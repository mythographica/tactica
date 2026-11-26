#!/usr/bin/env node
'use strict';

import * as fs from 'fs';
import * as path from 'path';
import { createRequire } from 'module';
import * as ts from 'typescript';
import { MnemonicaAnalyzer } from './analyzer';
import { TopologicaAnalyzer } from './topologica-analyzer';
import {
	TypesGenerator, GraphReferenceResolver 
} from './generator';
import { TypesWriter } from './writer';
import { ModuleGraphBuilder } from './module-graph';
import { CreationGraphBuilder } from './creation-graph';
import {
	LocalScopeWalker, ScopeTypeResolver
} from './scopes';
import {
	resolveGraphTypeReference, TypeGraphImpl 
} from './graph';
import {
	TacticaConfig, TypeNode, EDSInfo, ScopeAnalysis, AnalyzeError
} from './types';
import { TacticaPlugin } from './plugins';

/**
 * CLI entry point for Tactica
 *
 * Runs the analyzer over a tsconfig project and writes .tactica/ output
 */

interface CLIOptions extends TacticaConfig {
	watch?: boolean;
	project?: string;
	help?: boolean;
	/** Custom topologica directories to scan */
	topologicaDirs?: string[];
	/** Add .js extensions to relative imports for ESM NodeNext resolution */
	esm?: boolean;
	/** Enable EDS (Execution Data Storage) tracking */
	eds?: boolean;
	/** Programmatic plugins; config-file plugins are appended after these */
	plugins?: TacticaPlugin[];
}

/**
 * Parse command line arguments
 */
function parseArgs (args: string[]): CLIOptions {
	const options: CLIOptions = {};

	for (let i = 0; i < args.length; i++) {
		const arg = args[ i ];

		switch (arg) {
		case '-w':
		case '--watch':
			options.watch = true;
			break;
		case '-p':
		case '--project':
			options.project = args[ ++i ];
			break;
		case '-o':
		case '--output':
			options.outputDir = args[ ++i ];
			break;
		case '-i':
		case '--include':
			options.include = (options.include || []).concat(args[ ++i ].split(','));
			break;
		case '-e':
		case '--exclude':
			options.exclude = (options.exclude || []).concat(args[ ++i ].split(','));
			break;
		case '-v':
		case '--verbose':
			options.verbose = true;
			break;
		case '-t':
		case '--topologica':
			options.topologicaDirs = (options.topologicaDirs || []).concat(args[ ++i ].split(','));
			break;
		case '--esm':
			options.esm = true;
			break;
		case '--eds':
			options.eds = true;
			break;
		case '--no-eds':
			options.eds = false;
			break;
		case '-h':
		case '--help':
			options.help = true;
			break;
		}
	}

	return options;
}

/**
 * Print help message
 */
function printHelp (): void {
	console.log(`
Tactica - Type definition generator for Mnemonica

Usage: tactica [options]

Options:
  -w, --watch               Watch for file changes and regenerate types
  -p, --project             Path to tsconfig.json (default: ./tsconfig.json)
  -o, --output              Output directory for generated types (default: .tactica)
  -i, --include             Comma-separated list of file patterns to include
  -e, --exclude             Comma-separated list of file patterns to exclude
  -t, --topologica          Comma-separated list of topologica directories to scan
  --esm                     Add .js extensions to relative imports (NodeNext ESM)
  --eds                     Enable EDS (Execution Data Storage) tracking
  --no-eds                  Disable EDS tracking
  -v, --verbose             Enable verbose logging
  -h, --help                Show this help message

Configuration:
  Framework instrumentation vocabulary is supplied by plugins. Place a
  .tactica.js (or tactica.config.js) next to your tsconfig.json:

      module.exports = { plugins: [ 'your-framework-adapter/tactica' ] };

  Entries are module specifiers (required relative to the config file) or
  inline plugin objects. Without plugins, instrumentation.json points = [].

Examples:
  tactica                              # Generate types.ts and registry.ts
  tactica --watch                      # Watch mode
  tactica --project ./src/tsconfig.json # Custom tsconfig path
  tactica --output ./types/mnemonica   # Custom output directory
  tactica --topologica ./src/ai-types  # Scan specific topologica directory
`);
}

/**
 * Find tsconfig.json
 */
function findTsConfig (projectPath?: string): string | undefined {
	if (projectPath) {
		if (fs.existsSync(projectPath)) {
			return projectPath;
		}
		throw new Error(`Project file not found: ${projectPath}`);
	}

	// Look for tsconfig.json in current directory and parent directories
	let currentDir = process.cwd();
	while (currentDir !== path.dirname(currentDir)) {
		const tsconfigPath = path.join(currentDir, 'tsconfig.json');
		if (fs.existsSync(tsconfigPath)) {
			return tsconfigPath;
		}
		currentDir = path.dirname(currentDir);
	}

	return undefined;
}

/**
 * Load TypeScript program from tsconfig
 */
function loadProgram (tsconfigPath: string): ts.Program {
	const configFile = ts.readConfigFile(tsconfigPath, ts.sys.readFile);

	if (configFile.error) {
		const errorText = ts.flattenDiagnosticMessageText(
			configFile.error.messageText,
			'\n'
		);
		throw new Error(`Error reading tsconfig: ${errorText}`);
	}

	// Tactica analyzes with its own bundled TypeScript, which may be newer
	// than the compiler the user's tsconfig was written for (e.g. a TS5-era
	// config carrying `baseUrl`, deprecated-errored by TS6's TS5101).
	// Analysis never emits user code, so deprecation errors are about the
	// user's build pipeline, not about analyzability — silence them for the
	// analysis program. Unconditional: a user-pinned older value ('5.0')
	// does not silence 6.0 deprecations and would still fatal below.
	const rawConfig = configFile.config ?? {};
	rawConfig.compilerOptions = {
		...rawConfig.compilerOptions,
		ignoreDeprecations : '6.0',
	};

	const parsedConfig = ts.parseJsonConfigFileContent(
		rawConfig,
		ts.sys,
		path.dirname(tsconfigPath)
	);

	if (parsedConfig.errors.length > 0) {
		const errorMessages = parsedConfig.errors.map(e =>
			ts.flattenDiagnosticMessageText(e.messageText, '\n'));
		throw new Error(`Error parsing tsconfig: ${errorMessages.join('\n')}`);
	}

	const program = ts.createProgram({
		rootNames : parsedConfig.fileNames,
		options   : parsedConfig.options,
	});

	return program;
}

/**
 * Look up a variable by name starting from a scope, walking outward through
 * parentScopeId. The innermost binding wins even when it carries no typePath
 * (shadowing honesty — an untyped local shadows a typed outer one).
 */
function resolveScopedVariableTypePath (
	name: string,
	scopeId: string,
	scopeAnalysis: ScopeAnalysis
): string | undefined {
	let current: string | undefined = scopeId;
	while (current) {
		const variable = scopeAnalysis.variables.get(`${current}#${name}`);
		if (variable) {
			const { typePath } = variable;
			return typePath;
		}
		current = scopeAnalysis.scopes.get(current)?.parentScopeId;
	}
	return undefined;
}

/**
 * Join data for mnemographica's wrappers layer: pin each wrap entry to the
 * scope holding its call site, and resolve the wrapped instance argument's
 * mnemonica type through the scope-variable chain.
 */
function attachWrapJoinData (
	eds: Map<string, EDSInfo[]>,
	scopeWalker: LocalScopeWalker,
	scopeAnalysis: ScopeAnalysis
): void {
	for (const entries of eds.values()) {
		for (const entry of entries) {
			if (entry.kind !== 'wrap') {
				continue;
			}
			const holderScopeId = scopeWalker.findHolderScopeId(entry.location);
			if (!holderScopeId) {
				continue;
			}
			entry.scopeId = holderScopeId;
			if (!entry.instanceArg) {
				continue;
			}
			const wrapsTypePath = resolveScopedVariableTypePath(
				entry.instanceArg,
				holderScopeId,
				scopeAnalysis
			);
			if (wrapsTypePath) {
				entry.wrapsTypePath = wrapsTypePath;
			}
		}
	}
}

/**
 * Render type hierarchy as an ASCII tree string.
 * Display-only: siblings are sorted by fullPath at render time (code-unit
 * order — default-collection PascalCase roots land before the
 * `collection_N::`-prefixed ones). The graph itself keeps discovery order;
 * hierarchy.json is unaffected.
 */
function renderTypeHierarchy (graph: TypeGraphImpl): string {
	const lines: string[] = [ 'Type Hierarchy (Trie):' ];

	function sortedByFullPath (nodes: TypeNode[]): TypeNode[] {
		const sorted = Array.from(nodes);
		sorted.sort((a, b) => {
			if (a.fullPath < b.fullPath) { return -1; }
			if (a.fullPath > b.fullPath) { return 1; }
			return 0;
		});
		return sorted;
	}

	function renderNode (node: TypeNode, prefix = '', isLast = true): void {
		const connector = isLast ? '└── ' : '├── ';
		// Use node.fullPath directly and convert dots to underscores
		const instanceName = node.fullPath.replace(/\./g, '_');
		lines.push(`${prefix}${connector}${instanceName}`);

		const children = sortedByFullPath(Array.from(node.children.values()));
		const newPrefix = prefix + (isLast ? '    ' : '│   ');

		for (let i = 0; i < children.length; i++) {
			renderNode(children[ i ], newPrefix, i === children.length - 1);
		}
	}

	const roots = sortedByFullPath(Array.from(graph.roots.values()));
	for (let i = 0; i < roots.length; i++) {
		renderNode(roots[ i ], '', i === roots.length - 1);
	}
	// Empty line at end
	lines.push('');

	const result = lines.join('\n');
	return result;
}

/**
 * Print type hierarchy to the console.
 */
function printTypeHierarchy (graph: TypeGraphImpl): void {
	const output = renderTypeHierarchy(graph);
	console.log(output);
}

/**
 * Check if @mnemonica/dive is present in package.json dependencies
 */
function hasDiveDependency (projectDir: string): boolean {
	const packageJsonPath = path.join(projectDir, 'package.json');
	if (!fs.existsSync(packageJsonPath)) {
		return false;
	}
	try {
		const content = fs.readFileSync(packageJsonPath, 'utf-8');
		const pkg = JSON.parse(content);
		const deps = pkg.dependencies || {};
		const devDeps = pkg.devDependencies || {};
		const peerDeps = pkg.peerDependencies || {};
		return '@mnemonica/dive' in deps || '@mnemonica/dive' in devDeps || '@mnemonica/dive' in peerDeps;
	} catch {
		return false;
	}
}

/**
 * Scan for topologica directory structures
 */
function scanTopologicaDirectories (projectDir: string, customDirs?: string[]): string[] {
	const dirs: string[] = [];

	// First, add custom directories if specified
	if (customDirs) {
		for (const dir of customDirs) {
			const dirPath = path.isAbsolute(dir) ? dir : path.join(projectDir, dir);
			if (fs.existsSync(dirPath) && fs.statSync(dirPath).isDirectory()) {
				dirs.push(dirPath);
			} else {
				console.warn(`Warning: Topologica directory not found: ${dirPath}`);
			}
		}
	}

	// Then auto-discover standard topologica directories
	const possibleDirs = [ 'ai-types', 'types', 'topologica-types' ];

	for (const dirName of possibleDirs) {
		const dirPath = path.join(projectDir, dirName);
		if (fs.existsSync(dirPath) && fs.statSync(dirPath).isDirectory()) {
			// Avoid duplicates
			if (!dirs.includes(dirPath)) {
				dirs.push(dirPath);
			}
		}
	}

	// Also scan src/ subdirectory
	const srcPath = path.join(projectDir, 'src');
	if (fs.existsSync(srcPath) && fs.statSync(srcPath).isDirectory()) {
		for (const dirName of possibleDirs) {
			const dirPath = path.join(srcPath, dirName);
			if (fs.existsSync(dirPath) && fs.statSync(dirPath).isDirectory()) {
				// Avoid duplicates
				if (!dirs.includes(dirPath)) {
					dirs.push(dirPath);
				}
			}
		}
	}

	return dirs;
}

/**
 * Config file candidates (eslint-style project config), searched next to
 * the resolved tsconfig first, then in the current working directory.
 */
const CONFIG_FILE_NAMES = [ '.tactica.js', 'tactica.config.js' ];

interface TacticaConfigFile {
	plugins?: Array<TacticaPlugin | string>;
}

/**
 * Load framework-vocabulary plugins: programmatic options first, then the
 * project config file. String entries are module specifiers required
 * relative to the config file (e.g. an adapter package's plugin subpath).
 * Without a config file and without programmatic plugins the analyzer
 * stays framework-blind and instrumentation.json carries empty points.
 */
function loadTacticaPlugins (projectDir: string, options: CLIOptions): TacticaPlugin[] {
	const plugins: TacticaPlugin[] = [ ...(options.plugins || []) ];

	const searchDirs = [ projectDir ];
	const cwd = process.cwd();
	if (cwd !== projectDir) {
		searchDirs.push(cwd);
	}

	let configPath: string | undefined;
	for (const dir of searchDirs) {
		for (const name of CONFIG_FILE_NAMES) {
			const candidate = path.join(dir, name);
			if (fs.existsSync(candidate)) {
				configPath = candidate;
				break;
			}
		}
		if (configPath) {
			break;
		}
	}

	if (!configPath) {
		return plugins;
	}

	// createRequire anchored at the config file: the config's own imports
	// and string plugin specifiers resolve against the project's modules
	const configRequire = createRequire(configPath);
	const loaded = configRequire(configPath);
	const config: TacticaConfigFile = loaded && typeof loaded === 'object' && 'default' in loaded
		? loaded.default
		: loaded;
	const entries = config && Array.isArray(config.plugins) ? config.plugins : [];

	for (const entry of entries) {
		if (typeof entry !== 'string') {
			plugins.push(entry);
			continue;
		}
		const mod = configRequire(entry);
		const plugin: TacticaPlugin = mod && typeof mod === 'object' && 'default' in mod
			? mod.default
			: mod;
		plugins.push(plugin);
	}

	if (options.verbose) {
		const names = plugins.map(plugin => plugin.name || '(unnamed)').join(', ');
		console.log(`Loaded tactica config: ${configPath} (plugins: ${names || 'none'})`);
	}

	return plugins;
}

/**
 * Run type generation. Returns 0 on success; 1 when the graph identity law
 * aborted the run (failures printed, no .tactica output written).
 */
function run (options: CLIOptions): number {
	const tsconfigPath = findTsConfig(options.project);

	if (!tsconfigPath) {
		console.error('Error: Could not find tsconfig.json');
		process.exit(1);
	}

	if (options.verbose) {
		console.log(`Using tsconfig: ${tsconfigPath}`);
	}

	// Framework vocabulary arrives via plugins — a config file next to the
	// tsconfig (or in cwd) and/or programmatic options. None loaded means
	// the analyzer detects zero instrumentation points.
	const plugins = loadTacticaPlugins(path.dirname(path.resolve(tsconfigPath)), options);

	// Load TypeScript program
	const program = loadProgram(tsconfigPath);

	// Create analyzer
	const analyzer = new MnemonicaAnalyzer(program, plugins);

	// Determine output directories for exclusion
	const outputDirs = generatedOutputDirs(options, tsconfigPath);
	const [ outputDirPath, conventionalOutputDir ] = outputDirs;
	// a handler importing from either dir names its own generated type
	analyzer.setGeneratedOutputDirs(outputDirs);
	analyzer.setEsmMode(!!options.esm);

	// Collect source files to analyze
	const sourceFiles: ts.SourceFile[] = [];
	for (const sourceFile of program.getSourceFiles()) {
		if (sourceFile.isDeclarationFile) {
			continue;
		}

		const absoluteFileName = path.resolve(process.cwd(), sourceFile.fileName);
		if (absoluteFileName.startsWith(outputDirPath + path.sep) ||
			absoluteFileName.startsWith(conventionalOutputDir + path.sep)) {
			continue;
		}

		// Check exclude patterns
		if (options.exclude) {
			const shouldExclude = options.exclude.some(pattern =>
				sourceFile.fileName.includes(pattern.replace(/\*/g, '')));
			if (shouldExclude) {
				continue;
			}
		}

		// Check include patterns
		if (options.include && options.include.length > 0) {
			const shouldInclude = options.include.some(pattern =>
				sourceFile.fileName.includes(pattern.replace(/\*/g, '')));
			if (!shouldInclude) {
				continue;
			}
		}

		sourceFiles.push(sourceFile);
	}

	// Scan for topologica directory structures FIRST
	const projectDir = path.dirname(tsconfigPath);
	const topologicaDirs = scanTopologicaDirectories(projectDir, options.topologicaDirs);

	if (topologicaDirs.length > 0 && options.verbose) {
		console.log(`Found topologica directories: ${topologicaDirs.join(', ')}`);
	}

	// Analyze topologica directories BEFORE usage collection
	const topologicaAnalyzer = new TopologicaAnalyzer();
	const topologicaTypes = new Map<string, import('./types').TypeNode>();
	for (const dir of topologicaDirs) {
		const result = topologicaAnalyzer.analyzeDirectory(dir);
		if (result.types.size > 0) {
			// Collect topologica types for definitions and usage tracking
			for (const [ typePath, node ] of result.types) {
				topologicaTypes.set(typePath, node);
			}
			if (options.verbose) {
				console.log(`Added ${result.types.size} types from ${dir}`);
			}
		}
		if (result.errors.length > 0 && options.verbose) {
			result.errors.forEach(err => console.warn(`[Topologica] ${err}`));
		}
	}

	// Add topologica types to analyzer so they're available for usage detection
	// Process in order of path depth (parents first) to ensure proper hierarchy
	const sortedTypes = Array.from(topologicaTypes.entries()).sort((a, b) => {
		const depthA = (a[ 0 ].match(/\./g) || []).length;
		const depthB = (b[ 0 ].match(/\./g) || []).length;
		return depthA - depthB;
	});
	for (const [ typePath, node ] of sortedTypes) {
		analyzer.addTopologicaType(typePath, node);
	}

	// First pass: collect all definitions.
	// Module-scope tracking (imports/exports for modules.json) happens in the
	// same pass — it needs only the AST, not the collected definitions.
	const moduleGraphBuilder = new ModuleGraphBuilder(program);
	// Analyzer errors (e.g. an unnamed lazy() call) never abort the run —
	// the offending call is simply skipped — but they are ALWAYS printed,
	// once each: both passes visit the same call sites, so dedupe by key.
	const analyzerErrors: AnalyzeError[] = [];
	for (const sourceFile of sourceFiles) {
		if (options.verbose) {
			console.log(`Analyzing (definitions): ${sourceFile.fileName}`);
		}

		try {
			const definitionsPass = analyzer.analyzeFile(sourceFile);
			analyzerErrors.push(...definitionsPass.errors);
			moduleGraphBuilder.addFile(sourceFile);
		} catch (err) {
			console.error(`Error analyzing ${sourceFile.fileName}:`, err);
			throw err;
		}
	}

	// Second pass: collect usages (now all definitions are known, including topologica)
	analyzer.resetUsages();
	for (const sourceFile of sourceFiles) {
		if (options.verbose) {
			console.log(`Analyzing (usages): ${sourceFile.fileName}`);
		}

		try {
			const usagesPass = analyzer.analyzeFile(sourceFile);
			analyzerErrors.push(...usagesPass.errors);
		} catch (err) {
			console.error(`Error analyzing ${sourceFile.fileName}:`, err);
			throw err;
		}
	}

	const seenWarnings = new Set<string>();
	for (const analyzerError of analyzerErrors) {
		const key = `${analyzerError.file}:${analyzerError.line}:${analyzerError.column}:${analyzerError.message}`;
		if (seenWarnings.has(key)) {
			continue;
		}
		seenWarnings.add(key);
		const relFile = path.relative(projectDir, analyzerError.file);
		console.warn(`tactica: ${relFile}:${analyzerError.line}:${analyzerError.column} ${analyzerError.message}`);
	}

	// Generate types from mnemonica analysis
	// Note: topologica types are already added to the analyzer's graph via addTopologicaType()
	const graph = analyzer.getGraph();

	// Path-aware graph reference resolution (identity law): the generator
	// resolves names through the same relative-first/root/unique tiers the
	// analyzer uses; the analyzer's own value/import tiers already vetted the
	// type strings during extraction
	const referenceResolver: GraphReferenceResolver = (simpleName, anchor) => {
		const refResult = resolveGraphTypeReference(graph, simpleName, anchor);
		if (refResult.status === 'unique') {
			return refResult.node;
		}
		if (refResult.status === 'ambiguous') {
			return 'ambiguous';
		}
		return undefined;
	};
	const generator = new TypesGenerator(
		graph,
		options.esm,
		options.outputDir,
		referenceResolver,
		analyzer.getBuilderValues(),
		analyzer.getHoistedTypes()
	);

	// Generate everything into memory FIRST — the hard-fail law below may
	// abort the run, and no .tactica output at all may be written then
	const generatedTypes = generator.generateTypesFile();
	const registryTypes = generator.generateTypeRegistry();

	// HARD FAIL (graph identity law): same-namespace duplicate mnemonica
	// definitions, plus graph references that stay ambiguous after
	// path-aware resolution or resolve to nothing. Print every failure with
	// all its locations and write NO .tactica output at all.
	const fatalErrors = [ ...analyzer.getResolutionErrors(), ...generator.getResolutionErrors() ];
	if (fatalErrors.length > 0) {
		const seen = new Set<string>();
		let printed = 0;
		for (const error of fatalErrors) {
			const key = `${error.message}|${error.locations.join('|')}`;
			if (seen.has(key)) {
				continue;
			}
			seen.add(key);
			printed++;
			console.error(`tactica: ${error.message}`);
			for (const location of error.locations) {
				console.error(`  at ${location}`);
			}
		}
		console.error(`tactica: aborting — ${printed} resolution failure(s); no .tactica output written`);
		return 1;
	}

	// Project root anchors the relative paths the writer emits: .tactica
	// output must stay portable when the checkout moves between machines.
	// resolve() both sides — tsconfigPath itself may be relative.
	const projectRoot = path.resolve(process.cwd(), path.dirname(tsconfigPath));
	const writer = new TypesWriter(options.outputDir, projectRoot);
	// One run: the files below are written together at commit(), or not
	// at all when only their generatedAt stamps would change
	writer.begin();

	const outputPath = writer.writeTypesFile(generatedTypes);
	const registryPath = writer.writeTo('registry.ts', registryTypes.content);

	// Generate index.ts to export everything
	const indexContent = `// Generated by @mnemonica/tactica - DO NOT EDIT
// Export all generated types

export * from './types${options.esm ? '.js' : ''}';
export * from './registry${options.esm ? '.js' : ''}';
`;
	writer.writeTo('index.ts', indexContent);

	if (options.verbose) {
		console.log(`Generated registry.ts at: ${registryPath}`);
	}

	// Generate definitions.json and usages.json for code navigation
	// Include both mnemonica and topologica definitions
	const definitions = new Map(analyzer.getDefinitions());
	const usages = new Map(analyzer.getUsages());
	
	// Add topologica types to definitions
	for (const [ fullPath, typeNode ] of topologicaTypes) {
		// Skip if already exists (prefer mnemonica's analysis)
		if (definitions.has(fullPath)) {
			continue;
		}
		
		const definition: import('./types').DefinitionInfo = {
			name        : typeNode.name,
			location    : `${typeNode.sourceFile}:${typeNode.line}:${typeNode.column}`,
			kind        : 'define',
			parent      : typeNode.parent ? typeNode.parent.fullPath : null,
			strictChain : true,
			blockErrors : false
		};
		definitions.set(fullPath, definition);
	}

	// Local-scope walk (instrumentation walker Phase 2): function/method/arrow
	// scopes only (no block scopes — decision 5), variables with isMutable and
	// reassignment sites (decision 6). Runs after definitions are known so
	// variable typePaths can resolve; holderScopeId is attached to usages
	// before they are written.
	const scopeWalker = new LocalScopeWalker();
	for (const sourceFile of sourceFiles) {
		scopeWalker.addFile(sourceFile);
	}
	const scopeResolver: ScopeTypeResolver = {
		resolveByName : (name: string): string | undefined => {
			if (definitions.has(name)) {
				return name;
			}
			let found: string | undefined;
			for (const [ fullPath, definition ] of definitions) {
				if (definition.name !== name) {
					continue;
				}
				if (found) {
					// Ambiguous name — refuse to guess
					return undefined;
				}
				found = fullPath;
			}
			return found;
		},
		hasPath : (fullPath: string): boolean => {
			const result = definitions.has(fullPath);
			return result;
		},
		// The analyzer's own lookup law, against the same complete graph the
		// usages pass resolved with — a lookup() initializer the analyzer
		// accepted (e.g. an imported Holder.lookup('Token')) lands the same
		// fullPath in scopes.json instead of starving the creation-graph
		// anchors. Rejected lookups stay typePath-less here; the analyzer
		// already hard-failed the run above.
		resolveLookup : (call: ts.CallExpression): string | undefined => {
			const resolved = analyzer.resolveLookupCallPath(call);
			return resolved;
		},
	};
	const scopeAnalysis = scopeWalker.build(scopeResolver);
	LocalScopeWalker.attachHolderScopeIds(usages, scopeWalker);

	const definitionsPath = writer.writeDefinitionsFile(definitions, graph);
	const usagesPath = writer.writeUsagesFile(usages);

	if (options.verbose) {
		console.log(`Generated definitions.json at: ${definitionsPath}`);
		console.log(`Generated usages.json at: ${usagesPath}`);
	}

	// Determine EDS setting: explicit flag > auto-detect dive > default off
	let enableEDS = options.eds;
	if (enableEDS === undefined) {
		enableEDS = hasDiveDependency(projectDir);
	}

	if (enableEDS) {
		const eds = analyzer.getEDSUsages();
		attachWrapJoinData(eds, scopeWalker, scopeAnalysis);
		const edsPath = writer.writeEDSFile(eds);
		if (options.verbose) {
			console.log(`Generated eds.json at: ${edsPath}`);
		}
	}

	// Always generate flow.json (native instance usage tracking)
	const flow = analyzer.getFlowUsages();
	const flowPath = writer.writeFlowFile(flow);
	if (options.verbose) {
		const flowCount = Array.from(flow.values()).reduce((sum, arr) => sum + arr.length, 0);
		console.log(`Generated flow.json at: ${flowPath} (${flowCount} flow entries)`);
	}

	// Always generate modules.json (module-scope graph: imports/exports,
	// dependencies, cycles, cross-module mnemonica-type edges)
	const definedTypesByFile = new Map<string, string[]>();
	for (const [ fullPath, definition ] of definitions) {
		const { location } = definition;
		const lastColon = location.lastIndexOf(':');
		const prevColon = location.lastIndexOf(':', lastColon - 1);
		const file = location.slice(0, prevColon);
		const list = definedTypesByFile.get(file) ?? [];
		list.push(fullPath);
		definedTypesByFile.set(file, list);
	}
	const moduleGraph = moduleGraphBuilder.build(definedTypesByFile);
	const modulesPath = writer.writeModulesFile(moduleGraph);
	if (options.verbose) {
		const moduleCount = moduleGraph.modules.size;
		const edgeCount = moduleGraph.edges.length;
		console.log(`Generated modules.json at: ${modulesPath} (${moduleCount} modules, ${edgeCount} edges)`);
	}

	// Always generate scopes.json (local-scope walker: scopes, variables,
	// reassignment flow-termination points)
	const scopesPath = writer.writeScopesFile(scopeAnalysis);
	if (options.verbose) {
		const scopeCount = scopeAnalysis.scopes.size;
		const variableCount = scopeAnalysis.variables.size;
		console.log(`Generated scopes.json at: ${scopesPath} (${scopeCount} scopes, ${variableCount} variables)`);
	}

	// The inside-out creation walk (instrumentation walker Phase 3): anchors
	// are the instantiation usages; callers are followed same-file and
	// cross-file (module graph, barrels chased) until only starters remain.
	const sourceFilesByPath = new Map<string, ts.SourceFile>();
	for (const sourceFile of sourceFiles) {
		sourceFilesByPath.set(path.resolve(sourceFile.fileName), sourceFile);
	}
	const creationGraphBuilder = new CreationGraphBuilder(moduleGraph, scopeAnalysis, scopeWalker, sourceFilesByPath);
	const creationGraph = creationGraphBuilder.build(usages);

	// Always generate instrumentation.json (framework lifecycle crossroads
	// from the loaded plugins — syntactic detection needs no dive
	// dependency, unlike eds.json). v2 carries the creation graph
	// alongside the points.
	const instrumentation = analyzer.getInstrumentationPoints();
	const instrumentationPath = writer.writeInstrumentationFile(instrumentation, creationGraph);
	if (options.verbose) {
		const nodeCount = creationGraph.nodes.length;
		const edgeCount = creationGraph.edges.length;
		const anchorCount = creationGraph.anchors.length;
		console.log(`Generated instrumentation.json at: ${instrumentationPath} (${instrumentation.length} points)`);
		console.log(`  creation graph: ${nodeCount} nodes, ${edgeCount} edges, ${anchorCount} anchors`);
	}

	// Always generate control.json (lethe contract, format 1.2): the same
	// creation graph and points as instrumentation.json, rendered under the
	// cross-language `callers`/`points` keys.
	const controlPath = writer.writeControlFile(instrumentation, creationGraph);
	if (options.verbose) {
		console.log(`Generated control.json at: ${controlPath}`);
	}

	// Generate hierarchy.json (structured) and hierarchy.txt (ASCII tree) for the Trie
	const hierarchyRoots = graph.toHierarchy();
	const hierarchyJsonPath = writer.writeHierarchyFile(hierarchyRoots);
	const hierarchyText = renderTypeHierarchy(graph);
	const hierarchyTxtPath = writer.writeTo('hierarchy.txt', hierarchyText);
	if (options.verbose) {
		console.log(`Generated hierarchy.json at: ${hierarchyJsonPath}`);
		console.log(`Generated hierarchy.txt at: ${hierarchyTxtPath}`);
	}

	// Always generate collections.json (the collection manifest: ids, display
	// names, Option-B registry interfaces, call sites — the id↔interface join
	// key between the prefixed graph outputs and the types.ts aliases)
	const collectionsPath = writer.writeCollectionsFile(analyzer.getCollectionsManifest());
	if (options.verbose) {
		console.log(`Generated collections.json at: ${collectionsPath}`);
	}

	const written = writer.commit();
	const unchangedNote = written ? '' : ' (unchanged, nothing written)';

	if (options.verbose) {
		console.log(`Generated types at: ${outputPath}${unchangedNote}`);
		console.log('Mode: types file (default)');
		console.log(`Found ${generatedTypes.types.length} types:`);
		printTypeHierarchy(graph);
	} else {
		const shownDir = options.outputDir || '.tactica';
		console.log(`Generated ${generatedTypes.types.length} types at ${shownDir}${unchangedNote}`);
	}

	return 0;
}

/**
 * The directories tactica writes, as absolute paths: the --output dir and
 * the project-conventional .tactica dir (next to tsconfig). The conventional
 * one is ALWAYS excluded, even when --output points elsewhere: generated
 * files are never project source. resolve() both sides — tsconfigPath may
 * be relative ('./tsconfig.json') while file names are absolute
 */
function generatedOutputDirs (options: CLIOptions, tsconfigPath: string): [ string, string ] {
	const outputDirPath = path.resolve(process.cwd(), options.outputDir || '.tactica');
	const conventionalOutputDir = path.resolve(process.cwd(), path.dirname(tsconfigPath), '.tactica');
	const result: [ string, string ] = [ outputDirPath, conventionalOutputDir ];
	return result;
}

/**
 * chokidar options for watch mode. The initial run has already happened,
 * so existing files are not reported as added (ignoreInitial: one full
 * run per existing file otherwise). The directories tactica writes are
 * always ignored, whatever the include/exclude globs say: a written file
 * would trigger another run.
 */
function watchOptions (options: CLIOptions, tsconfigPath: string): {
	cwd           : string;
	ignored       : (string | ((filePath: string) => boolean))[];
	ignoreInitial : boolean;
	persistent    : boolean;
} {
	const projectDir = path.dirname(tsconfigPath);
	const outputDirs = generatedOutputDirs(options, tsconfigPath);
	const ignorePaths = options.exclude || [ '**/*.d.ts', 'node_modules/**', '.tactica/**' ];
	// chokidar passes paths joined with cwd; resolve() covers relative ones
	const isGenerated = (filePath: string): boolean => {
		const absolute = path.resolve(projectDir, filePath);
		const inside = outputDirs.some(dir => absolute === dir || absolute.startsWith(dir + path.sep));
		return inside;
	};
	const result = {
		cwd           : projectDir,
		ignored       : [ ...ignorePaths, isGenerated ],
		ignoreInitial : true,
		persistent    : true,
	};
	return result;
}

/**
 * Watch mode
 */
function watch (options: CLIOptions): void {
	console.log('Starting watch mode...');

	// Initial run
	run(options);

	// Set up file watching
	const chokidar = require('chokidar');
	const tsconfigPath = findTsConfig(options.project);

	if (!tsconfigPath) {
		console.error('Error: Could not find tsconfig.json');
		process.exit(1);
	}

	const watchPaths = options.include || [ '**/*.ts' ];
	const watcher = chokidar.watch(watchPaths, watchOptions(options, tsconfigPath));

	watcher.on('change', (filePath: string) => {
		if (options.verbose) {
			console.log(`File changed: ${filePath}`);
		}
		run(options);
	});

	watcher.on('add', (filePath: string) => {
		if (options.verbose) {
			console.log(`File added: ${filePath}`);
		}
		run(options);
	});

	console.log('Watching for changes... (Press Ctrl+C to stop)');
}

/**
 * Main entry point
 */
function main (): void {
	const args = process.argv.slice(2);
	const options = parseArgs(args);

	if (options.help) {
		printHelp();
		process.exit(0);
	}

	try {
		if (options.watch) {
			watch(options);
		} else {
			const code = run(options);
			if (code) {
				process.exit(code);
			}
		}
	} catch (error) {
		console.error('Error:', error instanceof Error ? error.message : error);
		process.exit(1);
	}
}

// Run if executed directly
if (require.main === module) {
	main();
}

export {
	main, run, watch, parseArgs, watchOptions
};
