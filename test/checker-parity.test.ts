'use strict';

import { expect } from 'chai';
import * as fs from 'fs';
import * as path from 'path';
import * as ts from 'typescript';
import { run } from '../src/cli';

const fixture = path.join(__dirname, 'fixtures', 'checker-parity');
const outputDir = path.join(fixture, '.tactica');
const compilerOptions = ts.parseJsonConfigFileContent(
	JSON.parse(fs.readFileSync(path.join(fixture, 'tsconfig.json'), 'utf8')),
	ts.sys,
	fixture
).options;

const filesUnder = (directory: string): string[] => {
	if (!fs.existsSync(directory)) {
		return [];
	}
	if (fs.statSync(directory).isFile()) {
		const result = directory.endsWith('.ts') ? [ directory ] : [];
		return result;
	}
	const result: string[] = [];
	for (const entry of fs.readdirSync(directory, { withFileTypes : true })) {
		const file = path.join(directory, entry.name);
		if (entry.isDirectory()) {
			result.push(...filesUnder(file));
		} else if (entry.isFile() && entry.name.endsWith('.ts')) {
			result.push(file);
		}
	}
	return result.sort();
};

const diagnosticsFor = (...directories: string[]): readonly ts.Diagnostic[] => {
	const rootNames = directories.flatMap(filesUnder);
	const program = ts.createProgram({ rootNames, options : compilerOptions });
	const result = program.getSemanticDiagnostics();
	return result;
};

const generate = (include: string[]): void => {
	fs.rmSync(outputDir, { recursive : true, force : true });
	const code = run({ project : path.join(fixture, 'tsconfig.json'), outputDir, include });
	expect(code).to.equal(0);
};

const generatedFiles = [ '.tactica/types.ts', '.tactica/registry.ts', '.tactica/index.ts' ].map(file => path.join(fixture, file));

describe('checker parity', function () {
	this.timeout(120000);

	it('keeps the builder control green for all 28 cases', () => {
		const diagnostics = diagnosticsFor(path.join(fixture, 'builder', 'src'));
		expect(diagnostics.map(diagnostic => ts.flattenDiagnosticMessageText(diagnostic.messageText, '\n'))).to.deep.equal([]);
	});

	it('passes every constructor parity case', () => {
		generate([ 'src/cases/', 'src/shared.ts' ]);
		const diagnostics = diagnosticsFor(
			path.join(fixture, 'src', 'shared.ts'),
			path.join(fixture, 'src', 'cases'),
			path.join(fixture, 'check', 'cases'),
			...generatedFiles
		);
		expect(diagnostics.map(diagnostic => ts.flattenDiagnosticMessageText(diagnostic.messageText, '\n'))).to.deep.equal([]);
	});

	it('passes 40 field types and keeps only the two documented limits', () => {
		generate([ 'src/fields/' ]);
		const diagnostics = diagnosticsFor(
			path.join(fixture, 'src', 'fields'),
			path.join(fixture, 'check', 'fields'),
			...generatedFiles
		);
		const failures = [ ...new Set(diagnostics.map(diagnostic => diagnostic.file?.fileName).filter(Boolean)) ];
		expect(failures.sort()).to.deep.equal([
			path.join(fixture, 'check', 'fields', 'Field36.ts'),
			path.join(fixture, 'check', 'fields', 'Field37.ts'),
		]);
	});

	it('does not crash or emit invalid TypeScript for the five bug repros', () => {
		generate([ 'src/repros/' ]);
		const diagnostics = diagnosticsFor(path.join(fixture, 'src', 'repros'), ...generatedFiles);
		expect(diagnostics.map(diagnostic => ts.flattenDiagnosticMessageText(diagnostic.messageText, '\n'))).to.deep.equal([]);
	});

	it('reads boolean and object config in every define and lazy form', () => {
		generate([ 'src/Configs.ts' ]);
		const { definitions } = JSON.parse(fs.readFileSync(path.join(outputDir, 'definitions.json'), 'utf8'));
		const expected = {
			CfgObject          : false,
			CfgFalse           : false,
			CfgFirstObject     : false,
			CfgFirstFalse      : false,
			CfgNoHandlerObject : false,
			CfgNoHandlerFalse  : false,
			CfgLazyObject      : false,
			CfgLazyFalse       : false,
		};
		for (const [ name, strictChain ] of Object.entries(expected)) {
			expect(definitions[ name ].strictChain, name).to.equal(strictChain);
		}
	});

	it('settles from absent and stale generated output', () => {
		const stateFile = path.join(fixture, 'src', 'Stateful.ts');
		const original = fs.readFileSync(stateFile, 'utf8');
		const settle = (): string[] => {
			let previous: string[] | undefined;
			for (let pass = 0; pass < 5; pass += 1) {
				const code = run({ project : path.join(fixture, 'tsconfig.json'), outputDir, include : [ 'src/Stateful.ts' ] });
				expect(code).to.equal(0);
				const current = generatedFiles.map(file => fs.readFileSync(file, 'utf8'));
				if (previous && current.every((text, index) => text === previous?.[ index ])) {
					return current;
				}
				previous = current;
			}
			throw new Error('Generated output did not settle after five passes');
		};
		try {
			fs.rmSync(outputDir, { recursive : true, force : true });
			const first = settle();

			fs.writeFileSync(stateFile, original
				.replace('type Shape = { size: number };', 'type Shape = { size: number; extra: boolean };')
				.replace('this.title = data.title;\n\tthis.count', 'this.heading = data.title;\n\tthis.count'));
			const third = settle();
			expect(third).to.not.deep.equal(first);
			const diagnostics = diagnosticsFor(...generatedFiles);
			expect(diagnostics.map(diagnostic => ts.flattenDiagnosticMessageText(diagnostic.messageText, '\n'))).to.deep.equal([]);
		} finally {
			fs.writeFileSync(stateFile, original);
			fs.rmSync(outputDir, { recursive : true, force : true });
		}
	});
});
