'use strict';

import { expect } from 'chai';
import * as fs from 'fs';
import * as os from 'os';
import * as path from 'path';
import * as ts from 'typescript';
import { run } from '../src/cli';

interface ProjectResult {
	code: number;
	registry: string;
	types: string;
	definitions: Record<string, { strictChain: boolean; args?: { type: string }[] }>;
	diagnostics: readonly ts.Diagnostic[];
	warnings: string[];
}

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

const makeProject = (files: Record<string, string>, options: { esm?: boolean; nodeNext?: boolean; links?: Record<string, string> } = {}): ProjectResult => {
	const directory = fs.mkdtempSync(path.join(os.tmpdir(), 'tactica-edges-'));
	for (const [ file, text ] of Object.entries(files)) {
		const target = path.join(directory, file);
		fs.mkdirSync(path.dirname(target), { recursive : true });
		fs.writeFileSync(target, text);
	}
	for (const [ link, target ] of Object.entries(options.links ?? {})) {
		const linkPath = path.join(directory, link);
		fs.mkdirSync(path.dirname(linkPath), { recursive : true });
		fs.symlinkSync(path.resolve(directory, target), linkPath, 'dir');
	}
	const compilerOptions: Record<string, unknown> = {
		target                 : 'ES2022',
		module                 : options.nodeNext ? 'NodeNext' : 'ESNext',
		moduleResolution       : options.nodeNext ? 'NodeNext' : 'Bundler',
		strict                 : true,
		noEmit                 : true,
		skipLibCheck           : true,
		experimentalDecorators : true,
		baseUrl                : directory,
		paths                  : { mnemonica : [ path.resolve(__dirname, '../node_modules/mnemonica/build/index.d.ts') ] },
	};
	const tsconfig = path.join(directory, 'tsconfig.json');
	fs.writeFileSync(tsconfig, JSON.stringify({ compilerOptions, include : [ 'src/**/*', '.tactica/**/*', 'check.ts' ] }));
	const outputDir = path.join(directory, '.tactica');
	const warnings: string[] = [];
	const originalWarn = console.warn;
	console.warn = (...args: unknown[]): void => {
		warnings.push(args.map(String).join(' '));
	};
	let code = 1;
	try {
		code = run({ project : tsconfig, outputDir, esm : options.esm });
	} finally {
		console.warn = originalWarn;
	}
	const read = (name: string): string => {
		const file = path.join(outputDir, name);
		const result = fs.existsSync(file) ? fs.readFileSync(file, 'utf8') : '';
		return result;
	};
	const parsed = ts.parseJsonConfigFileContent(JSON.parse(fs.readFileSync(tsconfig, 'utf8')), ts.sys, directory);
	const program = ts.createProgram({ rootNames : filesUnder(directory), options : parsed.options });
	const diagnostics = program.getSemanticDiagnostics();
	const result: ProjectResult = {
		code,
		registry    : read('registry.ts'),
		types       : read('types.ts'),
		definitions : JSON.parse(read('definitions.json') || '{"definitions":{}}').definitions,
		diagnostics,
		warnings,
	};
	fs.rmSync(directory, { recursive : true, force : true });
	return result;
};

const A = 'import { define } from \'mnemonica\';\n';

describe('checker edge cases', function () {
	this.timeout(120000);

	it('uses string literal types for names and skips dynamic strings and objects', () => {
		const dynamic = makeProject({ 'src/m.ts' : `${A}declare function pick (): string;\nconst widgetName = pick();\ndefine(widgetName, function (this: { a: number }) { this.a = 1; });` });
		expect(dynamic.registry).to.not.include('widgetName');
		const object = makeProject({ 'src/m.ts' : `${A}const table = { a: 1 };\n// @ts-expect-error not a name\ndefine(table, function (this: { a: number }) { this.a = 1; });` });
		expect(object.registry).to.not.include('table');
		const changing = makeProject({ 'src/m.ts' : `${A}let part = 'First';\npart = 'Second';\ndefine(part, function (this: { a: number }) { this.a = 1; });` });
		expect(changing.registry).to.not.include('First');
		const parameter = makeProject({ 'src/m.ts' : `${A}export function reg (label: string) { define(label, function (this: { a: number }) { this.a = 1; }); }` });
		expect(parameter.registry).to.not.include('label');
		const literal = makeProject({ 'src/m.ts' : `${A}declare function pick (): 'Widget';\nconst widgetName = pick();\ndefine(widgetName, function (this: { a: number }) { this.a = 1; });` });
		expect(literal.registry).to.include('Widget');
	});

	it('erases generic parameters to unknown or their constraint', () => {
		const inline = makeProject({ 'src/m.ts' : `${A}define('Widget', function <T> (this: { v: T }, v: T) { this.v = v; });` });
		expect(inline.types).to.include('v: unknown;');
		expect(inline.types).to.not.include('v: T;');
		const constrained = makeProject({ 'src/m.ts' : `${A}function Widget<T extends string> (this: { v: T }, v: T) { this.v = v; }\ndefine('Widget', Widget);` });
		expect(constrained.types).to.include('v: string;');
		const list = makeProject({ 'src/m.ts' : `${A}function Widget<T> (this: { v: T[] }, v: T[]) { this.v = v; }\ndefine('Widget', Widget);` });
		expect(list.types).to.include('v: unknown[];');
		const withDefault = makeProject({ 'src/m.ts' : `${A}function Widget<T = number> (this: { v: T }, v: T) { this.v = v; }\ndefine('Widget', Widget);` });
		expect(withDefault.types).to.include('v: unknown;');
		const boxed = makeProject({ 'src/m.ts' : `${A}class Box<T> { v: T; constructor (v: T) { this.v = v; } }\ndefine('Widget', Box);` });
		expect(boxed.types).to.include('v: unknown;');
		expect(boxed.registry).to.include('[v: unknown]');
		expect(boxed.registry).to.not.include('Box<T>');
		const boundBox = makeProject({ 'src/m.ts' : `${A}class BoundBox<T extends string> { v: T; constructor (v: T) { this.v = v; } }\ndefine('Widget', BoundBox);` });
		expect(boundBox.types, boundBox.types).to.include('v: string;');
		expect(boundBox.registry).to.include('[v: string]');
	});

	it('adds NodeNext extensions to generated relative imports', () => {
		const result = makeProject({
			'package.json' : '{"type":"module"}',
			'src/shape.ts' : 'export interface Shape { x: number }\n',
			'src/m.ts'     : `${A}import type { Shape } from './shape.js';\ndefine('Widget', function (this: { s: Shape }, s: Shape) { this.s = s; });`,
		}, { esm : true, nodeNext : true });
		expect(result.types).to.include('import(\'../src/shape.js\').Shape');
		expect(result.diagnostics, result.diagnostics.map(item => ts.flattenDiagnosticMessageText(item.messageText, '\n')).join('\n')).to.have.length(0);
	});

	it('writes package imports only when they resolve from the output folder', () => {
		const flat = makeProject({
			'node_modules/kit/package.json' : '{"name":"kit","types":"index.d.ts"}',
			'node_modules/kit/index.d.ts'   : 'export interface Shape { x: number }\n',
			'src/m.ts'                      : `${A}import type { Shape } from 'kit';\ndefine('Widget', function (this: { s: Shape }, s: Shape) { this.s = s; });`,
		});
		expect(flat.types).to.include('import(\'kit\').Shape');
		const subpath = makeProject({
			'node_modules/kit/package.json' : '{"name":"kit","types":"index.d.ts"}',
			'node_modules/kit/index.d.ts'   : 'export {};\n',
			'node_modules/kit/sub.d.ts'     : 'export interface Shape { x: number }\n',
			'src/m.ts'                      : `${A}import type { Shape } from 'kit/sub';\ndefine('Widget', function (this: { s: Shape }, s: Shape) { this.s = s; });`,
		});
		expect(subpath.types).to.include('import(\'kit/sub\').Shape');
		/* eslint-disable key-spacing */
		const nested = makeProject({
			'node_modules/kit/package.json'                    : '{"name":"kit","types":"index.d.ts"}',
			'node_modules/kit/index.d.ts'                      : 'import { Shape } from "dep";\nexport type Holder = { s: Shape };\n',
			'node_modules/kit/node_modules/dep/package.json'     : '{"name":"dep","types":"index.d.ts"}',
			'node_modules/kit/node_modules/dep/index.d.ts'       : 'export interface Shape { x: number }\n',
			'src/m.ts'                                         : `${A}import type { Holder } from 'kit';\ndefine('Widget', function (this: { s: Holder['s'] }, s: Holder['s']) { this.s = s; });`,
		});
		expect(nested.types).to.include('{ x: number }');
		expect(nested.types).to.not.include('import(\'kit\').Shape');
		/* eslint-enable key-spacing */
		const pnpm = makeProject({
			'node_modules/.pnpm/kit@1.0.0/node_modules/kit/package.json' : '{"name":"kit","types":"index.d.ts"}',
			'node_modules/.pnpm/kit@1.0.0/node_modules/kit/index.d.ts'   : 'export interface Shape { x: number }\n',
			'src/m.ts'                                                   : `${A}import type { Shape } from 'kit';\ndefine('Widget', function (this: { s: Shape }, s: Shape) { this.s = s; });`,
		}, { links : { 'node_modules/kit' : 'node_modules/.pnpm/kit@1.0.0/node_modules/kit' } });
		expect(pnpm.types).to.include('import(\'kit\').Shape');
		expect(pnpm.types).to.not.include('import(\'.pnpm\').Shape');
		expect(pnpm.diagnostics, pnpm.diagnostics.map(item => ts.flattenDiagnosticMessageText(item.messageText, '\n')).join('\n')).to.have.length(0);
		const scopedTypes = makeProject({
			'node_modules/@types/scope__kit/package.json' : '{"name":"@types/scope__kit","types":"index.d.ts"}',
			'node_modules/@types/scope__kit/index.d.ts'   : 'export interface Shape { x: number }\n',
			'src/m.ts'                                    : `${A}import type { Shape } from '@scope/kit';\ndefine('Widget', function (this: { s: Shape }, s: Shape) { this.s = s; });`,
		});
		expect(scopedTypes.types).to.include('import(\'@scope/kit\').Shape');
	});

	it('prints deep shapes without a fixed depth cut and avoids local-name collisions', () => {
		const declarations = [ 'interface D0 { m: number }' ];
		for (let index = 1; index <= 110; index += 1) {
			declarations.push(`interface D${index} { a: D${index - 1} }`);
		}
		const deep = makeProject({ 'src/m.ts' : `${A}${declarations.join('\n')}\ndefine('Widget', function (this: { d: D110 }) { void this; });` });
		expect(deep.types, deep.types).to.include('m: number');
		expect(deep.types).to.not.include('unknown');
		const clash = makeProject({ 'src/m.ts' : `${A}interface Item { next: Item | null }\ndefine('Local_1', function (this: { item: Item }, item: Item) { this.item = item; });` });
		expect(clash.types).to.include('Local_2');
		expect(clash.diagnostics, clash.diagnostics.map(item => ts.flattenDiagnosticMessageText(item.messageText, '\n')).join('\n')).to.have.length(0);
	});

	it('reads this and written parameters even when a parameter has no type', () => {
		const optional = makeProject({ 'src/m.ts' : `${A}define('Widget', function (this: { v: number; tags: readonly string[] }, v = 5) { this.v = Number(v); this.tags = []; });` });
		expect(optional.types).to.include('tags: readonly string[];');
		expect(optional.registry).to.include('[v?: unknown]');
		const rest = makeProject({ 'src/m.ts' : `${A}define('Widget', function (this: { tags: readonly string[] }, ...rest) { this.tags = rest.map(String); });` });
		expect(rest.types).to.include('tags: readonly string[];');
		expect(rest.registry).to.include('...rest: unknown[]');
	});

	it('names the skipped parent in the unknown-parent warning', () => {
		const result = makeProject({ 'src/m.ts' : `${A}const Parent = unknown;\nParent.define('Part', function (this: { b: number }) { this.b = 1; });` });
		expect(result.warnings.join('\n')).to.include('Part');
		expect(result.warnings.join('\n')).to.include('parent type is unknown');
	});

	it('follows parent symbols without resolving their define calls', () => {
		const renamed = makeProject({
			'src/p.ts'     : `${A}export const Widget = define('Widget', function (this: { a: number }) { this.a = 1; });`,
			'src/index.ts' : 'export { Widget as Gadget } from \'./p\';',
			'src/m.ts'     : 'import { Gadget } from \'./index\';\nGadget.define(\'Part\', function (this: { b: number }) { this.b = 1; });',
		});
		expect(renamed.registry).to.include('\'Widget.Part\'');
		const namespace = makeProject({
			'src/p.ts' : `${A}export const Widget = define('Widget', function (this: { a: number }) { this.a = 1; });`,
			'src/m.ts' : 'import * as p from \'./p\';\np.Widget.define(\'Part\', function (this: { b: number }) { this.b = 1; });',
		});
		expect(namespace.registry).to.include('\'Widget.Part\'');
		const objectHeld = makeProject({ 'src/m.ts' : `${A}const kit = { Widget: define('Widget', function (this: { a: number }) { this.a = 1; }) };\nkit.Widget.define('Part', function (this: { b: number }) { this.b = 1; });` });
		expect(objectHeld.registry).to.include('\'Widget.Part\'');
		const parameter = makeProject({ 'src/m.ts' : `${A}export const Widget = define('Widget', function (this: { a: number }) { this.a = 1; });\nexport function extend (T: typeof Widget) { T.define('Part', function (this: { b: number }) { this.b = 1; }); }` });
		expect(parameter.registry).to.include('\'Widget.Part\'');
		const defaultParent = makeProject({
			'src/p.ts' : `${A}export default define('Widget', function (this: { a: number }) { this.a = 1; });`,
			'src/m.ts' : 'import Parent from \'./p\';\nParent.define(\'Part\', function (this: { b: number }) { this.b = 1; });',
		});
		expect(defaultParent.registry).to.include('\'Widget.Part\'');
	});

	it('uses bare generated type names in types and definitions', () => {
		const result = makeProject({
			'.tactica/types.ts' : 'export type User = { name: string };\n',
			'src/m.ts'          : `${A}import type { User } from '../.tactica/types';\ndefine('User', function (this: { name: string }) { this.name = 'x'; });\ndefine('Note', function (this: { author: User }, author: User) { this.author = author; });`,
		});
		expect(result.registry, result.registry).to.include('[author: User]');
		expect(result.registry).to.not.include('import(');
		expect(result.types).to.include('author: User;');
		expect(result.definitions.Note.args?.[ 0 ]?.type).to.equal('User');
	});

	it('attaches parents by their defining call identity and ignores foreign define methods', () => {
		const result = makeProject({
			'src/a.ts'   : `${A}export const Widget = define('Widget', function (this: { a: number }) { this.a = 1; });`,
			'src/b.ts'   : `${A}export const Root = define('Root', function (this: { r: number }) { this.r = 1; });\nexport const Inner = Root.define('Widget', function (this: { w: number }) { this.w = 1; });\nexport default Inner;`,
			'src/c.ts'   : 'export { Inner as Gadget } from \'./b\';',
			'src/kit.ts' : 'export const tool = { define (name: string) { return { define (part: string) { return name + part; } }; } };',
			'src/m.ts'   : 'import Parent, { Root } from \'./b\';\nimport * as b from \'./b\';\nimport { Gadget } from \'./c\';\nimport { tool } from \'./kit\';\nParent.define(\'DefaultPart\', function (this: { b: number }) { this.b = 1; });\nb.Inner.define(\'NamespacePart\', function (this: { b: number }) { this.b = 1; });\nGadget.define(\'RenamedPart\', function (this: { b: number }) { this.b = 1; });\nRoot.lookup(\'Widget\').define(\'LookupPart\', function (this: { b: number }) { this.b = 1; });\nconst other = tool.define(\'Foreign\');\nother.define(\'ForeignPart\');',
		});
		for (const name of [ 'DefaultPart', 'NamespacePart', 'RenamedPart', 'LookupPart' ]) {
			expect(result.registry).to.include(`'Root.Widget.${name}'`);
			expect(result.registry).to.not.include(`'Widget.${name}'`);
		}
		expect(result.registry).to.not.include('ForeignPart');
	});

	it('erases outer generics while preserving only each signature own parameters', () => {
		const result = makeProject({
			'src/m.ts' : `${A}define('Generic', function <T> (this: { f: (x: T) => T; g: <U>(u: U) => T }, v: T) { void v; });\ndefine('Constrained', function <T extends string> (this: { f: (x: T) => T }, v: T) { void v; });`,
		});
		expect(result.types).to.include('f: (x: unknown) => unknown;');
		expect(result.types).to.include('g: <U>(u: U) => unknown;');
		expect(result.types).to.include('f: (x: string) => string;');
		expect(result.types).to.not.include('x: T');
		expect(result.types).to.not.include('=> T;');
	});

	it('keeps declared defaults and field any while limiting unknown to inline handler parameters', () => {
		const result = makeProject({
			'src/m.ts' : `${A}function build (this: { v: number }, v = 5) { this.v = v; }\nclass Made { v: number; constructor (v = 5) { this.v = v; } }\nclass Kit { scale (k = 2) { return k; } }\ndefine('NamedDefault', build);\ndefine('ClassDefault', Made);\ndefine('InlineClass', class { v: number; constructor (v = 5) { this.v = v; } });\ndefine('InlineDefault', function (this: { v: number }, v = 5) { this.v = v; });\ndefine('Destruct', function (this: { v: number }, { v } = { v : 1 }) { this.v = Number(v); });\ndefine('AnyField', function (this: { cb: (a: any) => any }) { void this; });\ndefine('MethodDefault', function (this: { kit: Kit }, kit: Kit) { this.kit = kit; });`,
		});
		expect(result.registry).to.include('\'NamedDefault\': RegistryEntry<NamedDefault, \'NamedDefault\', object, [v?: number]>');
		expect(result.registry).to.include('\'ClassDefault\': RegistryEntry<ClassDefault, \'ClassDefault\', object, [v?: number]>');
		expect(result.registry).to.include('\'InlineClass\': RegistryEntry<InlineClass, \'InlineClass\', object, [v?: number]>');
		expect(result.registry).to.include('\'InlineDefault\': RegistryEntry<InlineDefault, \'InlineDefault\', object, [v?: unknown]>');
		expect(result.registry).to.match(/'Destruct':[^\n]+__1\?: \{ v: any \}/);
		expect(result.types).to.include('cb: (a: any) => any;');
		expect(result.types).to.include('scale(k?: number): number');
	});

	it('hoists reused named shapes once in deterministic order', () => {
		const mutual = Array.from({ length : 10 }, (_, i) => `interface M${i} { ${Array.from({ length : 10 }, (_, j) => `f${j}: M${j} | null`).join('; ')} }`).join('\n');
		const dag = [ 'interface D0 { m: number }', ...Array.from({ length : 20 }, (_, i) => `interface D${i + 1} { a: D${i}; b: D${i} }`) ].join('\n');
		const result = makeProject({
			'src/m.ts' : `${A}${mutual}\n${dag}\ndefine('Mutual', function (this: { m: M0 }, m: M0) { this.m = m; });\ndefine('Dag', function (this: { d: D20 }, d: D20) { this.d = d; });`,
		});
		expect(result.types.match(/export (?:type|interface) Local_\d+/g)?.length).to.be.greaterThan(0);
		expect(result.types.match(/f0:/g)).to.have.length(10);
		expect(result.types.match(/\ba:/g)).to.have.length(20);
		expect(result.types.length).to.be.lessThan(100000);
		expect(result.diagnostics, result.diagnostics.map(item => ts.flattenDiagnosticMessageText(item.messageText, '\n')).join('\n')).to.have.length(0);
	});

	it('bounds total expansion work for endlessly branching generics', () => {
		const result = makeProject({
			'src/m.ts' : `${A}interface Grow<T> { a: Grow<T[]>; b: Grow<Set<T>>; c: Grow<Promise<T>> }\ndefine('Grow', function (this: { g: Grow<number> }, g: Grow<number>) { this.g = g; });`,
		});
		expect(result.types).to.match(/export interface Local_\d+<T> \{ a: Local_\d+<T\[\]>; b: Local_\d+<Set<T>>; c: Local_\d+<Promise<T>> \}/);
		expect(result.types).to.not.include('unknown');
		expect(result.types.length).to.be.lessThan(10000);
		expect(result.diagnostics, result.diagnostics.map(item => ts.flattenDiagnosticMessageText(item.messageText, '\n')).join('\n')).to.have.length(0);
	});

	it('writes non-importable generic declarations once and instantiates them at uses', () => {
		const result = makeProject({
			'src/m.ts' : `${A}interface Wrap<T> { v: T }\ntype WrapAlias<T> = { v: T; list: T[] };\ninterface WrapMethod<T> { v: T; map<R>(f: (x: T) => R): WrapMethod<R> }\ndefine('WrapUse', function (this: { f: <U>(u: U) => Wrap<U>; both: { a: Wrap<number>; b: Wrap<string>; c: Wrap<number> } }) { void this; });\ndefine('AliasUse', function (this: { f: <U extends string>(u: U) => WrapAlias<U> }) { void this; });\ndefine('MethodUse', function (this: { f: WrapMethod<number> }) { void this; });\nexport type WrapWritten = <U>(u: U) => Wrap<U>;\nexport type AliasWritten = <U extends string>(u: U) => WrapAlias<U>;\nexport type MethodWritten = WrapMethod<number>;`,
			'check.ts' : 'import type { WrapUse, AliasUse, MethodUse } from \'./.tactica/types\';\nimport type { WrapWritten, AliasWritten, MethodWritten } from \'./src/m\';\ntype Mutual<A, B> = [A] extends [B] ? [B] extends [A] ? true : false : false;\nconst wrap: Mutual<WrapUse[\'f\'], WrapWritten> = true;\nconst alias: Mutual<AliasUse[\'f\'], AliasWritten> = true;\nconst method: Mutual<MethodUse[\'f\'], MethodWritten> = true;\nconst notAny: 0 extends (1 & WrapUse[\'f\']) ? false : true = true;\nvoid wrap; void alias; void method; void notAny;',
		});
		expect(result.types).to.match(/export interface Local_\d+<T> \{ v: T \}/);
		expect(result.types).to.match(/<U>\(u: U\) => Local_\d+<U>/);
		expect(result.types).to.match(/<U extends string>\(u: U\) => Local_\d+<U>/);
		expect(result.types).to.match(/map<R>\(f: \(x: T\) => R\): Local_\d+<R>/);
		expect(result.types).to.match(/a: (Local_\d+)<number>;[\s\S]*b: \1<string>;[\s\S]*c: \1<number>/);
		expect(result.diagnostics, result.diagnostics.map(item => ts.flattenDiagnosticMessageText(item.messageText, '\n')).join('\n')).to.have.length(0);
	});

	it('emits every named declaration in a wide graph without silent unknown fields', () => {
		const declarations = Array.from({ length : 600 }, (_, i) => `interface S${i} { v${i}: number }`);
		declarations.push(`interface Big { ${Array.from({ length : 600 }, (_, i) => `s${i}: S${i}`).join('; ')} }`);
		const result = makeProject({
			'src/m.ts' : `${A}${declarations.join('\n')}\ndefine('Wide', function (this: { f: Big }, f: Big) { this.f = f; });\nexport type Written = Big;`,
			'check.ts' : 'import type { Wide } from \'./.tactica/types\';\nimport type { Written } from \'./src/m\';\ntype Mutual<A, B> = [A] extends [B] ? [B] extends [A] ? true : false : false;\nconst wide: Mutual<Wide[\'f\'], Written> = true;\nconst notAny: 0 extends (1 & Wide[\'f\']) ? false : true = true;\nvoid wide; void notAny;',
		});
		expect(result.types).to.not.include('unknown');
		expect(result.types).to.match(/s599: Local_\d+ \}/);
		expect(result.warnings).to.have.length(0);
		expect(result.diagnostics, result.diagnostics.map(item => ts.flattenDiagnosticMessageText(item.messageText, '\n')).join('\n')).to.have.length(0);
	});

	it('resolves direct chains and const-held parents by identity without following let or cycles', () => {
		const result = makeProject({
			'src/m.ts' : `${A}export const Widget = define('Widget', function (this: { a: number }) { this.a = 1; });\ndefine('Root', function (this: { r: number }) { this.r = 1; }).define('Widget', function (this: { w: number }) { this.w = 1; }).define('ChainPart', function (this: { b: number }) { this.b = 1; });\nconst Alias = Widget;\nconst Again = Alias;\nAgain.define('AliasPart', function (this: { b: number }) { this.b = 1; });\nconst kit = { Widget };\nconst { Widget: W2 } = kit;\nW2.define('DestructPart', function (this: { b: number }) { this.b = 1; });\nlet mutable = Widget;\nlet bad = mutable;\nbad.define('SkippedLet', function (this: { b: number }) { this.b = 1; });\nconst first = second;\nconst second = first;\nfirst.define('CyclePart', function (this: { b: number }) { this.b = 1; });`,
		});
		expect(result.registry).to.include('\'Root.Widget.ChainPart\'');
		expect(result.registry).to.not.include('\'Widget.ChainPart\'');
		expect(result.registry).to.include('\'Widget.AliasPart\'');
		expect(result.registry).to.include('\'Widget.DestructPart\'');
		expect(result.registry).to.not.include('SkippedLet');
		expect(result.registry).to.not.include('CyclePart');
		expect(result.warnings.join('\n')).to.include('SkippedLet');
		expect(result.warnings.join('\n')).to.include('CyclePart');
	});

	it('does not count finite inline object fields as endless expansion', () => {
		const fields = Array.from({ length : 600 }, (_, i) => `f${i}: { v${i}: number }`).join('; ');
		const result = makeProject({
			'src/m.ts' : `${A}type Big = { ${fields} };\ndefine('Bound', function (this: { f: Big }, f: Big) { this.f = f; });`,
		});
		expect(result.types).to.not.include('unknown');
		expect(result.warnings).to.have.length(0);
	});

	it('keeps class, union, tuple, nullable, callable, index, and this types assignable', () => {
		const result = makeProject({
			'src/m.ts' : `${A}class Kit { a = 1; next: Kit | null = null; static made = 0; run (x: number) { return x > 0; } }\ntype Json = string | number | boolean | null | Json[] | { [key: string]: Json };\ntype Pair = [a: number, b?: string];\ninterface Leaf { v: number }\ntype Maybe = Leaf | null;\ninterface Fn { (a: number): string; tag: string; new (s: string): Date }\ninterface Dict { readonly [key: string]: number }\ninterface Chain { add (n: number): this; end: number }\ndefine('ClassUse', function (this: { f: Kit }, f: Kit) { this.f = f; });\ndefine('JsonUse', function (this: { f: Json }, f: Json) { this.f = f; });\ndefine('PairUse', function (this: { f: { p: Pair; q: readonly Pair[] } }, f: { p: Pair; q: readonly Pair[] }) { this.f = f; });\ndefine('MaybeUse', function (this: { f: { x: Maybe; y?: Maybe; z: Leaf } }, f: { x: Maybe; y?: Maybe; z: Leaf }) { this.f = f; });\ndefine('CallableUse', function (this: { f: { a: Fn; b: Fn } }, f: { a: Fn; b: Fn }) { this.f = f; });\ndefine('IndexUse', function (this: { f: { a: Dict; b: Dict } }, f: { a: Dict; b: Dict }) { this.f = f; });\ndefine('ChainUse', function (this: { f: { a: Chain; b: Chain } }, f: { a: Chain; b: Chain }) { this.f = f; });\nexport type WrittenKit = Kit;\nexport type WrittenJson = Json;\nexport type WrittenPair = { p: Pair; q: readonly Pair[] };\nexport type WrittenMaybe = { x: Maybe; y?: Maybe; z: Leaf };\nexport type WrittenCallable = { a: Fn; b: Fn };\nexport type WrittenIndex = { a: Dict; b: Dict };\nexport type WrittenChain = { a: Chain; b: Chain };`,
			'check.ts' : 'import type { ClassUse, JsonUse, PairUse, MaybeUse, CallableUse, IndexUse, ChainUse } from \'./.tactica/types\';\nimport type { WrittenKit, WrittenJson, WrittenPair, WrittenMaybe, WrittenCallable, WrittenIndex, WrittenChain } from \'./src/m\';\ntype Mutual<A, B> = [A] extends [B] ? [B] extends [A] ? true : false : false;\nconst kit: Mutual<ClassUse[\'f\'], WrittenKit> = true;\nconst json: Mutual<JsonUse[\'f\'], WrittenJson> = true;\nconst pair: Mutual<PairUse[\'f\'], WrittenPair> = true;\nconst maybe: Mutual<MaybeUse[\'f\'], WrittenMaybe> = true;\nconst callable: Mutual<CallableUse[\'f\'], WrittenCallable> = true;\nconst index: Mutual<IndexUse[\'f\'], WrittenIndex> = true;\nconst chain: Mutual<ChainUse[\'f\'], WrittenChain> = true;\nconst notAny: 0 extends (1 & ClassUse[\'f\']) ? false : true = true;\nvoid kit; void json; void pair; void maybe; void callable; void index; void chain; void notAny;',
		});
		expect(result.diagnostics, result.diagnostics.map(item => ts.flattenDiagnosticMessageText(item.messageText, '\n')).join('\n')).to.have.length(0);
		expect(result.types).to.include('run(x: number): boolean');
		expect(result.types).to.include('readonly [key: string]: number');
		expect(result.types).to.include('new (s: string): Date');
	});

	it('resolves lookup, later-file, builder, and collection parents by identity', () => {
		const lookupDeep = makeProject({
			'src/m.ts' : 'import { define, lookup } from \'mnemonica\';\nexport const Widget = define(\'Widget\', function (this: { a: number }) { this.a = 1; });\nconst Root = define(\'Root\', function (this: { r: number }) { this.r = 1; });\nRoot.define(\'Widget\', function (this: { w: number }) { this.w = 1; });\nlookup(\'Root.Widget\')!.define(\'Part\', function (this: { b: number }) { this.b = 1; });',
		});
		expect(lookupDeep.registry).to.include('\'Root.Widget.Part\'');
		const later = makeProject({
			'src/a.ts' : 'import * as z from \'./z\';\nz.Inner.define(\'Part\', function (this: { b: number }) { this.b = 1; });',
			'src/b.ts' : 'import Parent from \'./z\';\nexport const X = Parent.define(\'Mid\', function (this: { b: number }) { this.b = 1; });',
			'src/z.ts' : `${A}export const Widget = define('Widget', function (this: { a: number }) { this.a = 1; });\nconst Root = define('Root', function (this: { r: number }) { this.r = 1; });\nexport const Inner = Root.define('Widget', function (this: { w: number }) { this.w = 1; });\nexport default Inner;`,
		});
		expect(later.registry).to.include('\'Root.Widget.Part\'');
		expect(later.registry).to.include('\'Root.Widget.Mid\'');
		const builder = makeProject({
			'src/m.ts' : 'import { mnemonica } from \'mnemonica\';\nexport const App = mnemonica.define(\'Root\', function (this: { r: number }) { this.r = 1; }).define(\'Widget\', function (this: { w: number }) { this.w = 1; });\nexport const Part = App.define(\'Part\', function (this: { b: number }) { this.b = 1; });',
		});
		expect(builder.definitions[ 'Root.Widget.Part' ]).to.exist;
		const collection = makeProject({
			'src/m.ts' : 'import { createTypesCollection } from \'mnemonica\';\nconst col = createTypesCollection();\nexport const Widget = col.define(\'Widget\', function (this: { w: number }) { this.w = 1; });\nWidget.define(\'Part\', function (this: { b: number }) { this.b = 1; });',
		});
		expect(collection.definitions[ 'collection_1::Widget.Part' ]).to.exist;
		const iface = makeProject({
			'src/m.ts' : `${A}interface Some { define (n: string, h: () => void): void }\nexport function extend (T: Some) { T.define('Part', function () { void 0; }); }`,
		});
		expect(iface.registry).to.not.include('\'Part\'');
		expect(iface.warnings.join('\n')).to.include('Part');
	});

	it('renders top-level methods and unevaluated formula signatures', () => {
		const result = makeProject({
			'src/m.ts' : `${A}interface Leaf { v: number; w: string }\ntype Opt<T> = { [K in keyof T]?: T[K] };\ntype Arr<T> = T extends string ? T[] : { one: T };\ninterface Base<T> { v: T }\ninterface Sub<T> extends Base<T[]> { w: T }\ninterface Wrap<U> { v: U }\nexport class Shape { a = 1; run (x: number) { return x > 0; } }\ndefine('TopClass', Shape);\ndefine('Formula', function (this: { mapped: Opt<Leaf>; conditional: Arr<string>; sub: Sub<number>; fn: <U = string>(u?: U) => Wrap<U>; abs: abstract new (x: Leaf) => Leaf; key: <K extends keyof Leaf>(k: K) => Leaf[K] }) { void this; });\nexport type WrittenFormula = { mapped: Opt<Leaf>; conditional: Arr<string>; sub: Sub<number>; fn: <U = string>(u?: U) => Wrap<U>; abs: abstract new (x: Leaf) => Leaf; key: <K extends keyof Leaf>(k: K) => Leaf[K] };`,
			'check.ts' : 'import type { TopClass, Formula } from \'./.tactica/types\';\nimport type { WrittenFormula, Shape } from \'./src/m\';\ntype Mutual<A, B> = [A] extends [B] ? [B] extends [A] ? true : false : false;\nconst methods: Mutual<Pick<TopClass, \'a\' | \'run\'>, Pick<Shape, \'a\' | \'run\'>> = true;\nconst formula: Mutual<Formula, WrittenFormula> = true;\nconst notAny: 0 extends (1 & Formula) ? false : true = true;\nvoid methods; void formula; void notAny;',
		});
		expect(result.types).to.include('run(x: number): boolean');
		expect(result.types).to.not.include('run: run');
		expect(result.types).to.include('[K in keyof T]?: T[K]');
		expect(result.types).to.include('conditional: string[];');
		expect(result.types).to.include('<U = string>(u?: U) =>');
		expect(result.types).to.include('abstract new (x:');
		expect(result.diagnostics, result.diagnostics.map(item => ts.flattenDiagnosticMessageText(item.messageText, '\n')).join('\n')).to.have.length(0);
	});

	it('does not cap finite field counts or erase nested declaration arguments', () => {
		const fields = Array.from({ length : 600 }, (_, i) => {
			if (i % 5 === 3) {
				return `s${i} (a: number[]): string[]`;
			}
			const kinds = [ 'number[]', 'Date', '(a: number) => void', '{ v: number }' ];
			return `s${i}: ${kinds[ i % 4 ]}`;
		}).join('; ');
		const result = makeProject({
			'src/m.ts' : `${A}interface Big { ${fields} }\nexport function make<T> (t: T) { interface Box<U> { v: U } define('Widget', function (this: { big: Big; b: Box<number>; t: T }, b: Box<number>) { void this; this.b = b; this.t = t; }); }`,
		});
		expect(result.types).to.not.include('s599: unknown');
		expect(result.types).to.match(/b: Local_\d+<number>;/);
		expect(result.types).to.not.include('Local_1<unknown>');
		expect(result.warnings).to.have.length(0);
		expect(result.diagnostics, result.diagnostics.map(item => ts.flattenDiagnosticMessageText(item.messageText, '\n')).join('\n')).to.have.length(0);
	});

	it('skips mutable object parents and resolves symbols before names and duplicate child keys', () => {
		const result = makeProject({
			'src/m.ts' : `${A}export const Widget = define('Widget', function (this: { a: number }) { this.a = 1; });\nexport const Other = define('Other', function (this: { o: number }) { this.o = 1; });\nlet kit = { Part: Widget };\nkit.Part.define('Deep', function (this: { b: number }) { this.b = 1; });\nexport function go () { const Widget = Other; Widget.define('Part', function (this: { b: number }) { this.b = 1; }); }\nconst Root = define('Root', function (this: { r: number }) { this.r = 1; });\nconst One = Root.define('Widget', function (this: { w: number }) { this.w = 1; });\nexport const Two = One.define('Widget', function (this: { b: number }) { this.b = 1; });\nconst nested = { inner: { Widget } };\nconst { inner: { Widget: W3 } } = nested;\nW3.define('NestedPart', function (this: { b: number }) { this.b = 1; });\nconst elements = { Widget };\nelements['Widget'].define('ElementPart', function (this: { b: number }) { this.b = 1; });`,
		});
		expect(result.registry).to.not.include('\'Deep\'');
		expect(result.registry).to.include('\'Other.Part\'');
		expect(result.registry).to.include('\'Widget.NestedPart\'');
		expect(result.registry).to.include('\'Widget.ElementPart\'');
		expect(result.registry).to.include('\'Root.Widget.Widget\'');
		expect(result.warnings.join('\n')).to.include('Deep');
		expect(result.diagnostics, result.diagnostics.map(item => ts.flattenDiagnosticMessageText(item.messageText, '\n')).join('\n')).to.have.length(0);
	});

	it('preserves advanced declaration forms and generic signatures', () => {
		const result = makeProject({
			'src/m.ts' : `${A}type On<T extends string> = \`on\${T}\`;\ninterface Ev<T extends string> { name: On<T> }\nclass Stack<T> { items: T[] = []; push (x: T): this { this.items.push(x); return this; } peek (): T | undefined { return this.items[ 0 ]; } }\ninterface SymbolS { [Symbol.iterator] (): Iterator<number>; n: number }\ninterface Over { run (a: string): string; run (a: number): number }\ninterface Opt { run? (a: string): string; 'odd-name' (): void; readonly r: number; get (): this }\nclass Getter { get v () { return 1; } set w (x: number) { void x; } }\ninterface Wrap<T> { v: T; f: <T>(x: T) => Wrap<T>; g: <U extends T>(u: U) => [T, U] }\ninterface Leaf { v: number }\ninterface Cmp<T extends Cmp<T>> { next: T | null }\ninterface Num extends Cmp<Num> { n: number }\ninterface Imported { m: Map<string, Leaf>; p: Promise<Leaf>; r: Record<'a' | 'b', Leaf> }\ndefine('EvUse', function (this: { f: Ev<'x' | 'y'> }) { void this; });\ndefine('StackUse', function (this: { f: Stack<number> }) { void this; });\ndefine('SymbolUse', function (this: { f: SymbolS }) { void this; });\ndefine('OverUse', function (this: { f: Over }) { void this; });\ndefine('OptUse', function (this: { f: Opt }) { void this; });\ndefine('GetterUse', function (this: { f: Getter }) { void this; });\ndefine('ShadowUse', function (this: { f: Wrap<number> }) { void this; });\ndefine('AbstractUse', function (this: { f: abstract new (x: Leaf) => Leaf }) { void this; });\ndefine('PredicateUse', function (this: { f: { is: (x: unknown) => x is Leaf; must (x: unknown): asserts x is Leaf } }) { void this; });\ndefine('MappedUse', function (this: { f: <T>(x: T) => { [K in keyof T]: T[K][] } }) { void this; });\ndefine('NumUse', function (this: { f: Num }) { void this; });\ndefine('ImportedUse', function (this: { f: Imported }) { void this; });\ndefine('KeyofUse', function (this: { f: <K extends keyof Leaf>(k: K) => Leaf[K] }) { void this; });`,
		});
		expect(result.types, result.types).to.match(/push\s*\(x: T\): this/);
		expect(result.types).to.match(/run\??\s*\(a: string\): string/);
		expect(result.types).to.include('abstract new (x:');
		expect(result.types).to.include('asserts x is Local_');
		expect(result.types).to.include('[K in keyof T]: T[K][]');
		expect(result.diagnostics, result.diagnostics.map(item => ts.flattenDiagnosticMessageText(item.messageText, '\n')).join('\n')).to.have.length(0);
	});

	it('follows nested const object paths and skips mutable or reassigned properties', () => {
		const result = makeProject({
			'src/m.ts' : `${A}export const Widget = define('Widget', function (this: { a: number }) { this.a = 1; });\nexport const Other = define('Other', function (this: { o: number }) { this.o = 1; });\nconst nested = { inner: { Widget } };\nconst { inner: { Widget: W3 } } = nested;\nW3.define('NestedPart', function (this: { b: number }) { this.b = 1; });\nconst kit = { Widget };\nconst { Part = Widget } = kit;\nPart.define('DefaultPart', function (this: { b: number }) { this.b = 1; });\nconst elements = { Widget };\nelements['Widget'].define('ElementPart', function (this: { b: number }) { this.b = 1; });\nlet mutable = { Part: Widget };\nmutable.Part.define('MutableSkip', function (this: { b: number }) { this.b = 1; });\nconst assigned: { Part: typeof Widget } = { Part: Widget };\nassigned.Part = Other as never;\nassigned.Part.define('AssignedSkip', function (this: { b: number }) { this.b = 1; });`,
		});
		expect(result.registry).to.include('\'Widget.NestedPart\'');
		expect(result.registry).to.include('\'Widget.DefaultPart\'');
		expect(result.registry).to.include('\'Widget.ElementPart\'');
		expect(result.registry).to.not.include('MutableSkip');
		expect(result.registry).to.not.include('AssignedSkip');
		expect(result.warnings.join('\n')).to.include('MutableSkip');
		expect(result.warnings.join('\n')).to.include('AssignedSkip');
	});

	it('emits merged interfaces and distinguishes constructor and instance types', () => {
		const result = makeProject({
			'src/m.ts' : `${A}interface Box { a: number }\ninterface Box { b: string }\nclass Kit { a = 1; static made = 0 }\ndefine('MergedUse', function (this: { f: Box }) { void this; });\ndefine('TypeofUse', function (this: { f: { c: typeof Kit; i: Kit } }) { void this; });\nexport type Written = { c: typeof Kit; i: Kit };\nexport type WrittenBox = Box;`,
			'check.ts' : 'import type { MergedUse, TypeofUse } from \'./.tactica/types\';\nimport type { Written, WrittenBox } from \'./src/m\';\ntype Mutual<A, B> = [A] extends [B] ? [B] extends [A] ? true : false : false;\nconst merged: Mutual<MergedUse[\'f\'], WrittenBox> = true;\nconst both: Mutual<TypeofUse[\'f\'], Written> = true;\nconst notAny: 0 extends (1 & TypeofUse[\'f\']) ? false : true = true;\nvoid merged; void both; void notAny;',
		});
		expect(result.types).to.include('a: number');
		expect(result.types).to.include('b: string');
		expect(result.types).to.include('new ():');
		expect(result.types).to.include('made: number');
		expect(result.diagnostics, result.diagnostics.map(item => ts.flattenDiagnosticMessageText(item.messageText, '\n')).join('\n')).to.have.length(0);
	});

	it('follows re-exported const aliases without using their local names', () => {
		const result = makeProject({
			'src/a.ts' : 'import { Again as Q } from \'./b\';\nconst R = Q;\nR.define(\'Part\', function (this: { b: number }) { this.b = 1; });',
			'src/b.ts' : `${A}export const Widget = define('Widget', function (this: { a: number }) { this.a = 1; });\nexport { Widget as Again };`,
		});
		expect(result.registry).to.include('\'Widget.Part\'');
		expect(result.registry).to.not.include('\'Q.Part\'');
		expect(result.registry).to.not.include('\'R.Part\'');
		expect(result.diagnostics, result.diagnostics.map(item => ts.flattenDiagnosticMessageText(item.messageText, '\n')).join('\n')).to.have.length(0);
	});

	it('resolves imported and inline import types without duplicating modifiers', () => {
		const result = makeProject({
			'src/other.ts' : 'export interface Thing { x: number }\ninterface Hidden { y: string }\nexport type { Hidden };',
			'src/m.ts'     : `${A}import type { Thing } from './other';\ninterface Holder { t: Thing; list: Thing[]; u: import('./other').Hidden }\nnamespace Inner { export interface Leaf { v: number } }\ndefine('Widget', function (this: { f: Holder; l: Inner.Leaf }) { void this; });`,
		});
		expect(result.types).to.include('t: import(\'../src/other\').Thing;');
		expect(result.types).to.include('list: import(\'../src/other\').Thing[];');
		expect(result.types).to.include('u: import(\'../src/other\').Hidden');
		expect(result.types).to.not.include('export export');
		expect(result.diagnostics, result.diagnostics.map(item => ts.flattenDiagnosticMessageText(item.messageText, '\n')).join('\n')).to.have.length(0);
	});

	it('uses concrete value and enum types instead of copying unresolved names', () => {
		const result = makeProject({
			'src/m.ts' : `${A}function makeApi<T> (v: T) { return { get (): T { return v; }, set: (x: T): void => { v = x; } }; }\nconst api = makeApi(5);\nconst config = { a : 1, b : 'x' };\nenum Mode { On, Off }\ninterface Holder { cfg: typeof config; api: typeof api; m: Mode; on: Mode.On }\ndefine('Widget', function (this: { f: Holder }) { void this; });\nexport type Written = Holder;`,
			'check.ts' : 'import type { Widget } from \'./.tactica/types\';\nimport type { Written } from \'./src/m\';\ntype Mutual<A, B> = [A] extends [B] ? [B] extends [A] ? true : false : false;\nconst ok: Mutual<Widget[\'f\'], Written> = true;\nconst keys: Mutual<keyof Widget[\'f\'], keyof Written> = true;\nconst notAny: 0 extends (1 & Widget[\'f\']) ? false : true = true;\nvoid ok; void keys; void notAny;',
		});
		expect(result.types).to.include('get(): number');
		expect(result.types).to.include('set: (x: number) => void');
		expect(result.types).to.include('cfg: { a: number; b: string }');
		expect(result.types).to.include('m: 0 | 1;');
		expect(result.types).to.include('on: 0');
		expect(result.diagnostics, result.diagnostics.map(item => ts.flattenDiagnosticMessageText(item.messageText, '\n')).join('\n')).to.have.length(0);
	});

	it('prints generic signatures through the checker when their text names an outer scope', () => {
		const result = makeProject({
			'src/m.ts' : `${A}function mk<T> (v: T) { return { map<R> (f: (x: T) => R): R { return f(v); } }; }\nconst api = mk(5);\nconst cfg = { a : 1, b : 'x' };\ninterface Holder { get: <K extends keyof typeof cfg>(k: K) => void }\ndefine('Widget', function (this: { f: typeof api; h: Holder }) { void this; });\nexport type Written = { f: typeof api; h: Holder };`,
			'check.ts' : 'import type { Widget } from \'./.tactica/types\';\nimport type { Written } from \'./src/m\';\ntype Mutual<A, B> = [A] extends [B] ? [B] extends [A] ? true : false : false;\nconst ok: Mutual<Widget[\'f\'], Written[\'f\']> = true;\nconst holder: Mutual<Widget[\'h\'], Written[\'h\']> = true;\nconst keys: Mutual<keyof Widget[\'f\'], keyof Written[\'f\']> = true;\nconst notAny: 0 extends (1 & Widget[\'f\']) ? false : true = true;\nvoid ok; void holder; void keys; void notAny;',
		});
		expect(result.types).to.include('map<R>(f: (x: number) => R): R');
		expect(result.types).to.include('get: <K extends "a" | "b">(k: K) => void');
		expect(result.diagnostics, result.diagnostics.map(item => ts.flattenDiagnosticMessageText(item.messageText, '\n')).join('\n')).to.have.length(0);
	});

	it('prints an indexed access return type instead of expanding it', () => {
		const result = makeProject({
			'src/m.ts' : `${A}function mk<T> (v: T) { return { pick: <K extends keyof T>(k: K): T[K] => v[ k ] }; }\nconst api = mk({ a : 1, b : 'x' });\ndefine('Widget', function (this: { f: typeof api }, f: typeof api) { this.f = f; });\nexport type Written = typeof api;`,
			'check.ts' : 'import type { Widget } from \'./.tactica/types\';\nimport type { Written } from \'./src/m\';\ntype Mutual<A, B> = [A] extends [B] ? [B] extends [A] ? true : false : false;\nconst ok: Mutual<Widget[\'f\'], Written> = true;\nconst keys: Mutual<keyof Widget[\'f\'], keyof Written> = true;\nconst notAny: 0 extends (1 & Widget[\'f\']) ? false : true = true;\nvoid ok; void keys; void notAny;',
		});
		expect(result.types).to.include('pick: <K extends "a" | "b">(k: K) => { a: number; b: string }[K]');
		expect(result.diagnostics, result.diagnostics.map(item => ts.flattenDiagnosticMessageText(item.messageText, '\n')).join('\n')).to.have.length(0);
	});

	it('keeps a copied generic signature whose outer parameter is bound by the hoisted declaration', () => {
		const result = makeProject({
			'src/m.ts' : `${A}class Box<T> { constructor (public v: T) {} map<R> (f: (x: T) => R): Box<R> { return new Box(f(this.v)); } }\ndefine('Widget', function (this: { f: Box<number> }, f: Box<number>) { this.f = f; });\nexport type Written = Box<number>;`,
			'check.ts' : 'import type { Widget } from \'./.tactica/types\';\nimport type { Written } from \'./src/m\';\ntype Mutual<A, B> = [A] extends [B] ? [B] extends [A] ? true : false : false;\nconst ok: Mutual<Widget[\'f\'], Written> = true;\nconst keys: Mutual<keyof Widget[\'f\'], keyof Written> = true;\nconst notAny: 0 extends (1 & Widget[\'f\']) ? false : true = true;\nvoid ok; void keys; void notAny;',
		});
		expect(result.types).to.include('map<R>(f: (x: T) => R):');
		expect(result.diagnostics, result.diagnostics.map(item => ts.flattenDiagnosticMessageText(item.messageText, '\n')).join('\n')).to.have.length(0);
	});

	it('detects async from the callee declared return type without resolving the returned call', () => {
		const result = makeProject({
			'src/m.ts' : `${A}declare function load<S> (shape: S): Promise<S>;\ndefine('Widget', function (this: { v: number }, v: number) { this.v = v; return load(this); });`,
		});
		expect(result.registry).to.include('AsyncRegistryEntry<Widget');
		expect(result.diagnostics, result.diagnostics.map(item => ts.flattenDiagnosticMessageText(item.messageText, '\n')).join('\n')).to.have.length(0);
	});

	it('falls back to resolving the returned call when the callee returns a bare type parameter', () => {
		const result = makeProject({
			'src/m.ts' : `${A}declare function wrap<T> (value: T): T;\ndefine('Widget', function (this: { v: number }, v: number) { this.v = v; return wrap(Promise.resolve(this)); });`,
		});
		expect(result.registry).to.include('AsyncRegistryEntry<Widget');
		expect(result.diagnostics, result.diagnostics.map(item => ts.flattenDiagnosticMessageText(item.messageText, '\n')).join('\n')).to.have.length(0);
	});

	it('falls back to resolving the returned call when the callee overloads disagree', () => {
		const result = makeProject({
			'src/m.ts' : `${A}declare function pick (value: string): Promise<number>;\ndeclare function pick (value: number): string;\ndefine('Widget', function (this: { v: number }, v: number) { this.v = v; return pick('s'); });`,
		});
		expect(result.registry).to.include('AsyncRegistryEntry<Widget');
		expect(result.diagnostics, result.diagnostics.map(item => ts.flattenDiagnosticMessageText(item.messageText, '\n')).join('\n')).to.have.length(0);
	});

	it('falls back to resolving the return type when a handler has several returns', () => {
		const result = makeProject({
			'src/m.ts' : `${A}declare function load<S> (shape: S): Promise<S>;\ndefine('Widget', function (this: { v: number }, v: number) { this.v = v; if (v > 0) { return load(this); } return load(this); });`,
		});
		expect(result.registry).to.include('AsyncRegistryEntry<Widget');
		expect(result.diagnostics, result.diagnostics.map(item => ts.flattenDiagnosticMessageText(item.messageText, '\n')).join('\n')).to.have.length(0);
	});

	it('reads a handler returning a stored promise through the resolved return type', () => {
		const result = makeProject({
			'src/m.ts' : `${A}define('Widget', function (this: { v: number; p: Promise<void> }, v: number) { this.v = v; return this.p; });`,
		});
		expect(result.registry).to.include('AsyncRegistryEntry<Widget');
		expect(result.diagnostics, result.diagnostics.map(item => ts.flattenDiagnosticMessageText(item.messageText, '\n')).join('\n')).to.have.length(0);
	});

	it('falls back to resolving the returned call when the declared return is a conditional', () => {
		const result = makeProject({
			'src/m.ts' : `${A}declare function maybe<S> (s: S): S extends object ? Promise<S> : S;\ndefine('Widget', function (this: { a: number }) { this.a = 1; return maybe(this); });`,
		});
		expect(result.registry).to.include('AsyncRegistryEntry<Widget');
		expect(result.diagnostics, result.diagnostics.map(item => ts.flattenDiagnosticMessageText(item.messageText, '\n')).join('\n')).to.have.length(0);
	});

	it('falls back to resolving the returned call when the declared return is an indexed access', () => {
		const result = makeProject({
			'src/m.ts' : `${A}interface Api { a: Promise<number>; b: number }\ndeclare function pick<K extends keyof Api> (k: K): Api[K];\ndefine('Widget', function (this: { a: number }) { this.a = 1; return pick('a'); });`,
		});
		expect(result.registry).to.include('AsyncRegistryEntry<Widget');
		expect(result.diagnostics, result.diagnostics.map(item => ts.flattenDiagnosticMessageText(item.messageText, '\n')).join('\n')).to.have.length(0);
	});

	it('reads declared unions and intersections in returned calls without inference when possible', () => {
		const result = makeProject({
			'src/m.ts' : `${A}declare function load<S> (s: S): Promise<S> | S;\ndeclare function both (s: string): string | number;\ndeclare function tied<S> (s: S): S & Promise<void>;\ndefine('Widget', function (this: { a: number }) { this.a = 1; return load(this); });\ndefine('Gadget', function (this: { a: number }) { this.a = 1; return both('s'); });\ndefine('Gizmo', function (this: { a: number }) { this.a = 1; return tied(this); });`,
		});
		expect(result.registry).to.not.include('AsyncRegistryEntry<Widget');
		expect(result.registry).to.include('RegistryEntry<Widget');
		expect(result.registry).to.not.include('AsyncRegistryEntry<Gadget');
		expect(result.registry).to.include('AsyncRegistryEntry<Gizmo');
		expect(result.diagnostics, result.diagnostics.map(item => ts.flattenDiagnosticMessageText(item.messageText, '\n')).join('\n')).to.have.length(0);
	});
});
