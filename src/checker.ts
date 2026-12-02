'use strict';

import * as nodePath from 'path';
import * as ts from 'typescript';
import {
	ConstructorParamInfo, PropertyInfo
} from './types';

type ConstructorHandler = ts.Expression | ts.FunctionDeclaration | ts.ClassDeclaration;
type FunctionHandler = ts.FunctionExpression | ts.ArrowFunction | ts.FunctionDeclaration;

export interface CheckerReadResult {
	properties: Map<string, PropertyInfo>;
	constructorParams: ConstructorParamInfo[];
	isAsync: boolean;
	useBodyReader: boolean;
	instanceTypeOverride?: 'any';
	warnings: string[];
}

export interface HoistedTypeInfo {
	text: string;
	parameters: string[];
	declaration?: string;
}

interface HoistedType extends Partial<HoistedTypeInfo> {
	name: string;
	symbol?: ts.Symbol;
}

type NamedDeclaration = ts.InterfaceDeclaration | ts.ClassDeclaration | ts.TypeAliasDeclaration;

interface ReusableDeclaration {
	declaration: NamedDeclaration;
	symbol: ts.Symbol;
}

interface TextReplacement {
	start: number;
	end: number;
	text: string;
}

interface CopiedSignature {
	generics: string;
	params: Map<ts.ParameterDeclaration, string>;
	returned?: string;
}

const isObjectType = (type: ts.Type): type is ts.ObjectType => !!(type.flags & ts.TypeFlags.Object);
const isTypeReference = (type: ts.Type): type is ts.TypeReference =>
	isObjectType(type) && !!(type.objectFlags & ts.ObjectFlags.Reference);
const isTupleType = (checker: ts.TypeChecker, type: ts.Type): type is ts.TupleType => checker.isTupleType(type);
const isIndexedAccess = (type: ts.Type): type is ts.IndexedAccessType =>
	!!(type.flags & ts.TypeFlags.IndexedAccess);
const isTupleTarget = (target: ts.GenericType): target is ts.TupleType => 'elementFlags' in target;

/**
 * Deliberately light use of TypeScript's checker: written types, named
 * handlers, and one inferred return type only where no async/return annotation
 * exists. Whole define() calls are never resolved here.
 */
export class CheckerReader {
	private checker: ts.TypeChecker;
	private compilerOptions: ts.CompilerOptions;
	private hoist = new Map<ts.Type, HoistedType>();
	private declarations = new Map<ts.Declaration, HoistedType>();
	private generatingDeclarations = new Set<ts.Declaration>();
	private reservedTypeNames = new Set<string>();
	private signatureParameters: (readonly ts.TypeParameter[])[] = [];
	private expansionWork = 0;
	private localIndex = 0;
	private warnings: string[] = [];
	private warnedExpansions = new Set<string>();
	private currentTypeName = 'unknown';
	private currentField = 'unknown';
	private esm = false;

	constructor (private program: ts.Program, private outDir: string) {
		this.checker = program.getTypeChecker();
		this.compilerOptions = program.getCompilerOptions();
	}

	setOutputDir (outDir: string): void {
		this.outDir = nodePath.resolve(outDir);
	}

	setEsmMode (esm: boolean): void {
		this.esm = esm;
	}

	reserveTypeName (name: string): void {
		this.reservedTypeNames.add(name);
		this.currentTypeName = name;
	}

	getHoistedTypes (): ReadonlyMap<string, HoistedTypeInfo> {
		const result = new Map<string, HoistedTypeInfo>();
		const add = ({
			name, text, parameters, declaration 
		}: HoistedType): void => {
			if (text !== undefined && parameters !== undefined) {
				let key = name;
				let suffix = 1;
				while (result.has(key)) {
					suffix += 1;
					key = `${name}#${suffix}`;
				}
				result.set(key, { text, parameters, declaration });
			}
		};
		for (const hoisted of this.hoist.values()) {
			add(hoisted);
		}
		for (const declaration of this.declarations.values()) {
			add(declaration);
		}
		return result;
	}

	private real (symbol: ts.Symbol | undefined): ts.Symbol | undefined {
		const result = symbol && symbol.flags & ts.SymbolFlags.Alias
			? this.checker.getAliasedSymbol(symbol)
			: symbol;
		return result;
	}

	private unwrap (node: ts.Expression): ts.Expression {
		let current = node;
		while (ts.isParenthesizedExpression(current) || ts.isAsExpression(current) ||
			ts.isSatisfiesExpression(current) || ts.isNonNullExpression(current)) {
			current = current.expression;
		}
		return current;
	}

	/** What JavaScript's fn.name would be, including aliases and const names. */
	handlerName (node: ts.Expression): string | undefined {
		const current = this.unwrap(node);
		if ((ts.isFunctionExpression(current) || ts.isClassExpression(current)) && current.name) {
			return current.name.text;
		}
		if (ts.isArrowFunction(current)) {
			return undefined;
		}
		if (!ts.isIdentifier(current) && !ts.isPropertyAccessExpression(current)) {
			return undefined;
		}
		const symbol = this.real(this.checker.getSymbolAtLocation(current));
		const declaration = symbol?.declarations?.[ 0 ];
		if (!declaration) {
			return undefined;
		}
		if ((ts.isFunctionDeclaration(declaration) || ts.isClassDeclaration(declaration)) && declaration.name) {
			return declaration.name.text;
		}
		if (ts.isVariableDeclaration(declaration)) {
			if (declaration.initializer) {
				const initializer = this.unwrap(declaration.initializer);
				if (ts.isStringLiteralLike(initializer)) {
					return initializer.text;
				}
				if ((ts.isFunctionExpression(initializer) || ts.isClassExpression(initializer) ||
					ts.isArrowFunction(initializer)) && initializer.name) {
					return initializer.name.text;
				}
				return undefined;
			}
			if (ts.isIdentifier(declaration.name)) {
				return declaration.name.text;
			}
		}
		return undefined;
	}

	/** Literal string names are exact; every other string type is undecidable. */
	nameFromType (node: ts.Expression): string | null | undefined {
		const type = this.checker.getTypeAtLocation(node);
		if (type.isStringLiteral()) {
			return type.value;
		}
		if (type.flags & ts.TypeFlags.StringLike) {
			return null;
		}
		if (type.isUnion() && type.types.every(part => part.flags & ts.TypeFlags.StringLike)) {
			return null;
		}
		return undefined;
	}

	private isDefinitionCall (node: ts.Node): node is ts.CallExpression {
		if (!ts.isCallExpression(node)) {
			return false;
		}
		const { expression } = node;
		if (ts.isIdentifier(expression)) {
			const result = expression.text === 'define' || expression.text === 'lazy' || expression.text === 'lookup';
			return result;
		}
		if (ts.isPropertyAccessExpression(expression)) {
			const { name } = expression;
			const result = name.text === 'define' || name.text === 'lazy' || name.text === 'lookup';
			return result;
		}
		return false;
	}

	private constVariable (declaration: ts.VariableDeclaration): boolean {
		const result = !!(declaration.parent.flags & ts.NodeFlags.Const);
		return result;
	}

	private constProperty (declaration: ts.Declaration): boolean {
		let current: ts.Node | undefined = declaration.parent;
		while (current) {
			if (ts.isVariableDeclaration(current)) {
				const result = this.constVariable(current);
				return result;
			}
			current = current.parent;
		}
		return false;
	}

	/** Follow only const-held symbols to their define()/lazy()/lookup() call. */
	defineCallOf (node: ts.Expression): ts.CallExpression | undefined {
		const seen = new Set<ts.Symbol>();
		const fromObjectSymbol = (
			candidateSymbol: ts.Symbol | undefined,
			propertyPath: string[]
		): ts.CallExpression | undefined => {
			const real = this.real(candidateSymbol);
			const [ propertyName ] = propertyPath;
			if (!real || seen.has(real)) {
				return undefined;
			}
			seen.add(real);
			for (const declaration of real.declarations ?? []) {
				if (ts.isVariableDeclaration(declaration) && this.constVariable(declaration) &&
					declaration.initializer) {
					const origin = fromObjectProperty(declaration.initializer, propertyPath);
					if (origin) {
						return origin;
					}
				} else if (ts.isPropertyAssignment(declaration) && this.constProperty(declaration) &&
					declaration.name.getText() === propertyName) {
					const origin = fromExpression(declaration.initializer);
					if (origin) {
						return origin;
					}
				} else if (ts.isShorthandPropertyAssignment(declaration) && this.constProperty(declaration) &&
					declaration.name.text === propertyName) {
					const origin = fromSymbol(this.checker.getShorthandAssignmentValueSymbol(declaration));
					if (origin) {
						return origin;
					}
				}
			}
			return undefined;
		};
		const fromObjectProperty = (
			expression: ts.Expression,
			propertyPath: string[]
		): ts.CallExpression | undefined => {
			const [ propertyName, ...remaining ] = propertyPath;
			const objectValue = this.unwrap(expression);
			if (ts.isObjectLiteralExpression(objectValue)) {
				for (const property of objectValue.properties) {
					if (ts.isPropertyAssignment(property) && property.name.getText() === propertyName) {
						const propertyResult = remaining.length === 0
							? fromExpression(property.initializer)
							: fromObjectProperty(property.initializer, remaining);
						return propertyResult;
					}
					if (ts.isShorthandPropertyAssignment(property) && property.name.text === propertyName) {
						const propertyResult = remaining.length === 0
							? fromSymbol(this.checker.getShorthandAssignmentValueSymbol(property))
							: fromObjectProperty(property.name, remaining);
						return propertyResult;
					}
				}
				return undefined;
			}
			if (!ts.isIdentifier(objectValue) && !ts.isPropertyAccessExpression(objectValue)) {
				return undefined;
			}
			const objectResult = fromObjectSymbol(this.checker.getSymbolAtLocation(objectValue), propertyPath);
			return objectResult;
		};
		const fromBindingElement = (declaration: ts.BindingElement): ts.CallExpression | undefined => {
			const propertyPath: string[] = [];
			let bindingCurrent: ts.Node = declaration;
			while (ts.isBindingElement(bindingCurrent)) {
				const property = bindingCurrent.propertyName ?? bindingCurrent.name;
				if (!ts.isIdentifier(property)) {
					return undefined;
				}
				propertyPath.unshift(property.text);
				bindingCurrent = bindingCurrent.parent.parent;
			}
			if (!ts.isVariableDeclaration(bindingCurrent) || !this.constVariable(bindingCurrent) ||
				!bindingCurrent.initializer) {
				return undefined;
			}
			const bindingResult = fromObjectProperty(bindingCurrent.initializer, propertyPath);
			if (!bindingResult && declaration.initializer) {
				const fallback = fromExpression(declaration.initializer);
				return fallback;
			}
			return bindingResult;
		};
		const fromExpression = (expression: ts.Expression): ts.CallExpression | undefined => {
			const expressionValue = this.unwrap(expression);
			if (this.isDefinitionCall(expressionValue)) {
				return expressionValue;
			}
			if (ts.isElementAccessExpression(expressionValue) &&
				ts.isStringLiteralLike(expressionValue.argumentExpression)) {
				const elementResult = fromObjectProperty(
					expressionValue.expression,
					[ expressionValue.argumentExpression.text ]
				);
				return elementResult;
			}
			if (!ts.isIdentifier(expressionValue) && !ts.isPropertyAccessExpression(expressionValue)) {
				return undefined;
			}
			const expressionResult = fromSymbol(this.checker.getSymbolAtLocation(expressionValue));
			return expressionResult;
		};
		const fromSymbol = (candidateSymbol: ts.Symbol | undefined): ts.CallExpression | undefined => {
			const real = this.real(candidateSymbol);
			if (!real || seen.has(real)) {
				return undefined;
			}
			seen.add(real);
			for (const declaration of real.declarations ?? []) {
				if (ts.isVariableDeclaration(declaration)) {
					if (!this.constVariable(declaration) || !declaration.initializer) {
						continue;
					}
					const origin = fromExpression(declaration.initializer);
					if (origin) {
						return origin;
					}
				} else if (ts.isPropertyAssignment(declaration) && this.constProperty(declaration)) {
					const origin = fromExpression(declaration.initializer);
					if (origin) {
						return origin;
					}
				} else if (ts.isShorthandPropertyAssignment(declaration) && this.constProperty(declaration)) {
					const origin = fromSymbol(this.checker.getShorthandAssignmentValueSymbol(declaration));
					if (origin) {
						return origin;
					}
				} else if (ts.isBindingElement(declaration)) {
					const origin = fromBindingElement(declaration);
					if (origin) {
						return origin;
					}
				} else if (ts.isExportAssignment(declaration)) {
					const origin = fromExpression(declaration.expression);
					if (origin) {
						return origin;
					}
				} else if (ts.isParameter(declaration) && declaration.type && ts.isTypeQueryNode(declaration.type)) {
					const queried = this.checker.getSymbolAtLocation(declaration.type.exprName);
					const origin = fromSymbol(queried);
					if (origin) {
						return origin;
					}
				}
			}
			return undefined;
		};
		const current = this.unwrap(node);
		const direct = fromExpression(current);
		if (direct) {
			return direct;
		}
		if (!ts.isIdentifier(current) && !ts.isPropertyAccessExpression(current)) {
			return undefined;
		}
		const type = this.checker.getTypeAtLocation(current);
		const result = fromSymbol(type.symbol);
		return result;
	}

	private thenable (type: ts.Type | undefined): boolean {
		if (!type || type.flags & (ts.TypeFlags.Any | ts.TypeFlags.Never | ts.TypeFlags.Unknown)) {
			return false;
		}
		const then = type.getProperty('then');
		const result = !!then && this.checker.getTypeOfSymbol(then).getCallSignatures().length > 0;
		return result;
	}

	private returnsValue (fn: FunctionHandler): boolean {
		if (fn.body && !ts.isBlock(fn.body)) {
			return true;
		}
		let found = false;
		const look = (node: ts.Node): void => {
			if (found || (ts.isFunctionLike(node) && node !== fn) || ts.isClassLike(node)) {
				return;
			}
			if (ts.isReturnStatement(node) && node.expression) {
				found = true;
				return;
			}
			ts.forEachChild(node, look);
		};
		if (fn.body) {
			look(fn.body);
		}
		return found;
	}

	private returnedType (fn: FunctionHandler, signature: ts.Signature): ts.Type | undefined {
		const returned = this.returnedExpression(fn);
		if (returned && ts.isCallExpression(returned)) {
			const declared = this.declaredReturnType(returned);
			if (declared) {
				return declared;
			}
		}
		const result = signature.getReturnType();
		return result;
	}

	// Async detection must not resolve a returned call: inferring the
	// callee's type arguments from a deep this chain is quadratic. The
	// callee's declared return type answers thenable without inference.
	// A return type still written in terms of the call's type arguments
	// (a bare type parameter, a conditional, an indexed access, a
	// substitution, or a union/intersection containing any of those) and
	// overloads that disagree fall back to the resolved type (undefined).
	private declaredReturnType (call: ts.CallExpression): ts.Type | undefined {
		const symbol = this.real(this.checker.getSymbolAtLocation(call.expression));
		if (!symbol) {
			return undefined;
		}
		const signatures = this.checker.getTypeOfSymbol(symbol).getCallSignatures();
		let agreed: ts.Type | undefined;
		for (const signature of signatures) {
			const declared = signature.getReturnType();
			if (this.mentionsCallTypeArguments(declared)) {
				return undefined;
			}
			if (agreed && agreed !== declared) {
				return undefined;
			}
			agreed = declared;
		}
		return agreed;
	}

	private mentionsCallTypeArguments (type: ts.Type): boolean {
		if (type.flags & ts.TypeFlags.TypeParameter) {
			return true;
		}
		if (type.flags & (ts.TypeFlags.Conditional | ts.TypeFlags.IndexedAccess | ts.TypeFlags.Substitution)) {
			return true;
		}
		if (type.isUnion() || type.isIntersection()) {
			const result = type.types.some(item => this.mentionsCallTypeArguments(item));
			return result;
		}
		return false;
	}

	private returnedExpression (fn: FunctionHandler): ts.Expression | undefined {
		if (fn.body && !ts.isBlock(fn.body)) {
			return fn.body;
		}
		const found: ts.Expression[] = [];
		const look = (node: ts.Node): void => {
			if (found.length > 1 || (ts.isFunctionLike(node) && node !== fn) || ts.isClassLike(node)) {
				return;
			}
			if (ts.isReturnStatement(node) && node.expression) {
				found.push(node.expression);
				return;
			}
			ts.forEachChild(node, look);
		};
		if (fn.body) {
			look(fn.body);
		}
		const result = found.length === 1 ? found[ 0 ] : undefined;
		return result;
	}

	private inlineFunctionHandler (handler: ConstructorHandler): boolean {
		if (!ts.isFunctionExpression(handler) && !ts.isArrowFunction(handler)) {
			return false;
		}
		let current: ts.Node = handler;
		while (ts.isParenthesizedExpression(current.parent) || ts.isAsExpression(current.parent) ||
			ts.isSatisfiesExpression(current.parent) || ts.isNonNullExpression(current.parent)) {
			current = current.parent;
		}
		const result = ts.isCallExpression(current.parent);
		return result;
	}

	readHandler (handler: ConstructorHandler): CheckerReadResult | undefined {
		this.expansionWork = 0;
		this.warnings = [];
		let signature: ts.Signature | undefined;
		let own: ts.Type | undefined;
		let isAsync = false;
		let useBodyReader = false;
		if (ts.isFunctionExpression(handler) || ts.isArrowFunction(handler) || ts.isFunctionDeclaration(handler)) {
			signature = this.checker.getSignatureFromDeclaration(handler);
			if (!signature) {
				return undefined;
			}
			const asyncFunction = !!(ts.getCombinedModifierFlags(handler) & ts.ModifierFlags.Async);
			if (asyncFunction) {
				isAsync = true;
			} else if (handler.type) {
				isAsync = this.thenable(this.checker.getTypeFromTypeNode(handler.type));
			} else if (this.returnsValue(handler)) {
				isAsync = this.thenable(this.returnedType(handler, signature));
			}
			if (signature.thisParameter) {
				own = this.checker.getTypeOfSymbol(signature.thisParameter);
			} else {
				useBodyReader = true;
			}
		} else if (ts.isIdentifier(handler) || ts.isClassExpression(handler) || ts.isClassDeclaration(handler) ||
			ts.isPropertyAccessExpression(handler)) {
			let symbol: ts.Symbol | undefined;
			if (ts.isIdentifier(handler) || ts.isPropertyAccessExpression(handler)) {
				symbol = this.real(this.checker.getSymbolAtLocation(handler));
			} else if (handler.name) {
				symbol = this.real(this.checker.getSymbolAtLocation(handler.name));
			}
			const type = symbol ? this.checker.getTypeOfSymbol(symbol) : this.checker.getTypeAtLocation(handler);
			if (type.flags & ts.TypeFlags.Any) {
				return undefined;
			}
			const constructors = type.getConstructSignatures();
			const calls = type.getCallSignatures();
			if (constructors.length > 0) {
				signature = constructors[ constructors.length - 1 ];
				const made = signature.getReturnType();
				isAsync = this.thenable(made);
				own = isAsync ? this.checker.getAwaitedType(made) : made;
			} else if (calls.length > 0) {
				signature = calls[ calls.length - 1 ];
				isAsync = this.thenable(signature.getReturnType());
				if (signature.thisParameter) {
					own = this.checker.getTypeOfSymbol(signature.thisParameter);
				} else {
					useBodyReader = true;
				}
			} else {
				return undefined;
			}
		} else {
			return undefined;
		}
		if (!signature) {
			return undefined;
		}
		const properties = own ? this.fields(own, [ own ]) : new Map<string, PropertyInfo>();
		const constructorParams = this.params(signature, [], true, this.inlineFunctionHandler(handler));
		const instanceTypeOverride = own && own.flags & ts.TypeFlags.Any ? 'any' : undefined;
		const result: CheckerReadResult = {
			properties,
			constructorParams,
			isAsync,
			useBodyReader,
			instanceTypeOverride,
			warnings : [ ...this.warnings ],
		};
		return result;
	}

	private relativeModule (file: string): string {
		let relative = nodePath.relative(this.outDir, file).replace(/\\/g, '/');
		if (this.esm) {
			relative = relative.replace(/(\.d)?\.[cm]?tsx?$/, extension => {
				let extensionResult = '.js';
				if (extension === '.mts' || extension === '.d.mts') {
					extensionResult = '.mjs';
				} else if (extension === '.cts' || extension === '.d.cts') {
					extensionResult = '.cjs';
				} else if (extension === '.mjs' || extension === '.cjs' || extension === '.js') {
					extensionResult = extension;
				}
				return extensionResult;
			});
		} else {
			relative = relative.replace(/(\.d)?\.[cm]?tsx?$/, '');
		}
		const result = relative.startsWith('.') ? relative : `./${relative}`;
		return result;
	}

	private packageSpecifier (file: string): string {
		const marker = '/node_modules/';
		const index = file.lastIndexOf(marker);
		if (index < 0) {
			return this.relativeModule(file);
		}
		const parts = file.slice(index + marker.length).split('/');
		const packageName = parts[ 0 ] === '@types'
			? parts[ 1 ].includes('__') ? `@${parts[ 1 ].replace('__', '/')}` : parts[ 1 ]
			: parts[ 0 ].startsWith('@')
				? `${parts[ 0 ]}/${parts[ 1 ]}`
				: parts[ 0 ];
		const rest = parts.slice(packageName.startsWith('@') ? 2 : 1).join('/')
			.replace(/\.d\.ts$/, '')
			.replace(/\.ts$/, '');
		if (!rest || rest === 'index') {
			return packageName;
		}
		const result = `${packageName}/${rest}`;
		return result;
	}

	private importResolves (from: string, file: string, symbol: ts.Symbol): boolean {
		const resolved = ts.resolveModuleName(
			from,
			nodePath.join(this.outDir, 'types.ts'),
			this.compilerOptions,
			ts.sys
		).resolvedModule?.resolvedFileName;
		if (!resolved) {
			return false;
		}
		if (nodePath.resolve(resolved) === nodePath.resolve(file)) {
			return true;
		}
		const source = this.program.getSourceFile(resolved);
		const moduleSymbol = source ? this.checker.getSymbolAtLocation(source) : undefined;
		if (!moduleSymbol) {
			return false;
		}
		const result = this.checker.getExportsOfModule(moduleSymbol).some(candidate => this.real(candidate) === symbol);
		return result;
	}

	/** How a symbol can be named from the generated file, if at all. */
	private nameOf (symbol: ts.Symbol): string | undefined {
		const declaration = symbol.declarations?.[ 0 ];
		if (!declaration) {
			return undefined;
		}
		if (ts.isEnumMember(declaration)) {
			const enumParent = this.checker.getSymbolAtLocation(declaration.parent.name);
			const parentName = enumParent ? this.nameOf(enumParent) : undefined;
			const enumResult = parentName ? `${parentName}.${symbol.name}` : undefined;
			return enumResult;
		}
		const file = declaration.getSourceFile();
		let { parent } = declaration;
		const chain = [ symbol.name ];
		while (parent && parent !== file) {
			if (ts.isModuleDeclaration(parent)) {
				if (ts.isStringLiteral(parent.name)) {
					const moduleResult = `import('${parent.name.text}').${chain.join('.')}`;
					return moduleResult;
				}
				if (parent.name.text !== 'global') {
					chain.unshift(parent.name.text);
				}
			}
			({ parent } = parent);
		}
		if (!ts.isExternalModule(file)) {
			const globalResult = declaration.parent === file || ts.isModuleBlock(declaration.parent)
				? this.checker.symbolToString(symbol)
				: undefined;
			return globalResult;
		}
		const moduleSymbol = this.checker.getSymbolAtLocation(file);
		const exported = moduleSymbol && this.checker.getExportsOfModule(moduleSymbol).find(candidate => {
			const target = candidate.flags & ts.SymbolFlags.Alias
				? this.checker.getAliasedSymbol(candidate)
				: candidate;
			return target === symbol;
		});
		if (!exported) {
			return undefined;
		}
		if (file.fileName.startsWith(`${this.outDir}${nodePath.sep}`)) {
			return symbol.name;
		}
		const from = this.packageSpecifier(file.fileName);
		const candidates = [ from ];
		if (!from.startsWith('.')) {
			const parts = from.split('/');
			const root = parts[ 0 ].startsWith('@') ? `${parts[ 0 ]}/${parts[ 1 ]}` : parts[ 0 ];
			if (root !== from) {
				candidates.unshift(root);
			}
		}
		const resolvedFrom = candidates.find(candidate => this.importResolves(candidate, file.fileName, symbol));
		if (!resolvedFrom) {
			return undefined;
		}
		const result = `import('${resolvedFrom}').${exported.name}`;
		return result;
	}

	private key (name: string): string {
		const result = /^[A-Za-z_$][\w$]*$/.test(name) ? name : JSON.stringify(name);
		return result;
	}

	private allocateLocalName (): string {
		let index = this.localIndex + 1;
		let name = `Local_${index}`;
		while (this.reservedTypeNames.has(name)) {
			index += 1;
			name = `Local_${index}`;
		}
		this.localIndex = index;
		this.reservedTypeNames.add(name);
		return name;
	}

	private reusableDeclaration (type: ts.Type): ReusableDeclaration | undefined {
		const symbol = type.aliasSymbol ?? type.symbol;
		const declaration = symbol?.declarations?.[ 0 ];
		if (!symbol || !declaration) {
			return undefined;
		}
		if (!ts.isInterfaceDeclaration(declaration) && !ts.isClassDeclaration(declaration) &&
			!ts.isTypeAliasDeclaration(declaration)) {
			return undefined;
		}
		const classValue = ts.isClassDeclaration(declaration) && !type.isClassOrInterface() &&
			(!isObjectType(type) || !(type.objectFlags & ts.ObjectFlags.Reference));
		if (classValue) {
			return undefined;
		}
		if (this.nameOf(symbol)) {
			return undefined;
		}
		const result = { declaration, symbol };
		return result;
	}

	private declarationTypeParameters (declaration: NamedDeclaration): ts.TypeParameter[] {
		const result: ts.TypeParameter[] = [];
		for (const parameter of declaration.typeParameters ?? []) {
			const type = this.checker.getTypeAtLocation(parameter.name);
			if (type.isTypeParameter()) {
				result.push(type);
			}
		}
		return result;
	}

	private declarationArguments (reusable: ReusableDeclaration, type: ts.Type): string {
		const { declaration, symbol } = reusable;
		const parameters = this.declarationTypeParameters(declaration);
		if (parameters.length === 0) {
			return '';
		}
		const fromAlias = type.aliasSymbol === symbol ? type.aliasTypeArguments : undefined;
		const fromReference = isTypeReference(type) ? this.checker.getTypeArguments(type) : undefined;
		const list = [ ...(fromAlias ?? fromReference ?? []) ].slice(-parameters.length);
		while (list.length > 0) {
			const fallback = this.checker.getDefaultFromTypeParameter(parameters[ list.length - 1 ]);
			if (!fallback || fallback !== list[ list.length - 1 ]) {
				break;
			}
			list.pop();
		}
		if (list.length === 0) {
			return '';
		}
		const result = `<${list.map(item => this.print(item, [])).join(', ')}>`;
		return result;
	}

	private rewriteText (
		root: ts.Node, declaration?: NamedDeclaration, aliasName?: string,
		boundParameters?: ReadonlySet<ts.Symbol>
	): string | undefined {
		const ownParameters = new Set<ts.Symbol>();
		const replacements: TextReplacement[] = [];
		let unsupported = false;
		const collect = (node: ts.Node): void => {
			if (ts.isTypeParameterDeclaration(node)) {
				const symbol = this.checker.getSymbolAtLocation(node.name);
				if (symbol) {
					ownParameters.add(symbol);
				}
			}
			ts.forEachChild(node, collect);
		};
		collect(root);
		if (declaration && declaration.name && aliasName) {
			replacements.push({
				start : declaration.name.getStart(),
				end   : declaration.name.getEnd(),
				text  : aliasName,
			});
		}
		const visit = (node: ts.Node): void => {
			const rewriteReference = (typeName: ts.Node): void => {
				const type = this.checker.getTypeAtLocation(typeName);
				if (type.isTypeParameter()) {
					if (type.symbol && ownParameters.has(type.symbol)) {
						return;
					}
					if (boundParameters) {
						// a type parameter bound by an enclosing declaration being
						// printed stays as written; an unbound one (a generic
						// factory's T) makes the copied text invalid, so the
						// caller falls back to the checker, which knows the
						// concrete type at the use site
						if (type.symbol && boundParameters.has(type.symbol)) {
							return;
						}
						unsupported = true;
						return;
					}
					replacements.push({
						start : typeName.getStart(),
						end   : typeName.getEnd(),
						text  : this.print(type, []),
					});
					return;
				}
				const symbol = this.real(this.checker.getSymbolAtLocation(typeName));
				if (!symbol) {
					return;
				}
				const named = this.nameOf(symbol);
				if (named) {
					if (named.startsWith('import(')) {
						replacements.push({
							start : typeName.getStart(),
							end   : typeName.getEnd(),
							text  : named,
						});
					}
					return;
				}
				const localDeclaration = symbol.declarations?.[ 0 ];
				if (!localDeclaration) {
					return;
				}
				if (ts.isEnumDeclaration(localDeclaration) || ts.isEnumMember(localDeclaration)) {
					unsupported = true;
					return;
				}
				if (!ts.isInterfaceDeclaration(localDeclaration) && !ts.isClassDeclaration(localDeclaration) &&
					!ts.isTypeAliasDeclaration(localDeclaration)) {
					return;
				}
				const reusable = { declaration : localDeclaration, symbol };
				replacements.push({
					start : typeName.getStart(),
					end   : typeName.getEnd(),
					text  : this.declarationName(reusable),
				});
			};
			if (ts.isImportTypeNode(node) && ts.isLiteralTypeNode(node.argument) &&
				ts.isStringLiteral(node.argument.literal)) {
				const type = this.checker.getTypeAtLocation(node);
				const symbol = this.real(type.symbol);
				const named = symbol ? this.nameOf(symbol) : undefined;
				if (named) {
					replacements.push({
						start : node.getStart(),
						end   : node.getEnd(),
						text  : named,
					});
					return;
				}
				unsupported = true;
				return;
			}
			if (ts.isTypeQueryNode(node)) {
				unsupported = true;
				return;
			}
			if (ts.isTypeReferenceNode(node)) {
				rewriteReference(node.typeName);
				ts.forEachChild(node, visit);
				return;
			}
			if (ts.isExpressionWithTypeArguments(node)) {
				rewriteReference(node.expression);
				ts.forEachChild(node, visit);
				return;
			}
			ts.forEachChild(node, visit);
		};
		visit(root);
		if (unsupported) {
			return undefined;
		}
		replacements.sort((a, b) => b.start - a.start);
		let text = root.getText();
		for (const replacement of replacements) {
			const start = replacement.start - root.getStart();
			const end = replacement.end - root.getStart();
			text = text.slice(0, start) + replacement.text + text.slice(end);
		}
		if (declaration) {
			const cleaned = text.replace(/^(?:(?:export|declare|default)\s+)+/, '');
			const result = `export ${cleaned}`;
			return result;
		}
		return text;
	}

	private writeDeclaration (reusable: ReusableDeclaration, entry: HoistedType): void {
		const { declaration, symbol } = reusable;
		this.generatingDeclarations.add(declaration);
		if (ts.isInterfaceDeclaration(declaration) || ts.isTypeAliasDeclaration(declaration)) {
			const rewritten = this.rewriteText(declaration, declaration, entry.name);
			if (rewritten !== undefined) {
				entry.declaration = rewritten;
				entry.text = '';
				entry.parameters = [];
				this.generatingDeclarations.delete(declaration);
				return;
			}
		}
		const declared = this.checker.getDeclaredTypeOfSymbol(symbol);
		const typeParameters = this.declarationTypeParameters(declaration);
		this.signatureParameters.push(typeParameters);
		try {
			entry.parameters = (declaration.typeParameters ?? []).map(parameter => {
				let { text } = parameter.name;
				if (parameter.constraint) {
					const constraint = this.checker.getTypeFromTypeNode(parameter.constraint);
					text += ` extends ${this.print(constraint, [])}`;
				}
				if (parameter.default) {
					const fallback = this.checker.getTypeFromTypeNode(parameter.default);
					text += ` = ${this.print(fallback, [])}`;
				}
				return text;
			});
			entry.text = this.printInner(declared, []);
			if (ts.isClassDeclaration(declaration)) {
				const parameters = entry.parameters.length > 0 ? `<${entry.parameters.join(', ')}>` : '';
				entry.declaration = `export interface ${entry.name}${parameters} ${entry.text}`;
			}
		} finally {
			this.signatureParameters.pop();
			this.generatingDeclarations.delete(declaration);
		}
	}

	private declarationName (reusable: ReusableDeclaration): string {
		const { declaration, symbol } = reusable;
		let entry = this.declarations.get(declaration);
		if (!entry) {
			const existing = Array.from(this.declarations.values()).find(candidate => candidate.symbol === symbol);
			entry = { name : existing?.name ?? this.allocateLocalName(), symbol };
			this.declarations.set(declaration, entry);
		}
		if (entry.text === undefined && entry.declaration === undefined &&
			!this.generatingDeclarations.has(declaration)) {
			this.writeDeclaration(reusable, entry);
		}
		for (const merged of symbol.declarations ?? []) {
			if (merged === declaration || !ts.isInterfaceDeclaration(merged)) {
				continue;
			}
			let mergedEntry = this.declarations.get(merged);
			if (!mergedEntry) {
				mergedEntry = { name : entry.name, symbol };
				this.declarations.set(merged, mergedEntry);
			}
			if (mergedEntry.text === undefined && mergedEntry.declaration === undefined &&
				!this.generatingDeclarations.has(merged)) {
				this.writeDeclaration({ declaration : merged, symbol }, mergedEntry);
			}
		}
		const result = entry.name;
		return result;
	}

	private declarationUse (reusable: ReusableDeclaration, type: ts.Type): string {
		const name = this.declarationName(reusable);
		const args = this.declarationArguments(reusable, type);
		const result = `${name}${args}`;
		return result;
	}

	private expansionUnknown (): string {
		const key = `${this.currentTypeName}.${this.currentField}`;
		if (!this.warnedExpansions.has(key)) {
			this.warnedExpansions.add(key);
			const message = `Expansion limit reached while writing field '${this.currentField}' ` +
				`of type '${this.currentTypeName}'; wrote unknown`;
			this.warnings.push(message);
		}
		return 'unknown';
	}

	private print (type: ts.Type, stack: ts.Type[]): string {
		const reusable = this.reusableDeclaration(type);
		if (reusable) {
			const useResult = this.declarationUse(reusable, type);
			return useResult;
		}
		const expanding = !stack.includes(type) && (type.aliasSymbol || isTypeReference(type)) &&
			(!type.symbol || !this.nameOf(type.symbol));
		if (expanding) {
			if (this.expansionWork >= 500) {
				const limitResult = this.expansionUnknown();
				return limitResult;
			}
			this.expansionWork += 1;
		}
		const text = this.printInner(type, stack);
		const closed = this.hoist.get(type);
		if (closed?.text !== undefined) {
			return closed.name;
		}
		const printResult = this.close(type, text);
		return printResult;
	}

	private printInner (type: ts.Type, stack: ts.Type[]): string {
		const flags = ts.TypeFlags;
		const args = (list: readonly ts.Type[] | undefined): string => {
			const result = list && list.length > 0 ? `<${list.map(item => this.print(item, stack)).join(', ')}>` : '';
			return result;
		};
		if (type.aliasSymbol) {
			const name = this.nameOf(type.aliasSymbol);
			if (name) {
				return name + args(type.aliasTypeArguments);
			}
		}
		if (type.flags & flags.EnumLike && type.symbol) {
			const own = this.nameOf(type.symbol);
			if (own) {
				return own;
			}
			if (type.isUnion()) {
				const result = type.types.map(item => this.print(item, stack)).join(' | ');
				return result;
			}
			if (type.isStringLiteral()) {
				return JSON.stringify(type.value);
			}
			if (type.isNumberLiteral()) {
				return String(type.value);
			}
		}
		if (type.flags & (flags.Any | flags.Unknown | flags.Never | flags.Void | flags.Undefined |
			flags.Null | flags.StringLike | flags.NumberLike | flags.BooleanLike | flags.BigIntLike |
			flags.NonPrimitive | flags.ESSymbol)) {
			const result = this.checker.typeToString(type, undefined, ts.TypeFormatFlags.NoTruncation);
			return result;
		}
		if (type.flags & flags.TypeParameter) {
			const ownParameter = this.signatureParameters.some(parameters =>
				parameters.some(parameter => parameter === type));
			if (ownParameter) {
				const result = this.checker.typeToString(type, undefined, ts.TypeFormatFlags.NoTruncation);
				return result;
			}
			const constraint = this.checker.getBaseConstraintOfType(type);
			if (constraint && constraint !== type) {
				return this.print(constraint, stack);
			}
			return 'unknown';
		}
		// Exact recursion is hoisted. Only repeated expansion of the same
		// generic symbol is capped; ordinary deep nesting is not truncated.
		if (stack.includes(type)) {
			return this.hoisted(type);
		}
		const expansionSymbol = type.aliasSymbol ?? (isTypeReference(type) ? type.symbol : undefined);
		if (expansionSymbol) {
			const expansions = stack.filter(item => {
				const itemSymbol = item.aliasSymbol ?? (isTypeReference(item) ? item.symbol : undefined);
				return itemSymbol === expansionSymbol;
			}).length;
			if (expansions > 12) {
				const result = this.expansionUnknown();
				return result;
			}
		}
		if (type.isUnion()) {
			const unionInner = [ ...stack, type ];
			const result = [ ...new Set(type.types.map(item => {
				const printed = this.print(item, unionInner);
				return /=>|^new /.test(printed) ? `(${printed})` : printed;
			})) ].join(' | ').replace(/\b(false \| true|true \| false)\b/, 'boolean');
			return this.close(type, result);
		}
		if (type.isIntersection()) {
			const result = type.types.map(item => {
				const printed = this.print(item, stack);
				return /=>|\|/.test(printed) ? `(${printed})` : printed;
			}).join(' & ');
			return result;
		}
		if (isIndexedAccess(type)) {
			const objectPrinted = this.print(type.objectType, stack);
			const objectText = /=>|\|/.test(objectPrinted) ? `(${objectPrinted})` : objectPrinted;
			const indexText = this.print(type.indexType, stack);
			const result = `${objectText}[${indexText}]`;
			return result;
		}
		if (isTupleType(this.checker, type)) {
			return this.tuple(type, stack);
		}
		if (this.checker.isArrayType(type) && isTypeReference(type)) {
			const [ element ] = this.checker.getTypeArguments(type);
			const printed = this.print(element, stack);
			const elementType = /=>|\|/.test(printed) ? `(${printed})` : printed;
			const arrayName = /^readonly|^Readonly/.test(type.symbol.name) ? 'readonly ' : '';
			const result = `${arrayName}${elementType}[]`;
			return result;
		}
		if (type.symbol && !(type.symbol.flags & (ts.SymbolFlags.TypeLiteral | ts.SymbolFlags.ObjectLiteral |
			ts.SymbolFlags.Function | ts.SymbolFlags.Method))) {
			const name = this.nameOf(type.symbol);
			const isValue = type.symbol.flags & ts.SymbolFlags.Class && !type.isClassOrInterface() &&
				(!isObjectType(type) || !(type.objectFlags & ts.ObjectFlags.Reference));
			if (name && !isValue) {
				const reference = isTypeReference(type) ? type : undefined;
				const target = reference?.target;
				const list = reference
					? [ ...this.checker.getTypeArguments(reference) ].slice(0, (target?.typeParameters || []).length)
					: [];
				const parameters = target?.typeParameters ?? [];
				while (list.length > 0) {
					const fallback = this.checker.getDefaultFromTypeParameter(parameters[ list.length - 1 ]);
					if (!fallback || fallback !== list[ list.length - 1 ]) {
						break;
					}
					list.pop();
				}
				return name + args(list);
			}
			if (name && isValue) {
				return name.replace(/^import/, 'typeof import');
			}
		}
		const shapeInner = [ ...stack, type ];
		return this.close(type, this.shape(type, shapeInner));
	}

	private hoisted (type: ts.Type): string {
		if (!this.hoist.has(type)) {
			this.hoist.set(type, { name : this.allocateLocalName(), parameters : [] });
		}
		const result = this.hoist.get(type)!.name;
		return result;
	}

	private close (type: ts.Type, text: string): string {
		const hoisted = this.hoist.get(type);
		if (!hoisted) {
			return text;
		}
		hoisted.text = text;
		return hoisted.name;
	}

	private stripUndefined (type: ts.Type): ts.Type {
		if (!type.isUnion()) {
			return type;
		}
		const rest = type.types.filter(item => !(item.flags & ts.TypeFlags.Undefined));
		if (rest.length === type.types.length) {
			return type;
		}
		const nonNullable = this.checker.getNonNullableType(type);
		const hasNull = type.types.some(item => item.flags & ts.TypeFlags.Null);
		return hasNull ? type : nonNullable;
	}

	private tuple (type: ts.TupleType, stack: ts.Type[]): string {
		const { target } = type;
		if (!isTupleTarget(target)) {
			return 'unknown';
		}
		const {
			elementFlags,
			labeledElementDeclarations : labeled,
			readonly,
		} = target;
		const items = this.checker.getTypeArguments(type).map((element, index) => {
			const flag = elementFlags[ index ] ?? ts.ElementFlags.Required;
			const label = labeled?.[ index ]?.name?.getText() ?? '';
			const printed = this.print(flag & ts.ElementFlags.Optional
				? this.checker.getNonNullableType(element) === element ? element : this.stripUndefined(element)
				: element, stack);
			if (flag & ts.ElementFlags.Rest) {
				return `...${label ? `${label}: ` : ''}Array<${printed}>`;
			}
			if (flag & ts.ElementFlags.Variadic) {
				return `...${label ? `${label}: ` : ''}${printed}`;
			}
			const optional = flag & ts.ElementFlags.Optional;
			if (label) {
				return `${label}${optional ? '?' : ''}: ${printed}`;
			}
			return optional ? `(${printed})?` : printed;
		});
		const result = `${readonly ? 'readonly ' : ''}[${items.join(', ')}]`;
		return result;
	}

	private params (
		signature: ts.Signature,
		stack: ts.Type[],
		handlerArguments = false,
		unknownUnwritten = false
	): ConstructorParamInfo[] {
		const result = signature.getParameters().map(parameter => {
			const declaration = parameter.valueDeclaration;
			const type = this.checker.getTypeOfSymbol(parameter);
			const rest = declaration && ts.isParameter(declaration) && declaration.dotDotDotToken !== undefined;
			const optional = declaration && ts.isParameter(declaration) &&
				this.checker.isOptionalParameter(declaration);
			const typeText = this.checker.typeToString(type);
			const unwritten = declaration && ts.isParameter(declaration) && declaration.type === undefined &&
				ts.isIdentifier(declaration.name);
			let printed: string;
			if (unwritten && unknownUnwritten) {
				printed = rest ? 'unknown[]' : 'unknown';
			} else if (handlerArguments && rest && typeText === 'any[]') {
				printed = 'unknown[]';
			} else if (handlerArguments && type.flags & ts.TypeFlags.Any) {
				printed = 'unknown';
			} else {
				printed = this.print(optional && !rest ? this.stripUndefined(type) : type, stack);
			}
			const info: ConstructorParamInfo = {
				name     : /^\w+$/.test(parameter.name) ? parameter.name : 'arg',
				type     : printed,
				optional : optional && !rest ? true : false,
				kind     : rest ? 'rest' : undefined,
			};
			return info;
		});
		return result;
	}

	private copiedSignatureText (
		declaration: ts.SignatureDeclaration | ts.JSDocSignature,
		boundParameters: ReadonlySet<ts.Symbol>
	): CopiedSignature | undefined {
		const generics: string[] = [];
		for (const parameter of declaration.typeParameters ?? []) {
			const text = this.rewriteText(parameter, undefined, undefined, boundParameters);
			if (text === undefined) {
				return undefined;
			}
			generics.push(text);
		}
		const params = new Map<ts.ParameterDeclaration, string>();
		for (const parameter of declaration.parameters) {
			if (!ts.isParameter(parameter) || !parameter.type) {
				continue;
			}
			const text = this.rewriteText(parameter.type, undefined, undefined, boundParameters);
			if (text === undefined) {
				return undefined;
			}
			params.set(parameter, text);
		}
		let returned: string | undefined;
		if (declaration.type && !ts.isThisTypeNode(declaration.type)) {
			returned = this.rewriteText(declaration.type, undefined, undefined, boundParameters);
			if (returned === undefined) {
				return undefined;
			}
		}
		const result: CopiedSignature = {
			generics : `<${generics.join(', ')}>`,
			params,
			returned,
		};
		return result;
	}

	private printedTypeParameters (signature: ts.Signature, stack: ts.Type[]): string {
		const parameters = signature.typeParameters ?? [];
		if (parameters.length === 0) {
			return '';
		}
		const parts = parameters.map(parameter => {
			let text = this.checker.typeToString(parameter);
			const constraint = this.checker.getBaseConstraintOfType(parameter);
			if (constraint) {
				text += ` extends ${this.print(constraint, stack)}`;
			}
			const fallback = this.checker.getDefaultFromTypeParameter(parameter);
			if (fallback) {
				text += ` = ${this.print(fallback, stack)}`;
			}
			return text;
		});
		const result = `<${parts.join(', ')}>`;
		return result;
	}

	private signature (signature: ts.Signature, stack: ts.Type[], separator: string): string {
		this.signatureParameters.push(signature.typeParameters ?? []);
		try {
			const { declaration } = signature;
			const predicate = this.checker.getTypePredicateOfSignature(signature);
			let on = 'this';
			if (predicate && (predicate.kind === ts.TypePredicateKind.Identifier ||
				predicate.kind === ts.TypePredicateKind.AssertsIdentifier)) {
				on = predicate.parameterName;
			}
			const asserts = predicate && (predicate.kind === ts.TypePredicateKind.AssertsIdentifier ||
				predicate.kind === ts.TypePredicateKind.AssertsThis) ? 'asserts ' : '';
			const predicateReturn = predicate?.type ? ` is ${this.print(predicate.type, stack)}` : '';
			const ownGeneric = (declaration?.typeParameters?.length ?? 0) > 0;
			const thisReturn = declaration?.type && ts.isThisTypeNode(declaration.type) ? 'this' : undefined;
			// the written text is copied only when every piece rewrites
			// cleanly; a signature whose text names an unbound outer type
			// parameter or a value (typeof) is printed by the checker instead
			let copied: CopiedSignature | undefined;
			if (ownGeneric && declaration) {
				const boundParameters = new Set<ts.Symbol>();
				for (const parameters of this.signatureParameters) {
					for (const parameter of parameters) {
						if (parameter.symbol) {
							boundParameters.add(parameter.symbol);
						}
					}
				}
				copied = this.copiedSignatureText(declaration, boundParameters);
			}
			const writtenReturn = thisReturn ?? (declaration?.type ? copied?.returned : undefined);
			const returned = predicate
				? `${asserts}${on}${predicateReturn}`
				: writtenReturn ?? this.print(signature.getReturnType(), stack);
			const generics = copied
				? copied.generics
				: this.printedTypeParameters(signature, stack);
			const parameterDeclarations = declaration?.parameters;
			const params = this.params(signature, stack).map((parameter, index) => {
				const rest = parameter.kind === 'rest' ? '...' : '';
				const optional = parameter.optional ? '?' : '';
				const parameterDeclaration = parameterDeclarations?.[ index + (signature.thisParameter ? 1 : 0) ];
				const written = parameterDeclaration && ts.isParameter(parameterDeclaration)
					? copied?.params.get(parameterDeclaration)
					: undefined;
				const type = written ?? parameter.type;
				return `${rest}${parameter.name}${optional}: ${type}`;
			});
			if (signature.thisParameter) {
				const thisDeclaration = parameterDeclarations?.[ 0 ];
				const written = thisDeclaration && ts.isParameter(thisDeclaration)
					? copied?.params.get(thisDeclaration)
					: undefined;
				const type = written ?? this.print(this.checker.getTypeOfSymbol(signature.thisParameter), stack);
				params.unshift(`this: ${type}`);
			}
			const result = `${generics}(${params.join(', ')})${separator}${returned}`;
			return result;
		} finally {
			this.signatureParameters.pop();
		}
	}

	private abstractSignature (signature: ts.Signature): boolean {
		const { declaration } = signature;
		const result = !!declaration && !!(ts.getCombinedModifierFlags(declaration) & ts.ModifierFlags.Abstract);
		return result;
	}

	private shape (type: ts.Type, stack: ts.Type[]): string {
		const calls = type.getCallSignatures();
		const constructors = type.getConstructSignatures();
		const fields = this.fields(type, stack);
		if (fields.size === 0 && calls.length === 1 && constructors.length === 0) {
			return this.signature(calls[ 0 ], stack, ' => ');
		}
		if (fields.size === 0 && constructors.length === 1 && calls.length === 0) {
			const abstract = this.abstractSignature(constructors[ 0 ]) ? 'abstract ' : '';
			return `${abstract}new ${this.signature(constructors[ 0 ], stack, ' => ')}`;
		}
		const members = [
			...calls.map(item => this.signature(item, stack, ': ')),
			...constructors.map(item => {
				const abstract = this.abstractSignature(item) ? 'abstract ' : '';
				return `${abstract}new ${this.signature(item, stack, ': ')}`;
			}),
			...this.checker.getIndexInfosOfType(type).map(info => {
				const readonly = info.isReadonly ? 'readonly ' : '';
				return `${readonly}[key: ${this.print(info.keyType, stack)}]: ${this.print(info.type, stack)}`;
			}),
			...Array.from(fields.values(), field => (field.method
				? field.type
				: `${field.name}${field.optional ? '?' : ''}: ${field.type}`)),
		];
		const result = members.length > 0 ? `{ ${members.join('; ')} }` : '{}';
		return result;
	}

	private fields (type: ts.Type, stack: ts.Type[]): Map<string, PropertyInfo> {
		const result = new Map<string, PropertyInfo>();
		const properties = [ ...this.checker.getPropertiesOfType(type) ].sort((a, b) => {
			const declarationA = a.valueDeclaration || a.declarations?.[ 0 ];
			const declarationB = b.valueDeclaration || b.declarations?.[ 0 ];
			const fileA = declarationA?.getSourceFile().fileName ?? '';
			const fileB = declarationB?.getSourceFile().fileName ?? '';
			if (fileA !== fileB) {
				return fileA.localeCompare(fileB);
			}
			const startA = declarationA?.getStart() ?? Number.MAX_SAFE_INTEGER;
			const startB = declarationB?.getStart() ?? Number.MAX_SAFE_INTEGER;
			return startA - startB;
		});
		for (const property of properties) {
			const declaration = property.valueDeclaration || property.declarations?.[ 0 ];
			const known = /^__@(\w+)@/.exec(property.name);
			if (property.name.startsWith('#') || property.name.startsWith('__#') ||
				(property.name.startsWith('__@') && !known)) {
				continue;
			}
			const modifiers = declaration ? ts.getCombinedModifierFlags(declaration) : 0;
			if (modifiers & (ts.ModifierFlags.Private | ts.ModifierFlags.Protected)) {
				continue;
			}
			const optional = !!(property.flags & ts.SymbolFlags.Optional);
			const propertyType = this.checker.getTypeOfSymbol(property);
			const readonly = modifiers & ts.ModifierFlags.Readonly;
			const name = known ? `[Symbol.${known[ 1 ]}]` : this.key(property.name);
			const calls = propertyType.getCallSignatures();
			const method = !!declaration &&
				(ts.isMethodSignature(declaration) || ts.isMethodDeclaration(declaration)) &&
				calls.length === 1;
			const previousField = this.currentField;
			this.currentField = property.name;
			let printed: string;
			try {
				printed = method
					? `${name}${optional ? '?' : ''}${this.signature(calls[ 0 ], stack, ': ')}`
					: this.print(optional ? this.stripUndefined(propertyType) : propertyType, stack);
			} finally {
				this.currentField = previousField;
			}
			const info: PropertyInfo = {
				name,
				type     : printed,
				optional,
				readonly : readonly && !method ? true : undefined,
				method   : method ? true : undefined,
			};
			result.set(name, info);
		}
		return result;
	}
}
