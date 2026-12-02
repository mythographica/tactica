import * as ts from 'typescript';
import { ConstructorParamInfo, PropertyInfo } from './types';
type ConstructorHandler = ts.Expression | ts.FunctionDeclaration | ts.ClassDeclaration;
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
/**
 * Deliberately light use of TypeScript's checker: written types, named
 * handlers, and one inferred return type only where no async/return annotation
 * exists. Whole define() calls are never resolved here.
 */
export declare class CheckerReader {
    private program;
    private outDir;
    private checker;
    private compilerOptions;
    private hoist;
    private declarations;
    private generatingDeclarations;
    private reservedTypeNames;
    private signatureParameters;
    private expansionWork;
    private localIndex;
    private warnings;
    private warnedExpansions;
    private currentTypeName;
    private currentField;
    private esm;
    constructor(program: ts.Program, outDir: string);
    setOutputDir(outDir: string): void;
    setEsmMode(esm: boolean): void;
    reserveTypeName(name: string): void;
    getHoistedTypes(): ReadonlyMap<string, HoistedTypeInfo>;
    private real;
    private unwrap;
    /** What JavaScript's fn.name would be, including aliases and const names. */
    handlerName(node: ts.Expression): string | undefined;
    /** Literal string names are exact; every other string type is undecidable. */
    nameFromType(node: ts.Expression): string | null | undefined;
    private isDefinitionCall;
    private constVariable;
    private constProperty;
    /** Follow only const-held symbols to their define()/lazy()/lookup() call. */
    defineCallOf(node: ts.Expression): ts.CallExpression | undefined;
    private thenable;
    private returnsValue;
    private returnedType;
    private declaredReturnType;
    private mentionsCallTypeArguments;
    private returnedExpression;
    private inlineFunctionHandler;
    readHandler(handler: ConstructorHandler): CheckerReadResult | undefined;
    private relativeModule;
    private packageSpecifier;
    private importResolves;
    /** How a symbol can be named from the generated file, if at all. */
    private nameOf;
    private key;
    private allocateLocalName;
    private reusableDeclaration;
    private declarationTypeParameters;
    private declarationArguments;
    private rewriteText;
    private writeDeclaration;
    private declarationName;
    private declarationUse;
    private expansionUnknown;
    private print;
    private printInner;
    private hoisted;
    private close;
    private stripUndefined;
    private tuple;
    private params;
    private copiedSignatureText;
    private printedTypeParameters;
    private signature;
    private abstractSignature;
    private shape;
    private fields;
}
export {};
