'use strict';
var __createBinding = (this && this.__createBinding) || (Object.create ? (function(o, m, k, k2) {
    if (k2 === undefined) k2 = k;
    var desc = Object.getOwnPropertyDescriptor(m, k);
    if (!desc || ("get" in desc ? !m.__esModule : desc.writable || desc.configurable)) {
      desc = { enumerable: true, get: function() { return m[k]; } };
    }
    Object.defineProperty(o, k2, desc);
}) : (function(o, m, k, k2) {
    if (k2 === undefined) k2 = k;
    o[k2] = m[k];
}));
var __setModuleDefault = (this && this.__setModuleDefault) || (Object.create ? (function(o, v) {
    Object.defineProperty(o, "default", { enumerable: true, value: v });
}) : function(o, v) {
    o["default"] = v;
});
var __importStar = (this && this.__importStar) || (function () {
    var ownKeys = function(o) {
        ownKeys = Object.getOwnPropertyNames || function (o) {
            var ar = [];
            for (var k in o) if (Object.prototype.hasOwnProperty.call(o, k)) ar[ar.length] = k;
            return ar;
        };
        return ownKeys(o);
    };
    return function (mod) {
        if (mod && mod.__esModule) return mod;
        var result = {};
        if (mod != null) for (var k = ownKeys(mod), i = 0; i < k.length; i++) if (k[i] !== "default") __createBinding(result, mod, k[i]);
        __setModuleDefault(result, mod);
        return result;
    };
})();
Object.defineProperty(exports, "__esModule", { value: true });
exports.CheckerReader = void 0;
const nodePath = __importStar(require("path"));
const ts = __importStar(require("typescript"));
const isObjectType = (type) => !!(type.flags & ts.TypeFlags.Object);
const isTypeReference = (type) => isObjectType(type) && !!(type.objectFlags & ts.ObjectFlags.Reference);
const isTupleType = (checker, type) => checker.isTupleType(type);
const isTupleTarget = (target) => 'elementFlags' in target;
/**
 * Deliberately light use of TypeScript's checker: written types, named
 * handlers, and one inferred return type only where no async/return annotation
 * exists. Whole define() calls are never resolved here.
 */
class CheckerReader {
    constructor(program, outDir) {
        this.program = program;
        this.outDir = outDir;
        this.hoist = new Map();
        this.declarations = new Map();
        this.generatingDeclarations = new Set();
        this.reservedTypeNames = new Set();
        this.signatureParameters = [];
        this.expansionWork = 0;
        this.localIndex = 0;
        this.warnings = [];
        this.warnedExpansions = new Set();
        this.currentTypeName = 'unknown';
        this.currentField = 'unknown';
        this.esm = false;
        this.checker = program.getTypeChecker();
        this.compilerOptions = program.getCompilerOptions();
    }
    setOutputDir(outDir) {
        this.outDir = nodePath.resolve(outDir);
    }
    setEsmMode(esm) {
        this.esm = esm;
    }
    reserveTypeName(name) {
        this.reservedTypeNames.add(name);
        this.currentTypeName = name;
    }
    getHoistedTypes() {
        const result = new Map();
        const add = ({ name, text, parameters, declaration }) => {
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
    real(symbol) {
        const result = symbol && symbol.flags & ts.SymbolFlags.Alias
            ? this.checker.getAliasedSymbol(symbol)
            : symbol;
        return result;
    }
    unwrap(node) {
        let current = node;
        while (ts.isParenthesizedExpression(current) || ts.isAsExpression(current) ||
            ts.isSatisfiesExpression(current) || ts.isNonNullExpression(current)) {
            current = current.expression;
        }
        return current;
    }
    /** What JavaScript's fn.name would be, including aliases and const names. */
    handlerName(node) {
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
        const declaration = symbol?.declarations?.[0];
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
    nameFromType(node) {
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
    isDefinitionCall(node) {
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
    constVariable(declaration) {
        const result = !!(declaration.parent.flags & ts.NodeFlags.Const);
        return result;
    }
    constProperty(declaration) {
        let current = declaration.parent;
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
    defineCallOf(node) {
        const seen = new Set();
        const fromObjectSymbol = (candidateSymbol, propertyPath) => {
            const real = this.real(candidateSymbol);
            const [propertyName] = propertyPath;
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
                }
                else if (ts.isPropertyAssignment(declaration) && this.constProperty(declaration) &&
                    declaration.name.getText() === propertyName) {
                    const origin = fromExpression(declaration.initializer);
                    if (origin) {
                        return origin;
                    }
                }
                else if (ts.isShorthandPropertyAssignment(declaration) && this.constProperty(declaration) &&
                    declaration.name.text === propertyName) {
                    const origin = fromSymbol(this.checker.getShorthandAssignmentValueSymbol(declaration));
                    if (origin) {
                        return origin;
                    }
                }
            }
            return undefined;
        };
        const fromObjectProperty = (expression, propertyPath) => {
            const [propertyName, ...remaining] = propertyPath;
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
        const fromBindingElement = (declaration) => {
            const propertyPath = [];
            let bindingCurrent = declaration;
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
        const fromExpression = (expression) => {
            const expressionValue = this.unwrap(expression);
            if (this.isDefinitionCall(expressionValue)) {
                return expressionValue;
            }
            if (ts.isElementAccessExpression(expressionValue) &&
                ts.isStringLiteralLike(expressionValue.argumentExpression)) {
                const elementResult = fromObjectProperty(expressionValue.expression, [expressionValue.argumentExpression.text]);
                return elementResult;
            }
            if (!ts.isIdentifier(expressionValue) && !ts.isPropertyAccessExpression(expressionValue)) {
                return undefined;
            }
            const expressionResult = fromSymbol(this.checker.getSymbolAtLocation(expressionValue));
            return expressionResult;
        };
        const fromSymbol = (candidateSymbol) => {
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
                }
                else if (ts.isPropertyAssignment(declaration) && this.constProperty(declaration)) {
                    const origin = fromExpression(declaration.initializer);
                    if (origin) {
                        return origin;
                    }
                }
                else if (ts.isShorthandPropertyAssignment(declaration) && this.constProperty(declaration)) {
                    const origin = fromSymbol(this.checker.getShorthandAssignmentValueSymbol(declaration));
                    if (origin) {
                        return origin;
                    }
                }
                else if (ts.isBindingElement(declaration)) {
                    const origin = fromBindingElement(declaration);
                    if (origin) {
                        return origin;
                    }
                }
                else if (ts.isExportAssignment(declaration)) {
                    const origin = fromExpression(declaration.expression);
                    if (origin) {
                        return origin;
                    }
                }
                else if (ts.isParameter(declaration) && declaration.type && ts.isTypeQueryNode(declaration.type)) {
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
    thenable(type) {
        if (!type || type.flags & (ts.TypeFlags.Any | ts.TypeFlags.Never | ts.TypeFlags.Unknown)) {
            return false;
        }
        const then = type.getProperty('then');
        const result = !!then && this.checker.getTypeOfSymbol(then).getCallSignatures().length > 0;
        return result;
    }
    returnsValue(fn) {
        if (fn.body && !ts.isBlock(fn.body)) {
            return true;
        }
        let found = false;
        const look = (node) => {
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
    inlineFunctionHandler(handler) {
        if (!ts.isFunctionExpression(handler) && !ts.isArrowFunction(handler)) {
            return false;
        }
        let current = handler;
        while (ts.isParenthesizedExpression(current.parent) || ts.isAsExpression(current.parent) ||
            ts.isSatisfiesExpression(current.parent) || ts.isNonNullExpression(current.parent)) {
            current = current.parent;
        }
        const result = ts.isCallExpression(current.parent);
        return result;
    }
    readHandler(handler) {
        this.expansionWork = 0;
        this.warnings = [];
        let signature;
        let own;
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
            }
            else if (handler.type) {
                isAsync = this.thenable(this.checker.getTypeFromTypeNode(handler.type));
            }
            else if (this.returnsValue(handler)) {
                isAsync = this.thenable(signature.getReturnType());
            }
            if (signature.thisParameter) {
                own = this.checker.getTypeOfSymbol(signature.thisParameter);
            }
            else {
                useBodyReader = true;
            }
        }
        else if (ts.isIdentifier(handler) || ts.isClassExpression(handler) || ts.isClassDeclaration(handler) ||
            ts.isPropertyAccessExpression(handler)) {
            let symbol;
            if (ts.isIdentifier(handler) || ts.isPropertyAccessExpression(handler)) {
                symbol = this.real(this.checker.getSymbolAtLocation(handler));
            }
            else if (handler.name) {
                symbol = this.real(this.checker.getSymbolAtLocation(handler.name));
            }
            const type = symbol ? this.checker.getTypeOfSymbol(symbol) : this.checker.getTypeAtLocation(handler);
            if (type.flags & ts.TypeFlags.Any) {
                return undefined;
            }
            const constructors = type.getConstructSignatures();
            const calls = type.getCallSignatures();
            if (constructors.length > 0) {
                signature = constructors[constructors.length - 1];
                const made = signature.getReturnType();
                isAsync = this.thenable(made);
                own = isAsync ? this.checker.getAwaitedType(made) : made;
            }
            else if (calls.length > 0) {
                signature = calls[calls.length - 1];
                isAsync = this.thenable(signature.getReturnType());
                if (signature.thisParameter) {
                    own = this.checker.getTypeOfSymbol(signature.thisParameter);
                }
                else {
                    useBodyReader = true;
                }
            }
            else {
                return undefined;
            }
        }
        else {
            return undefined;
        }
        if (!signature) {
            return undefined;
        }
        const properties = own ? this.fields(own, [own]) : new Map();
        const constructorParams = this.params(signature, [], true, this.inlineFunctionHandler(handler));
        const instanceTypeOverride = own && own.flags & ts.TypeFlags.Any ? 'any' : undefined;
        const result = {
            properties,
            constructorParams,
            isAsync,
            useBodyReader,
            instanceTypeOverride,
            warnings: [...this.warnings],
        };
        return result;
    }
    relativeModule(file) {
        let relative = nodePath.relative(this.outDir, file).replace(/\\/g, '/');
        if (this.esm) {
            relative = relative.replace(/(\.d)?\.[cm]?tsx?$/, extension => {
                let extensionResult = '.js';
                if (extension === '.mts' || extension === '.d.mts') {
                    extensionResult = '.mjs';
                }
                else if (extension === '.cts' || extension === '.d.cts') {
                    extensionResult = '.cjs';
                }
                else if (extension === '.mjs' || extension === '.cjs' || extension === '.js') {
                    extensionResult = extension;
                }
                return extensionResult;
            });
        }
        else {
            relative = relative.replace(/(\.d)?\.[cm]?tsx?$/, '');
        }
        const result = relative.startsWith('.') ? relative : `./${relative}`;
        return result;
    }
    packageSpecifier(file) {
        const marker = '/node_modules/';
        const index = file.lastIndexOf(marker);
        if (index < 0) {
            return this.relativeModule(file);
        }
        const parts = file.slice(index + marker.length).split('/');
        const packageName = parts[0] === '@types'
            ? parts[1].includes('__') ? `@${parts[1].replace('__', '/')}` : parts[1]
            : parts[0].startsWith('@')
                ? `${parts[0]}/${parts[1]}`
                : parts[0];
        const rest = parts.slice(packageName.startsWith('@') ? 2 : 1).join('/')
            .replace(/\.d\.ts$/, '')
            .replace(/\.ts$/, '');
        if (!rest || rest === 'index') {
            return packageName;
        }
        const result = `${packageName}/${rest}`;
        return result;
    }
    importResolves(from, file, symbol) {
        const resolved = ts.resolveModuleName(from, nodePath.join(this.outDir, 'types.ts'), this.compilerOptions, ts.sys).resolvedModule?.resolvedFileName;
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
    nameOf(symbol) {
        const declaration = symbol.declarations?.[0];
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
        const chain = [symbol.name];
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
        const candidates = [from];
        if (!from.startsWith('.')) {
            const parts = from.split('/');
            const root = parts[0].startsWith('@') ? `${parts[0]}/${parts[1]}` : parts[0];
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
    key(name) {
        const result = /^[A-Za-z_$][\w$]*$/.test(name) ? name : JSON.stringify(name);
        return result;
    }
    allocateLocalName() {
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
    reusableDeclaration(type) {
        const symbol = type.aliasSymbol ?? type.symbol;
        const declaration = symbol?.declarations?.[0];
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
    declarationTypeParameters(declaration) {
        const result = [];
        for (const parameter of declaration.typeParameters ?? []) {
            const type = this.checker.getTypeAtLocation(parameter.name);
            if (type.isTypeParameter()) {
                result.push(type);
            }
        }
        return result;
    }
    declarationArguments(reusable, type) {
        const { declaration, symbol } = reusable;
        const parameters = this.declarationTypeParameters(declaration);
        if (parameters.length === 0) {
            return '';
        }
        const fromAlias = type.aliasSymbol === symbol ? type.aliasTypeArguments : undefined;
        const fromReference = isTypeReference(type) ? this.checker.getTypeArguments(type) : undefined;
        const list = [...(fromAlias ?? fromReference ?? [])].slice(-parameters.length);
        while (list.length > 0) {
            const fallback = this.checker.getDefaultFromTypeParameter(parameters[list.length - 1]);
            if (!fallback || fallback !== list[list.length - 1]) {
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
    rewriteText(root, declaration, aliasName) {
        const ownParameters = new Set();
        const replacements = [];
        let unsupported = false;
        const collect = (node) => {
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
                start: declaration.name.getStart(),
                end: declaration.name.getEnd(),
                text: aliasName,
            });
        }
        const visit = (node) => {
            const rewriteReference = (typeName) => {
                const type = this.checker.getTypeAtLocation(typeName);
                if (type.isTypeParameter()) {
                    if (type.symbol && ownParameters.has(type.symbol)) {
                        return;
                    }
                    replacements.push({
                        start: typeName.getStart(),
                        end: typeName.getEnd(),
                        text: this.print(type, []),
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
                            start: typeName.getStart(),
                            end: typeName.getEnd(),
                            text: named,
                        });
                    }
                    return;
                }
                const localDeclaration = symbol.declarations?.[0];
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
                const reusable = { declaration: localDeclaration, symbol };
                replacements.push({
                    start: typeName.getStart(),
                    end: typeName.getEnd(),
                    text: this.declarationName(reusable),
                });
            };
            if (ts.isImportTypeNode(node) && ts.isLiteralTypeNode(node.argument) &&
                ts.isStringLiteral(node.argument.literal)) {
                const type = this.checker.getTypeAtLocation(node);
                const symbol = this.real(type.symbol);
                const named = symbol ? this.nameOf(symbol) : undefined;
                if (named) {
                    replacements.push({
                        start: node.getStart(),
                        end: node.getEnd(),
                        text: named,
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
    writeDeclaration(reusable, entry) {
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
        }
        finally {
            this.signatureParameters.pop();
            this.generatingDeclarations.delete(declaration);
        }
    }
    declarationName(reusable) {
        const { declaration, symbol } = reusable;
        let entry = this.declarations.get(declaration);
        if (!entry) {
            const existing = Array.from(this.declarations.values()).find(candidate => candidate.symbol === symbol);
            entry = { name: existing?.name ?? this.allocateLocalName(), symbol };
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
                mergedEntry = { name: entry.name, symbol };
                this.declarations.set(merged, mergedEntry);
            }
            if (mergedEntry.text === undefined && mergedEntry.declaration === undefined &&
                !this.generatingDeclarations.has(merged)) {
                this.writeDeclaration({ declaration: merged, symbol }, mergedEntry);
            }
        }
        const result = entry.name;
        return result;
    }
    declarationUse(reusable, type) {
        const name = this.declarationName(reusable);
        const args = this.declarationArguments(reusable, type);
        const result = `${name}${args}`;
        return result;
    }
    expansionUnknown() {
        const key = `${this.currentTypeName}.${this.currentField}`;
        if (!this.warnedExpansions.has(key)) {
            this.warnedExpansions.add(key);
            const message = `Expansion limit reached while writing field '${this.currentField}' ` +
                `of type '${this.currentTypeName}'; wrote unknown`;
            this.warnings.push(message);
        }
        return 'unknown';
    }
    print(type, stack) {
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
    printInner(type, stack) {
        const flags = ts.TypeFlags;
        const args = (list) => {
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
            const ownParameter = this.signatureParameters.some(parameters => parameters.some(parameter => parameter === type));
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
            const unionInner = [...stack, type];
            const result = [...new Set(type.types.map(item => {
                    const printed = this.print(item, unionInner);
                    return /=>|^new /.test(printed) ? `(${printed})` : printed;
                }))].join(' | ').replace(/\b(false \| true|true \| false)\b/, 'boolean');
            return this.close(type, result);
        }
        if (type.isIntersection()) {
            const result = type.types.map(item => {
                const printed = this.print(item, stack);
                return /=>|\|/.test(printed) ? `(${printed})` : printed;
            }).join(' & ');
            return result;
        }
        if (isTupleType(this.checker, type)) {
            return this.tuple(type, stack);
        }
        if (this.checker.isArrayType(type) && isTypeReference(type)) {
            const [element] = this.checker.getTypeArguments(type);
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
                    ? [...this.checker.getTypeArguments(reference)].slice(0, (target?.typeParameters || []).length)
                    : [];
                const parameters = target?.typeParameters ?? [];
                while (list.length > 0) {
                    const fallback = this.checker.getDefaultFromTypeParameter(parameters[list.length - 1]);
                    if (!fallback || fallback !== list[list.length - 1]) {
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
        const shapeInner = [...stack, type];
        return this.close(type, this.shape(type, shapeInner));
    }
    hoisted(type) {
        if (!this.hoist.has(type)) {
            this.hoist.set(type, { name: this.allocateLocalName(), parameters: [] });
        }
        const result = this.hoist.get(type).name;
        return result;
    }
    close(type, text) {
        const hoisted = this.hoist.get(type);
        if (!hoisted) {
            return text;
        }
        hoisted.text = text;
        return hoisted.name;
    }
    stripUndefined(type) {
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
    tuple(type, stack) {
        const { target } = type;
        if (!isTupleTarget(target)) {
            return 'unknown';
        }
        const { elementFlags, labeledElementDeclarations: labeled, readonly, } = target;
        const items = this.checker.getTypeArguments(type).map((element, index) => {
            const flag = elementFlags[index] ?? ts.ElementFlags.Required;
            const label = labeled?.[index]?.name?.getText() ?? '';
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
    params(signature, stack, handlerArguments = false, unknownUnwritten = false) {
        const result = signature.getParameters().map(parameter => {
            const declaration = parameter.valueDeclaration;
            const type = this.checker.getTypeOfSymbol(parameter);
            const rest = declaration && ts.isParameter(declaration) && declaration.dotDotDotToken !== undefined;
            const optional = declaration && ts.isParameter(declaration) &&
                this.checker.isOptionalParameter(declaration);
            const typeText = this.checker.typeToString(type);
            const unwritten = declaration && ts.isParameter(declaration) && declaration.type === undefined &&
                ts.isIdentifier(declaration.name);
            let printed;
            if (unwritten && unknownUnwritten) {
                printed = rest ? 'unknown[]' : 'unknown';
            }
            else if (handlerArguments && rest && typeText === 'any[]') {
                printed = 'unknown[]';
            }
            else if (handlerArguments && type.flags & ts.TypeFlags.Any) {
                printed = 'unknown';
            }
            else {
                printed = this.print(optional && !rest ? this.stripUndefined(type) : type, stack);
            }
            const info = {
                name: /^\w+$/.test(parameter.name) ? parameter.name : 'arg',
                type: printed,
                optional: optional && !rest ? true : false,
                kind: rest ? 'rest' : undefined,
            };
            return info;
        });
        return result;
    }
    signature(signature, stack, separator) {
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
            const writtenReturn = thisReturn ??
                (ownGeneric && declaration?.type ? this.rewriteText(declaration.type) : undefined);
            const returned = predicate
                ? `${asserts}${on}${predicateReturn}`
                : writtenReturn ?? this.print(signature.getReturnType(), stack);
            const generics = declaration?.typeParameters?.length
                ? `<${declaration.typeParameters.map(parameter => this.rewriteText(parameter)).join(', ')}>`
                : '';
            const parameterDeclarations = declaration?.parameters;
            const params = this.params(signature, stack).map((parameter, index) => {
                const rest = parameter.kind === 'rest' ? '...' : '';
                const optional = parameter.optional ? '?' : '';
                const parameterDeclaration = parameterDeclarations?.[index + (signature.thisParameter ? 1 : 0)];
                const written = ownGeneric && parameterDeclaration && ts.isParameter(parameterDeclaration) &&
                    parameterDeclaration.type
                    ? this.rewriteText(parameterDeclaration.type)
                    : undefined;
                const type = written ?? parameter.type;
                return `${rest}${parameter.name}${optional}: ${type}`;
            });
            if (signature.thisParameter) {
                const thisDeclaration = parameterDeclarations?.[0];
                const written = ownGeneric && thisDeclaration && ts.isParameter(thisDeclaration) && thisDeclaration.type
                    ? this.rewriteText(thisDeclaration.type)
                    : undefined;
                const type = written ?? this.print(this.checker.getTypeOfSymbol(signature.thisParameter), stack);
                params.unshift(`this: ${type}`);
            }
            const result = `${generics}(${params.join(', ')})${separator}${returned}`;
            return result;
        }
        finally {
            this.signatureParameters.pop();
        }
    }
    abstractSignature(signature) {
        const { declaration } = signature;
        const result = !!declaration && !!(ts.getCombinedModifierFlags(declaration) & ts.ModifierFlags.Abstract);
        return result;
    }
    shape(type, stack) {
        const calls = type.getCallSignatures();
        const constructors = type.getConstructSignatures();
        const fields = this.fields(type, stack);
        if (fields.size === 0 && calls.length === 1 && constructors.length === 0) {
            return this.signature(calls[0], stack, ' => ');
        }
        if (fields.size === 0 && constructors.length === 1 && calls.length === 0) {
            const abstract = this.abstractSignature(constructors[0]) ? 'abstract ' : '';
            return `${abstract}new ${this.signature(constructors[0], stack, ' => ')}`;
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
    fields(type, stack) {
        const result = new Map();
        const properties = [...this.checker.getPropertiesOfType(type)].sort((a, b) => {
            const declarationA = a.valueDeclaration || a.declarations?.[0];
            const declarationB = b.valueDeclaration || b.declarations?.[0];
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
            const declaration = property.valueDeclaration || property.declarations?.[0];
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
            const name = known ? `[Symbol.${known[1]}]` : this.key(property.name);
            const calls = propertyType.getCallSignatures();
            const method = !!declaration &&
                (ts.isMethodSignature(declaration) || ts.isMethodDeclaration(declaration)) &&
                calls.length === 1;
            const previousField = this.currentField;
            this.currentField = property.name;
            let printed;
            try {
                printed = method
                    ? `${name}${optional ? '?' : ''}${this.signature(calls[0], stack, ': ')}`
                    : this.print(optional ? this.stripUndefined(propertyType) : propertyType, stack);
            }
            finally {
                this.currentField = previousField;
            }
            const info = {
                name,
                type: printed,
                optional,
                readonly: readonly && !method ? true : undefined,
                method: method ? true : undefined,
            };
            result.set(name, info);
        }
        return result;
    }
}
exports.CheckerReader = CheckerReader;
//# sourceMappingURL=data:application/json;base64,eyJ2ZXJzaW9uIjozLCJmaWxlIjoiY2hlY2tlci5qcyIsInNvdXJjZVJvb3QiOiIiLCJzb3VyY2VzIjpbIi4uL3NyYy9jaGVja2VyLnRzIl0sIm5hbWVzIjpbXSwibWFwcGluZ3MiOiJBQUFBLFlBQVksQ0FBQzs7Ozs7Ozs7Ozs7Ozs7Ozs7Ozs7Ozs7Ozs7Ozs7Ozs7Ozs7O0FBRWIsK0NBQWlDO0FBQ2pDLCtDQUFpQztBQXdDakMsTUFBTSxZQUFZLEdBQUcsQ0FBQyxJQUFhLEVBQXlCLEVBQUUsQ0FBQyxDQUFDLENBQUMsQ0FBQyxJQUFJLENBQUMsS0FBSyxHQUFHLEVBQUUsQ0FBQyxTQUFTLENBQUMsTUFBTSxDQUFDLENBQUM7QUFDcEcsTUFBTSxlQUFlLEdBQUcsQ0FBQyxJQUFhLEVBQTRCLEVBQUUsQ0FDbkUsWUFBWSxDQUFDLElBQUksQ0FBQyxJQUFJLENBQUMsQ0FBQyxDQUFDLElBQUksQ0FBQyxXQUFXLEdBQUcsRUFBRSxDQUFDLFdBQVcsQ0FBQyxTQUFTLENBQUMsQ0FBQztBQUN2RSxNQUFNLFdBQVcsR0FBRyxDQUFDLE9BQXVCLEVBQUUsSUFBYSxFQUF3QixFQUFFLENBQUMsT0FBTyxDQUFDLFdBQVcsQ0FBQyxJQUFJLENBQUMsQ0FBQztBQUNoSCxNQUFNLGFBQWEsR0FBRyxDQUFDLE1BQXNCLEVBQTBCLEVBQUUsQ0FBQyxjQUFjLElBQUksTUFBTSxDQUFDO0FBRW5HOzs7O0dBSUc7QUFDSCxNQUFhLGFBQWE7SUFnQnpCLFlBQXFCLE9BQW1CLEVBQVUsTUFBYztRQUEzQyxZQUFPLEdBQVAsT0FBTyxDQUFZO1FBQVUsV0FBTSxHQUFOLE1BQU0sQ0FBUTtRQWJ4RCxVQUFLLEdBQUcsSUFBSSxHQUFHLEVBQXdCLENBQUM7UUFDeEMsaUJBQVksR0FBRyxJQUFJLEdBQUcsRUFBK0IsQ0FBQztRQUN0RCwyQkFBc0IsR0FBRyxJQUFJLEdBQUcsRUFBa0IsQ0FBQztRQUNuRCxzQkFBaUIsR0FBRyxJQUFJLEdBQUcsRUFBVSxDQUFDO1FBQ3RDLHdCQUFtQixHQUFvQyxFQUFFLENBQUM7UUFDMUQsa0JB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LENBQUMsQ0FBQyxHQUFHLElBQUksR0FBRyxRQUFRLENBQUMsQ0FBQyxDQUFDLEdBQUcsQ0FBQyxDQUFDLENBQUMsRUFBRSxHQUFHLElBQUksQ0FBQyxTQUFTLENBQUMsS0FBSyxDQUFFLENBQUMsQ0FBRSxFQUFFLEtBQUssRUFBRSxJQUFJLENBQUMsRUFBRTtvQkFDM0UsQ0FBQyxDQUFDLElBQUksQ0FBQyxLQUFLLENBQUMsUUFBUSxDQUFDLENBQUMsQ0FBQyxJQUFJLENBQUMsY0FBYyxDQUFDLFlBQVksQ0FBQyxDQUFDLENBQUMsQ0FBQyxZQUFZLEVBQUUsS0FBSyxDQUFDLENBQUM7WUFDbkYsQ0FBQztvQkFBUyxDQUFDO2dCQUNWLElBQUksQ0FBQyxZQUFZLEdBQUcsYUFBYSxDQUFDO1lBQ25DLENBQUM7WUFDRCxNQUFNLElBQUksR0FBaUI7Z0JBQzFCLElBQUk7Z0JBQ0osSUFBSSxFQUFPLE9BQU87Z0JBQ2xCLFFBQVE7Z0JBQ1IsUUFBUSxFQUFHLFFBQVEsSUFBSSxDQUFDLE1BQU0sQ0FBQyxDQUFDLENBQUMsSUFBSSxDQUFDLENBQUMsQ0FBQyxTQUFTO2dCQUNqRCxNQUFNLEVBQUssTUFBTSxDQUFDLENBQUMsQ0FBQyxJQUFJLENBQUMsQ0FBQyxDQUFDLFNBQVM7YUFDcEMsQ0FBQztZQUNGLE1BQU0sQ0FBQyxHQUFHLENBQUMsSUFBSSxFQUFFLElBQUksQ0FBQyxDQUFDO1FBQ3hCLENBQUM7UUFDRCxPQUFPLE1BQU0sQ0FBQztJQUNmLENBQUM7Q0FDRDtBQWh0Q0Qsc0NBZ3RDQyIsInNvdXJjZXNDb250ZW50IjpbIid1c2Ugc3RyaWN0JztcblxuaW1wb3J0ICogYXMgbm9kZVBhdGggZnJvbSAncGF0aCc7XG5pbXBvcnQgKiBhcyB0cyBmcm9tICd0eXBlc2NyaXB0JztcbmltcG9ydCB7XG5cdENvbnN0cnVjdG9yUGFyYW1JbmZvLCBQcm9wZXJ0eUluZm9cbn0gZnJvbSAnLi90eXBlcyc7XG5cbnR5cGUgQ29uc3RydWN0b3JIYW5kbGVyID0gdHMuRXhwcmVzc2lvbiB8IHRzLkZ1bmN0aW9uRGVjbGFyYXRpb24gfCB0cy5DbGFzc0RlY2xhcmF0aW9uO1xuXG5leHBvcnQgaW50ZXJmYWNlIENoZWNrZXJSZWFkUmVzdWx0IHtcblx0cHJvcGVydGllczogTWFwPHN0cmluZywgUHJvcGVydHlJbmZvPjtcblx0Y29uc3RydWN0b3JQYXJhbXM6IENvbnN0cnVjdG9yUGFyYW1JbmZvW107XG5cdGlzQXN5bmM6IGJvb2xlYW47XG5cdHVzZUJvZHlSZWFkZXI6IGJvb2xlYW47XG5cdGluc3RhbmNlVHlwZU92ZXJyaWRlPzogJ2FueSc7XG5cdHdhcm5pbmdzOiBzdHJpbmdbXTtcbn1cblxuZXhwb3J0IGludGVyZmFjZSBIb2lzdGVkVHlwZUluZm8ge1xuXHR0ZXh0OiBzdHJpbmc7XG5cdHBhcmFtZXRlcnM6IHN0cmluZ1tdO1xuXHRkZWNsYXJhdGlvbj86IHN0cmluZztcbn1cblxuaW50ZXJmYWNlIEhvaXN0ZWRUeXBlIGV4dGVuZHMgUGFydGlhbDxIb2lzdGVkVHlwZUluZm8+IHtcblx0bmFtZTogc3RyaW5nO1xuXHRzeW1ib2w/OiB0cy5TeW1ib2w7XG59XG5cbnR5cGUgTmFtZWREZWNsYXJhdGlvbiA9IHRzLkludGVyZmFjZURlY2xhcmF0aW9uIHwgdHMuQ2xhc3NEZWNsYXJhdGlvbiB8IHRzLlR5cGVBbGlhc0RlY2xhcmF0aW9uO1xuXG5pbnRlcmZhY2UgUmV1c2FibGVEZWNsYXJhdGlvbiB7XG5cdGRlY2xhcmF0aW9uOiBOYW1lZERlY2xhcmF0aW9uO1xuXHRzeW1ib2w6IHRzLlN5bWJvbDtcbn1cblxuaW50ZXJmYWNlIFRleHRSZXBsYWNlbWVudCB7XG5cdHN0YXJ0OiBudW1iZXI7XG5cdGVuZDogbnVtYmVyO1xuXHR0ZXh0OiBzdHJpbmc7XG59XG5cbmNvbnN0IGlzT2JqZWN0VHlwZSA9ICh0eXBlOiB0cy5UeXBlKTogdHlwZSBpcyB0cy5PYmplY3RUeXBlID0+ICEhKHR5cGUuZmxhZ3MgJiB0cy5UeXBlRmxhZ3MuT2JqZWN0KTtcbmNvbnN0IGlzVHlwZVJlZmVyZW5jZSA9ICh0eXBlOiB0cy5UeXBlKTogdHlwZSBpcyB0cy5UeXBlUmVmZXJlbmNlID0+XG5cdGlzT2JqZWN0VHlwZSh0eXBlKSAmJiAhISh0eXBlLm9iamVjdEZsYWdzICYgdHMuT2JqZWN0RmxhZ3MuUmVmZXJlbmNlKTtcbmNvbnN0IGlzVHVwbGVUeXBlID0gKGNoZWNrZXI6IHRzLlR5cGVDaGVja2VyLCB0eXBlOiB0cy5UeXBlKTogdHlwZSBpcyB0cy5UdXBsZVR5cGUgPT4gY2hlY2tlci5pc1R1cGxlVHlwZSh0eXBlKTtcbmNvbnN0IGlzVHVwbGVUYXJnZXQgPSAodGFyZ2V0OiB0cy5HZW5lcmljVHlwZSk6IHRhcmdldCBpcyB0cy5UdXBsZVR5cGUgPT4gJ2VsZW1lbnRGbGFncycgaW4gdGFyZ2V0O1xuXG4vKipcbiAqIERlbGliZXJhdGVseSBsaWdodCB1c2Ugb2YgVHlwZVNjcmlwdCdzIGNoZWNrZXI6IHdyaXR0ZW4gdHlwZXMsIG5hbWVkXG4gKiBoYW5kbGVycywgYW5kIG9uZSBpbmZlcnJlZCByZXR1cm4gdHlwZSBvbmx5IHdoZXJlIG5vIGFzeW5jL3JldHVybiBhbm5vdGF0aW9uXG4gKiBleGlzdHMuIFdob2xlIGRlZmluZSgpIGNhbGxzIGFyZSBuZXZlciByZXNvbHZlZCBoZXJlLlxuICovXG5leHBvcnQgY2xhc3MgQ2hlY2tlclJlYWRlciB7XG5cdHByaXZhdGUgY2hlY2tlcjogdHMuVHlwZUNoZWNrZXI7XG5cdHByaXZhdGUgY29tcGlsZXJPcHRpb25zOiB0cy5Db21waWxlck9wdGlvbnM7XG5cdHByaXZhdGUgaG9pc3QgPSBuZXcgTWFwPHRzLlR5cGUsIEhvaXN0ZWRUeXBlPigpO1xuXHRwcml2YXRlIGRlY2xhcmF0aW9ucyA9IG5ldyBNYXA8dHMuRGVjbGFyYXRpb24sIEhvaXN0ZWRUeXBlPigpO1xuXHRwcml2YXRlIGdlbmVyYXRpbmdEZWNsYXJhdGlvbnMgPSBuZXcgU2V0PHRzLkRlY2xhcmF0aW9uPigpO1xuXHRwcml2YXRlIHJlc2VydmVkVHlwZU5hbWVzID0gbmV3IFNldDxzdHJpbmc+KCk7XG5cdHByaXZhdGUgc2lnbmF0dXJlUGFyYW1ldGVyczogKHJlYWRvbmx5IHRzLlR5cGVQYXJhbWV0ZXJbXSlbXSA9IFtdO1xuXHRwcml2YXRlIGV4cGFuc2lvbldvcmsgPSAwO1xuXHRwcml2YXRlIGxvY2FsSW5kZXggPSAwO1xuXHRwcml2YXRlIHdhcm5pbmdzOiBzdHJpbmdbXSA9IFtdO1xuXHRwcml2YXRlIHdhcm5lZEV4cGFuc2lvbnMgPSBuZXcgU2V0PHN0cmluZz4oKTtcblx0cHJpdmF0ZSBjdXJyZW50VHlwZU5hbWUgPSAndW5rbm93bic7XG5cdHByaXZhdGUgY3VycmVudEZpZWxkID0gJ3Vua25vd24nO1xuXHRwcml2YXRlIGVzbSA9IGZhbHNlO1xuXG5cdGNvbnN0cnVjdG9yIChwcml2YXRlIHByb2dyYW06IHRzLlByb2dyYW0sIHByaXZhdGUgb3V0RGlyOiBzdHJpbmcpIHtcblx0XHR0aGlzLmNoZWNrZXIgPSBwcm9ncmFtLmdldFR5cGVDaGVja2VyKCk7XG5cdFx0dGhpcy5jb21waWxlck9wdGlvbnMgPSBwcm9ncmFtLmdldENvbXBpbGVyT3B0aW9ucygpO1xuXHR9XG5cblx0c2V0T3V0cHV0RGlyIChvdXREaXI6IHN0cmluZyk6IHZvaWQge1xuXHRcdHRoaXMub3V0RGlyID0gbm9kZVBhdGgucmVzb2x2ZShvdXREaXIpO1xuXHR9XG5cblx0c2V0RXNtTW9kZSAoZXNtOiBib29sZWFuKTogdm9pZCB7XG5cdFx0dGhpcy5lc20gPSBlc207XG5cdH1cblxuXHRyZXNlcnZlVHlwZU5hbWUgKG5hbWU6IHN0cmluZyk6IHZvaWQge1xuXHRcdHRoaXMucmVzZXJ2ZWRUeXBlTmFtZXMuYWRkKG5hbWUpO1xuXHRcdHRoaXMuY3VycmVudFR5cGVOYW1lID0gbmFtZTtcblx0fVxuXG5cdGdldEhvaXN0ZWRUeXBlcyAoKTogUmVhZG9ubHlNYXA8c3RyaW5nLCBIb2lzdGVkVHlwZUluZm8+IHtcblx0XHRjb25zdCByZXN1bHQgPSBuZXcgTWFwPHN0cmluZywgSG9pc3RlZFR5cGVJbmZvPigpO1xuXHRcdGNvbnN0IGFkZCA9ICh7XG5cdFx0XHRuYW1lLCB0ZXh0LCBwYXJhbWV0ZXJzLCBkZWNsYXJhdGlvbiBcblx0XHR9OiBIb2lzdGVkVHlwZSk6IHZvaWQgPT4ge1xuXHRcdFx0aWYgKHRleHQgIT09IHVuZGVmaW5lZCAmJiBwYXJhbWV0ZXJzICE9PSB1bmRlZmluZWQpIHtcblx0XHRcdFx0bGV0IGtleSA9IG5hbWU7XG5cdFx0XHRcdGxldCBzdWZmaXggPSAxO1xuXHRcdFx0XHR3aGlsZSAocmVzdWx0LmhhcyhrZXkpKSB7XG5cdFx0XHRcdFx0c3VmZml4ICs9IDE7XG5cdFx0XHRcdFx0a2V5ID0gYCR7bmFtZX0jJHtzdWZmaXh9YDtcblx0XHRcdFx0fVxuXHRcdFx0XHRyZXN1bHQuc2V0KGtleSwgeyB0ZXh0LCBwYXJhbWV0ZXJzLCBkZWNsYXJhdGlvbiB9KTtcblx0XHRcdH1cblx0XHR9O1xuXHRcdGZvciAoY29uc3QgaG9pc3RlZCBvZiB0aGlzLmhvaXN0LnZhbHVlcygpKSB7XG5cdFx0XHRhZGQoaG9pc3RlZCk7XG5cdFx0fVxuXHRcdGZvciAoY29uc3QgZGVjbGFyYXRpb24gb2YgdGhpcy5kZWNsYXJhdGlvbnMudmFsdWVzKCkpIHtcblx0XHRcdGFkZChkZWNsYXJhdGlvbik7XG5cdFx0fVxuXHRcdHJldHVybiByZXN1bHQ7XG5cdH1cblxuXHRwcml2YXRlIHJlYWwgKHN5bWJvbDogdHMuU3ltYm9sIHwgdW5kZWZpbmVkKTogdHMuU3ltYm9sIHwgdW5kZWZpbmVkIHtcblx0XHRjb25zdCByZXN1bHQgPSBzeW1ib2wgJiYgc3ltYm9sLmZsYWdzICYgdHMuU3ltYm9sRmxhZ3MuQWxpYXNcblx0XHRcdD8gdGhpcy5jaGVja2VyLmdldEFsaWFzZWRTeW1ib2woc3ltYm9sKVxuXHRcdFx0OiBzeW1ib2w7XG5cdFx0cmV0dXJuIHJlc3VsdDtcblx0fVxuXG5cdHByaXZhdGUgdW53cmFwIChub2RlOiB0cy5FeHByZXNzaW9uKTogdHMuRXhwcmVzc2lvbiB7XG5cdFx0bGV0IGN1cnJlbnQgPSBub2RlO1xuXHRcdHdoaWxlICh0cy5pc1BhcmVudGhlc2l6ZWRFeHByZXNzaW9uKGN1cnJlbnQpIHx8IHRzLmlzQXNFeHByZXNzaW9uKGN1cnJlbnQpIHx8XG5cdFx0XHR0cy5pc1NhdGlzZmllc0V4cHJlc3Npb24oY3VycmVudCkgfHwgdHMuaXNOb25OdWxsRXhwcmVzc2lvbihjdXJyZW50KSkge1xuXHRcdFx0Y3VycmVudCA9IGN1cnJlbnQuZXhwcmVzc2lvbjtcblx0XHR9XG5cdFx0cmV0dXJuIGN1cnJlbnQ7XG5cdH1cblxuXHQvKiogV2hhdCBKYXZhU2NyaXB0J3MgZm4ubmFtZSB3b3VsZCBiZSwgaW5jbHVkaW5nIGFsaWFzZXMgYW5kIGNvbnN0IG5hbWVzLiAqL1xuXHRoYW5kbGVyTmFtZSAobm9kZTogdHMuRXhwcmVzc2lvbik6IHN0cmluZyB8IHVuZGVmaW5lZCB7XG5cdFx0Y29uc3QgY3VycmVudCA9IHRoaXMudW53cmFwKG5vZGUpO1xuXHRcdGlmICgodHMuaXNGdW5jdGlvbkV4cHJlc3Npb24oY3VycmVudCkgfHwgdHMuaXNDbGFzc0V4cHJlc3Npb24oY3VycmVudCkpICYmIGN1cnJlbnQubmFtZSkge1xuXHRcdFx0cmV0dXJuIGN1cnJlbnQubmFtZS50ZXh0O1xuXHRcdH1cblx0XHRpZiAodHMuaXNBcnJvd0Z1bmN0aW9uKGN1cnJlbnQpKSB7XG5cdFx0XHRyZXR1cm4gdW5kZWZpbmVkO1xuXHRcdH1cblx0XHRpZiAoIXRzLmlzSWRlbnRpZmllcihjdXJyZW50KSAmJiAhdHMuaXNQcm9wZXJ0eUFjY2Vzc0V4cHJlc3Npb24oY3VycmVudCkpIHtcblx0XHRcdHJldHVybiB1bmRlZmluZWQ7XG5cdFx0fVxuXHRcdGNvbnN0IHN5bWJvbCA9IHRoaXMucmVhbCh0aGlzLmNoZWNrZXIuZ2V0U3ltYm9sQXRMb2NhdGlvbihjdXJyZW50KSk7XG5cdFx0Y29uc3QgZGVjbGFyYXRpb24gPSBzeW1ib2w/LmRlY2xhcmF0aW9ucz8uWyAwIF07XG5cdFx0aWYgKCFkZWNsYXJhdGlvbikge1xuXHRcdFx0cmV0dXJuIHVuZGVmaW5lZDtcblx0XHR9XG5cdFx0aWYgKCh0cy5pc0Z1bmN0aW9uRGVjbGFyYXRpb24oZGVjbGFyYXRpb24pIHx8IHRzLmlzQ2xhc3NEZWNsYXJhdGlvbihkZWNsYXJhdGlvbikpICYmIGRlY2xhcmF0aW9uLm5hbWUpIHtcblx0XHRcdHJldHVybiBkZWNsYXJhdGlvbi5uYW1lLnRleHQ7XG5cdFx0fVxuXHRcdGlmICh0cy5pc1ZhcmlhYmxlRGVjbGFyYXRpb24oZGVjbGFyYXRpb24pKSB7XG5cdFx0XHRpZiAoZGVjbGFyYXRpb24uaW5pdGlhbGl6ZXIpIHtcblx0XHRcdFx0Y29uc3QgaW5pdGlhbGl6ZXIgPSB0aGlzLnVud3JhcChkZWNsYXJhdGlvbi5pbml0aWFsaXplcik7XG5cdFx0XHRcdGlmICh0cy5pc1N0cmluZ0xpdGVyYWxMaWtlKGluaXRpYWxpemVyKSkge1xuXHRcdFx0XHRcdHJldHVybiBpbml0aWFsaXplci50ZXh0O1xuXHRcdFx0XHR9XG5cdFx0XHRcdGlmICgodHMuaXNGdW5jdGlvbkV4cHJlc3Npb24oaW5pdGlhbGl6ZXIpIHx8IHRzLmlzQ2xhc3NFeHByZXNzaW9uKGluaXRpYWxpemVyKSB8fFxuXHRcdFx0XHRcdHRzLmlzQXJyb3dGdW5jdGlvbihpbml0aWFsaXplcikpICYmIGluaXRpYWxpemVyLm5hbWUpIHtcblx0XHRcdFx0XHRyZXR1cm4gaW5pdGlhbGl6ZXIubmFtZS50ZXh0O1xuXHRcdFx0XHR9XG5cdFx0XHRcdHJldHVybiB1bmRlZmluZWQ7XG5cdFx0XHR9XG5cdFx0XHRpZiAodHMuaXNJZGVudGlmaWVyKGRlY2xhcmF0aW9uLm5hbWUpKSB7XG5cdFx0XHRcdHJldHVybiBkZWNsYXJhdGlvbi5uYW1lLnRleHQ7XG5cdFx0XHR9XG5cdFx0fVxuXHRcdHJldHVybiB1bmRlZmluZWQ7XG5cdH1cblxuXHQvKiogTGl0ZXJhbCBzdHJpbmcgbmFtZXMgYXJlIGV4YWN0OyBldmVyeSBvdGhlciBzdHJpbmcgdHlwZSBpcyB1bmRlY2lkYWJsZS4gKi9cblx0bmFtZUZyb21UeXBlIChub2RlOiB0cy5FeHByZXNzaW9uKTogc3RyaW5nIHwgbnVsbCB8IHVuZGVmaW5lZCB7XG5cdFx0Y29uc3QgdHlwZSA9IHRoaXMuY2hlY2tlci5nZXRUeXBlQXRMb2NhdGlvbihub2RlKTtcblx0XHRpZiAodHlwZS5pc1N0cmluZ0xpdGVyYWwoKSkge1xuXHRcdFx0cmV0dXJuIHR5cGUudmFsdWU7XG5cdFx0fVxuXHRcdGlmICh0eXBlLmZsYWdzICYgdHMuVHlwZUZsYWdzLlN0cmluZ0xpa2UpIHtcblx0XHRcdHJldHVybiBudWxsO1xuXHRcdH1cblx0XHRpZiAodHlwZS5pc1VuaW9uKCkgJiYgdHlwZS50eXBlcy5ldmVyeShwYXJ0ID0+IHBhcnQuZmxhZ3MgJiB0cy5UeXBlRmxhZ3MuU3RyaW5nTGlrZSkpIHtcblx0XHRcdHJldHVybiBudWxsO1xuXHRcdH1cblx0XHRyZXR1cm4gdW5kZWZpbmVkO1xuXHR9XG5cblx0cHJpdmF0ZSBpc0RlZmluaXRpb25DYWxsIChub2RlOiB0cy5Ob2RlKTogbm9kZSBpcyB0cy5DYWxsRXhwcmVzc2lvbiB7XG5cdFx0aWYgKCF0cy5pc0NhbGxFeHByZXNzaW9uKG5vZGUpKSB7XG5cdFx0XHRyZXR1cm4gZmFsc2U7XG5cdFx0fVxuXHRcdGNvbnN0IHsgZXhwcmVzc2lvbiB9ID0gbm9kZTtcblx0XHRpZiAodHMuaXNJZGVudGlmaWVyKGV4cHJlc3Npb24pKSB7XG5cdFx0XHRjb25zdCByZXN1bHQgPSBleHByZXNzaW9uLnRleHQgPT09ICdkZWZpbmUnIHx8IGV4cHJlc3Npb24udGV4dCA9PT0gJ2xhenknIHx8IGV4cHJlc3Npb24udGV4dCA9PT0gJ2xvb2t1cCc7XG5cdFx0XHRyZXR1cm4gcmVzdWx0O1xuXHRcdH1cblx0XHRpZiAodHMuaXNQcm9wZXJ0eUFjY2Vzc0V4cHJlc3Npb24oZXhwcmVzc2lvbikpIHtcblx0XHRcdGNvbnN0IHsgbmFtZSB9ID0gZXhwcmVzc2lvbjtcblx0XHRcdGNvbnN0IHJlc3VsdCA9IG5hbWUudGV4dCA9PT0gJ2RlZmluZScgfHwgbmFtZS50ZXh0ID09PSAnbGF6eScgfHwgbmFtZS50ZXh0ID09PSAnbG9va3VwJztcblx0XHRcdHJldHVybiByZXN1bHQ7XG5cdFx0fVxuXHRcdHJldHVybiBmYWxzZTtcblx0fVxuXG5cdHByaXZhdGUgY29uc3RWYXJpYWJsZSAoZGVjbGFyYXRpb246IHRzLlZhcmlhYmxlRGVjbGFyYXRpb24pOiBib29sZWFuIHtcblx0XHRjb25zdCByZXN1bHQgPSAhIShkZWNsYXJhdGlvbi5wYXJlbnQuZmxhZ3MgJiB0cy5Ob2RlRmxhZ3MuQ29uc3QpO1xuXHRcdHJldHVybiByZXN1bHQ7XG5cdH1cblxuXHRwcml2YXRlIGNvbnN0UHJvcGVydHkgKGRlY2xhcmF0aW9uOiB0cy5EZWNsYXJhdGlvbik6IGJvb2xlYW4ge1xuXHRcdGxldCBjdXJyZW50OiB0cy5Ob2RlIHwgdW5kZWZpbmVkID0gZGVjbGFyYXRpb24ucGFyZW50O1xuXHRcdHdoaWxlIChjdXJyZW50KSB7XG5cdFx0XHRpZiAodHMuaXNWYXJpYWJsZURlY2xhcmF0aW9uKGN1cnJlbnQpKSB7XG5cdFx0XHRcdGNvbnN0IHJlc3VsdCA9IHRoaXMuY29uc3RWYXJpYWJsZShjdXJyZW50KTtcblx0XHRcdFx0cmV0dXJuIHJlc3VsdDtcblx0XHRcdH1cblx0XHRcdGN1cnJlbnQgPSBjdXJyZW50LnBhcmVudDtcblx0XHR9XG5cdFx0cmV0dXJuIGZhbHNlO1xuXHR9XG5cblx0LyoqIEZvbGxvdyBvbmx5IGNvbnN0LWhlbGQgc3ltYm9scyB0byB0aGVpciBkZWZpbmUoKS9sYXp5KCkvbG9va3VwKCkgY2FsbC4gKi9cblx0ZGVmaW5lQ2FsbE9mIChub2RlOiB0cy5FeHByZXNzaW9uKTogdHMuQ2FsbEV4cHJlc3Npb24gfCB1bmRlZmluZWQge1xuXHRcdGNvbnN0IHNlZW4gPSBuZXcgU2V0PHRzLlN5bWJvbD4oKTtcblx0XHRjb25zdCBmcm9tT2JqZWN0U3ltYm9sID0gKFxuXHRcdFx0Y2FuZGlkYXRlU3ltYm9sOiB0cy5TeW1ib2wgfCB1bmRlZmluZWQsXG5cdFx0XHRwcm9wZXJ0eVBhdGg6IHN0cmluZ1tdXG5cdFx0KTogdHMuQ2FsbEV4cHJlc3Npb24gfCB1bmRlZmluZWQgPT4ge1xuXHRcdFx0Y29uc3QgcmVhbCA9IHRoaXMucmVhbChjYW5kaWRhdGVTeW1ib2wpO1xuXHRcdFx0Y29uc3QgWyBwcm9wZXJ0eU5hbWUgXSA9IHByb3BlcnR5UGF0aDtcblx0XHRcdGlmICghcmVhbCB8fCBzZWVuLmhhcyhyZWFsKSkge1xuXHRcdFx0XHRyZXR1cm4gdW5kZWZpbmVkO1xuXHRcdFx0fVxuXHRcdFx0c2Vlbi5hZGQocmVhbCk7XG5cdFx0XHRmb3IgKGNvbnN0IGRlY2xhcmF0aW9uIG9mIHJlYWwuZGVjbGFyYXRpb25zID8/IFtdKSB7XG5cdFx0XHRcdGlmICh0cy5pc1ZhcmlhYmxlRGVjbGFyYXRpb24oZGVjbGFyYXRpb24pICYmIHRoaXMuY29uc3RWYXJpYWJsZShkZWNsYXJhdGlvbikgJiZcblx0XHRcdFx0XHRkZWNsYXJhdGlvbi5pbml0aWFsaXplcikge1xuXHRcdFx0XHRcdGNvbnN0IG9yaWdpbiA9IGZyb21PYmplY3RQcm9wZXJ0eShkZWNsYXJhdGlvbi5pbml0aWFsaXplciwgcHJvcGVydHlQYXRoKTtcblx0XHRcdFx0XHRpZiAob3JpZ2luKSB7XG5cdFx0XHRcdFx0XHRyZXR1cm4gb3JpZ2luO1xuXHRcdFx0XHRcdH1cblx0XHRcdFx0fSBlbHNlIGlmICh0cy5pc1Byb3BlcnR5QXNzaWdubWVudChkZWNsYXJhdGlvbikgJiYgdGhpcy5jb25zdFByb3BlcnR5KGRlY2xhcmF0aW9uKSAmJlxuXHRcdFx0XHRcdGRlY2xhcmF0aW9uLm5hbWUuZ2V0VGV4dCgpID09PSBwcm9wZXJ0eU5hbWUpIHtcblx0XHRcdFx0XHRjb25zdCBvcmlnaW4gPSBmcm9tRXhwcmVzc2lvbihkZWNsYXJhdGlvbi5pbml0aWFsaXplcik7XG5cdFx0XHRcdFx0aWYgKG9yaWdpbikge1xuXHRcdFx0XHRcdFx0cmV0dXJuIG9yaWdpbjtcblx0XHRcdFx0XHR9XG5cdFx0XHRcdH0gZWxzZSBpZiAodHMuaXNTaG9ydGhhbmRQcm9wZXJ0eUFzc2lnbm1lbnQoZGVjbGFyYXRpb24pICYmIHRoaXMuY29uc3RQcm9wZXJ0eShkZWNsYXJhdGlvbikgJiZcblx0XHRcdFx0XHRkZWNsYXJhdGlvbi5uYW1lLnRleHQgPT09IHByb3BlcnR5TmFtZSkge1xuXHRcdFx0XHRcdGNvbnN0IG9yaWdpbiA9IGZyb21TeW1ib2wodGhpcy5jaGVja2VyLmdldFNob3J0aGFuZEFzc2lnbm1lbnRWYWx1ZVN5bWJvbChkZWNsYXJhdGlvbikpO1xuXHRcdFx0XHRcdGlmIChvcmlnaW4pIHtcblx0XHRcdFx0XHRcdHJldHVybiBvcmlnaW47XG5cdFx0XHRcdFx0fVxuXHRcdFx0XHR9XG5cdFx0XHR9XG5cdFx0XHRyZXR1cm4gdW5kZWZpbmVkO1xuXHRcdH07XG5cdFx0Y29uc3QgZnJvbU9iamVjdFByb3BlcnR5ID0gKFxuXHRcdFx0ZXhwcmVzc2lvbjogdHMuRXhwcmVzc2lvbixcblx0XHRcdHByb3BlcnR5UGF0aDogc3RyaW5nW11cblx0XHQpOiB0cy5DYWxsRXhwcmVzc2lvbiB8IHVuZGVmaW5lZCA9PiB7XG5cdFx0XHRjb25zdCBbIHByb3BlcnR5TmFtZSwgLi4ucmVtYWluaW5nIF0gPSBwcm9wZXJ0eVBhdGg7XG5cdFx0XHRjb25zdCBvYmplY3RWYWx1ZSA9IHRoaXMudW53cmFwKGV4cHJlc3Npb24pO1xuXHRcdFx0aWYgKHRzLmlzT2JqZWN0TGl0ZXJhbEV4cHJlc3Npb24ob2JqZWN0VmFsdWUpKSB7XG5cdFx0XHRcdGZvciAoY29uc3QgcHJvcGVydHkgb2Ygb2JqZWN0VmFsdWUucHJvcGVydGllcykge1xuXHRcdFx0XHRcdGlmICh0cy5pc1Byb3BlcnR5QXNzaWdubWVudChwcm9wZXJ0eSkgJiYgcHJvcGVydHkubmFtZS5nZXRUZXh0KCkgPT09IHByb3BlcnR5TmFtZSkge1xuXHRcdFx0XHRcdFx0Y29uc3QgcHJvcGVydHlSZXN1bHQgPSByZW1haW5pbmcubGVuZ3RoID09PSAwXG5cdFx0XHRcdFx0XHRcdD8gZnJvbUV4cHJlc3Npb24ocHJvcGVydHkuaW5pdGlhbGl6ZXIpXG5cdFx0XHRcdFx0XHRcdDogZnJvbU9iamVjdFByb3BlcnR5KHByb3BlcnR5LmluaXRpYWxpemVyLCByZW1haW5pbmcpO1xuXHRcdFx0XHRcdFx0cmV0dXJuIHByb3BlcnR5UmVzdWx0O1xuXHRcdFx0XHRcdH1cblx0XHRcdFx0XHRpZiAodHMuaXNTaG9ydGhhbmRQcm9wZXJ0eUFzc2lnbm1lbnQocHJvcGVydHkpICYmIHByb3BlcnR5Lm5hbWUudGV4dCA9PT0gcHJvcGVydHlOYW1lKSB7XG5cdFx0XHRcdFx0XHRjb25zdCBwcm9wZXJ0eVJlc3VsdCA9IHJlbWFpbmluZy5sZW5ndGggPT09IDBcblx0XHRcdFx0XHRcdFx0PyBmcm9tU3ltYm9sKHRoaXMuY2hlY2tlci5nZXRTaG9ydGhhbmRBc3NpZ25tZW50VmFsdWVTeW1ib2wocHJvcGVydHkpKVxuXHRcdFx0XHRcdFx0XHQ6IGZyb21PYmplY3RQcm9wZXJ0eShwcm9wZXJ0eS5uYW1lLCByZW1haW5pbmcpO1xuXHRcdFx0XHRcdFx0cmV0dXJuIHByb3BlcnR5UmVzdWx0O1xuXHRcdFx0XHRcdH1cblx0XHRcdFx0fVxuXHRcdFx0XHRyZXR1cm4gdW5kZWZpbmVkO1xuXHRcdFx0fVxuXHRcdFx0aWYgKCF0cy5pc0lkZW50aWZpZXIob2JqZWN0VmFsdWUpICYmICF0cy5pc1Byb3BlcnR5QWNjZXNzRXhwcmVzc2lvbihvYmplY3RWYWx1ZSkpIHtcblx0XHRcdFx0cmV0dXJuIHVuZGVmaW5lZDtcblx0XHRcdH1cblx0XHRcdGNvbnN0IG9iamVjdFJlc3VsdCA9IGZyb21PYmplY3RTeW1ib2wodGhpcy5jaGVja2VyLmdldFN5bWJvbEF0TG9jYXRpb24ob2JqZWN0VmFsdWUpLCBwcm9wZXJ0eVBhdGgpO1xuXHRcdFx0cmV0dXJuIG9iamVjdFJlc3VsdDtcblx0XHR9O1xuXHRcdGNvbnN0IGZyb21CaW5kaW5nRWxlbWVudCA9IChkZWNsYXJhdGlvbjogdHMuQmluZGluZ0VsZW1lbnQpOiB0cy5DYWxsRXhwcmVzc2lvbiB8IHVuZGVmaW5lZCA9PiB7XG5cdFx0XHRjb25zdCBwcm9wZXJ0eVBhdGg6IHN0cmluZ1tdID0gW107XG5cdFx0XHRsZXQgYmluZGluZ0N1cnJlbnQ6IHRzLk5vZGUgPSBkZWNsYXJhdGlvbjtcblx0XHRcdHdoaWxlICh0cy5pc0JpbmRpbmdFbGVtZW50KGJpbmRpbmdDdXJyZW50KSkge1xuXHRcdFx0XHRjb25zdCBwcm9wZXJ0eSA9IGJpbmRpbmdDdXJyZW50LnByb3BlcnR5TmFtZSA/PyBiaW5kaW5nQ3VycmVudC5uYW1lO1xuXHRcdFx0XHRpZiAoIXRzLmlzSWRlbnRpZmllcihwcm9wZXJ0eSkpIHtcblx0XHRcdFx0XHRyZXR1cm4gdW5kZWZpbmVkO1xuXHRcdFx0XHR9XG5cdFx0XHRcdHByb3BlcnR5UGF0aC51bnNoaWZ0KHByb3BlcnR5LnRleHQpO1xuXHRcdFx0XHRiaW5kaW5nQ3VycmVudCA9IGJpbmRpbmdDdXJyZW50LnBhcmVudC5wYXJlbnQ7XG5cdFx0XHR9XG5cdFx0XHRpZiAoIXRzLmlzVmFyaWFibGVEZWNsYXJhdGlvbihiaW5kaW5nQ3VycmVudCkgfHwgIXRoaXMuY29uc3RWYXJpYWJsZShiaW5kaW5nQ3VycmVudCkgfHxcblx0XHRcdFx0IWJpbmRpbmdDdXJyZW50LmluaXRpYWxpemVyKSB7XG5cdFx0XHRcdHJldHVybiB1bmRlZmluZWQ7XG5cdFx0XHR9XG5cdFx0XHRjb25zdCBiaW5kaW5nUmVzdWx0ID0gZnJvbU9iamVjdFByb3BlcnR5KGJpbmRpbmdDdXJyZW50LmluaXRpYWxpemVyLCBwcm9wZXJ0eVBhdGgpO1xuXHRcdFx0aWYgKCFiaW5kaW5nUmVzdWx0ICYmIGRlY2xhcmF0aW9uLmluaXRpYWxpemVyKSB7XG5cdFx0XHRcdGNvbnN0IGZhbGxiYWNrID0gZnJvbUV4cHJlc3Npb24oZGVjbGFyYXRpb24uaW5pdGlhbGl6ZXIpO1xuXHRcdFx0XHRyZXR1cm4gZmFsbGJhY2s7XG5cdFx0XHR9XG5cdFx0XHRyZXR1cm4gYmluZGluZ1Jlc3VsdDtcblx0XHR9O1xuXHRcdGNvbnN0IGZyb21FeHByZXNzaW9uID0gKGV4cHJlc3Npb246IHRzLkV4cHJlc3Npb24pOiB0cy5DYWxsRXhwcmVzc2lvbiB8IHVuZGVmaW5lZCA9PiB7XG5cdFx0XHRjb25zdCBleHByZXNzaW9uVmFsdWUgPSB0aGlzLnVud3JhcChleHByZXNzaW9uKTtcblx0XHRcdGlmICh0aGlzLmlzRGVmaW5pdGlvbkNhbGwoZXhwcmVzc2lvblZhbHVlKSkge1xuXHRcdFx0XHRyZXR1cm4gZXhwcmVzc2lvblZhbHVlO1xuXHRcdFx0fVxuXHRcdFx0aWYgKHRzLmlzRWxlbWVudEFjY2Vzc0V4cHJlc3Npb24oZXhwcmVzc2lvblZhbHVlKSAmJlxuXHRcdFx0XHR0cy5pc1N0cmluZ0xpdGVyYWxMaWtlKGV4cHJlc3Npb25WYWx1ZS5hcmd1bWVudEV4cHJlc3Npb24pKSB7XG5cdFx0XHRcdGNvbnN0IGVsZW1lbnRSZXN1bHQgPSBmcm9tT2JqZWN0UHJvcGVydHkoXG5cdFx0XHRcdFx0ZXhwcmVzc2lvblZhbHVlLmV4cHJlc3Npb24sXG5cdFx0XHRcdFx0WyBleHByZXNzaW9uVmFsdWUuYXJndW1lbnRFeHByZXNzaW9uLnRleHQgXVxuXHRcdFx0XHQpO1xuXHRcdFx0XHRyZXR1cm4gZWxlbWVudFJlc3VsdDtcblx0XHRcdH1cblx0XHRcdGlmICghdHMuaXNJZGVudGlmaWVyKGV4cHJlc3Npb25WYWx1ZSkgJiYgIXRzLmlzUHJvcGVydHlBY2Nlc3NFeHByZXNzaW9uKGV4cHJlc3Npb25WYWx1ZSkpIHtcblx0XHRcdFx0cmV0dXJuIHVuZGVmaW5lZDtcblx0XHRcdH1cblx0XHRcdGNvbnN0IGV4cHJlc3Npb25SZXN1bHQgPSBmcm9tU3ltYm9sKHRoaXMuY2hlY2tlci5nZXRTeW1ib2xBdExvY2F0aW9uKGV4cHJlc3Npb25WYWx1ZSkpO1xuXHRcdFx0cmV0dXJuIGV4cHJlc3Npb25SZXN1bHQ7XG5cdFx0fTtcblx0XHRjb25zdCBmcm9tU3ltYm9sID0gKGNhbmRpZGF0ZVN5bWJvbDogdHMuU3ltYm9sIHwgdW5kZWZpbmVkKTogdHMuQ2FsbEV4cHJlc3Npb24gfCB1bmRlZmluZWQgPT4ge1xuXHRcdFx0Y29uc3QgcmVhbCA9IHRoaXMucmVhbChjYW5kaWRhdGVTeW1ib2wpO1xuXHRcdFx0aWYgKCFyZWFsIHx8IHNlZW4uaGFzKHJlYWwpKSB7XG5cdFx0XHRcdHJldHVybiB1bmRlZmluZWQ7XG5cdFx0XHR9XG5cdFx0XHRzZWVuLmFkZChyZWFsKTtcblx0XHRcdGZvciAoY29uc3QgZGVjbGFyYXRpb24gb2YgcmVhbC5kZWNsYXJhdGlvbnMgPz8gW10pIHtcblx0XHRcdFx0aWYgKHRzLmlzVmFyaWFibGVEZWNsYXJhdGlvbihkZWNsYXJhdGlvbikpIHtcblx0XHRcdFx0XHRpZiAoIXRoaXMuY29uc3RWYXJpYWJsZShkZWNsYXJhdGlvbikgfHwgIWRlY2xhcmF0aW9uLmluaXRpYWxpemVyKSB7XG5cdFx0XHRcdFx0XHRjb250aW51ZTtcblx0XHRcdFx0XHR9XG5cdFx0XHRcdFx0Y29uc3Qgb3JpZ2luID0gZnJvbUV4cHJlc3Npb24oZGVjbGFyYXRpb24uaW5pdGlhbGl6ZXIpO1xuXHRcdFx0XHRcdGlmIChvcmlnaW4pIHtcblx0XHRcdFx0XHRcdHJldHVybiBvcmlnaW47XG5cdFx0XHRcdFx0fVxuXHRcdFx0XHR9IGVsc2UgaWYgKHRzLmlzUHJvcGVydHlBc3NpZ25tZW50KGRlY2xhcmF0aW9uKSAmJiB0aGlzLmNvbnN0UHJvcGVydHkoZGVjbGFyYXRpb24pKSB7XG5cdFx0XHRcdFx0Y29uc3Qgb3JpZ2luID0gZnJvbUV4cHJlc3Npb24oZGVjbGFyYXRpb24uaW5pdGlhbGl6ZXIpO1xuXHRcdFx0XHRcdGlmIChvcmlnaW4pIHtcblx0XHRcdFx0XHRcdHJldHVybiBvcmlnaW47XG5cdFx0XHRcdFx0fVxuXHRcdFx0XHR9IGVsc2UgaWYgKHRzLmlzU2hvcnRoYW5kUHJvcGVydHlBc3NpZ25tZW50KGRlY2xhcmF0aW9uKSAmJiB0aGlzLmNvbnN0UHJvcGVydHkoZGVjbGFyYXRpb24pKSB7XG5cdFx0XHRcdFx0Y29uc3Qgb3JpZ2luID0gZnJvbVN5bWJvbCh0aGlzLmNoZWNrZXIuZ2V0U2hvcnRoYW5kQXNzaWdubWVudFZhbHVlU3ltYm9sKGRlY2xhcmF0aW9uKSk7XG5cdFx0XHRcdFx0aWYgKG9yaWdpbikge1xuXHRcdFx0XHRcdFx0cmV0dXJuIG9yaWdpbjtcblx0XHRcdFx0XHR9XG5cdFx0XHRcdH0gZWxzZSBpZiAodHMuaXNCaW5kaW5nRWxlbWVudChkZWNsYXJhdGlvbikpIHtcblx0XHRcdFx0XHRjb25zdCBvcmlnaW4gPSBmcm9tQmluZGluZ0VsZW1lbnQoZGVjbGFyYXRpb24pO1xuXHRcdFx0XHRcdGlmIChvcmlnaW4pIHtcblx0XHRcdFx0XHRcdHJldHVybiBvcmlnaW47XG5cdFx0XHRcdFx0fVxuXHRcdFx0XHR9IGVsc2UgaWYgKHRzLmlzRXhwb3J0QXNzaWdubWVudChkZWNsYXJhdGlvbikpIHtcblx0XHRcdFx0XHRjb25zdCBvcmlnaW4gPSBmcm9tRXhwcmVzc2lvbihkZWNsYXJhdGlvbi5leHByZXNzaW9uKTtcblx0XHRcdFx0XHRpZiAob3JpZ2luKSB7XG5cdFx0XHRcdFx0XHRyZXR1cm4gb3JpZ2luO1xuXHRcdFx0XHRcdH1cblx0XHRcdFx0fSBlbHNlIGlmICh0cy5pc1BhcmFtZXRlcihkZWNsYXJhdGlvbikgJiYgZGVjbGFyYXRpb24udHlwZSAmJiB0cy5pc1R5cGVRdWVyeU5vZGUoZGVjbGFyYXRpb24udHlwZSkpIHtcblx0XHRcdFx0XHRjb25zdCBxdWVyaWVkID0gdGhpcy5jaGVja2VyLmdldFN5bWJvbEF0TG9jYXRpb24oZGVjbGFyYXRpb24udHlwZS5leHByTmFtZSk7XG5cdFx0XHRcdFx0Y29uc3Qgb3JpZ2luID0gZnJvbVN5bWJvbChxdWVyaWVkKTtcblx0XHRcdFx0XHRpZiAob3JpZ2luKSB7XG5cdFx0XHRcdFx0XHRyZXR1cm4gb3JpZ2luO1xuXHRcdFx0XHRcdH1cblx0XHRcdFx0fVxuXHRcdFx0fVxuXHRcdFx0cmV0dXJuIHVuZGVmaW5lZDtcblx0XHR9O1xuXHRcdGNvbnN0IGN1cnJlbnQgPSB0aGlzLnVud3JhcChub2RlKTtcblx0XHRjb25zdCBkaXJlY3QgPSBmcm9tRXhwcmVzc2lvbihjdXJyZW50KTtcblx0XHRpZiAoZGlyZWN0KSB7XG5cdFx0XHRyZXR1cm4gZGlyZWN0O1xuXHRcdH1cblx0XHRpZiAoIXRzLmlzSWRlbnRpZmllcihjdXJyZW50KSAmJiAhdHMuaXNQcm9wZXJ0eUFjY2Vzc0V4cHJlc3Npb24oY3VycmVudCkpIHtcblx0XHRcdHJldHVybiB1bmRlZmluZWQ7XG5cdFx0fVxuXHRcdGNvbnN0IHR5cGUgPSB0aGlzLmNoZWNrZXIuZ2V0VHlwZUF0TG9jYXRpb24oY3VycmVudCk7XG5cdFx0Y29uc3QgcmVzdWx0ID0gZnJvbVN5bWJvbCh0eXBlLnN5bWJvbCk7XG5cdFx0cmV0dXJuIHJlc3VsdDtcblx0fVxuXG5cdHByaXZhdGUgdGhlbmFibGUgKHR5cGU6IHRzLlR5cGUgfCB1bmRlZmluZWQpOiBib29sZWFuIHtcblx0XHRpZiAoIXR5cGUgfHwgdHlwZS5mbGFncyAmICh0cy5UeXBlRmxhZ3MuQW55IHwgdHMuVHlwZUZsYWdzLk5ldmVyIHwgdHMuVHlwZUZsYWdzLlVua25vd24pKSB7XG5cdFx0XHRyZXR1cm4gZmFsc2U7XG5cdFx0fVxuXHRcdGNvbnN0IHRoZW4gPSB0eXBlLmdldFByb3BlcnR5KCd0aGVuJyk7XG5cdFx0Y29uc3QgcmVzdWx0ID0gISF0aGVuICYmIHRoaXMuY2hlY2tlci5nZXRUeXBlT2ZTeW1ib2wodGhlbikuZ2V0Q2FsbFNpZ25hdHVyZXMoKS5sZW5ndGggPiAwO1xuXHRcdHJldHVybiByZXN1bHQ7XG5cdH1cblxuXHRwcml2YXRlIHJldHVybnNWYWx1ZSAoZm46IHRzLkZ1bmN0aW9uRXhwcmVzc2lvbiB8IHRzLkFycm93RnVuY3Rpb24gfCB0cy5GdW5jdGlvbkRlY2xhcmF0aW9uKTogYm9vbGVhbiB7XG5cdFx0aWYgKGZuLmJvZHkgJiYgIXRzLmlzQmxvY2soZm4uYm9keSkpIHtcblx0XHRcdHJldHVybiB0cnVlO1xuXHRcdH1cblx0XHRsZXQgZm91bmQgPSBmYWxzZTtcblx0XHRjb25zdCBsb29rID0gKG5vZGU6IHRzLk5vZGUpOiB2b2lkID0+IHtcblx0XHRcdGlmIChmb3VuZCB8fCAodHMuaXNGdW5jdGlvbkxpa2Uobm9kZSkgJiYgbm9kZSAhPT0gZm4pIHx8IHRzLmlzQ2xhc3NMaWtlKG5vZGUpKSB7XG5cdFx0XHRcdHJldHVybjtcblx0XHRcdH1cblx0XHRcdGlmICh0cy5pc1JldHVyblN0YXRlbWVudChub2RlKSAmJiBub2RlLmV4cHJlc3Npb24pIHtcblx0XHRcdFx0Zm91bmQgPSB0cnVlO1xuXHRcdFx0XHRyZXR1cm47XG5cdFx0XHR9XG5cdFx0XHR0cy5mb3JFYWNoQ2hpbGQobm9kZSwgbG9vayk7XG5cdFx0fTtcblx0XHRpZiAoZm4uYm9keSkge1xuXHRcdFx0bG9vayhmbi5ib2R5KTtcblx0XHR9XG5cdFx0cmV0dXJuIGZvdW5kO1xuXHR9XG5cblx0cHJpdmF0ZSBpbmxpbmVGdW5jdGlvbkhhbmRsZXIgKGhhbmRsZXI6IENvbnN0cnVjdG9ySGFuZGxlcik6IGJvb2xlYW4ge1xuXHRcdGlmICghdHMuaXNGdW5jdGlvbkV4cHJlc3Npb24oaGFuZGxlcikgJiYgIXRzLmlzQXJyb3dGdW5jdGlvbihoYW5kbGVyKSkge1xuXHRcdFx0cmV0dXJuIGZhbHNlO1xuXHRcdH1cblx0XHRsZXQgY3VycmVudDogdHMuTm9kZSA9IGhhbmRsZXI7XG5cdFx0d2hpbGUgKHRzLmlzUGFyZW50aGVzaXplZEV4cHJlc3Npb24oY3VycmVudC5wYXJlbnQpIHx8IHRzLmlzQXNFeHByZXNzaW9uKGN1cnJlbnQucGFyZW50KSB8fFxuXHRcdFx0dHMuaXNTYXRpc2ZpZXNFeHByZXNzaW9uKGN1cnJlbnQucGFyZW50KSB8fCB0cy5pc05vbk51bGxFeHByZXNzaW9uKGN1cnJlbnQucGFyZW50KSkge1xuXHRcdFx0Y3VycmVudCA9IGN1cnJlbnQucGFyZW50O1xuXHRcdH1cblx0XHRjb25zdCByZXN1bHQgPSB0cy5pc0NhbGxFeHByZXNzaW9uKGN1cnJlbnQucGFyZW50KTtcblx0XHRyZXR1cm4gcmVzdWx0O1xuXHR9XG5cblx0cmVhZEhhbmRsZXIgKGhhbmRsZXI6IENvbnN0cnVjdG9ySGFuZGxlcik6IENoZWNrZXJSZWFkUmVzdWx0IHwgdW5kZWZpbmVkIHtcblx0XHR0aGlzLmV4cGFuc2lvbldvcmsgPSAwO1xuXHRcdHRoaXMud2FybmluZ3MgPSBbXTtcblx0XHRsZXQgc2lnbmF0dXJlOiB0cy5TaWduYXR1cmUgfCB1bmRlZmluZWQ7XG5cdFx0bGV0IG93bjogdHMuVHlwZSB8IHVuZGVmaW5lZDtcblx0XHRsZXQgaXNBc3luYyA9IGZhbHNlO1xuXHRcdGxldCB1c2VCb2R5UmVhZGVyID0gZmFsc2U7XG5cdFx0aWYgKHRzLmlzRnVuY3Rpb25FeHByZXNzaW9uKGhhbmRsZXIpIHx8IHRzLmlzQXJyb3dGdW5jdGlvbihoYW5kbGVyKSB8fCB0cy5pc0Z1bmN0aW9uRGVjbGFyYXRpb24oaGFuZGxlcikpIHtcblx0XHRcdHNpZ25hdHVyZSA9IHRoaXMuY2hlY2tlci5nZXRTaWduYXR1cmVGcm9tRGVjbGFyYXRpb24oaGFuZGxlcik7XG5cdFx0XHRpZiAoIXNpZ25hdHVyZSkge1xuXHRcdFx0XHRyZXR1cm4gdW5kZWZpbmVkO1xuXHRcdFx0fVxuXHRcdFx0Y29uc3QgYXN5bmNGdW5jdGlvbiA9ICEhKHRzLmdldENvbWJpbmVkTW9kaWZpZXJGbGFncyhoYW5kbGVyKSAmIHRzLk1vZGlmaWVyRmxhZ3MuQXN5bmMpO1xuXHRcdFx0aWYgKGFzeW5jRnVuY3Rpb24pIHtcblx0XHRcdFx0aXNBc3luYyA9IHRydWU7XG5cdFx0XHR9IGVsc2UgaWYgKGhhbmRsZXIudHlwZSkge1xuXHRcdFx0XHRpc0FzeW5jID0gdGhpcy50aGVuYWJsZSh0aGlzLmNoZWNrZXIuZ2V0VHlwZUZyb21UeXBlTm9kZShoYW5kbGVyLnR5cGUpKTtcblx0XHRcdH0gZWxzZSBpZiAodGhpcy5yZXR1cm5zVmFsdWUoaGFuZGxlcikpIHtcblx0XHRcdFx0aXNBc3luYyA9IHRoaXMudGhlbmFibGUoc2lnbmF0dXJlLmdldFJldHVyblR5cGUoKSk7XG5cdFx0XHR9XG5cdFx0XHRpZiAoc2lnbmF0dXJlLnRoaXNQYXJhbWV0ZXIpIHtcblx0XHRcdFx0b3duID0gdGhpcy5jaGVja2VyLmdldFR5cGVPZlN5bWJvbChzaWduYXR1cmUudGhpc1BhcmFtZXRlcik7XG5cdFx0XHR9IGVsc2Uge1xuXHRcdFx0XHR1c2VCb2R5UmVhZGVyID0gdHJ1ZTtcblx0XHRcdH1cblx0XHR9IGVsc2UgaWYgKHRzLmlzSWRlbnRpZmllcihoYW5kbGVyKSB8fCB0cy5pc0NsYXNzRXhwcmVzc2lvbihoYW5kbGVyKSB8fCB0cy5pc0NsYXNzRGVjbGFyYXRpb24oaGFuZGxlcikgfHxcblx0XHRcdHRzLmlzUHJvcGVydHlBY2Nlc3NFeHByZXNzaW9uKGhhbmRsZXIpKSB7XG5cdFx0XHRsZXQgc3ltYm9sOiB0cy5TeW1ib2wgfCB1bmRlZmluZWQ7XG5cdFx0XHRpZiAodHMuaXNJZGVudGlmaWVyKGhhbmRsZXIpIHx8IHRzLmlzUHJvcGVydHlBY2Nlc3NFeHByZXNzaW9uKGhhbmRsZXIpKSB7XG5cdFx0XHRcdHN5bWJvbCA9IHRoaXMucmVhbCh0aGlzLmNoZWNrZXIuZ2V0U3ltYm9sQXRMb2NhdGlvbihoYW5kbGVyKSk7XG5cdFx0XHR9IGVsc2UgaWYgKGhhbmRsZXIubmFtZSkge1xuXHRcdFx0XHRzeW1ib2wgPSB0aGlzLnJlYWwodGhpcy5jaGVja2VyLmdldFN5bWJvbEF0TG9jYXRpb24oaGFuZGxlci5uYW1lKSk7XG5cdFx0XHR9XG5cdFx0XHRjb25zdCB0eXBlID0gc3ltYm9sID8gdGhpcy5jaGVja2VyLmdldFR5cGVPZlN5bWJvbChzeW1ib2wpIDogdGhpcy5jaGVja2VyLmdldFR5cGVBdExvY2F0aW9uKGhhbmRsZXIpO1xuXHRcdFx0aWYgKHR5cGUuZmxhZ3MgJiB0cy5UeXBlRmxhZ3MuQW55KSB7XG5cdFx0XHRcdHJldHVybiB1bmRlZmluZWQ7XG5cdFx0XHR9XG5cdFx0XHRjb25zdCBjb25zdHJ1Y3RvcnMgPSB0eXBlLmdldENvbnN0cnVjdFNpZ25hdHVyZXMoKTtcblx0XHRcdGNvbnN0IGNhbGxzID0gdHlwZS5nZXRDYWxsU2lnbmF0dXJlcygpO1xuXHRcdFx0aWYgKGNvbnN0cnVjdG9ycy5sZW5ndGggPiAwKSB7XG5cdFx0XHRcdHNpZ25hdHVyZSA9IGNvbnN0cnVjdG9yc1sgY29uc3RydWN0b3JzLmxlbmd0aCAtIDEgXTtcblx0XHRcdFx0Y29uc3QgbWFkZSA9IHNpZ25hdHVyZS5nZXRSZXR1cm5UeXBlKCk7XG5cdFx0XHRcdGlzQXN5bmMgPSB0aGlzLnRoZW5hYmxlKG1hZGUpO1xuXHRcdFx0XHRvd24gPSBpc0FzeW5jID8gdGhpcy5jaGVja2VyLmdldEF3YWl0ZWRUeXBlKG1hZGUpIDogbWFkZTtcblx0XHRcdH0gZWxzZSBpZiAoY2FsbHMubGVuZ3RoID4gMCkge1xuXHRcdFx0XHRzaWduYXR1cmUgPSBjYWxsc1sgY2FsbHMubGVuZ3RoIC0gMSBdO1xuXHRcdFx0XHRpc0FzeW5jID0gdGhpcy50aGVuYWJsZShzaWduYXR1cmUuZ2V0UmV0dXJuVHlwZSgpKTtcblx0XHRcdFx0aWYgKHNpZ25hdHVyZS50aGlzUGFyYW1ldGVyKSB7XG5cdFx0XHRcdFx0b3duID0gdGhpcy5jaGVja2VyLmdldFR5cGVPZlN5bWJvbChzaWduYXR1cmUudGhpc1BhcmFtZXRlcik7XG5cdFx0XHRcdH0gZWxzZSB7XG5cdFx0XHRcdFx0dXNlQm9keVJlYWRlciA9IHRydWU7XG5cdFx0XHRcdH1cblx0XHRcdH0gZWxzZSB7XG5cdFx0XHRcdHJldHVybiB1bmRlZmluZWQ7XG5cdFx0XHR9XG5cdFx0fSBlbHNlIHtcblx0XHRcdHJldHVybiB1bmRlZmluZWQ7XG5cdFx0fVxuXHRcdGlmICghc2lnbmF0dXJlKSB7XG5cdFx0XHRyZXR1cm4gdW5kZWZpbmVkO1xuXHRcdH1cblx0XHRjb25zdCBwcm9wZXJ0aWVzID0gb3duID8gdGhpcy5maWVsZHMob3duLCBbIG93biBdKSA6IG5ldyBNYXA8c3RyaW5nLCBQcm9wZXJ0eUluZm8+KCk7XG5cdFx0Y29uc3QgY29uc3RydWN0b3JQYXJhbXMgPSB0aGlzLnBhcmFtcyhzaWduYXR1cmUsIFtdLCB0cnVlLCB0aGlzLmlubGluZUZ1bmN0aW9uSGFuZGxlcihoYW5kbGVyKSk7XG5cdFx0Y29uc3QgaW5zdGFuY2VUeXBlT3ZlcnJpZGUgPSBvd24gJiYgb3duLmZsYWdzICYgdHMuVHlwZUZsYWdzLkFueSA/ICdhbnknIDogdW5kZWZpbmVkO1xuXHRcdGNvbnN0IHJlc3VsdDogQ2hlY2tlclJlYWRSZXN1bHQgPSB7XG5cdFx0XHRwcm9wZXJ0aWVzLFxuXHRcdFx0Y29uc3RydWN0b3JQYXJhbXMsXG5cdFx0XHRpc0FzeW5jLFxuXHRcdFx0dXNlQm9keVJlYWRlcixcblx0XHRcdGluc3RhbmNlVHlwZU92ZXJyaWRlLFxuXHRcdFx0d2FybmluZ3MgOiBbIC4uLnRoaXMud2FybmluZ3MgXSxcblx0XHR9O1xuXHRcdHJldHVybiByZXN1bHQ7XG5cdH1cblxuXHRwcml2YXRlIHJlbGF0aXZlTW9kdWxlIChmaWxlOiBzdHJpbmcpOiBzdHJpbmcge1xuXHRcdGxldCByZWxhdGl2ZSA9IG5vZGVQYXRoLnJlbGF0aXZlKHRoaXMub3V0RGlyLCBmaWxlKS5yZXBsYWNlKC9cXFxcL2csICcvJyk7XG5cdFx0aWYgKHRoaXMuZXNtKSB7XG5cdFx0XHRyZWxhdGl2ZSA9IHJlbGF0aXZlLnJlcGxhY2UoLyhcXC5kKT9cXC5bY21dP3RzeD8kLywgZXh0ZW5zaW9uID0+IHtcblx0XHRcdFx0bGV0IGV4dGVuc2lvblJlc3VsdCA9ICcuanMnO1xuXHRcdFx0XHRpZiAoZXh0ZW5zaW9uID09PSAnLm10cycgfHwgZXh0ZW5zaW9uID09PSAnLmQubXRzJykge1xuXHRcdFx0XHRcdGV4dGVuc2lvblJlc3VsdCA9ICcubWpzJztcblx0XHRcdFx0fSBlbHNlIGlmIChleHRlbnNpb24gPT09ICcuY3RzJyB8fCBleHRlbnNpb24gPT09ICcuZC5jdHMnKSB7XG5cdFx0XHRcdFx0ZXh0ZW5zaW9uUmVzdWx0ID0gJy5janMnO1xuXHRcdFx0XHR9IGVsc2UgaWYgKGV4dGVuc2lvbiA9PT0gJy5tanMnIHx8IGV4dGVuc2lvbiA9PT0gJy5janMnIHx8IGV4dGVuc2lvbiA9PT0gJy5qcycpIHtcblx0XHRcdFx0XHRleHRlbnNpb25SZXN1bHQgPSBleHRlbnNpb247XG5cdFx0XHRcdH1cblx0XHRcdFx0cmV0dXJuIGV4dGVuc2lvblJlc3VsdDtcblx0XHRcdH0pO1xuXHRcdH0gZWxzZSB7XG5cdFx0XHRyZWxhdGl2ZSA9IHJlbGF0aXZlLnJlcGxhY2UoLyhcXC5kKT9cXC5bY21dP3RzeD8kLywgJycpO1xuXHRcdH1cblx0XHRjb25zdCByZXN1bHQgPSByZWxhdGl2ZS5zdGFydHNXaXRoKCcuJykgPyByZWxhdGl2ZSA6IGAuLyR7cmVsYXRpdmV9YDtcblx0XHRyZXR1cm4gcmVzdWx0O1xuXHR9XG5cblx0cHJpdmF0ZSBwYWNrYWdlU3BlY2lmaWVyIChmaWxlOiBzdHJpbmcpOiBzdHJpbmcge1xuXHRcdGNvbnN0IG1hcmtlciA9ICcvbm9kZV9tb2R1bGVzLyc7XG5cdFx0Y29uc3QgaW5kZXggPSBmaWxlLmxhc3RJbmRleE9mKG1hcmtlcik7XG5cdFx0aWYgKGluZGV4IDwgMCkge1xuXHRcdFx0cmV0dXJuIHRoaXMucmVsYXRpdmVNb2R1bGUoZmlsZSk7XG5cdFx0fVxuXHRcdGNvbnN0IHBhcnRzID0gZmlsZS5zbGljZShpbmRleCArIG1hcmtlci5sZW5ndGgpLnNwbGl0KCcvJyk7XG5cdFx0Y29uc3QgcGFja2FnZU5hbWUgPSBwYXJ0c1sgMCBdID09PSAnQHR5cGVzJ1xuXHRcdFx0PyBwYXJ0c1sgMSBdLmluY2x1ZGVzKCdfXycpID8gYEAke3BhcnRzWyAxIF0ucmVwbGFjZSgnX18nLCAnLycpfWAgOiBwYXJ0c1sgMSBdXG5cdFx0XHQ6IHBhcnRzWyAwIF0uc3RhcnRzV2l0aCgnQCcpXG5cdFx0XHRcdD8gYCR7cGFydHNbIDAgXX0vJHtwYXJ0c1sgMSBdfWBcblx0XHRcdFx0OiBwYXJ0c1sgMCBdO1xuXHRcdGNvbnN0IHJlc3QgPSBwYXJ0cy5zbGljZShwYWNrYWdlTmFtZS5zdGFydHNXaXRoKCdAJykgPyAyIDogMSkuam9pbignLycpXG5cdFx0XHQucmVwbGFjZSgvXFwuZFxcLnRzJC8sICcnKVxuXHRcdFx0LnJlcGxhY2UoL1xcLnRzJC8sICcnKTtcblx0XHRpZiAoIXJlc3QgfHwgcmVzdCA9PT0gJ2luZGV4Jykge1xuXHRcdFx0cmV0dXJuIHBhY2thZ2VOYW1lO1xuXHRcdH1cblx0XHRjb25zdCByZXN1bHQgPSBgJHtwYWNrYWdlTmFtZX0vJHtyZXN0fWA7XG5cdFx0cmV0dXJuIHJlc3VsdDtcblx0fVxuXG5cdHByaXZhdGUgaW1wb3J0UmVzb2x2ZXMgKGZyb206IHN0cmluZywgZmlsZTogc3RyaW5nLCBzeW1ib2w6IHRzLlN5bWJvbCk6IGJvb2xlYW4ge1xuXHRcdGNvbnN0IHJlc29sdmVkID0gdHMucmVzb2x2ZU1vZHVsZU5hbWUoXG5cdFx0XHRmcm9tLFxuXHRcdFx0bm9kZVBhdGguam9pbih0aGlzLm91dERpciwgJ3R5cGVzLnRzJyksXG5cdFx0XHR0aGlzLmNvbXBpbGVyT3B0aW9ucyxcblx0XHRcdHRzLnN5c1xuXHRcdCkucmVzb2x2ZWRNb2R1bGU/LnJlc29sdmVkRmlsZU5hbWU7XG5cdFx0aWYgKCFyZXNvbHZlZCkge1xuXHRcdFx0cmV0dXJuIGZhbHNlO1xuXHRcdH1cblx0XHRpZiAobm9kZVBhdGgucmVzb2x2ZShyZXNvbHZlZCkgPT09IG5vZGVQYXRoLnJlc29sdmUoZmlsZSkpIHtcblx0XHRcdHJldHVybiB0cnVlO1xuXHRcdH1cblx0XHRjb25zdCBzb3VyY2UgPSB0aGlzLnByb2dyYW0uZ2V0U291cmNlRmlsZShyZXNvbHZlZCk7XG5cdFx0Y29uc3QgbW9kdWxlU3ltYm9sID0gc291cmNlID8gdGhpcy5jaGVja2VyLmdldFN5bWJvbEF0TG9jYXRpb24oc291cmNlKSA6IHVuZGVmaW5lZDtcblx0XHRpZiAoIW1vZHVsZVN5bWJvbCkge1xuXHRcdFx0cmV0dXJuIGZhbHNlO1xuXHRcdH1cblx0XHRjb25zdCByZXN1bHQgPSB0aGlzLmNoZWNrZXIuZ2V0RXhwb3J0c09mTW9kdWxlKG1vZHVsZVN5bWJvbCkuc29tZShjYW5kaWRhdGUgPT4gdGhpcy5yZWFsKGNhbmRpZGF0ZSkgPT09IHN5bWJvbCk7XG5cdFx0cmV0dXJuIHJlc3VsdDtcblx0fVxuXG5cdC8qKiBIb3cgYSBzeW1ib2wgY2FuIGJlIG5hbWVkIGZyb20gdGhlIGdlbmVyYXRlZCBmaWxlLCBpZiBhdCBhbGwuICovXG5cdHByaXZhdGUgbmFtZU9mIChzeW1ib2w6IHRzLlN5bWJvbCk6IHN0cmluZyB8IHVuZGVmaW5lZCB7XG5cdFx0Y29uc3QgZGVjbGFyYXRpb24gPSBzeW1ib2wuZGVjbGFyYXRpb25zPy5bIDAgXTtcblx0XHRpZiAoIWRlY2xhcmF0aW9uKSB7XG5cdFx0XHRyZXR1cm4gdW5kZWZpbmVkO1xuXHRcdH1cblx0XHRpZiAodHMuaXNFbnVtTWVtYmVyKGRlY2xhcmF0aW9uKSkge1xuXHRcdFx0Y29uc3QgZW51bVBhcmVudCA9IHRoaXMuY2hlY2tlci5nZXRTeW1ib2xBdExvY2F0aW9uKGRlY2xhcmF0aW9uLnBhcmVudC5uYW1lKTtcblx0XHRcdGNvbnN0IHBhcmVudE5hbWUgPSBlbnVtUGFyZW50ID8gdGhpcy5uYW1lT2YoZW51bVBhcmVudCkgOiB1bmRlZmluZWQ7XG5cdFx0XHRjb25zdCBlbnVtUmVzdWx0ID0gcGFyZW50TmFtZSA/IGAke3BhcmVudE5hbWV9LiR7c3ltYm9sLm5hbWV9YCA6IHVuZGVmaW5lZDtcblx0XHRcdHJldHVybiBlbnVtUmVzdWx0O1xuXHRcdH1cblx0XHRjb25zdCBmaWxlID0gZGVjbGFyYXRpb24uZ2V0U291cmNlRmlsZSgpO1xuXHRcdGxldCB7IHBhcmVudCB9ID0gZGVjbGFyYXRpb247XG5cdFx0Y29uc3QgY2hhaW4gPSBbIHN5bWJvbC5uYW1lIF07XG5cdFx0d2hpbGUgKHBhcmVudCAmJiBwYXJlbnQgIT09IGZpbGUpIHtcblx0XHRcdGlmICh0cy5pc01vZHVsZURlY2xhcmF0aW9uKHBhcmVudCkpIHtcblx0XHRcdFx0aWYgKHRzLmlzU3RyaW5nTGl0ZXJhbChwYXJlbnQubmFtZSkpIHtcblx0XHRcdFx0XHRjb25zdCBtb2R1bGVSZXN1bHQgPSBgaW1wb3J0KCcke3BhcmVudC5uYW1lLnRleHR9JykuJHtjaGFpbi5qb2luKCcuJyl9YDtcblx0XHRcdFx0XHRyZXR1cm4gbW9kdWxlUmVzdWx0O1xuXHRcdFx0XHR9XG5cdFx0XHRcdGlmIChwYXJlbnQubmFtZS50ZXh0ICE9PSAnZ2xvYmFsJykge1xuXHRcdFx0XHRcdGNoYWluLnVuc2hpZnQocGFyZW50Lm5hbWUudGV4dCk7XG5cdFx0XHRcdH1cblx0XHRcdH1cblx0XHRcdCh7IHBhcmVudCB9ID0gcGFyZW50KTtcblx0XHR9XG5cdFx0aWYgKCF0cy5pc0V4dGVybmFsTW9kdWxlKGZpbGUpKSB7XG5cdFx0XHRjb25zdCBnbG9iYWxSZXN1bHQgPSBkZWNsYXJhdGlvbi5wYXJlbnQgPT09IGZpbGUgfHwgdHMuaXNNb2R1bGVCbG9jayhkZWNsYXJhdGlvbi5wYXJlbnQpXG5cdFx0XHRcdD8gdGhpcy5jaGVja2VyLnN5bWJvbFRvU3RyaW5nKHN5bWJvbClcblx0XHRcdFx0OiB1bmRlZmluZWQ7XG5cdFx0XHRyZXR1cm4gZ2xvYmFsUmVzdWx0O1xuXHRcdH1cblx0XHRjb25zdCBtb2R1bGVTeW1ib2wgPSB0aGlzLmNoZWNrZXIuZ2V0U3ltYm9sQXRMb2NhdGlvbihmaWxlKTtcblx0XHRjb25zdCBleHBvcnRlZCA9IG1vZHVsZVN5bWJvbCAmJiB0aGlzLmNoZWNrZXIuZ2V0RXhwb3J0c09mTW9kdWxlKG1vZHVsZVN5bWJvbCkuZmluZChjYW5kaWRhdGUgPT4ge1xuXHRcdFx0Y29uc3QgdGFyZ2V0ID0gY2FuZGlkYXRlLmZsYWdzICYgdHMuU3ltYm9sRmxhZ3MuQWxpYXNcblx0XHRcdFx0PyB0aGlzLmNoZWNrZXIuZ2V0QWxpYXNlZFN5bWJvbChjYW5kaWRhdGUpXG5cdFx0XHRcdDogY2FuZGlkYXRlO1xuXHRcdFx0cmV0dXJuIHRhcmdldCA9PT0gc3ltYm9sO1xuXHRcdH0pO1xuXHRcdGlmICghZXhwb3J0ZWQpIHtcblx0XHRcdHJldHVybiB1bmRlZmluZWQ7XG5cdFx0fVxuXHRcdGlmIChmaWxlLmZpbGVOYW1lLnN0YXJ0c1dpdGgoYCR7dGhpcy5vdXREaXJ9JHtub2RlUGF0aC5zZXB9YCkpIHtcblx0XHRcdHJldHVybiBzeW1ib2wubmFtZTtcblx0XHR9XG5cdFx0Y29uc3QgZnJvbSA9IHRoaXMucGFja2FnZVNwZWNpZmllcihmaWxlLmZpbGVOYW1lKTtcblx0XHRjb25zdCBjYW5kaWRhdGVzID0gWyBmcm9tIF07XG5cdFx0aWYgKCFmcm9tLnN0YXJ0c1dpdGgoJy4nKSkge1xuXHRcdFx0Y29uc3QgcGFydHMgPSBmcm9tLnNwbGl0KCcvJyk7XG5cdFx0XHRjb25zdCByb290ID0gcGFydHNbIDAgXS5zdGFydHNXaXRoKCdAJykgPyBgJHtwYXJ0c1sgMCBdfS8ke3BhcnRzWyAxIF19YCA6IHBhcnRzWyAwIF07XG5cdFx0XHRpZiAocm9vdCAhPT0gZnJvbSkge1xuXHRcdFx0XHRjYW5kaWRhdGVzLnVuc2hpZnQocm9vdCk7XG5cdFx0XHR9XG5cdFx0fVxuXHRcdGNvbnN0IHJlc29sdmVkRnJvbSA9IGNhbmRpZGF0ZXMuZmluZChjYW5kaWRhdGUgPT4gdGhpcy5pbXBvcnRSZXNvbHZlcyhjYW5kaWRhdGUsIGZpbGUuZmlsZU5hbWUsIHN5bWJvbCkpO1xuXHRcdGlmICghcmVzb2x2ZWRGcm9tKSB7XG5cdFx0XHRyZXR1cm4gdW5kZWZpbmVkO1xuXHRcdH1cblx0XHRjb25zdCByZXN1bHQgPSBgaW1wb3J0KCcke3Jlc29sdmVkRnJvbX0nKS4ke2V4cG9ydGVkLm5hbWV9YDtcblx0XHRyZXR1cm4gcmVzdWx0O1xuXHR9XG5cblx0cHJpdmF0ZSBrZXkgKG5hbWU6IHN0cmluZyk6IHN0cmluZyB7XG5cdFx0Y29uc3QgcmVzdWx0ID0gL15bQS1aYS16XyRdW1xcdyRdKiQvLnRlc3QobmFtZSkgPyBuYW1lIDogSlNPTi5zdHJpbmdpZnkobmFtZSk7XG5cdFx0cmV0dXJuIHJlc3VsdDtcblx0fVxuXG5cdHByaXZhdGUgYWxsb2NhdGVMb2NhbE5hbWUgKCk6IHN0cmluZyB7XG5cdFx0bGV0IGluZGV4ID0gdGhpcy5sb2NhbEluZGV4ICsgMTtcblx0XHRsZXQgbmFtZSA9IGBMb2NhbF8ke2luZGV4fWA7XG5cdFx0d2hpbGUgKHRoaXMucmVzZXJ2ZWRUeXBlTmFtZXMuaGFzKG5hbWUpKSB7XG5cdFx0XHRpbmRleCArPSAxO1xuXHRcdFx0bmFtZSA9IGBMb2NhbF8ke2luZGV4fWA7XG5cdFx0fVxuXHRcdHRoaXMubG9jYWxJbmRleCA9IGluZGV4O1xuXHRcdHRoaXMucmVzZXJ2ZWRUeXBlTmFtZXMuYWRkKG5hbWUpO1xuXHRcdHJldHVybiBuYW1lO1xuXHR9XG5cblx0cHJpdmF0ZSByZXVzYWJsZURlY2xhcmF0aW9uICh0eXBlOiB0cy5UeXBlKTogUmV1c2FibGVEZWNsYXJhdGlvbiB8IHVuZGVmaW5lZCB7XG5cdFx0Y29uc3Qgc3ltYm9sID0gdHlwZS5hbGlhc1N5bWJvbCA/PyB0eXBlLnN5bWJvbDtcblx0XHRjb25zdCBkZWNsYXJhdGlvbiA9IHN5bWJvbD8uZGVjbGFyYXRpb25zPy5bIDAgXTtcblx0XHRpZiAoIXN5bWJvbCB8fCAhZGVjbGFyYXRpb24pIHtcblx0XHRcdHJldHVybiB1bmRlZmluZWQ7XG5cdFx0fVxuXHRcdGlmICghdHMuaXNJbnRlcmZhY2VEZWNsYXJhdGlvbihkZWNsYXJhdGlvbikgJiYgIXRzLmlzQ2xhc3NEZWNsYXJhdGlvbihkZWNsYXJhdGlvbikgJiZcblx0XHRcdCF0cy5pc1R5cGVBbGlhc0RlY2xhcmF0aW9uKGRlY2xhcmF0aW9uKSkge1xuXHRcdFx0cmV0dXJuIHVuZGVmaW5lZDtcblx0XHR9XG5cdFx0Y29uc3QgY2xhc3NWYWx1ZSA9IHRzLmlzQ2xhc3NEZWNsYXJhdGlvbihkZWNsYXJhdGlvbikgJiYgIXR5cGUuaXNDbGFzc09ySW50ZXJmYWNlKCkgJiZcblx0XHRcdCghaXNPYmplY3RUeXBlKHR5cGUpIHx8ICEodHlwZS5vYmplY3RGbGFncyAmIHRzLk9iamVjdEZsYWdzLlJlZmVyZW5jZSkpO1xuXHRcdGlmIChjbGFzc1ZhbHVlKSB7XG5cdFx0XHRyZXR1cm4gdW5kZWZpbmVkO1xuXHRcdH1cblx0XHRpZiAodGhpcy5uYW1lT2Yoc3ltYm9sKSkge1xuXHRcdFx0cmV0dXJuIHVuZGVmaW5lZDtcblx0XHR9XG5cdFx0Y29uc3QgcmVzdWx0ID0geyBkZWNsYXJhdGlvbiwgc3ltYm9sIH07XG5cdFx0cmV0dXJuIHJlc3VsdDtcblx0fVxuXG5cdHByaXZhdGUgZGVjbGFyYXRpb25UeXBlUGFyYW1ldGVycyAoZGVjbGFyYXRpb246IE5hbWVkRGVjbGFyYXRpb24pOiB0cy5UeXBlUGFyYW1ldGVyW10ge1xuXHRcdGNvbnN0IHJlc3VsdDogdHMuVHlwZVBhcmFtZXRlcltdID0gW107XG5cdFx0Zm9yIChjb25zdCBwYXJhbWV0ZXIgb2YgZGVjbGFyYXRpb24udHlwZVBhcmFtZXRlcnMgPz8gW10pIHtcblx0XHRcdGNvbnN0IHR5cGUgPSB0aGlzLmNoZWNrZXIuZ2V0VHlwZUF0TG9jYXRpb24ocGFyYW1ldGVyLm5hbWUpO1xuXHRcdFx0aWYgKHR5cGUuaXNUeXBlUGFyYW1ldGVyKCkpIHtcblx0XHRcdFx0cmVzdWx0LnB1c2godHlwZSk7XG5cdFx0XHR9XG5cdFx0fVxuXHRcdHJldHVybiByZXN1bHQ7XG5cdH1cblxuXHRwcml2YXRlIGRlY2xhcmF0aW9uQXJndW1lbnRzIChyZXVzYWJsZTogUmV1c2FibGVEZWNsYXJhdGlvbiwgdHlwZTogdHMuVHlwZSk6IHN0cmluZyB7XG5cdFx0Y29uc3QgeyBkZWNsYXJhdGlvbiwgc3ltYm9sIH0gPSByZXVzYWJsZTtcblx0XHRjb25zdCBwYXJhbWV0ZXJzID0gdGhpcy5kZWNsYXJhdGlvblR5cGVQYXJhbWV0ZXJzKGRlY2xhcmF0aW9uKTtcblx0XHRpZiAocGFyYW1ldGVycy5sZW5ndGggPT09IDApIHtcblx0XHRcdHJldHVybiAnJztcblx0XHR9XG5cdFx0Y29uc3QgZnJvbUFsaWFzID0gdHlwZS5hbGlhc1N5bWJvbCA9PT0gc3ltYm9sID8gdHlwZS5hbGlhc1R5cGVBcmd1bWVudHMgOiB1bmRlZmluZWQ7XG5cdFx0Y29uc3QgZnJvbVJlZmVyZW5jZSA9IGlzVHlwZVJlZmVyZW5jZSh0eXBlKSA/IHRoaXMuY2hlY2tlci5nZXRUeXBlQXJndW1lbnRzKHR5cGUpIDogdW5kZWZpbmVkO1xuXHRcdGNvbnN0IGxpc3QgPSBbIC4uLihmcm9tQWxpYXMgPz8gZnJvbVJlZmVyZW5jZSA/PyBbXSkgXS5zbGljZSgtcGFyYW1ldGVycy5sZW5ndGgpO1xuXHRcdHdoaWxlIChsaXN0Lmxlbmd0aCA+IDApIHtcblx0XHRcdGNvbnN0IGZhbGxiYWNrID0gdGhpcy5jaGVja2VyLmdldERlZmF1bHRGcm9tVHlwZVBhcmFtZXRlcihwYXJhbWV0ZXJzWyBsaXN0Lmxlbmd0aCAtIDEgXSk7XG5cdFx0XHRpZiAoIWZhbGxiYWNrIHx8IGZhbGxiYWNrICE9PSBsaXN0WyBsaXN0Lmxlbmd0aCAtIDEgXSkge1xuXHRcdFx0XHRicmVhaztcblx0XHRcdH1cblx0XHRcdGxpc3QucG9wKCk7XG5cdFx0fVxuXHRcdGlmIChsaXN0Lmxlbmd0aCA9PT0gMCkge1xuXHRcdFx0cmV0dXJuICcnO1xuXHRcdH1cblx0XHRjb25zdCByZXN1bHQgPSBgPCR7bGlzdC5tYXAoaXRlbSA9PiB0aGlzLnByaW50KGl0ZW0sIFtdKSkuam9pbignLCAnKX0+YDtcblx0XHRyZXR1cm4gcmVzdWx0O1xuXHR9XG5cblx0cHJpdmF0ZSByZXdyaXRlVGV4dCAocm9vdDogdHMuTm9kZSwgZGVjbGFyYXRpb24/OiBOYW1lZERlY2xhcmF0aW9uLCBhbGlhc05hbWU/OiBzdHJpbmcpOiBzdHJpbmcgfCB1bmRlZmluZWQge1xuXHRcdGNvbnN0IG93blBhcmFtZXRlcnMgPSBuZXcgU2V0PHRzLlN5bWJvbD4oKTtcblx0XHRjb25zdCByZXBsYWNlbWVudHM6IFRleHRSZXBsYWNlbWVudFtdID0gW107XG5cdFx0bGV0IHVuc3VwcG9ydGVkID0gZmFsc2U7XG5cdFx0Y29uc3QgY29sbGVjdCA9IChub2RlOiB0cy5Ob2RlKTogdm9pZCA9PiB7XG5cdFx0XHRpZiAodHMuaXNUeXBlUGFyYW1ldGVyRGVjbGFyYXRpb24obm9kZSkpIHtcblx0XHRcdFx0Y29uc3Qgc3ltYm9sID0gdGhpcy5jaGVja2VyLmdldFN5bWJvbEF0TG9jYXRpb24obm9kZS5uYW1lKTtcblx0XHRcdFx0aWYgKHN5bWJvbCkge1xuXHRcdFx0XHRcdG93blBhcmFtZXRlcnMuYWRkKHN5bWJvbCk7XG5cdFx0XHRcdH1cblx0XHRcdH1cblx0XHRcdHRzLmZvckVhY2hDaGlsZChub2RlLCBjb2xsZWN0KTtcblx0XHR9O1xuXHRcdGNvbGxlY3Qocm9vdCk7XG5cdFx0aWYgKGRlY2xhcmF0aW9uICYmIGRlY2xhcmF0aW9uLm5hbWUgJiYgYWxpYXNOYW1lKSB7XG5cdFx0XHRyZXBsYWNlbWVudHMucHVzaCh7XG5cdFx0XHRcdHN0YXJ0IDogZGVjbGFyYXRpb24ubmFtZS5nZXRTdGFydCgpLFxuXHRcdFx0XHRlbmQgICA6IGRlY2xhcmF0aW9uLm5hbWUuZ2V0RW5kKCksXG5cdFx0XHRcdHRleHQgIDogYWxpYXNOYW1lLFxuXHRcdFx0fSk7XG5cdFx0fVxuXHRcdGNvbnN0IHZpc2l0ID0gKG5vZGU6IHRzLk5vZGUpOiB2b2lkID0+IHtcblx0XHRcdGNvbnN0IHJld3JpdGVSZWZlcmVuY2UgPSAodHlwZU5hbWU6IHRzLk5vZGUpOiB2b2lkID0+IHtcblx0XHRcdFx0Y29uc3QgdHlwZSA9IHRoaXMuY2hlY2tlci5nZXRUeXBlQXRMb2NhdGlvbih0eXBlTmFtZSk7XG5cdFx0XHRcdGlmICh0eXBlLmlzVHlwZVBhcmFtZXRlcigpKSB7XG5cdFx0XHRcdFx0aWYgKHR5cGUuc3ltYm9sICYmIG93blBhcmFtZXRlcnMuaGFzKHR5cGUuc3ltYm9sKSkge1xuXHRcdFx0XHRcdFx0cmV0dXJuO1xuXHRcdFx0XHRcdH1cblx0XHRcdFx0XHRyZXBsYWNlbWVudHMucHVzaCh7XG5cdFx0XHRcdFx0XHRzdGFydCA6IHR5cGVOYW1lLmdldFN0YXJ0KCksXG5cdFx0XHRcdFx0XHRlbmQgICA6IHR5cGVOYW1lLmdldEVuZCgpLFxuXHRcdFx0XHRcdFx0dGV4dCAgOiB0aGlzLnByaW50KHR5cGUsIFtdKSxcblx0XHRcdFx0XHR9KTtcblx0XHRcdFx0XHRyZXR1cm47XG5cdFx0XHRcdH1cblx0XHRcdFx0Y29uc3Qgc3ltYm9sID0gdGhpcy5yZWFsKHRoaXMuY2hlY2tlci5nZXRTeW1ib2xBdExvY2F0aW9uKHR5cGVOYW1lKSk7XG5cdFx0XHRcdGlmICghc3ltYm9sKSB7XG5cdFx0XHRcdFx0cmV0dXJuO1xuXHRcdFx0XHR9XG5cdFx0XHRcdGNvbnN0IG5hbWVkID0gdGhpcy5uYW1lT2Yoc3ltYm9sKTtcblx0XHRcdFx0aWYgKG5hbWVkKSB7XG5cdFx0XHRcdFx0aWYgKG5hbWVkLnN0YXJ0c1dpdGgoJ2ltcG9ydCgnKSkge1xuXHRcdFx0XHRcdFx0cmVwbGFjZW1lbnRzLnB1c2goe1xuXHRcdFx0XHRcdFx0XHRzdGFydCA6IHR5cGVOYW1lLmdldFN0YXJ0KCksXG5cdFx0XHRcdFx0XHRcdGVuZCAgIDogdHlwZU5hbWUuZ2V0RW5kKCksXG5cdFx0XHRcdFx0XHRcdHRleHQgIDogbmFtZWQsXG5cdFx0XHRcdFx0XHR9KTtcblx0XHRcdFx0XHR9XG5cdFx0XHRcdFx0cmV0dXJuO1xuXHRcdFx0XHR9XG5cdFx0XHRcdGNvbnN0IGxvY2FsRGVjbGFyYXRpb24gPSBzeW1ib2wuZGVjbGFyYXRpb25zPy5bIDAgXTtcblx0XHRcdFx0aWYgKCFsb2NhbERlY2xhcmF0aW9uKSB7XG5cdFx0XHRcdFx0cmV0dXJuO1xuXHRcdFx0XHR9XG5cdFx0XHRcdGlmICh0cy5pc0VudW1EZWNsYXJhdGlvbihsb2NhbERlY2xhcmF0aW9uKSB8fCB0cy5pc0VudW1NZW1iZXIobG9jYWxEZWNsYXJhdGlvbikpIHtcblx0XHRcdFx0XHR1bnN1cHBvcnRlZCA9IHRydWU7XG5cdFx0XHRcdFx0cmV0dXJuO1xuXHRcdFx0XHR9XG5cdFx0XHRcdGlmICghdHMuaXNJbnRlcmZhY2VEZWNsYXJhdGlvbihsb2NhbERlY2xhcmF0aW9uKSAmJiAhdHMuaXNDbGFzc0RlY2xhcmF0aW9uKGxvY2FsRGVjbGFyYXRpb24pICYmXG5cdFx0XHRcdFx0IXRzLmlzVHlwZUFsaWFzRGVjbGFyYXRpb24obG9jYWxEZWNsYXJhdGlvbikpIHtcblx0XHRcdFx0XHRyZXR1cm47XG5cdFx0XHRcdH1cblx0XHRcdFx0Y29uc3QgcmV1c2FibGUgPSB7IGRlY2xhcmF0aW9uIDogbG9jYWxEZWNsYXJhdGlvbiwgc3ltYm9sIH07XG5cdFx0XHRcdHJlcGxhY2VtZW50cy5wdXNoKHtcblx0XHRcdFx0XHRzdGFydCA6IHR5cGVOYW1lLmdldFN0YXJ0KCksXG5cdFx0XHRcdFx0ZW5kICAgOiB0eXBlTmFtZS5nZXRFbmQoKSxcblx0XHRcdFx0XHR0ZXh0ICA6IHRoaXMuZGVjbGFyYXRpb25OYW1lKHJldXNhYmxlKSxcblx0XHRcdFx0fSk7XG5cdFx0XHR9O1xuXHRcdFx0aWYgKHRzLmlzSW1wb3J0VHlwZU5vZGUobm9kZSkgJiYgdHMuaXNMaXRlcmFsVHlwZU5vZGUobm9kZS5hcmd1bWVudCkgJiZcblx0XHRcdFx0dHMuaXNTdHJpbmdMaXRlcmFsKG5vZGUuYXJndW1lbnQubGl0ZXJhbCkpIHtcblx0XHRcdFx0Y29uc3QgdHlwZSA9IHRoaXMuY2hlY2tlci5nZXRUeXBlQXRMb2NhdGlvbihub2RlKTtcblx0XHRcdFx0Y29uc3Qgc3ltYm9sID0gdGhpcy5yZWFsKHR5cGUuc3ltYm9sKTtcblx0XHRcdFx0Y29uc3QgbmFtZWQgPSBzeW1ib2wgPyB0aGlzLm5hbWVPZihzeW1ib2wpIDogdW5kZWZpbmVkO1xuXHRcdFx0XHRpZiAobmFtZWQpIHtcblx0XHRcdFx0XHRyZXBsYWNlbWVudHMucHVzaCh7XG5cdFx0XHRcdFx0XHRzdGFydCA6IG5vZGUuZ2V0U3RhcnQoKSxcblx0XHRcdFx0XHRcdGVuZCAgIDogbm9kZS5nZXRFbmQoKSxcblx0XHRcdFx0XHRcdHRleHQgIDogbmFtZWQsXG5cdFx0XHRcdFx0fSk7XG5cdFx0XHRcdFx0cmV0dXJuO1xuXHRcdFx0XHR9XG5cdFx0XHRcdHVuc3VwcG9ydGVkID0gdHJ1ZTtcblx0XHRcdFx0cmV0dXJuO1xuXHRcdFx0fVxuXHRcdFx0aWYgKHRzLmlzVHlwZVF1ZXJ5Tm9kZShub2RlKSkge1xuXHRcdFx0XHR1bnN1cHBvcnRlZCA9IHRydWU7XG5cdFx0XHRcdHJldHVybjtcblx0XHRcdH1cblx0XHRcdGlmICh0cy5pc1R5cGVSZWZlcmVuY2VOb2RlKG5vZGUpKSB7XG5cdFx0XHRcdHJld3JpdGVSZWZlcmVuY2Uobm9kZS50eXBlTmFtZSk7XG5cdFx0XHRcdHRzLmZvckVhY2hDaGlsZChub2RlLCB2aXNpdCk7XG5cdFx0XHRcdHJldHVybjtcblx0XHRcdH1cblx0XHRcdGlmICh0cy5pc0V4cHJlc3Npb25XaXRoVHlwZUFyZ3VtZW50cyhub2RlKSkge1xuXHRcdFx0XHRyZXdyaXRlUmVmZXJlbmNlKG5vZGUuZXhwcmVzc2lvbik7XG5cdFx0XHRcdHRzLmZvckVhY2hDaGlsZChub2RlLCB2aXNpdCk7XG5cdFx0XHRcdHJldHVybjtcblx0XHRcdH1cblx0XHRcdHRzLmZvckVhY2hDaGlsZChub2RlLCB2aXNpdCk7XG5cdFx0fTtcblx0XHR2aXNpdChyb290KTtcblx0XHRpZiAodW5zdXBwb3J0ZWQpIHtcblx0XHRcdHJldHVybiB1bmRlZmluZWQ7XG5cdFx0fVxuXHRcdHJlcGxhY2VtZW50cy5zb3J0KChhLCBiKSA9PiBiLnN0YXJ0IC0gYS5zdGFydCk7XG5cdFx0bGV0IHRleHQgPSByb290LmdldFRleHQoKTtcblx0XHRmb3IgKGNvbnN0IHJlcGxhY2VtZW50IG9mIHJlcGxhY2VtZW50cykge1xuXHRcdFx0Y29uc3Qgc3RhcnQgPSByZXBsYWNlbWVudC5zdGFydCAtIHJvb3QuZ2V0U3RhcnQoKTtcblx0XHRcdGNvbnN0IGVuZCA9IHJlcGxhY2VtZW50LmVuZCAtIHJvb3QuZ2V0U3RhcnQoKTtcblx0XHRcdHRleHQgPSB0ZXh0LnNsaWNlKDAsIHN0YXJ0KSArIHJlcGxhY2VtZW50LnRleHQgKyB0ZXh0LnNsaWNlKGVuZCk7XG5cdFx0fVxuXHRcdGlmIChkZWNsYXJhdGlvbikge1xuXHRcdFx0Y29uc3QgY2xlYW5lZCA9IHRleHQucmVwbGFjZSgvXig/Oig/OmV4cG9ydHxkZWNsYXJlfGRlZmF1bHQpXFxzKykrLywgJycpO1xuXHRcdFx0Y29uc3QgcmVzdWx0ID0gYGV4cG9ydCAke2NsZWFuZWR9YDtcblx0XHRcdHJldHVybiByZXN1bHQ7XG5cdFx0fVxuXHRcdHJldHVybiB0ZXh0O1xuXHR9XG5cblx0cHJpdmF0ZSB3cml0ZURlY2xhcmF0aW9uIChyZXVzYWJsZTogUmV1c2FibGVEZWNsYXJhdGlvbiwgZW50cnk6IEhvaXN0ZWRUeXBlKTogdm9pZCB7XG5cdFx0Y29uc3QgeyBkZWNsYXJhdGlvbiwgc3ltYm9sIH0gPSByZXVzYWJsZTtcblx0XHR0aGlzLmdlbmVyYXRpbmdEZWNsYXJhdGlvbnMuYWRkKGRlY2xhcmF0aW9uKTtcblx0XHRpZiAodHMuaXNJbnRlcmZhY2VEZWNsYXJhdGlvbihkZWNsYXJhdGlvbikgfHwgdHMuaXNUeXBlQWxpYXNEZWNsYXJhdGlvbihkZWNsYXJhdGlvbikpIHtcblx0XHRcdGNvbnN0IHJld3JpdHRlbiA9IHRoaXMucmV3cml0ZVRleHQoZGVjbGFyYXRpb24sIGRlY2xhcmF0aW9uLCBlbnRyeS5uYW1lKTtcblx0XHRcdGlmIChyZXdyaXR0ZW4gIT09IHVuZGVmaW5lZCkge1xuXHRcdFx0XHRlbnRyeS5kZWNsYXJhdGlvbiA9IHJld3JpdHRlbjtcblx0XHRcdFx0ZW50cnkudGV4dCA9ICcnO1xuXHRcdFx0XHRlbnRyeS5wYXJhbWV0ZXJzID0gW107XG5cdFx0XHRcdHRoaXMuZ2VuZXJhdGluZ0RlY2xhcmF0aW9ucy5kZWxldGUoZGVjbGFyYXRpb24pO1xuXHRcdFx0XHRyZXR1cm47XG5cdFx0XHR9XG5cdFx0fVxuXHRcdGNvbnN0IGRlY2xhcmVkID0gdGhpcy5jaGVja2VyLmdldERlY2xhcmVkVHlwZU9mU3ltYm9sKHN5bWJvbCk7XG5cdFx0Y29uc3QgdHlwZVBhcmFtZXRlcnMgPSB0aGlzLmRlY2xhcmF0aW9uVHlwZVBhcmFtZXRlcnMoZGVjbGFyYXRpb24pO1xuXHRcdHRoaXMuc2lnbmF0dXJlUGFyYW1ldGVycy5wdXNoKHR5cGVQYXJhbWV0ZXJzKTtcblx0XHR0cnkge1xuXHRcdFx0ZW50cnkucGFyYW1ldGVycyA9IChkZWNsYXJhdGlvbi50eXBlUGFyYW1ldGVycyA/PyBbXSkubWFwKHBhcmFtZXRlciA9PiB7XG5cdFx0XHRcdGxldCB7IHRleHQgfSA9IHBhcmFtZXRlci5uYW1lO1xuXHRcdFx0XHRpZiAocGFyYW1ldGVyLmNvbnN0cmFpbnQpIHtcblx0XHRcdFx0XHRjb25zdCBjb25zdHJhaW50ID0gdGhpcy5jaGVja2VyLmdldFR5cGVGcm9tVHlwZU5vZGUocGFyYW1ldGVyLmNvbnN0cmFpbnQpO1xuXHRcdFx0XHRcdHRleHQgKz0gYCBleHRlbmRzICR7dGhpcy5wcmludChjb25zdHJhaW50LCBbXSl9YDtcblx0XHRcdFx0fVxuXHRcdFx0XHRpZiAocGFyYW1ldGVyLmRlZmF1bHQpIHtcblx0XHRcdFx0XHRjb25zdCBmYWxsYmFjayA9IHRoaXMuY2hlY2tlci5nZXRUeXBlRnJvbVR5cGVOb2RlKHBhcmFtZXRlci5kZWZhdWx0KTtcblx0XHRcdFx0XHR0ZXh0ICs9IGAgPSAke3RoaXMucHJpbnQoZmFsbGJhY2ssIFtdKX1gO1xuXHRcdFx0XHR9XG5cdFx0XHRcdHJldHVybiB0ZXh0O1xuXHRcdFx0fSk7XG5cdFx0XHRlbnRyeS50ZXh0ID0gdGhpcy5wcmludElubmVyKGRlY2xhcmVkLCBbXSk7XG5cdFx0XHRpZiAodHMuaXNDbGFzc0RlY2xhcmF0aW9uKGRlY2xhcmF0aW9uKSkge1xuXHRcdFx0XHRjb25zdCBwYXJhbWV0ZXJzID0gZW50cnkucGFyYW1ldGVycy5sZW5ndGggPiAwID8gYDwke2VudHJ5LnBhcmFtZXRlcnMuam9pbignLCAnKX0+YCA6ICcnO1xuXHRcdFx0XHRlbnRyeS5kZWNsYXJhdGlvbiA9IGBleHBvcnQgaW50ZXJmYWNlICR7ZW50cnkubmFtZX0ke3BhcmFtZXRlcnN9ICR7ZW50cnkudGV4dH1gO1xuXHRcdFx0fVxuXHRcdH0gZmluYWxseSB7XG5cdFx0XHR0aGlzLnNpZ25hdHVyZVBhcmFtZXRlcnMucG9wKCk7XG5cdFx0XHR0aGlzLmdlbmVyYXRpbmdEZWNsYXJhdGlvbnMuZGVsZXRlKGRlY2xhcmF0aW9uKTtcblx0XHR9XG5cdH1cblxuXHRwcml2YXRlIGRlY2xhcmF0aW9uTmFtZSAocmV1c2FibGU6IFJldXNhYmxlRGVjbGFyYXRpb24pOiBzdHJpbmcge1xuXHRcdGNvbnN0IHsgZGVjbGFyYXRpb24sIHN5bWJvbCB9ID0gcmV1c2FibGU7XG5cdFx0bGV0IGVudHJ5ID0gdGhpcy5kZWNsYXJhdGlvbnMuZ2V0KGRlY2xhcmF0aW9uKTtcblx0XHRpZiAoIWVudHJ5KSB7XG5cdFx0XHRjb25zdCBleGlzdGluZyA9IEFycmF5LmZyb20odGhpcy5kZWNsYXJhdGlvbnMudmFsdWVzKCkpLmZpbmQoY2FuZGlkYXRlID0+IGNhbmRpZGF0ZS5zeW1ib2wgPT09IHN5bWJvbCk7XG5cdFx0XHRlbnRyeSA9IHsgbmFtZSA6IGV4aXN0aW5nPy5uYW1lID8/IHRoaXMuYWxsb2NhdGVMb2NhbE5hbWUoKSwgc3ltYm9sIH07XG5cdFx0XHR0aGlzLmRlY2xhcmF0aW9ucy5zZXQoZGVjbGFyYXRpb24sIGVudHJ5KTtcblx0XHR9XG5cdFx0aWYgKGVudHJ5LnRleHQgPT09IHVuZGVmaW5lZCAmJiBlbnRyeS5kZWNsYXJhdGlvbiA9PT0gdW5kZWZpbmVkICYmXG5cdFx0XHQhdGhpcy5nZW5lcmF0aW5nRGVjbGFyYXRpb25zLmhhcyhkZWNsYXJhdGlvbikpIHtcblx0XHRcdHRoaXMud3JpdGVEZWNsYXJhdGlvbihyZXVzYWJsZSwgZW50cnkpO1xuXHRcdH1cblx0XHRmb3IgKGNvbnN0IG1lcmdlZCBvZiBzeW1ib2wuZGVjbGFyYXRpb25zID8/IFtdKSB7XG5cdFx0XHRpZiAobWVyZ2VkID09PSBkZWNsYXJhdGlvbiB8fCAhdHMuaXNJbnRlcmZhY2VEZWNsYXJhdGlvbihtZXJnZWQpKSB7XG5cdFx0XHRcdGNvbnRpbnVlO1xuXHRcdFx0fVxuXHRcdFx0bGV0IG1lcmdlZEVudHJ5ID0gdGhpcy5kZWNsYXJhdGlvbnMuZ2V0KG1lcmdlZCk7XG5cdFx0XHRpZiAoIW1lcmdlZEVudHJ5KSB7XG5cdFx0XHRcdG1lcmdlZEVudHJ5ID0geyBuYW1lIDogZW50cnkubmFtZSwgc3ltYm9sIH07XG5cdFx0XHRcdHRoaXMuZGVjbGFyYXRpb25zLnNldChtZXJnZWQsIG1lcmdlZEVudHJ5KTtcblx0XHRcdH1cblx0XHRcdGlmIChtZXJnZWRFbnRyeS50ZXh0ID09PSB1bmRlZmluZWQgJiYgbWVyZ2VkRW50cnkuZGVjbGFyYXRpb24gPT09IHVuZGVmaW5lZCAmJlxuXHRcdFx0XHQhdGhpcy5nZW5lcmF0aW5nRGVjbGFyYXRpb25zLmhhcyhtZXJnZWQpKSB7XG5cdFx0XHRcdHRoaXMud3JpdGVEZWNsYXJhdGlvbih7IGRlY2xhcmF0aW9uIDogbWVyZ2VkLCBzeW1ib2wgfSwgbWVyZ2VkRW50cnkpO1xuXHRcdFx0fVxuXHRcdH1cblx0XHRjb25zdCByZXN1bHQgPSBlbnRyeS5uYW1lO1xuXHRcdHJldHVybiByZXN1bHQ7XG5cdH1cblxuXHRwcml2YXRlIGRlY2xhcmF0aW9uVXNlIChyZXVzYWJsZTogUmV1c2FibGVEZWNsYXJhdGlvbiwgdHlwZTogdHMuVHlwZSk6IHN0cmluZyB7XG5cdFx0Y29uc3QgbmFtZSA9IHRoaXMuZGVjbGFyYXRpb25OYW1lKHJldXNhYmxlKTtcblx0XHRjb25zdCBhcmdzID0gdGhpcy5kZWNsYXJhdGlvbkFyZ3VtZW50cyhyZXVzYWJsZSwgdHlwZSk7XG5cdFx0Y29uc3QgcmVzdWx0ID0gYCR7bmFtZX0ke2FyZ3N9YDtcblx0XHRyZXR1cm4gcmVzdWx0O1xuXHR9XG5cblx0cHJpdmF0ZSBleHBhbnNpb25Vbmtub3duICgpOiBzdHJpbmcge1xuXHRcdGNvbnN0IGtleSA9IGAke3RoaXMuY3VycmVudFR5cGVOYW1lfS4ke3RoaXMuY3VycmVudEZpZWxkfWA7XG5cdFx0aWYgKCF0aGlzLndhcm5lZEV4cGFuc2lvbnMuaGFzKGtleSkpIHtcblx0XHRcdHRoaXMud2FybmVkRXhwYW5zaW9ucy5hZGQoa2V5KTtcblx0XHRcdGNvbnN0IG1lc3NhZ2UgPSBgRXhwYW5zaW9uIGxpbWl0IHJlYWNoZWQgd2hpbGUgd3JpdGluZyBmaWVsZCAnJHt0aGlzLmN1cnJlbnRGaWVsZH0nIGAgK1xuXHRcdFx0XHRgb2YgdHlwZSAnJHt0aGlzLmN1cnJlbnRUeXBlTmFtZX0nOyB3cm90ZSB1bmtub3duYDtcblx0XHRcdHRoaXMud2FybmluZ3MucHVzaChtZXNzYWdlKTtcblx0XHR9XG5cdFx0cmV0dXJuICd1bmtub3duJztcblx0fVxuXG5cdHByaXZhdGUgcHJpbnQgKHR5cGU6IHRzLlR5cGUsIHN0YWNrOiB0cy5UeXBlW10pOiBzdHJpbmcge1xuXHRcdGNvbnN0IHJldXNhYmxlID0gdGhpcy5yZXVzYWJsZURlY2xhcmF0aW9uKHR5cGUpO1xuXHRcdGlmIChyZXVzYWJsZSkge1xuXHRcdFx0Y29uc3QgdXNlUmVzdWx0ID0gdGhpcy5kZWNsYXJhdGlvblVzZShyZXVzYWJsZSwgdHlwZSk7XG5cdFx0XHRyZXR1cm4gdXNlUmVzdWx0O1xuXHRcdH1cblx0XHRjb25zdCBleHBhbmRpbmcgPSAhc3RhY2suaW5jbHVkZXModHlwZSkgJiYgKHR5cGUuYWxpYXNTeW1ib2wgfHwgaXNUeXBlUmVmZXJlbmNlKHR5cGUpKSAmJlxuXHRcdFx0KCF0eXBlLnN5bWJvbCB8fCAhdGhpcy5uYW1lT2YodHlwZS5zeW1ib2wpKTtcblx0XHRpZiAoZXhwYW5kaW5nKSB7XG5cdFx0XHRpZiAodGhpcy5leHBhbnNpb25Xb3JrID49IDUwMCkge1xuXHRcdFx0XHRjb25zdCBsaW1pdFJlc3VsdCA9IHRoaXMuZXhwYW5zaW9uVW5rbm93bigpO1xuXHRcdFx0XHRyZXR1cm4gbGltaXRSZXN1bHQ7XG5cdFx0XHR9XG5cdFx0XHR0aGlzLmV4cGFuc2lvbldvcmsgKz0gMTtcblx0XHR9XG5cdFx0Y29uc3QgdGV4dCA9IHRoaXMucHJpbnRJbm5lcih0eXBlLCBzdGFjayk7XG5cdFx0Y29uc3QgY2xvc2VkID0gdGhpcy5ob2lzdC5nZXQodHlwZSk7XG5cdFx0aWYgKGNsb3NlZD8udGV4dCAhPT0gdW5kZWZpbmVkKSB7XG5cdFx0XHRyZXR1cm4gY2xvc2VkLm5hbWU7XG5cdFx0fVxuXHRcdGNvbnN0IHByaW50UmVzdWx0ID0gdGhpcy5jbG9zZSh0eXBlLCB0ZXh0KTtcblx0XHRyZXR1cm4gcHJpbnRSZXN1bHQ7XG5cdH1cblxuXHRwcml2YXRlIHByaW50SW5uZXIgKHR5cGU6IHRzLlR5cGUsIHN0YWNrOiB0cy5UeXBlW10pOiBzdHJpbmcge1xuXHRcdGNvbnN0IGZsYWdzID0gdHMuVHlwZUZsYWdzO1xuXHRcdGNvbnN0IGFyZ3MgPSAobGlzdDogcmVhZG9ubHkgdHMuVHlwZVtdIHwgdW5kZWZpbmVkKTogc3RyaW5nID0+IHtcblx0XHRcdGNvbnN0IHJlc3VsdCA9IGxpc3QgJiYgbGlzdC5sZW5ndGggPiAwID8gYDwke2xpc3QubWFwKGl0ZW0gPT4gdGhpcy5wcmludChpdGVtLCBzdGFjaykpLmpvaW4oJywgJyl9PmAgOiAnJztcblx0XHRcdHJldHVybiByZXN1bHQ7XG5cdFx0fTtcblx0XHRpZiAodHlwZS5hbGlhc1N5bWJvbCkge1xuXHRcdFx0Y29uc3QgbmFtZSA9IHRoaXMubmFtZU9mKHR5cGUuYWxpYXNTeW1ib2wpO1xuXHRcdFx0aWYgKG5hbWUpIHtcblx0XHRcdFx0cmV0dXJuIG5hbWUgKyBhcmdzKHR5cGUuYWxpYXNUeXBlQXJndW1lbnRzKTtcblx0XHRcdH1cblx0XHR9XG5cdFx0aWYgKHR5cGUuZmxhZ3MgJiBmbGFncy5FbnVtTGlrZSAmJiB0eXBlLnN5bWJvbCkge1xuXHRcdFx0Y29uc3Qgb3duID0gdGhpcy5uYW1lT2YodHlwZS5zeW1ib2wpO1xuXHRcdFx0aWYgKG93bikge1xuXHRcdFx0XHRyZXR1cm4gb3duO1xuXHRcdFx0fVxuXHRcdFx0aWYgKHR5cGUuaXNVbmlvbigpKSB7XG5cdFx0XHRcdGNvbnN0IHJlc3VsdCA9IHR5cGUudHlwZXMubWFwKGl0ZW0gPT4gdGhpcy5wcmludChpdGVtLCBzdGFjaykpLmpvaW4oJyB8ICcpO1xuXHRcdFx0XHRyZXR1cm4gcmVzdWx0O1xuXHRcdFx0fVxuXHRcdFx0aWYgKHR5cGUuaXNTdHJpbmdMaXRlcmFsKCkpIHtcblx0XHRcdFx0cmV0dXJuIEpTT04uc3RyaW5naWZ5KHR5cGUudmFsdWUpO1xuXHRcdFx0fVxuXHRcdFx0aWYgKHR5cGUuaXNOdW1iZXJMaXRlcmFsKCkpIHtcblx0XHRcdFx0cmV0dXJuIFN0cmluZyh0eXBlLnZhbHVlKTtcblx0XHRcdH1cblx0XHR9XG5cdFx0aWYgKHR5cGUuZmxhZ3MgJiAoZmxhZ3MuQW55IHwgZmxhZ3MuVW5rbm93biB8IGZsYWdzLk5ldmVyIHwgZmxhZ3MuVm9pZCB8IGZsYWdzLlVuZGVmaW5lZCB8XG5cdFx0XHRmbGFncy5OdWxsIHwgZmxhZ3MuU3RyaW5nTGlrZSB8IGZsYWdzLk51bWJlckxpa2UgfCBmbGFncy5Cb29sZWFuTGlrZSB8IGZsYWdzLkJpZ0ludExpa2UgfFxuXHRcdFx0ZmxhZ3MuTm9uUHJpbWl0aXZlIHwgZmxhZ3MuRVNTeW1ib2wpKSB7XG5cdFx0XHRjb25zdCByZXN1bHQgPSB0aGlzLmNoZWNrZXIudHlwZVRvU3RyaW5nKHR5cGUsIHVuZGVmaW5lZCwgdHMuVHlwZUZvcm1hdEZsYWdzLk5vVHJ1bmNhdGlvbik7XG5cdFx0XHRyZXR1cm4gcmVzdWx0O1xuXHRcdH1cblx0XHRpZiAodHlwZS5mbGFncyAmIGZsYWdzLlR5cGVQYXJhbWV0ZXIpIHtcblx0XHRcdGNvbnN0IG93blBhcmFtZXRlciA9IHRoaXMuc2lnbmF0dXJlUGFyYW1ldGVycy5zb21lKHBhcmFtZXRlcnMgPT5cblx0XHRcdFx0cGFyYW1ldGVycy5zb21lKHBhcmFtZXRlciA9PiBwYXJhbWV0ZXIgPT09IHR5cGUpKTtcblx0XHRcdGlmIChvd25QYXJhbWV0ZXIpIHtcblx0XHRcdFx0Y29uc3QgcmVzdWx0ID0gdGhpcy5jaGVja2VyLnR5cGVUb1N0cmluZyh0eXBlLCB1bmRlZmluZWQsIHRzLlR5cGVGb3JtYXRGbGFncy5Ob1RydW5jYXRpb24pO1xuXHRcdFx0XHRyZXR1cm4gcmVzdWx0O1xuXHRcdFx0fVxuXHRcdFx0Y29uc3QgY29uc3RyYWludCA9IHRoaXMuY2hlY2tlci5nZXRCYXNlQ29uc3RyYWludE9mVHlwZSh0eXBlKTtcblx0XHRcdGlmIChjb25zdHJhaW50ICYmIGNvbnN0cmFpbnQgIT09IHR5cGUpIHtcblx0XHRcdFx0cmV0dXJuIHRoaXMucHJpbnQoY29uc3RyYWludCwgc3RhY2spO1xuXHRcdFx0fVxuXHRcdFx0cmV0dXJuICd1bmtub3duJztcblx0XHR9XG5cdFx0Ly8gRXhhY3QgcmVjdXJzaW9uIGlzIGhvaXN0ZWQuIE9ubHkgcmVwZWF0ZWQgZXhwYW5zaW9uIG9mIHRoZSBzYW1lXG5cdFx0Ly8gZ2VuZXJpYyBzeW1ib2wgaXMgY2FwcGVkOyBvcmRpbmFyeSBkZWVwIG5lc3RpbmcgaXMgbm90IHRydW5jYXRlZC5cblx0XHRpZiAoc3RhY2suaW5jbHVkZXModHlwZSkpIHtcblx0XHRcdHJldHVybiB0aGlzLmhvaXN0ZWQodHlwZSk7XG5cdFx0fVxuXHRcdGNvbnN0IGV4cGFuc2lvblN5bWJvbCA9IHR5cGUuYWxpYXNTeW1ib2wgPz8gKGlzVHlwZVJlZmVyZW5jZSh0eXBlKSA/IHR5cGUuc3ltYm9sIDogdW5kZWZpbmVkKTtcblx0XHRpZiAoZXhwYW5zaW9uU3ltYm9sKSB7XG5cdFx0XHRjb25zdCBleHBhbnNpb25zID0gc3RhY2suZmlsdGVyKGl0ZW0gPT4ge1xuXHRcdFx0XHRjb25zdCBpdGVtU3ltYm9sID0gaXRlbS5hbGlhc1N5bWJvbCA/PyAoaXNUeXBlUmVmZXJlbmNlKGl0ZW0pID8gaXRlbS5zeW1ib2wgOiB1bmRlZmluZWQpO1xuXHRcdFx0XHRyZXR1cm4gaXRlbVN5bWJvbCA9PT0gZXhwYW5zaW9uU3ltYm9sO1xuXHRcdFx0fSkubGVuZ3RoO1xuXHRcdFx0aWYgKGV4cGFuc2lvbnMgPiAxMikge1xuXHRcdFx0XHRjb25zdCByZXN1bHQgPSB0aGlzLmV4cGFuc2lvblVua25vd24oKTtcblx0XHRcdFx0cmV0dXJuIHJlc3VsdDtcblx0XHRcdH1cblx0XHR9XG5cdFx0aWYgKHR5cGUuaXNVbmlvbigpKSB7XG5cdFx0XHRjb25zdCB1bmlvbklubmVyID0gWyAuLi5zdGFjaywgdHlwZSBdO1xuXHRcdFx0Y29uc3QgcmVzdWx0ID0gWyAuLi5uZXcgU2V0KHR5cGUudHlwZXMubWFwKGl0ZW0gPT4ge1xuXHRcdFx0XHRjb25zdCBwcmludGVkID0gdGhpcy5wcmludChpdGVtLCB1bmlvbklubmVyKTtcblx0XHRcdFx0cmV0dXJuIC89PnxebmV3IC8udGVzdChwcmludGVkKSA/IGAoJHtwcmludGVkfSlgIDogcHJpbnRlZDtcblx0XHRcdH0pKSBdLmpvaW4oJyB8ICcpLnJlcGxhY2UoL1xcYihmYWxzZSBcXHwgdHJ1ZXx0cnVlIFxcfCBmYWxzZSlcXGIvLCAnYm9vbGVhbicpO1xuXHRcdFx0cmV0dXJuIHRoaXMuY2xvc2UodHlwZSwgcmVzdWx0KTtcblx0XHR9XG5cdFx0aWYgKHR5cGUuaXNJbnRlcnNlY3Rpb24oKSkge1xuXHRcdFx0Y29uc3QgcmVzdWx0ID0gdHlwZS50eXBlcy5tYXAoaXRlbSA9PiB7XG5cdFx0XHRcdGNvbnN0IHByaW50ZWQgPSB0aGlzLnByaW50KGl0ZW0sIHN0YWNrKTtcblx0XHRcdFx0cmV0dXJuIC89PnxcXHwvLnRlc3QocHJpbnRlZCkgPyBgKCR7cHJpbnRlZH0pYCA6IHByaW50ZWQ7XG5cdFx0XHR9KS5qb2luKCcgJiAnKTtcblx0XHRcdHJldHVybiByZXN1bHQ7XG5cdFx0fVxuXHRcdGlmIChpc1R1cGxlVHlwZSh0aGlzLmNoZWNrZXIsIHR5cGUpKSB7XG5cdFx0XHRyZXR1cm4gdGhpcy50dXBsZSh0eXBlLCBzdGFjayk7XG5cdFx0fVxuXHRcdGlmICh0aGlzLmNoZWNrZXIuaXNBcnJheVR5cGUodHlwZSkgJiYgaXNUeXBlUmVmZXJlbmNlKHR5cGUpKSB7XG5cdFx0XHRjb25zdCBbIGVsZW1lbnQgXSA9IHRoaXMuY2hlY2tlci5nZXRUeXBlQXJndW1lbnRzKHR5cGUpO1xuXHRcdFx0Y29uc3QgcHJpbnRlZCA9IHRoaXMucHJpbnQoZWxlbWVudCwgc3RhY2spO1xuXHRcdFx0Y29uc3QgZWxlbWVudFR5cGUgPSAvPT58XFx8Ly50ZXN0KHByaW50ZWQpID8gYCgke3ByaW50ZWR9KWAgOiBwcmludGVkO1xuXHRcdFx0Y29uc3QgYXJyYXlOYW1lID0gL15yZWFkb25seXxeUmVhZG9ubHkvLnRlc3QodHlwZS5zeW1ib2wubmFtZSkgPyAncmVhZG9ubHkgJyA6ICcnO1xuXHRcdFx0Y29uc3QgcmVzdWx0ID0gYCR7YXJyYXlOYW1lfSR7ZWxlbWVudFR5cGV9W11gO1xuXHRcdFx0cmV0dXJuIHJlc3VsdDtcblx0XHR9XG5cdFx0aWYgKHR5cGUuc3ltYm9sICYmICEodHlwZS5zeW1ib2wuZmxhZ3MgJiAodHMuU3ltYm9sRmxhZ3MuVHlwZUxpdGVyYWwgfCB0cy5TeW1ib2xGbGFncy5PYmplY3RMaXRlcmFsIHxcblx0XHRcdHRzLlN5bWJvbEZsYWdzLkZ1bmN0aW9uIHwgdHMuU3ltYm9sRmxhZ3MuTWV0aG9kKSkpIHtcblx0XHRcdGNvbnN0IG5hbWUgPSB0aGlzLm5hbWVPZih0eXBlLnN5bWJvbCk7XG5cdFx0XHRjb25zdCBpc1ZhbHVlID0gdHlwZS5zeW1ib2wuZmxhZ3MgJiB0cy5TeW1ib2xGbGFncy5DbGFzcyAmJiAhdHlwZS5pc0NsYXNzT3JJbnRlcmZhY2UoKSAmJlxuXHRcdFx0XHQoIWlzT2JqZWN0VHlwZSh0eXBlKSB8fCAhKHR5cGUub2JqZWN0RmxhZ3MgJiB0cy5PYmplY3RGbGFncy5SZWZlcmVuY2UpKTtcblx0XHRcdGlmIChuYW1lICYmICFpc1ZhbHVlKSB7XG5cdFx0XHRcdGNvbnN0IHJlZmVyZW5jZSA9IGlzVHlwZVJlZmVyZW5jZSh0eXBlKSA/IHR5cGUgOiB1bmRlZmluZWQ7XG5cdFx0XHRcdGNvbnN0IHRhcmdldCA9IHJlZmVyZW5jZT8udGFyZ2V0O1xuXHRcdFx0XHRjb25zdCBsaXN0ID0gcmVmZXJlbmNlXG5cdFx0XHRcdFx0PyBbIC4uLnRoaXMuY2hlY2tlci5nZXRUeXBlQXJndW1lbnRzKHJlZmVyZW5jZSkgXS5zbGljZSgwLCAodGFyZ2V0Py50eXBlUGFyYW1ldGVycyB8fCBbXSkubGVuZ3RoKVxuXHRcdFx0XHRcdDogW107XG5cdFx0XHRcdGNvbnN0IHBhcmFtZXRlcnMgPSB0YXJnZXQ/LnR5cGVQYXJhbWV0ZXJzID8/IFtdO1xuXHRcdFx0XHR3aGlsZSAobGlzdC5sZW5ndGggPiAwKSB7XG5cdFx0XHRcdFx0Y29uc3QgZmFsbGJhY2sgPSB0aGlzLmNoZWNrZXIuZ2V0RGVmYXVsdEZyb21UeXBlUGFyYW1ldGVyKHBhcmFtZXRlcnNbIGxpc3QubGVuZ3RoIC0gMSBdKTtcblx0XHRcdFx0XHRpZiAoIWZhbGxiYWNrIHx8IGZhbGxiYWNrICE9PSBsaXN0WyBsaXN0Lmxlbmd0aCAtIDEgXSkge1xuXHRcdFx0XHRcdFx0YnJlYWs7XG5cdFx0XHRcdFx0fVxuXHRcdFx0XHRcdGxpc3QucG9wKCk7XG5cdFx0XHRcdH1cblx0XHRcdFx0cmV0dXJuIG5hbWUgKyBhcmdzKGxpc3QpO1xuXHRcdFx0fVxuXHRcdFx0aWYgKG5hbWUgJiYgaXNWYWx1ZSkge1xuXHRcdFx0XHRyZXR1cm4gbmFtZS5yZXBsYWNlKC9eaW1wb3J0LywgJ3R5cGVvZiBpbXBvcnQnKTtcblx0XHRcdH1cblx0XHR9XG5cdFx0Y29uc3Qgc2hhcGVJbm5lciA9IFsgLi4uc3RhY2ssIHR5cGUgXTtcblx0XHRyZXR1cm4gdGhpcy5jbG9zZSh0eXBlLCB0aGlzLnNoYXBlKHR5cGUsIHNoYXBlSW5uZXIpKTtcblx0fVxuXG5cdHByaXZhdGUgaG9pc3RlZCAodHlwZTogdHMuVHlwZSk6IHN0cmluZyB7XG5cdFx0aWYgKCF0aGlzLmhvaXN0Lmhhcyh0eXBlKSkge1xuXHRcdFx0dGhpcy5ob2lzdC5zZXQodHlwZSwgeyBuYW1lIDogdGhpcy5hbGxvY2F0ZUxvY2FsTmFtZSgpLCBwYXJhbWV0ZXJzIDogW10gfSk7XG5cdFx0fVxuXHRcdGNvbnN0IHJlc3VsdCA9IHRoaXMuaG9pc3QuZ2V0KHR5cGUpIS5uYW1lO1xuXHRcdHJldHVybiByZXN1bHQ7XG5cdH1cblxuXHRwcml2YXRlIGNsb3NlICh0eXBlOiB0cy5UeXBlLCB0ZXh0OiBzdHJpbmcpOiBzdHJpbmcge1xuXHRcdGNvbnN0IGhvaXN0ZWQgPSB0aGlzLmhvaXN0LmdldCh0eXBlKTtcblx0XHRpZiAoIWhvaXN0ZWQpIHtcblx0XHRcdHJldHVybiB0ZXh0O1xuXHRcdH1cblx0XHRob2lzdGVkLnRleHQgPSB0ZXh0O1xuXHRcdHJldHVybiBob2lzdGVkLm5hbWU7XG5cdH1cblxuXHRwcml2YXRlIHN0cmlwVW5kZWZpbmVkICh0eXBlOiB0cy5UeXBlKTogdHMuVHlwZSB7XG5cdFx0aWYgKCF0eXBlLmlzVW5pb24oKSkge1xuXHRcdFx0cmV0dXJuIHR5cGU7XG5cdFx0fVxuXHRcdGNvbnN0IHJlc3QgPSB0eXBlLnR5cGVzLmZpbHRlcihpdGVtID0+ICEoaXRlbS5mbGFncyAmIHRzLlR5cGVGbGFncy5VbmRlZmluZWQpKTtcblx0XHRpZiAocmVzdC5sZW5ndGggPT09IHR5cGUudHlwZXMubGVuZ3RoKSB7XG5cdFx0XHRyZXR1cm4gdHlwZTtcblx0XHR9XG5cdFx0Y29uc3Qgbm9uTnVsbGFibGUgPSB0aGlzLmNoZWNrZXIuZ2V0Tm9uTnVsbGFibGVUeXBlKHR5cGUpO1xuXHRcdGNvbnN0IGhhc051bGwgPSB0eXBlLnR5cGVzLnNvbWUoaXRlbSA9PiBpdGVtLmZsYWdzICYgdHMuVHlwZUZsYWdzLk51bGwpO1xuXHRcdHJldHVybiBoYXNOdWxsID8gdHlwZSA6IG5vbk51bGxhYmxlO1xuXHR9XG5cblx0cHJpdmF0ZSB0dXBsZSAodHlwZTogdHMuVHVwbGVUeXBlLCBzdGFjazogdHMuVHlwZVtdKTogc3RyaW5nIHtcblx0XHRjb25zdCB7IHRhcmdldCB9ID0gdHlwZTtcblx0XHRpZiAoIWlzVHVwbGVUYXJnZXQodGFyZ2V0KSkge1xuXHRcdFx0cmV0dXJuICd1bmtub3duJztcblx0XHR9XG5cdFx0Y29uc3Qge1xuXHRcdFx0ZWxlbWVudEZsYWdzLFxuXHRcdFx0bGFiZWxlZEVsZW1lbnREZWNsYXJhdGlvbnMgOiBsYWJlbGVkLFxuXHRcdFx0cmVhZG9ubHksXG5cdFx0fSA9IHRhcmdldDtcblx0XHRjb25zdCBpdGVtcyA9IHRoaXMuY2hlY2tlci5nZXRUeXBlQXJndW1lbnRzKHR5cGUpLm1hcCgoZWxlbWVudCwgaW5kZXgpID0+IHtcblx0XHRcdGNvbnN0IGZsYWcgPSBlbGVtZW50RmxhZ3NbIGluZGV4IF0gPz8gdHMuRWxlbWVudEZsYWdzLlJlcXVpcmVkO1xuXHRcdFx0Y29uc3QgbGFiZWwgPSBsYWJlbGVkPy5bIGluZGV4IF0/Lm5hbWU/LmdldFRleHQoKSA/PyAnJztcblx0XHRcdGNvbnN0IHByaW50ZWQgPSB0aGlzLnByaW50KGZsYWcgJiB0cy5FbGVtZW50RmxhZ3MuT3B0aW9uYWxcblx0XHRcdFx0PyB0aGlzLmNoZWNrZXIuZ2V0Tm9uTnVsbGFibGVUeXBlKGVsZW1lbnQpID09PSBlbGVtZW50ID8gZWxlbWVudCA6IHRoaXMuc3RyaXBVbmRlZmluZWQoZWxlbWVudClcblx0XHRcdFx0OiBlbGVtZW50LCBzdGFjayk7XG5cdFx0XHRpZiAoZmxhZyAmIHRzLkVsZW1lbnRGbGFncy5SZXN0KSB7XG5cdFx0XHRcdHJldHVybiBgLi4uJHtsYWJlbCA/IGAke2xhYmVsfTogYCA6ICcnfUFycmF5PCR7cHJpbnRlZH0+YDtcblx0XHRcdH1cblx0XHRcdGlmIChmbGFnICYgdHMuRWxlbWVudEZsYWdzLlZhcmlhZGljKSB7XG5cdFx0XHRcdHJldHVybiBgLi4uJHtsYWJlbCA/IGAke2xhYmVsfTogYCA6ICcnfSR7cHJpbnRlZH1gO1xuXHRcdFx0fVxuXHRcdFx0Y29uc3Qgb3B0aW9uYWwgPSBmbGFnICYgdHMuRWxlbWVudEZsYWdzLk9wdGlvbmFsO1xuXHRcdFx0aWYgKGxhYmVsKSB7XG5cdFx0XHRcdHJldHVybiBgJHtsYWJlbH0ke29wdGlvbmFsID8gJz8nIDogJyd9OiAke3ByaW50ZWR9YDtcblx0XHRcdH1cblx0XHRcdHJldHVybiBvcHRpb25hbCA/IGAoJHtwcmludGVkfSk/YCA6IHByaW50ZWQ7XG5cdFx0fSk7XG5cdFx0Y29uc3QgcmVzdWx0ID0gYCR7cmVhZG9ubHkgPyAncmVhZG9ubHkgJyA6ICcnfVske2l0ZW1zLmpvaW4oJywgJyl9XWA7XG5cdFx0cmV0dXJuIHJlc3VsdDtcblx0fVxuXG5cdHByaXZhdGUgcGFyYW1zIChcblx0XHRzaWduYXR1cmU6IHRzLlNpZ25hdHVyZSxcblx0XHRzdGFjazogdHMuVHlwZVtdLFxuXHRcdGhhbmRsZXJBcmd1bWVudHMgPSBmYWxzZSxcblx0XHR1bmtub3duVW53cml0dGVuID0gZmFsc2Vcblx0KTogQ29uc3RydWN0b3JQYXJhbUluZm9bXSB7XG5cdFx0Y29uc3QgcmVzdWx0ID0gc2lnbmF0dXJlLmdldFBhcmFtZXRlcnMoKS5tYXAocGFyYW1ldGVyID0+IHtcblx0XHRcdGNvbnN0IGRlY2xhcmF0aW9uID0gcGFyYW1ldGVyLnZhbHVlRGVjbGFyYXRpb247XG5cdFx0XHRjb25zdCB0eXBlID0gdGhpcy5jaGVja2VyLmdldFR5cGVPZlN5bWJvbChwYXJhbWV0ZXIpO1xuXHRcdFx0Y29uc3QgcmVzdCA9IGRlY2xhcmF0aW9uICYmIHRzLmlzUGFyYW1ldGVyKGRlY2xhcmF0aW9uKSAmJiBkZWNsYXJhdGlvbi5kb3REb3REb3RUb2tlbiAhPT0gdW5kZWZpbmVkO1xuXHRcdFx0Y29uc3Qgb3B0aW9uYWwgPSBkZWNsYXJhdGlvbiAmJiB0cy5pc1BhcmFtZXRlcihkZWNsYXJhdGlvbikgJiZcblx0XHRcdFx0dGhpcy5jaGVja2VyLmlzT3B0aW9uYWxQYXJhbWV0ZXIoZGVjbGFyYXRpb24pO1xuXHRcdFx0Y29uc3QgdHlwZVRleHQgPSB0aGlzLmNoZWNrZXIudHlwZVRvU3RyaW5nKHR5cGUpO1xuXHRcdFx0Y29uc3QgdW53cml0dGVuID0gZGVjbGFyYXRpb24gJiYgdHMuaXNQYXJhbWV0ZXIoZGVjbGFyYXRpb24pICYmIGRlY2xhcmF0aW9uLnR5cGUgPT09IHVuZGVmaW5lZCAmJlxuXHRcdFx0XHR0cy5pc0lkZW50aWZpZXIoZGVjbGFyYXRpb24ubmFtZSk7XG5cdFx0XHRsZXQgcHJpbnRlZDogc3RyaW5nO1xuXHRcdFx0aWYgKHVud3JpdHRlbiAmJiB1bmtub3duVW53cml0dGVuKSB7XG5cdFx0XHRcdHByaW50ZWQgPSByZXN0ID8gJ3Vua25vd25bXScgOiAndW5rbm93bic7XG5cdFx0XHR9IGVsc2UgaWYgKGhhbmRsZXJBcmd1bWVudHMgJiYgcmVzdCAmJiB0eXBlVGV4dCA9PT0gJ2FueVtdJykge1xuXHRcdFx0XHRwcmludGVkID0gJ3Vua25vd25bXSc7XG5cdFx0XHR9IGVsc2UgaWYgKGhhbmRsZXJBcmd1bWVudHMgJiYgdHlwZS5mbGFncyAmIHRzLlR5cGVGbGFncy5BbnkpIHtcblx0XHRcdFx0cHJpbnRlZCA9ICd1bmtub3duJztcblx0XHRcdH0gZWxzZSB7XG5cdFx0XHRcdHByaW50ZWQgPSB0aGlzLnByaW50KG9wdGlvbmFsICYmICFyZXN0ID8gdGhpcy5zdHJpcFVuZGVmaW5lZCh0eXBlKSA6IHR5cGUsIHN0YWNrKTtcblx0XHRcdH1cblx0XHRcdGNvbnN0IGluZm86IENvbnN0cnVjdG9yUGFyYW1JbmZvID0ge1xuXHRcdFx0XHRuYW1lICAgICA6IC9eXFx3KyQvLnRlc3QocGFyYW1ldGVyLm5hbWUpID8gcGFyYW1ldGVyLm5hbWUgOiAnYXJnJyxcblx0XHRcdFx0dHlwZSAgICAgOiBwcmludGVkLFxuXHRcdFx0XHRvcHRpb25hbCA6IG9wdGlvbmFsICYmICFyZXN0ID8gdHJ1ZSA6IGZhbHNlLFxuXHRcdFx0XHRraW5kICAgICA6IHJlc3QgPyAncmVzdCcgOiB1bmRlZmluZWQsXG5cdFx0XHR9O1xuXHRcdFx0cmV0dXJuIGluZm87XG5cdFx0fSk7XG5cdFx0cmV0dXJuIHJlc3VsdDtcblx0fVxuXG5cdHByaXZhdGUgc2lnbmF0dXJlIChzaWduYXR1cmU6IHRzLlNpZ25hdHVyZSwgc3RhY2s6IHRzLlR5cGVbXSwgc2VwYXJhdG9yOiBzdHJpbmcpOiBzdHJpbmcge1xuXHRcdHRoaXMuc2lnbmF0dXJlUGFyYW1ldGVycy5wdXNoKHNpZ25hdHVyZS50eXBlUGFyYW1ldGVycyA/PyBbXSk7XG5cdFx0dHJ5IHtcblx0XHRcdGNvbnN0IHsgZGVjbGFyYXRpb24gfSA9IHNpZ25hdHVyZTtcblx0XHRcdGNvbnN0IHByZWRpY2F0ZSA9IHRoaXMuY2hlY2tlci5nZXRUeXBlUHJlZGljYXRlT2ZTaWduYXR1cmUoc2lnbmF0dXJlKTtcblx0XHRcdGxldCBvbiA9ICd0aGlzJztcblx0XHRcdGlmIChwcmVkaWNhdGUgJiYgKHByZWRpY2F0ZS5raW5kID09PSB0cy5UeXBlUHJlZGljYXRlS2luZC5JZGVudGlmaWVyIHx8XG5cdFx0XHRcdHByZWRpY2F0ZS5raW5kID09PSB0cy5UeXBlUHJlZGljYXRlS2luZC5Bc3NlcnRzSWRlbnRpZmllcikpIHtcblx0XHRcdFx0b24gPSBwcmVkaWNhdGUucGFyYW1ldGVyTmFtZTtcblx0XHRcdH1cblx0XHRcdGNvbnN0IGFzc2VydHMgPSBwcmVkaWNhdGUgJiYgKHByZWRpY2F0ZS5raW5kID09PSB0cy5UeXBlUHJlZGljYXRlS2luZC5Bc3NlcnRzSWRlbnRpZmllciB8fFxuXHRcdFx0XHRwcmVkaWNhdGUua2luZCA9PT0gdHMuVHlwZVByZWRpY2F0ZUtpbmQuQXNzZXJ0c1RoaXMpID8gJ2Fzc2VydHMgJyA6ICcnO1xuXHRcdFx0Y29uc3QgcHJlZGljYXRlUmV0dXJuID0gcHJlZGljYXRlPy50eXBlID8gYCBpcyAke3RoaXMucHJpbnQocHJlZGljYXRlLnR5cGUsIHN0YWNrKX1gIDogJyc7XG5cdFx0XHRjb25zdCBvd25HZW5lcmljID0gKGRlY2xhcmF0aW9uPy50eXBlUGFyYW1ldGVycz8ubGVuZ3RoID8/IDApID4gMDtcblx0XHRcdGNvbnN0IHRoaXNSZXR1cm4gPSBkZWNsYXJhdGlvbj8udHlwZSAmJiB0cy5pc1RoaXNUeXBlTm9kZShkZWNsYXJhdGlvbi50eXBlKSA/ICd0aGlzJyA6IHVuZGVmaW5lZDtcblx0XHRcdGNvbnN0IHdyaXR0ZW5SZXR1cm4gPSB0aGlzUmV0dXJuID8/XG5cdFx0XHRcdChvd25HZW5lcmljICYmIGRlY2xhcmF0aW9uPy50eXBlID8gdGhpcy5yZXdyaXRlVGV4dChkZWNsYXJhdGlvbi50eXBlKSA6IHVuZGVmaW5lZCk7XG5cdFx0XHRjb25zdCByZXR1cm5lZCA9IHByZWRpY2F0ZVxuXHRcdFx0XHQ/IGAke2Fzc2VydHN9JHtvbn0ke3ByZWRpY2F0ZVJldHVybn1gXG5cdFx0XHRcdDogd3JpdHRlblJldHVybiA/PyB0aGlzLnByaW50KHNpZ25hdHVyZS5nZXRSZXR1cm5UeXBlKCksIHN0YWNrKTtcblx0XHRcdGNvbnN0IGdlbmVyaWNzID0gZGVjbGFyYXRpb24/LnR5cGVQYXJhbWV0ZXJzPy5sZW5ndGhcblx0XHRcdFx0PyBgPCR7ZGVjbGFyYXRpb24udHlwZVBhcmFtZXRlcnMubWFwKHBhcmFtZXRlciA9PiB0aGlzLnJld3JpdGVUZXh0KHBhcmFtZXRlcikpLmpvaW4oJywgJyl9PmBcblx0XHRcdFx0OiAnJztcblx0XHRcdGNvbnN0IHBhcmFtZXRlckRlY2xhcmF0aW9ucyA9IGRlY2xhcmF0aW9uPy5wYXJhbWV0ZXJzO1xuXHRcdFx0Y29uc3QgcGFyYW1zID0gdGhpcy5wYXJhbXMoc2lnbmF0dXJlLCBzdGFjaykubWFwKChwYXJhbWV0ZXIsIGluZGV4KSA9PiB7XG5cdFx0XHRcdGNvbnN0IHJlc3QgPSBwYXJhbWV0ZXIua2luZCA9PT0gJ3Jlc3QnID8gJy4uLicgOiAnJztcblx0XHRcdFx0Y29uc3Qgb3B0aW9uYWwgPSBwYXJhbWV0ZXIub3B0aW9uYWwgPyAnPycgOiAnJztcblx0XHRcdFx0Y29uc3QgcGFyYW1ldGVyRGVjbGFyYXRpb24gPSBwYXJhbWV0ZXJEZWNsYXJhdGlvbnM/LlsgaW5kZXggKyAoc2lnbmF0dXJlLnRoaXNQYXJhbWV0ZXIgPyAxIDogMCkgXTtcblx0XHRcdFx0Y29uc3Qgd3JpdHRlbiA9IG93bkdlbmVyaWMgJiYgcGFyYW1ldGVyRGVjbGFyYXRpb24gJiYgdHMuaXNQYXJhbWV0ZXIocGFyYW1ldGVyRGVjbGFyYXRpb24pICYmXG5cdFx0XHRcdFx0cGFyYW1ldGVyRGVjbGFyYXRpb24udHlwZVxuXHRcdFx0XHRcdD8gdGhpcy5yZXdyaXRlVGV4dChwYXJhbWV0ZXJEZWNsYXJhdGlvbi50eXBlKVxuXHRcdFx0XHRcdDogdW5kZWZpbmVkO1xuXHRcdFx0XHRjb25zdCB0eXBlID0gd3JpdHRlbiA/PyBwYXJhbWV0ZXIudHlwZTtcblx0XHRcdFx0cmV0dXJuIGAke3Jlc3R9JHtwYXJhbWV0ZXIubmFtZX0ke29wdGlvbmFsfTogJHt0eXBlfWA7XG5cdFx0XHR9KTtcblx0XHRcdGlmIChzaWduYXR1cmUudGhpc1BhcmFtZXRlcikge1xuXHRcdFx0XHRjb25zdCB0aGlzRGVjbGFyYXRpb24gPSBwYXJhbWV0ZXJEZWNsYXJhdGlvbnM/LlsgMCBdO1xuXHRcdFx0XHRjb25zdCB3cml0dGVuID0gb3duR2VuZXJpYyAmJiB0aGlzRGVjbGFyYXRpb24gJiYgdHMuaXNQYXJhbWV0ZXIodGhpc0RlY2xhcmF0aW9uKSAmJiB0aGlzRGVjbGFyYXRpb24udHlwZVxuXHRcdFx0XHRcdD8gdGhpcy5yZXdyaXRlVGV4dCh0aGlzRGVjbGFyYXRpb24udHlwZSlcblx0XHRcdFx0XHQ6IHVuZGVmaW5lZDtcblx0XHRcdFx0Y29uc3QgdHlwZSA9IHdyaXR0ZW4gPz8gdGhpcy5wcmludCh0aGlzLmNoZWNrZXIuZ2V0VHlwZU9mU3ltYm9sKHNpZ25hdHVyZS50aGlzUGFyYW1ldGVyKSwgc3RhY2spO1xuXHRcdFx0XHRwYXJhbXMudW5zaGlmdChgdGhpczogJHt0eXBlfWApO1xuXHRcdFx0fVxuXHRcdFx0Y29uc3QgcmVzdWx0ID0gYCR7Z2VuZXJpY3N9KCR7cGFyYW1zLmpvaW4oJywgJyl9KSR7c2VwYXJhdG9yfSR7cmV0dXJuZWR9YDtcblx0XHRcdHJldHVybiByZXN1bHQ7XG5cdFx0fSBmaW5hbGx5IHtcblx0XHRcdHRoaXMuc2lnbmF0dXJlUGFyYW1ldGVycy5wb3AoKTtcblx0XHR9XG5cdH1cblxuXHRwcml2YXRlIGFic3RyYWN0U2lnbmF0dXJlIChzaWduYXR1cmU6IHRzLlNpZ25hdHVyZSk6IGJvb2xlYW4ge1xuXHRcdGNvbnN0IHsgZGVjbGFyYXRpb24gfSA9IHNpZ25hdHVyZTtcblx0XHRjb25zdCByZXN1bHQgPSAhIWRlY2xhcmF0aW9uICYmICEhKHRzLmdldENvbWJpbmVkTW9kaWZpZXJGbGFncyhkZWNsYXJhdGlvbikgJiB0cy5Nb2RpZmllckZsYWdzLkFic3RyYWN0KTtcblx0XHRyZXR1cm4gcmVzdWx0O1xuXHR9XG5cblx0cHJpdmF0ZSBzaGFwZSAodHlwZTogdHMuVHlwZSwgc3RhY2s6IHRzLlR5cGVbXSk6IHN0cmluZyB7XG5cdFx0Y29uc3QgY2FsbHMgPSB0eXBlLmdldENhbGxTaWduYXR1cmVzKCk7XG5cdFx0Y29uc3QgY29uc3RydWN0b3JzID0gdHlwZS5nZXRDb25zdHJ1Y3RTaWduYXR1cmVzKCk7XG5cdFx0Y29uc3QgZmllbGRzID0gdGhpcy5maWVsZHModHlwZSwgc3RhY2spO1xuXHRcdGlmIChmaWVsZHMuc2l6ZSA9PT0gMCAmJiBjYWxscy5sZW5ndGggPT09IDEgJiYgY29uc3RydWN0b3JzLmxlbmd0aCA9PT0gMCkge1xuXHRcdFx0cmV0dXJuIHRoaXMuc2lnbmF0dXJlKGNhbGxzWyAwIF0sIHN0YWNrLCAnID0+ICcpO1xuXHRcdH1cblx0XHRpZiAoZmllbGRzLnNpemUgPT09IDAgJiYgY29uc3RydWN0b3JzLmxlbmd0aCA9PT0gMSAmJiBjYWxscy5sZW5ndGggPT09IDApIHtcblx0XHRcdGNvbnN0IGFic3RyYWN0ID0gdGhpcy5hYnN0cmFjdFNpZ25hdHVyZShjb25zdHJ1Y3RvcnNbIDAgXSkgPyAnYWJzdHJhY3QgJyA6ICcnO1xuXHRcdFx0cmV0dXJuIGAke2Fic3RyYWN0fW5ldyAke3RoaXMuc2lnbmF0dXJlKGNvbnN0cnVjdG9yc1sgMCBdLCBzdGFjaywgJyA9PiAnKX1gO1xuXHRcdH1cblx0XHRjb25zdCBtZW1iZXJzID0gW1xuXHRcdFx0Li4uY2FsbHMubWFwKGl0ZW0gPT4gdGhpcy5zaWduYXR1cmUoaXRlbSwgc3RhY2ssICc6ICcpKSxcblx0XHRcdC4uLmNvbnN0cnVjdG9ycy5tYXAoaXRlbSA9PiB7XG5cdFx0XHRcdGNvbnN0IGFic3RyYWN0ID0gdGhpcy5hYnN0cmFjdFNpZ25hdHVyZShpdGVtKSA/ICdhYnN0cmFjdCAnIDogJyc7XG5cdFx0XHRcdHJldHVybiBgJHthYnN0cmFjdH1uZXcgJHt0aGlzLnNpZ25hdHVyZShpdGVtLCBzdGFjaywgJzogJyl9YDtcblx0XHRcdH0pLFxuXHRcdFx0Li4udGhpcy5jaGVja2VyLmdldEluZGV4SW5mb3NPZlR5cGUodHlwZSkubWFwKGluZm8gPT4ge1xuXHRcdFx0XHRjb25zdCByZWFkb25seSA9IGluZm8uaXNSZWFkb25seSA/ICdyZWFkb25seSAnIDogJyc7XG5cdFx0XHRcdHJldHVybiBgJHtyZWFkb25seX1ba2V5OiAke3RoaXMucHJpbnQoaW5mby5rZXlUeXBlLCBzdGFjayl9XTogJHt0aGlzLnByaW50KGluZm8udHlwZSwgc3RhY2spfWA7XG5cdFx0XHR9KSxcblx0XHRcdC4uLkFycmF5LmZyb20oZmllbGRzLnZhbHVlcygpLCBmaWVsZCA9PiAoZmllbGQubWV0aG9kXG5cdFx0XHRcdD8gZmllbGQudHlwZVxuXHRcdFx0XHQ6IGAke2ZpZWxkLm5hbWV9JHtmaWVsZC5vcHRpb25hbCA/ICc/JyA6ICcnfTogJHtmaWVsZC50eXBlfWApKSxcblx0XHRdO1xuXHRcdGNvbnN0IHJlc3VsdCA9IG1lbWJlcnMubGVuZ3RoID4gMCA/IGB7ICR7bWVtYmVycy5qb2luKCc7ICcpfSB9YCA6ICd7fSc7XG5cdFx0cmV0dXJuIHJlc3VsdDtcblx0fVxuXG5cdHByaXZhdGUgZmllbGRzICh0eXBlOiB0cy5UeXBlLCBzdGFjazogdHMuVHlwZVtdKTogTWFwPHN0cmluZywgUHJvcGVydHlJbmZvPiB7XG5cdFx0Y29uc3QgcmVzdWx0ID0gbmV3IE1hcDxzdHJpbmcsIFByb3BlcnR5SW5mbz4oKTtcblx0XHRjb25zdCBwcm9wZXJ0aWVzID0gWyAuLi50aGlzLmNoZWNrZXIuZ2V0UHJvcGVydGllc09mVHlwZSh0eXBlKSBdLnNvcnQoKGEsIGIpID0+IHtcblx0XHRcdGNvbnN0IGRlY2xhcmF0aW9uQSA9IGEudmFsdWVEZWNsYXJhdGlvbiB8fCBhLmRlY2xhcmF0aW9ucz8uWyAwIF07XG5cdFx0XHRjb25zdCBkZWNsYXJhdGlvbkIgPSBiLnZhbHVlRGVjbGFyYXRpb24gfHwgYi5kZWNsYXJhdGlvbnM/LlsgMCBdO1xuXHRcdFx0Y29uc3QgZmlsZUEgPSBkZWNsYXJhdGlvbkE/LmdldFNvdXJjZUZpbGUoKS5maWxlTmFtZSA/PyAnJztcblx0XHRcdGNvbnN0IGZpbGVCID0gZGVjbGFyYXRpb25CPy5nZXRTb3VyY2VGaWxlKCkuZmlsZU5hbWUgPz8gJyc7XG5cdFx0XHRpZiAoZmlsZUEgIT09IGZpbGVCKSB7XG5cdFx0XHRcdHJldHVybiBmaWxlQS5sb2NhbGVDb21wYXJlKGZpbGVCKTtcblx0XHRcdH1cblx0XHRcdGNvbnN0IHN0YXJ0QSA9IGRlY2xhcmF0aW9uQT8uZ2V0U3RhcnQoKSA/PyBOdW1iZXIuTUFYX1NBRkVfSU5URUdFUjtcblx0XHRcdGNvbnN0IHN0YXJ0QiA9IGRlY2xhcmF0aW9uQj8uZ2V0U3RhcnQoKSA/PyBOdW1iZXIuTUFYX1NBRkVfSU5URUdFUjtcblx0XHRcdHJldHVybiBzdGFydEEgLSBzdGFydEI7XG5cdFx0fSk7XG5cdFx0Zm9yIChjb25zdCBwcm9wZXJ0eSBvZiBwcm9wZXJ0aWVzKSB7XG5cdFx0XHRjb25zdCBkZWNsYXJhdGlvbiA9IHByb3BlcnR5LnZhbHVlRGVjbGFyYXRpb24gfHwgcHJvcGVydHkuZGVjbGFyYXRpb25zPy5bIDAgXTtcblx0XHRcdGNvbnN0IGtub3duID0gL15fX0AoXFx3KylALy5leGVjKHByb3BlcnR5Lm5hbWUpO1xuXHRcdFx0aWYgKHByb3BlcnR5Lm5hbWUuc3RhcnRzV2l0aCgnIycpIHx8IHByb3BlcnR5Lm5hbWUuc3RhcnRzV2l0aCgnX18jJykgfHxcblx0XHRcdFx0KHByb3BlcnR5Lm5hbWUuc3RhcnRzV2l0aCgnX19AJykgJiYgIWtub3duKSkge1xuXHRcdFx0XHRjb250aW51ZTtcblx0XHRcdH1cblx0XHRcdGNvbnN0IG1vZGlmaWVycyA9IGRlY2xhcmF0aW9uID8gdHMuZ2V0Q29tYmluZWRNb2RpZmllckZsYWdzKGRlY2xhcmF0aW9uKSA6IDA7XG5cdFx0XHRpZiAobW9kaWZpZXJzICYgKHRzLk1vZGlmaWVyRmxhZ3MuUHJpdmF0ZSB8IHRzLk1vZGlmaWVyRmxhZ3MuUHJvdGVjdGVkKSkge1xuXHRcdFx0XHRjb250aW51ZTtcblx0XHRcdH1cblx0XHRcdGNvbnN0IG9wdGlvbmFsID0gISEocHJvcGVydHkuZmxhZ3MgJiB0cy5TeW1ib2xGbGFncy5PcHRpb25hbCk7XG5cdFx0XHRjb25zdCBwcm9wZXJ0eVR5cGUgPSB0aGlzLmNoZWNrZXIuZ2V0VHlwZU9mU3ltYm9sKHByb3BlcnR5KTtcblx0XHRcdGNvbnN0IHJlYWRvbmx5ID0gbW9kaWZpZXJzICYgdHMuTW9kaWZpZXJGbGFncy5SZWFkb25seTtcblx0XHRcdGNvbnN0IG5hbWUgPSBrbm93biA/IGBbU3ltYm9sLiR7a25vd25bIDEgXX1dYCA6IHRoaXMua2V5KHByb3BlcnR5Lm5hbWUpO1xuXHRcdFx0Y29uc3QgY2FsbHMgPSBwcm9wZXJ0eVR5cGUuZ2V0Q2FsbFNpZ25hdHVyZXMoKTtcblx0XHRcdGNvbnN0IG1ldGhvZCA9ICEhZGVjbGFyYXRpb24gJiZcblx0XHRcdFx0KHRzLmlzTWV0aG9kU2lnbmF0dXJlKGRlY2xhcmF0aW9uKSB8fCB0cy5pc01ldGhvZERlY2xhcmF0aW9uKGRlY2xhcmF0aW9uKSkgJiZcblx0XHRcdFx0Y2FsbHMubGVuZ3RoID09PSAxO1xuXHRcdFx0Y29uc3QgcHJldmlvdXNGaWVsZCA9IHRoaXMuY3VycmVudEZpZWxkO1xuXHRcdFx0dGhpcy5jdXJyZW50RmllbGQgPSBwcm9wZXJ0eS5uYW1lO1xuXHRcdFx0bGV0IHByaW50ZWQ6IHN0cmluZztcblx0XHRcdHRyeSB7XG5cdFx0XHRcdHByaW50ZWQgPSBtZXRob2Rcblx0XHRcdFx0XHQ/IGAke25hbWV9JHtvcHRpb25hbCA/ICc/JyA6ICcnfSR7dGhpcy5zaWduYXR1cmUoY2FsbHNbIDAgXSwgc3RhY2ssICc6ICcpfWBcblx0XHRcdFx0XHQ6IHRoaXMucHJpbnQob3B0aW9uYWwgPyB0aGlzLnN0cmlwVW5kZWZpbmVkKHByb3BlcnR5VHlwZSkgOiBwcm9wZXJ0eVR5cGUsIHN0YWNrKTtcblx0XHRcdH0gZmluYWxseSB7XG5cdFx0XHRcdHRoaXMuY3VycmVudEZpZWxkID0gcHJldmlvdXNGaWVsZDtcblx0XHRcdH1cblx0XHRcdGNvbnN0IGluZm86IFByb3BlcnR5SW5mbyA9IHtcblx0XHRcdFx0bmFtZSxcblx0XHRcdFx0dHlwZSAgICAgOiBwcmludGVkLFxuXHRcdFx0XHRvcHRpb25hbCxcblx0XHRcdFx0cmVhZG9ubHkgOiByZWFkb25seSAmJiAhbWV0aG9kID8gdHJ1ZSA6IHVuZGVmaW5lZCxcblx0XHRcdFx0bWV0aG9kICAgOiBtZXRob2QgPyB0cnVlIDogdW5kZWZpbmVkLFxuXHRcdFx0fTtcblx0XHRcdHJlc3VsdC5zZXQobmFtZSwgaW5mbyk7XG5cdFx0fVxuXHRcdHJldHVybiByZXN1bHQ7XG5cdH1cbn1cbiJdfQ==