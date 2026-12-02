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
const isIndexedAccess = (type) => !!(type.flags & ts.TypeFlags.IndexedAccess);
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
    returnedType(fn, signature) {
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
    declaredReturnType(call) {
        const symbol = this.real(this.checker.getSymbolAtLocation(call.expression));
        if (!symbol) {
            return undefined;
        }
        const signatures = this.checker.getTypeOfSymbol(symbol).getCallSignatures();
        let agreed;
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
    mentionsCallTypeArguments(type) {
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
    returnedExpression(fn) {
        if (fn.body && !ts.isBlock(fn.body)) {
            return fn.body;
        }
        const found = [];
        const look = (node) => {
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
        const result = found.length === 1 ? found[0] : undefined;
        return result;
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
                isAsync = this.thenable(this.returnedType(handler, signature));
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
    rewriteText(root, declaration, aliasName, boundParameters) {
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
    copiedSignatureText(declaration, boundParameters) {
        const generics = [];
        for (const parameter of declaration.typeParameters ?? []) {
            const text = this.rewriteText(parameter, undefined, undefined, boundParameters);
            if (text === undefined) {
                return undefined;
            }
            generics.push(text);
        }
        const params = new Map();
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
        let returned;
        if (declaration.type && !ts.isThisTypeNode(declaration.type)) {
            returned = this.rewriteText(declaration.type, undefined, undefined, boundParameters);
            if (returned === undefined) {
                return undefined;
            }
        }
        const result = {
            generics: `<${generics.join(', ')}>`,
            params,
            returned,
        };
        return result;
    }
    printedTypeParameters(signature, stack) {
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
            // the written text is copied only when every piece rewrites
            // cleanly; a signature whose text names an unbound outer type
            // parameter or a value (typeof) is printed by the checker instead
            let copied;
            if (ownGeneric && declaration) {
                const boundParameters = new Set();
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
                const parameterDeclaration = parameterDeclarations?.[index + (signature.thisParameter ? 1 : 0)];
                const written = parameterDeclaration && ts.isParameter(parameterDeclaration)
                    ? copied?.params.get(parameterDeclaration)
                    : undefined;
                const type = written ?? parameter.type;
                return `${rest}${parameter.name}${optional}: ${type}`;
            });
            if (signature.thisParameter) {
                const thisDeclaration = parameterDeclarations?.[0];
                const written = thisDeclaration && ts.isParameter(thisDeclaration)
                    ? copied?.params.get(thisDeclaration)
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
//# sourceMappingURL=data:application/json;base64,eyJ2ZXJzaW9uIjozLCJmaWxlIjoiY2hlY2tlci5qcyIsInNvdXJjZVJvb3QiOiIiLCJzb3VyY2VzIjpbIi4uL3NyYy9jaGVja2VyLnRzIl0sIm5hbWVzIjpbXSwibWFwcGluZ3MiOiJBQUFBLFlBQVksQ0FBQzs7Ozs7Ozs7Ozs7Ozs7Ozs7Ozs7Ozs7Ozs7Ozs7Ozs7Ozs7O0FBRWIsK0NBQWlDO0FBQ2pDLCtDQUFpQztBQStDakMsTUFBTSxZQUFZLEdBQUcsQ0FBQyxJQUFhLEVBQXlCLEVBQUUsQ0FBQyxDQUFDLENBQUMsQ0FBQyxJQUFJLENBQUMsS0FBSyxHQUFHLEVBQUUsQ0FBQyxTQUFTLENBQUMsTUFBTSxDQUFDLENBQUM7QUFDcEcsTUFBTSxlQUFlLEdBQUcsQ0FBQyxJQUFhLEVBQTRCLEVBQUUsQ0FDbkUsWUFBWSxDQUFDLElBQUksQ0FBQyxJQUFJLENBQUMsQ0FBQyxDQUFDLElBQUksQ0FBQyxXQUFXLEdBQUcsRUFBRSxDQUFDLFdBQVcsQ0FBQyxTQUFTLENBQUMsQ0FBQztBQUN2RSxNQUFNLFdBQVcsR0FBRyxDQUFDLE9BQXVCLEVBQUUsSUFBYSxFQUF3QixFQUFFLENBQUMsT0FBTyxDQUFDLFdBQVcsQ0FBQyxJQUFJLENBQUMsQ0FBQztBQUNoSCxNQUFNLGVBQWUsR0FBRyxDQUFDLElBQWEsRUFBZ0MsRUFBRSxDQUN2RSxDQUFDLENBQUMsQ0FBQyxJQUFJLENBQUMsS0FBSyxHQUFHLEVBQUUsQ0FBQyxTQUFTLENBQUMsYUFBYSxDQUFDLENBQUM7QUFDN0MsTUFBTSxhQUFhLEdBQUcsQ0FBQyxNQUFzQixFQUEwQixFQUFFLENBQUMsY0FBYyxJQUFJLE1BQU0sQ0FBQztBQUVuRzs7OztHQUlHO0FBQ0gsTUFBYSxhQUFhO0lBZ0J6QixZQUFxQixPQUFtQixFQUFVLE1BQWM7UUFBM0MsWUFBTyxHQUFQLE9BQU8sQ0FBWTtRQUFVLFdBQU0sR0FBTixNQUFNLENBQVE7UUFieEQsVUFBSyxHQUFHLElBQUksR0FBRyxFQUF3QixDQUFDO1FBQ3hDLGlCQUFZLEdBQUcsSUFBSSxHQUFHLEVBQStCLENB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QUMsQ0FBQyxDQUFDLEdBQUcsQ0FBQyxDQUFDLENBQUMsRUFBRSxHQUFHLElBQUksQ0FBQyxTQUFTLENBQUMsS0FBSyxDQUFFLENBQUMsQ0FBRSxFQUFFLEtBQUssRUFBRSxJQUFJLENBQUMsRUFBRTtvQkFDM0UsQ0FBQyxDQUFDLElBQUksQ0FBQyxLQUFLLENBQUMsUUFBUSxDQUFDLENBQUMsQ0FBQyxJQUFJLENBQUMsY0FBYyxDQUFDLFlBQVksQ0FBQyxDQUFDLENBQUMsQ0FBQyxZQUFZLEVBQUUsS0FBSyxDQUFDLENBQUM7WUFDbkYsQ0FBQztvQkFBUyxDQUFDO2dCQUNWLElBQUksQ0FBQyxZQUFZLEdBQUcsYUFBYSxDQUFDO1lBQ25DLENBQUM7WUFDRCxNQUFNLElBQUksR0FBaUI7Z0JBQzFCLElBQUk7Z0JBQ0osSUFBSSxFQUFPLE9BQU87Z0JBQ2xCLFFBQVE7Z0JBQ1IsUUFBUSxFQUFHLFFBQVEsSUFBSSxDQUFDLE1BQU0sQ0FBQyxDQUFDLENBQUMsSUFBSSxDQUFDLENBQUMsQ0FBQyxTQUFTO2dCQUNqRCxNQUFNLEVBQUssTUFBTSxDQUFDLENBQUMsQ0FBQyxJQUFJLENBQUMsQ0FBQyxDQUFDLFNBQVM7YUFDcEMsQ0FBQztZQUNGLE1BQU0sQ0FBQyxHQUFHLENBQUMsSUFBSSxFQUFFLElBQUksQ0FBQyxDQUFDO1FBQ3hCLENBQUM7UUFDRCxPQUFPLE1BQU0sQ0FBQztJQUNmLENBQUM7Q0FDRDtBQXozQ0Qsc0NBeTNDQyIsInNvdXJjZXNDb250ZW50IjpbIid1c2Ugc3RyaWN0JztcblxuaW1wb3J0ICogYXMgbm9kZVBhdGggZnJvbSAncGF0aCc7XG5pbXBvcnQgKiBhcyB0cyBmcm9tICd0eXBlc2NyaXB0JztcbmltcG9ydCB7XG5cdENvbnN0cnVjdG9yUGFyYW1JbmZvLCBQcm9wZXJ0eUluZm9cbn0gZnJvbSAnLi90eXBlcyc7XG5cbnR5cGUgQ29uc3RydWN0b3JIYW5kbGVyID0gdHMuRXhwcmVzc2lvbiB8IHRzLkZ1bmN0aW9uRGVjbGFyYXRpb24gfCB0cy5DbGFzc0RlY2xhcmF0aW9uO1xudHlwZSBGdW5jdGlvbkhhbmRsZXIgPSB0cy5GdW5jdGlvbkV4cHJlc3Npb24gfCB0cy5BcnJvd0Z1bmN0aW9uIHwgdHMuRnVuY3Rpb25EZWNsYXJhdGlvbjtcblxuZXhwb3J0IGludGVyZmFjZSBDaGVja2VyUmVhZFJlc3VsdCB7XG5cdHByb3BlcnRpZXM6IE1hcDxzdHJpbmcsIFByb3BlcnR5SW5mbz47XG5cdGNvbnN0cnVjdG9yUGFyYW1zOiBDb25zdHJ1Y3RvclBhcmFtSW5mb1tdO1xuXHRpc0FzeW5jOiBib29sZWFuO1xuXHR1c2VCb2R5UmVhZGVyOiBib29sZWFuO1xuXHRpbnN0YW5jZVR5cGVPdmVycmlkZT86ICdhbnknO1xuXHR3YXJuaW5nczogc3RyaW5nW107XG59XG5cbmV4cG9ydCBpbnRlcmZhY2UgSG9pc3RlZFR5cGVJbmZvIHtcblx0dGV4dDogc3RyaW5nO1xuXHRwYXJhbWV0ZXJzOiBzdHJpbmdbXTtcblx0ZGVjbGFyYXRpb24/OiBzdHJpbmc7XG59XG5cbmludGVyZmFjZSBIb2lzdGVkVHlwZSBleHRlbmRzIFBhcnRpYWw8SG9pc3RlZFR5cGVJbmZvPiB7XG5cdG5hbWU6IHN0cmluZztcblx0c3ltYm9sPzogdHMuU3ltYm9sO1xufVxuXG50eXBlIE5hbWVkRGVjbGFyYXRpb24gPSB0cy5JbnRlcmZhY2VEZWNsYXJhdGlvbiB8IHRzLkNsYXNzRGVjbGFyYXRpb24gfCB0cy5UeXBlQWxpYXNEZWNsYXJhdGlvbjtcblxuaW50ZXJmYWNlIFJldXNhYmxlRGVjbGFyYXRpb24ge1xuXHRkZWNsYXJhdGlvbjogTmFtZWREZWNsYXJhdGlvbjtcblx0c3ltYm9sOiB0cy5TeW1ib2w7XG59XG5cbmludGVyZmFjZSBUZXh0UmVwbGFjZW1lbnQge1xuXHRzdGFydDogbnVtYmVyO1xuXHRlbmQ6IG51bWJlcjtcblx0dGV4dDogc3RyaW5nO1xufVxuXG5pbnRlcmZhY2UgQ29waWVkU2lnbmF0dXJlIHtcblx0Z2VuZXJpY3M6IHN0cmluZztcblx0cGFyYW1zOiBNYXA8dHMuUGFyYW1ldGVyRGVjbGFyYXRpb24sIHN0cmluZz47XG5cdHJldHVybmVkPzogc3RyaW5nO1xufVxuXG5jb25zdCBpc09iamVjdFR5cGUgPSAodHlwZTogdHMuVHlwZSk6IHR5cGUgaXMgdHMuT2JqZWN0VHlwZSA9PiAhISh0eXBlLmZsYWdzICYgdHMuVHlwZUZsYWdzLk9iamVjdCk7XG5jb25zdCBpc1R5cGVSZWZlcmVuY2UgPSAodHlwZTogdHMuVHlwZSk6IHR5cGUgaXMgdHMuVHlwZVJlZmVyZW5jZSA9PlxuXHRpc09iamVjdFR5cGUodHlwZSkgJiYgISEodHlwZS5vYmplY3RGbGFncyAmIHRzLk9iamVjdEZsYWdzLlJlZmVyZW5jZSk7XG5jb25zdCBpc1R1cGxlVHlwZSA9IChjaGVja2VyOiB0cy5UeXBlQ2hlY2tlciwgdHlwZTogdHMuVHlwZSk6IHR5cGUgaXMgdHMuVHVwbGVUeXBlID0+IGNoZWNrZXIuaXNUdXBsZVR5cGUodHlwZSk7XG5jb25zdCBpc0luZGV4ZWRBY2Nlc3MgPSAodHlwZTogdHMuVHlwZSk6IHR5cGUgaXMgdHMuSW5kZXhlZEFjY2Vzc1R5cGUgPT5cblx0ISEodHlwZS5mbGFncyAmIHRzLlR5cGVGbGFncy5JbmRleGVkQWNjZXNzKTtcbmNvbnN0IGlzVHVwbGVUYXJnZXQgPSAodGFyZ2V0OiB0cy5HZW5lcmljVHlwZSk6IHRhcmdldCBpcyB0cy5UdXBsZVR5cGUgPT4gJ2VsZW1lbnRGbGFncycgaW4gdGFyZ2V0O1xuXG4vKipcbiAqIERlbGliZXJhdGVseSBsaWdodCB1c2Ugb2YgVHlwZVNjcmlwdCdzIGNoZWNrZXI6IHdyaXR0ZW4gdHlwZXMsIG5hbWVkXG4gKiBoYW5kbGVycywgYW5kIG9uZSBpbmZlcnJlZCByZXR1cm4gdHlwZSBvbmx5IHdoZXJlIG5vIGFzeW5jL3JldHVybiBhbm5vdGF0aW9uXG4gKiBleGlzdHMuIFdob2xlIGRlZmluZSgpIGNhbGxzIGFyZSBuZXZlciByZXNvbHZlZCBoZXJlLlxuICovXG5leHBvcnQgY2xhc3MgQ2hlY2tlclJlYWRlciB7XG5cdHByaXZhdGUgY2hlY2tlcjogdHMuVHlwZUNoZWNrZXI7XG5cdHByaXZhdGUgY29tcGlsZXJPcHRpb25zOiB0cy5Db21waWxlck9wdGlvbnM7XG5cdHByaXZhdGUgaG9pc3QgPSBuZXcgTWFwPHRzLlR5cGUsIEhvaXN0ZWRUeXBlPigpO1xuXHRwcml2YXRlIGRlY2xhcmF0aW9ucyA9IG5ldyBNYXA8dHMuRGVjbGFyYXRpb24sIEhvaXN0ZWRUeXBlPigpO1xuXHRwcml2YXRlIGdlbmVyYXRpbmdEZWNsYXJhdGlvbnMgPSBuZXcgU2V0PHRzLkRlY2xhcmF0aW9uPigpO1xuXHRwcml2YXRlIHJlc2VydmVkVHlwZU5hbWVzID0gbmV3IFNldDxzdHJpbmc+KCk7XG5cdHByaXZhdGUgc2lnbmF0dXJlUGFyYW1ldGVyczogKHJlYWRvbmx5IHRzLlR5cGVQYXJhbWV0ZXJbXSlbXSA9IFtdO1xuXHRwcml2YXRlIGV4cGFuc2lvbldvcmsgPSAwO1xuXHRwcml2YXRlIGxvY2FsSW5kZXggPSAwO1xuXHRwcml2YXRlIHdhcm5pbmdzOiBzdHJpbmdbXSA9IFtdO1xuXHRwcml2YXRlIHdhcm5lZEV4cGFuc2lvbnMgPSBuZXcgU2V0PHN0cmluZz4oKTtcblx0cHJpdmF0ZSBjdXJyZW50VHlwZU5hbWUgPSAndW5rbm93bic7XG5cdHByaXZhdGUgY3VycmVudEZpZWxkID0gJ3Vua25vd24nO1xuXHRwcml2YXRlIGVzbSA9IGZhbHNlO1xuXG5cdGNvbnN0cnVjdG9yIChwcml2YXRlIHByb2dyYW06IHRzLlByb2dyYW0sIHByaXZhdGUgb3V0RGlyOiBzdHJpbmcpIHtcblx0XHR0aGlzLmNoZWNrZXIgPSBwcm9ncmFtLmdldFR5cGVDaGVja2VyKCk7XG5cdFx0dGhpcy5jb21waWxlck9wdGlvbnMgPSBwcm9ncmFtLmdldENvbXBpbGVyT3B0aW9ucygpO1xuXHR9XG5cblx0c2V0T3V0cHV0RGlyIChvdXREaXI6IHN0cmluZyk6IHZvaWQge1xuXHRcdHRoaXMub3V0RGlyID0gbm9kZVBhdGgucmVzb2x2ZShvdXREaXIpO1xuXHR9XG5cblx0c2V0RXNtTW9kZSAoZXNtOiBib29sZWFuKTogdm9pZCB7XG5cdFx0dGhpcy5lc20gPSBlc207XG5cdH1cblxuXHRyZXNlcnZlVHlwZU5hbWUgKG5hbWU6IHN0cmluZyk6IHZvaWQge1xuXHRcdHRoaXMucmVzZXJ2ZWRUeXBlTmFtZXMuYWRkKG5hbWUpO1xuXHRcdHRoaXMuY3VycmVudFR5cGVOYW1lID0gbmFtZTtcblx0fVxuXG5cdGdldEhvaXN0ZWRUeXBlcyAoKTogUmVhZG9ubHlNYXA8c3RyaW5nLCBIb2lzdGVkVHlwZUluZm8+IHtcblx0XHRjb25zdCByZXN1bHQgPSBuZXcgTWFwPHN0cmluZywgSG9pc3RlZFR5cGVJbmZvPigpO1xuXHRcdGNvbnN0IGFkZCA9ICh7XG5cdFx0XHRuYW1lLCB0ZXh0LCBwYXJhbWV0ZXJzLCBkZWNsYXJhdGlvbiBcblx0XHR9OiBIb2lzdGVkVHlwZSk6IHZvaWQgPT4ge1xuXHRcdFx0aWYgKHRleHQgIT09IHVuZGVmaW5lZCAmJiBwYXJhbWV0ZXJzICE9PSB1bmRlZmluZWQpIHtcblx0XHRcdFx0bGV0IGtleSA9IG5hbWU7XG5cdFx0XHRcdGxldCBzdWZmaXggPSAxO1xuXHRcdFx0XHR3aGlsZSAocmVzdWx0LmhhcyhrZXkpKSB7XG5cdFx0XHRcdFx0c3VmZml4ICs9IDE7XG5cdFx0XHRcdFx0a2V5ID0gYCR7bmFtZX0jJHtzdWZmaXh9YDtcblx0XHRcdFx0fVxuXHRcdFx0XHRyZXN1bHQuc2V0KGtleSwgeyB0ZXh0LCBwYXJhbWV0ZXJzLCBkZWNsYXJhdGlvbiB9KTtcblx0XHRcdH1cblx0XHR9O1xuXHRcdGZvciAoY29uc3QgaG9pc3RlZCBvZiB0aGlzLmhvaXN0LnZhbHVlcygpKSB7XG5cdFx0XHRhZGQoaG9pc3RlZCk7XG5cdFx0fVxuXHRcdGZvciAoY29uc3QgZGVjbGFyYXRpb24gb2YgdGhpcy5kZWNsYXJhdGlvbnMudmFsdWVzKCkpIHtcblx0XHRcdGFkZChkZWNsYXJhdGlvbik7XG5cdFx0fVxuXHRcdHJldHVybiByZXN1bHQ7XG5cdH1cblxuXHRwcml2YXRlIHJlYWwgKHN5bWJvbDogdHMuU3ltYm9sIHwgdW5kZWZpbmVkKTogdHMuU3ltYm9sIHwgdW5kZWZpbmVkIHtcblx0XHRjb25zdCByZXN1bHQgPSBzeW1ib2wgJiYgc3ltYm9sLmZsYWdzICYgdHMuU3ltYm9sRmxhZ3MuQWxpYXNcblx0XHRcdD8gdGhpcy5jaGVja2VyLmdldEFsaWFzZWRTeW1ib2woc3ltYm9sKVxuXHRcdFx0OiBzeW1ib2w7XG5cdFx0cmV0dXJuIHJlc3VsdDtcblx0fVxuXG5cdHByaXZhdGUgdW53cmFwIChub2RlOiB0cy5FeHByZXNzaW9uKTogdHMuRXhwcmVzc2lvbiB7XG5cdFx0bGV0IGN1cnJlbnQgPSBub2RlO1xuXHRcdHdoaWxlICh0cy5pc1BhcmVudGhlc2l6ZWRFeHByZXNzaW9uKGN1cnJlbnQpIHx8IHRzLmlzQXNFeHByZXNzaW9uKGN1cnJlbnQpIHx8XG5cdFx0XHR0cy5pc1NhdGlzZmllc0V4cHJlc3Npb24oY3VycmVudCkgfHwgdHMuaXNOb25OdWxsRXhwcmVzc2lvbihjdXJyZW50KSkge1xuXHRcdFx0Y3VycmVudCA9IGN1cnJlbnQuZXhwcmVzc2lvbjtcblx0XHR9XG5cdFx0cmV0dXJuIGN1cnJlbnQ7XG5cdH1cblxuXHQvKiogV2hhdCBKYXZhU2NyaXB0J3MgZm4ubmFtZSB3b3VsZCBiZSwgaW5jbHVkaW5nIGFsaWFzZXMgYW5kIGNvbnN0IG5hbWVzLiAqL1xuXHRoYW5kbGVyTmFtZSAobm9kZTogdHMuRXhwcmVzc2lvbik6IHN0cmluZyB8IHVuZGVmaW5lZCB7XG5cdFx0Y29uc3QgY3VycmVudCA9IHRoaXMudW53cmFwKG5vZGUpO1xuXHRcdGlmICgodHMuaXNGdW5jdGlvbkV4cHJlc3Npb24oY3VycmVudCkgfHwgdHMuaXNDbGFzc0V4cHJlc3Npb24oY3VycmVudCkpICYmIGN1cnJlbnQubmFtZSkge1xuXHRcdFx0cmV0dXJuIGN1cnJlbnQubmFtZS50ZXh0O1xuXHRcdH1cblx0XHRpZiAodHMuaXNBcnJvd0Z1bmN0aW9uKGN1cnJlbnQpKSB7XG5cdFx0XHRyZXR1cm4gdW5kZWZpbmVkO1xuXHRcdH1cblx0XHRpZiAoIXRzLmlzSWRlbnRpZmllcihjdXJyZW50KSAmJiAhdHMuaXNQcm9wZXJ0eUFjY2Vzc0V4cHJlc3Npb24oY3VycmVudCkpIHtcblx0XHRcdHJldHVybiB1bmRlZmluZWQ7XG5cdFx0fVxuXHRcdGNvbnN0IHN5bWJvbCA9IHRoaXMucmVhbCh0aGlzLmNoZWNrZXIuZ2V0U3ltYm9sQXRMb2NhdGlvbihjdXJyZW50KSk7XG5cdFx0Y29uc3QgZGVjbGFyYXRpb24gPSBzeW1ib2w/LmRlY2xhcmF0aW9ucz8uWyAwIF07XG5cdFx0aWYgKCFkZWNsYXJhdGlvbikge1xuXHRcdFx0cmV0dXJuIHVuZGVmaW5lZDtcblx0XHR9XG5cdFx0aWYgKCh0cy5pc0Z1bmN0aW9uRGVjbGFyYXRpb24oZGVjbGFyYXRpb24pIHx8IHRzLmlzQ2xhc3NEZWNsYXJhdGlvbihkZWNsYXJhdGlvbikpICYmIGRlY2xhcmF0aW9uLm5hbWUpIHtcblx0XHRcdHJldHVybiBkZWNsYXJhdGlvbi5uYW1lLnRleHQ7XG5cdFx0fVxuXHRcdGlmICh0cy5pc1ZhcmlhYmxlRGVjbGFyYXRpb24oZGVjbGFyYXRpb24pKSB7XG5cdFx0XHRpZiAoZGVjbGFyYXRpb24uaW5pdGlhbGl6ZXIpIHtcblx0XHRcdFx0Y29uc3QgaW5pdGlhbGl6ZXIgPSB0aGlzLnVud3JhcChkZWNsYXJhdGlvbi5pbml0aWFsaXplcik7XG5cdFx0XHRcdGlmICh0cy5pc1N0cmluZ0xpdGVyYWxMaWtlKGluaXRpYWxpemVyKSkge1xuXHRcdFx0XHRcdHJldHVybiBpbml0aWFsaXplci50ZXh0O1xuXHRcdFx0XHR9XG5cdFx0XHRcdGlmICgodHMuaXNGdW5jdGlvbkV4cHJlc3Npb24oaW5pdGlhbGl6ZXIpIHx8IHRzLmlzQ2xhc3NFeHByZXNzaW9uKGluaXRpYWxpemVyKSB8fFxuXHRcdFx0XHRcdHRzLmlzQXJyb3dGdW5jdGlvbihpbml0aWFsaXplcikpICYmIGluaXRpYWxpemVyLm5hbWUpIHtcblx0XHRcdFx0XHRyZXR1cm4gaW5pdGlhbGl6ZXIubmFtZS50ZXh0O1xuXHRcdFx0XHR9XG5cdFx0XHRcdHJldHVybiB1bmRlZmluZWQ7XG5cdFx0XHR9XG5cdFx0XHRpZiAodHMuaXNJZGVudGlmaWVyKGRlY2xhcmF0aW9uLm5hbWUpKSB7XG5cdFx0XHRcdHJldHVybiBkZWNsYXJhdGlvbi5uYW1lLnRleHQ7XG5cdFx0XHR9XG5cdFx0fVxuXHRcdHJldHVybiB1bmRlZmluZWQ7XG5cdH1cblxuXHQvKiogTGl0ZXJhbCBzdHJpbmcgbmFtZXMgYXJlIGV4YWN0OyBldmVyeSBvdGhlciBzdHJpbmcgdHlwZSBpcyB1bmRlY2lkYWJsZS4gKi9cblx0bmFtZUZyb21UeXBlIChub2RlOiB0cy5FeHByZXNzaW9uKTogc3RyaW5nIHwgbnVsbCB8IHVuZGVmaW5lZCB7XG5cdFx0Y29uc3QgdHlwZSA9IHRoaXMuY2hlY2tlci5nZXRUeXBlQXRMb2NhdGlvbihub2RlKTtcblx0XHRpZiAodHlwZS5pc1N0cmluZ0xpdGVyYWwoKSkge1xuXHRcdFx0cmV0dXJuIHR5cGUudmFsdWU7XG5cdFx0fVxuXHRcdGlmICh0eXBlLmZsYWdzICYgdHMuVHlwZUZsYWdzLlN0cmluZ0xpa2UpIHtcblx0XHRcdHJldHVybiBudWxsO1xuXHRcdH1cblx0XHRpZiAodHlwZS5pc1VuaW9uKCkgJiYgdHlwZS50eXBlcy5ldmVyeShwYXJ0ID0+IHBhcnQuZmxhZ3MgJiB0cy5UeXBlRmxhZ3MuU3RyaW5nTGlrZSkpIHtcblx0XHRcdHJldHVybiBudWxsO1xuXHRcdH1cblx0XHRyZXR1cm4gdW5kZWZpbmVkO1xuXHR9XG5cblx0cHJpdmF0ZSBpc0RlZmluaXRpb25DYWxsIChub2RlOiB0cy5Ob2RlKTogbm9kZSBpcyB0cy5DYWxsRXhwcmVzc2lvbiB7XG5cdFx0aWYgKCF0cy5pc0NhbGxFeHByZXNzaW9uKG5vZGUpKSB7XG5cdFx0XHRyZXR1cm4gZmFsc2U7XG5cdFx0fVxuXHRcdGNvbnN0IHsgZXhwcmVzc2lvbiB9ID0gbm9kZTtcblx0XHRpZiAodHMuaXNJZGVudGlmaWVyKGV4cHJlc3Npb24pKSB7XG5cdFx0XHRjb25zdCByZXN1bHQgPSBleHByZXNzaW9uLnRleHQgPT09ICdkZWZpbmUnIHx8IGV4cHJlc3Npb24udGV4dCA9PT0gJ2xhenknIHx8IGV4cHJlc3Npb24udGV4dCA9PT0gJ2xvb2t1cCc7XG5cdFx0XHRyZXR1cm4gcmVzdWx0O1xuXHRcdH1cblx0XHRpZiAodHMuaXNQcm9wZXJ0eUFjY2Vzc0V4cHJlc3Npb24oZXhwcmVzc2lvbikpIHtcblx0XHRcdGNvbnN0IHsgbmFtZSB9ID0gZXhwcmVzc2lvbjtcblx0XHRcdGNvbnN0IHJlc3VsdCA9IG5hbWUudGV4dCA9PT0gJ2RlZmluZScgfHwgbmFtZS50ZXh0ID09PSAnbGF6eScgfHwgbmFtZS50ZXh0ID09PSAnbG9va3VwJztcblx0XHRcdHJldHVybiByZXN1bHQ7XG5cdFx0fVxuXHRcdHJldHVybiBmYWxzZTtcblx0fVxuXG5cdHByaXZhdGUgY29uc3RWYXJpYWJsZSAoZGVjbGFyYXRpb246IHRzLlZhcmlhYmxlRGVjbGFyYXRpb24pOiBib29sZWFuIHtcblx0XHRjb25zdCByZXN1bHQgPSAhIShkZWNsYXJhdGlvbi5wYXJlbnQuZmxhZ3MgJiB0cy5Ob2RlRmxhZ3MuQ29uc3QpO1xuXHRcdHJldHVybiByZXN1bHQ7XG5cdH1cblxuXHRwcml2YXRlIGNvbnN0UHJvcGVydHkgKGRlY2xhcmF0aW9uOiB0cy5EZWNsYXJhdGlvbik6IGJvb2xlYW4ge1xuXHRcdGxldCBjdXJyZW50OiB0cy5Ob2RlIHwgdW5kZWZpbmVkID0gZGVjbGFyYXRpb24ucGFyZW50O1xuXHRcdHdoaWxlIChjdXJyZW50KSB7XG5cdFx0XHRpZiAodHMuaXNWYXJpYWJsZURlY2xhcmF0aW9uKGN1cnJlbnQpKSB7XG5cdFx0XHRcdGNvbnN0IHJlc3VsdCA9IHRoaXMuY29uc3RWYXJpYWJsZShjdXJyZW50KTtcblx0XHRcdFx0cmV0dXJuIHJlc3VsdDtcblx0XHRcdH1cblx0XHRcdGN1cnJlbnQgPSBjdXJyZW50LnBhcmVudDtcblx0XHR9XG5cdFx0cmV0dXJuIGZhbHNlO1xuXHR9XG5cblx0LyoqIEZvbGxvdyBvbmx5IGNvbnN0LWhlbGQgc3ltYm9scyB0byB0aGVpciBkZWZpbmUoKS9sYXp5KCkvbG9va3VwKCkgY2FsbC4gKi9cblx0ZGVmaW5lQ2FsbE9mIChub2RlOiB0cy5FeHByZXNzaW9uKTogdHMuQ2FsbEV4cHJlc3Npb24gfCB1bmRlZmluZWQge1xuXHRcdGNvbnN0IHNlZW4gPSBuZXcgU2V0PHRzLlN5bWJvbD4oKTtcblx0XHRjb25zdCBmcm9tT2JqZWN0U3ltYm9sID0gKFxuXHRcdFx0Y2FuZGlkYXRlU3ltYm9sOiB0cy5TeW1ib2wgfCB1bmRlZmluZWQsXG5cdFx0XHRwcm9wZXJ0eVBhdGg6IHN0cmluZ1tdXG5cdFx0KTogdHMuQ2FsbEV4cHJlc3Npb24gfCB1bmRlZmluZWQgPT4ge1xuXHRcdFx0Y29uc3QgcmVhbCA9IHRoaXMucmVhbChjYW5kaWRhdGVTeW1ib2wpO1xuXHRcdFx0Y29uc3QgWyBwcm9wZXJ0eU5hbWUgXSA9IHByb3BlcnR5UGF0aDtcblx0XHRcdGlmICghcmVhbCB8fCBzZWVuLmhhcyhyZWFsKSkge1xuXHRcdFx0XHRyZXR1cm4gdW5kZWZpbmVkO1xuXHRcdFx0fVxuXHRcdFx0c2Vlbi5hZGQocmVhbCk7XG5cdFx0XHRmb3IgKGNvbnN0IGRlY2xhcmF0aW9uIG9mIHJlYWwuZGVjbGFyYXRpb25zID8/IFtdKSB7XG5cdFx0XHRcdGlmICh0cy5pc1ZhcmlhYmxlRGVjbGFyYXRpb24oZGVjbGFyYXRpb24pICYmIHRoaXMuY29uc3RWYXJpYWJsZShkZWNsYXJhdGlvbikgJiZcblx0XHRcdFx0XHRkZWNsYXJhdGlvbi5pbml0aWFsaXplcikge1xuXHRcdFx0XHRcdGNvbnN0IG9yaWdpbiA9IGZyb21PYmplY3RQcm9wZXJ0eShkZWNsYXJhdGlvbi5pbml0aWFsaXplciwgcHJvcGVydHlQYXRoKTtcblx0XHRcdFx0XHRpZiAob3JpZ2luKSB7XG5cdFx0XHRcdFx0XHRyZXR1cm4gb3JpZ2luO1xuXHRcdFx0XHRcdH1cblx0XHRcdFx0fSBlbHNlIGlmICh0cy5pc1Byb3BlcnR5QXNzaWdubWVudChkZWNsYXJhdGlvbikgJiYgdGhpcy5jb25zdFByb3BlcnR5KGRlY2xhcmF0aW9uKSAmJlxuXHRcdFx0XHRcdGRlY2xhcmF0aW9uLm5hbWUuZ2V0VGV4dCgpID09PSBwcm9wZXJ0eU5hbWUpIHtcblx0XHRcdFx0XHRjb25zdCBvcmlnaW4gPSBmcm9tRXhwcmVzc2lvbihkZWNsYXJhdGlvbi5pbml0aWFsaXplcik7XG5cdFx0XHRcdFx0aWYgKG9yaWdpbikge1xuXHRcdFx0XHRcdFx0cmV0dXJuIG9yaWdpbjtcblx0XHRcdFx0XHR9XG5cdFx0XHRcdH0gZWxzZSBpZiAodHMuaXNTaG9ydGhhbmRQcm9wZXJ0eUFzc2lnbm1lbnQoZGVjbGFyYXRpb24pICYmIHRoaXMuY29uc3RQcm9wZXJ0eShkZWNsYXJhdGlvbikgJiZcblx0XHRcdFx0XHRkZWNsYXJhdGlvbi5uYW1lLnRleHQgPT09IHByb3BlcnR5TmFtZSkge1xuXHRcdFx0XHRcdGNvbnN0IG9yaWdpbiA9IGZyb21TeW1ib2wodGhpcy5jaGVja2VyLmdldFNob3J0aGFuZEFzc2lnbm1lbnRWYWx1ZVN5bWJvbChkZWNsYXJhdGlvbikpO1xuXHRcdFx0XHRcdGlmIChvcmlnaW4pIHtcblx0XHRcdFx0XHRcdHJldHVybiBvcmlnaW47XG5cdFx0XHRcdFx0fVxuXHRcdFx0XHR9XG5cdFx0XHR9XG5cdFx0XHRyZXR1cm4gdW5kZWZpbmVkO1xuXHRcdH07XG5cdFx0Y29uc3QgZnJvbU9iamVjdFByb3BlcnR5ID0gKFxuXHRcdFx0ZXhwcmVzc2lvbjogdHMuRXhwcmVzc2lvbixcblx0XHRcdHByb3BlcnR5UGF0aDogc3RyaW5nW11cblx0XHQpOiB0cy5DYWxsRXhwcmVzc2lvbiB8IHVuZGVmaW5lZCA9PiB7XG5cdFx0XHRjb25zdCBbIHByb3BlcnR5TmFtZSwgLi4ucmVtYWluaW5nIF0gPSBwcm9wZXJ0eVBhdGg7XG5cdFx0XHRjb25zdCBvYmplY3RWYWx1ZSA9IHRoaXMudW53cmFwKGV4cHJlc3Npb24pO1xuXHRcdFx0aWYgKHRzLmlzT2JqZWN0TGl0ZXJhbEV4cHJlc3Npb24ob2JqZWN0VmFsdWUpKSB7XG5cdFx0XHRcdGZvciAoY29uc3QgcHJvcGVydHkgb2Ygb2JqZWN0VmFsdWUucHJvcGVydGllcykge1xuXHRcdFx0XHRcdGlmICh0cy5pc1Byb3BlcnR5QXNzaWdubWVudChwcm9wZXJ0eSkgJiYgcHJvcGVydHkubmFtZS5nZXRUZXh0KCkgPT09IHByb3BlcnR5TmFtZSkge1xuXHRcdFx0XHRcdFx0Y29uc3QgcHJvcGVydHlSZXN1bHQgPSByZW1haW5pbmcubGVuZ3RoID09PSAwXG5cdFx0XHRcdFx0XHRcdD8gZnJvbUV4cHJlc3Npb24ocHJvcGVydHkuaW5pdGlhbGl6ZXIpXG5cdFx0XHRcdFx0XHRcdDogZnJvbU9iamVjdFByb3BlcnR5KHByb3BlcnR5LmluaXRpYWxpemVyLCByZW1haW5pbmcpO1xuXHRcdFx0XHRcdFx0cmV0dXJuIHByb3BlcnR5UmVzdWx0O1xuXHRcdFx0XHRcdH1cblx0XHRcdFx0XHRpZiAodHMuaXNTaG9ydGhhbmRQcm9wZXJ0eUFzc2lnbm1lbnQocHJvcGVydHkpICYmIHByb3BlcnR5Lm5hbWUudGV4dCA9PT0gcHJvcGVydHlOYW1lKSB7XG5cdFx0XHRcdFx0XHRjb25zdCBwcm9wZXJ0eVJlc3VsdCA9IHJlbWFpbmluZy5sZW5ndGggPT09IDBcblx0XHRcdFx0XHRcdFx0PyBmcm9tU3ltYm9sKHRoaXMuY2hlY2tlci5nZXRTaG9ydGhhbmRBc3NpZ25tZW50VmFsdWVTeW1ib2wocHJvcGVydHkpKVxuXHRcdFx0XHRcdFx0XHQ6IGZyb21PYmplY3RQcm9wZXJ0eShwcm9wZXJ0eS5uYW1lLCByZW1haW5pbmcpO1xuXHRcdFx0XHRcdFx0cmV0dXJuIHByb3BlcnR5UmVzdWx0O1xuXHRcdFx0XHRcdH1cblx0XHRcdFx0fVxuXHRcdFx0XHRyZXR1cm4gdW5kZWZpbmVkO1xuXHRcdFx0fVxuXHRcdFx0aWYgKCF0cy5pc0lkZW50aWZpZXIob2JqZWN0VmFsdWUpICYmICF0cy5pc1Byb3BlcnR5QWNjZXNzRXhwcmVzc2lvbihvYmplY3RWYWx1ZSkpIHtcblx0XHRcdFx0cmV0dXJuIHVuZGVmaW5lZDtcblx0XHRcdH1cblx0XHRcdGNvbnN0IG9iamVjdFJlc3VsdCA9IGZyb21PYmplY3RTeW1ib2wodGhpcy5jaGVja2VyLmdldFN5bWJvbEF0TG9jYXRpb24ob2JqZWN0VmFsdWUpLCBwcm9wZXJ0eVBhdGgpO1xuXHRcdFx0cmV0dXJuIG9iamVjdFJlc3VsdDtcblx0XHR9O1xuXHRcdGNvbnN0IGZyb21CaW5kaW5nRWxlbWVudCA9IChkZWNsYXJhdGlvbjogdHMuQmluZGluZ0VsZW1lbnQpOiB0cy5DYWxsRXhwcmVzc2lvbiB8IHVuZGVmaW5lZCA9PiB7XG5cdFx0XHRjb25zdCBwcm9wZXJ0eVBhdGg6IHN0cmluZ1tdID0gW107XG5cdFx0XHRsZXQgYmluZGluZ0N1cnJlbnQ6IHRzLk5vZGUgPSBkZWNsYXJhdGlvbjtcblx0XHRcdHdoaWxlICh0cy5pc0JpbmRpbmdFbGVtZW50KGJpbmRpbmdDdXJyZW50KSkge1xuXHRcdFx0XHRjb25zdCBwcm9wZXJ0eSA9IGJpbmRpbmdDdXJyZW50LnByb3BlcnR5TmFtZSA/PyBiaW5kaW5nQ3VycmVudC5uYW1lO1xuXHRcdFx0XHRpZiAoIXRzLmlzSWRlbnRpZmllcihwcm9wZXJ0eSkpIHtcblx0XHRcdFx0XHRyZXR1cm4gdW5kZWZpbmVkO1xuXHRcdFx0XHR9XG5cdFx0XHRcdHByb3BlcnR5UGF0aC51bnNoaWZ0KHByb3BlcnR5LnRleHQpO1xuXHRcdFx0XHRiaW5kaW5nQ3VycmVudCA9IGJpbmRpbmdDdXJyZW50LnBhcmVudC5wYXJlbnQ7XG5cdFx0XHR9XG5cdFx0XHRpZiAoIXRzLmlzVmFyaWFibGVEZWNsYXJhdGlvbihiaW5kaW5nQ3VycmVudCkgfHwgIXRoaXMuY29uc3RWYXJpYWJsZShiaW5kaW5nQ3VycmVudCkgfHxcblx0XHRcdFx0IWJpbmRpbmdDdXJyZW50LmluaXRpYWxpemVyKSB7XG5cdFx0XHRcdHJldHVybiB1bmRlZmluZWQ7XG5cdFx0XHR9XG5cdFx0XHRjb25zdCBiaW5kaW5nUmVzdWx0ID0gZnJvbU9iamVjdFByb3BlcnR5KGJpbmRpbmdDdXJyZW50LmluaXRpYWxpemVyLCBwcm9wZXJ0eVBhdGgpO1xuXHRcdFx0aWYgKCFiaW5kaW5nUmVzdWx0ICYmIGRlY2xhcmF0aW9uLmluaXRpYWxpemVyKSB7XG5cdFx0XHRcdGNvbnN0IGZhbGxiYWNrID0gZnJvbUV4cHJlc3Npb24oZGVjbGFyYXRpb24uaW5pdGlhbGl6ZXIpO1xuXHRcdFx0XHRyZXR1cm4gZmFsbGJhY2s7XG5cdFx0XHR9XG5cdFx0XHRyZXR1cm4gYmluZGluZ1Jlc3VsdDtcblx0XHR9O1xuXHRcdGNvbnN0IGZyb21FeHByZXNzaW9uID0gKGV4cHJlc3Npb246IHRzLkV4cHJlc3Npb24pOiB0cy5DYWxsRXhwcmVzc2lvbiB8IHVuZGVmaW5lZCA9PiB7XG5cdFx0XHRjb25zdCBleHByZXNzaW9uVmFsdWUgPSB0aGlzLnVud3JhcChleHByZXNzaW9uKTtcblx0XHRcdGlmICh0aGlzLmlzRGVmaW5pdGlvbkNhbGwoZXhwcmVzc2lvblZhbHVlKSkge1xuXHRcdFx0XHRyZXR1cm4gZXhwcmVzc2lvblZhbHVlO1xuXHRcdFx0fVxuXHRcdFx0aWYgKHRzLmlzRWxlbWVudEFjY2Vzc0V4cHJlc3Npb24oZXhwcmVzc2lvblZhbHVlKSAmJlxuXHRcdFx0XHR0cy5pc1N0cmluZ0xpdGVyYWxMaWtlKGV4cHJlc3Npb25WYWx1ZS5hcmd1bWVudEV4cHJlc3Npb24pKSB7XG5cdFx0XHRcdGNvbnN0IGVsZW1lbnRSZXN1bHQgPSBmcm9tT2JqZWN0UHJvcGVydHkoXG5cdFx0XHRcdFx0ZXhwcmVzc2lvblZhbHVlLmV4cHJlc3Npb24sXG5cdFx0XHRcdFx0WyBleHByZXNzaW9uVmFsdWUuYXJndW1lbnRFeHByZXNzaW9uLnRleHQgXVxuXHRcdFx0XHQpO1xuXHRcdFx0XHRyZXR1cm4gZWxlbWVudFJlc3VsdDtcblx0XHRcdH1cblx0XHRcdGlmICghdHMuaXNJZGVudGlmaWVyKGV4cHJlc3Npb25WYWx1ZSkgJiYgIXRzLmlzUHJvcGVydHlBY2Nlc3NFeHByZXNzaW9uKGV4cHJlc3Npb25WYWx1ZSkpIHtcblx0XHRcdFx0cmV0dXJuIHVuZGVmaW5lZDtcblx0XHRcdH1cblx0XHRcdGNvbnN0IGV4cHJlc3Npb25SZXN1bHQgPSBmcm9tU3ltYm9sKHRoaXMuY2hlY2tlci5nZXRTeW1ib2xBdExvY2F0aW9uKGV4cHJlc3Npb25WYWx1ZSkpO1xuXHRcdFx0cmV0dXJuIGV4cHJlc3Npb25SZXN1bHQ7XG5cdFx0fTtcblx0XHRjb25zdCBmcm9tU3ltYm9sID0gKGNhbmRpZGF0ZVN5bWJvbDogdHMuU3ltYm9sIHwgdW5kZWZpbmVkKTogdHMuQ2FsbEV4cHJlc3Npb24gfCB1bmRlZmluZWQgPT4ge1xuXHRcdFx0Y29uc3QgcmVhbCA9IHRoaXMucmVhbChjYW5kaWRhdGVTeW1ib2wpO1xuXHRcdFx0aWYgKCFyZWFsIHx8IHNlZW4uaGFzKHJlYWwpKSB7XG5cdFx0XHRcdHJldHVybiB1bmRlZmluZWQ7XG5cdFx0XHR9XG5cdFx0XHRzZWVuLmFkZChyZWFsKTtcblx0XHRcdGZvciAoY29uc3QgZGVjbGFyYXRpb24gb2YgcmVhbC5kZWNsYXJhdGlvbnMgPz8gW10pIHtcblx0XHRcdFx0aWYgKHRzLmlzVmFyaWFibGVEZWNsYXJhdGlvbihkZWNsYXJhdGlvbikpIHtcblx0XHRcdFx0XHRpZiAoIXRoaXMuY29uc3RWYXJpYWJsZShkZWNsYXJhdGlvbikgfHwgIWRlY2xhcmF0aW9uLmluaXRpYWxpemVyKSB7XG5cdFx0XHRcdFx0XHRjb250aW51ZTtcblx0XHRcdFx0XHR9XG5cdFx0XHRcdFx0Y29uc3Qgb3JpZ2luID0gZnJvbUV4cHJlc3Npb24oZGVjbGFyYXRpb24uaW5pdGlhbGl6ZXIpO1xuXHRcdFx0XHRcdGlmIChvcmlnaW4pIHtcblx0XHRcdFx0XHRcdHJldHVybiBvcmlnaW47XG5cdFx0XHRcdFx0fVxuXHRcdFx0XHR9IGVsc2UgaWYgKHRzLmlzUHJvcGVydHlBc3NpZ25tZW50KGRlY2xhcmF0aW9uKSAmJiB0aGlzLmNvbnN0UHJvcGVydHkoZGVjbGFyYXRpb24pKSB7XG5cdFx0XHRcdFx0Y29uc3Qgb3JpZ2luID0gZnJvbUV4cHJlc3Npb24oZGVjbGFyYXRpb24uaW5pdGlhbGl6ZXIpO1xuXHRcdFx0XHRcdGlmIChvcmlnaW4pIHtcblx0XHRcdFx0XHRcdHJldHVybiBvcmlnaW47XG5cdFx0XHRcdFx0fVxuXHRcdFx0XHR9IGVsc2UgaWYgKHRzLmlzU2hvcnRoYW5kUHJvcGVydHlBc3NpZ25tZW50KGRlY2xhcmF0aW9uKSAmJiB0aGlzLmNvbnN0UHJvcGVydHkoZGVjbGFyYXRpb24pKSB7XG5cdFx0XHRcdFx0Y29uc3Qgb3JpZ2luID0gZnJvbVN5bWJvbCh0aGlzLmNoZWNrZXIuZ2V0U2hvcnRoYW5kQXNzaWdubWVudFZhbHVlU3ltYm9sKGRlY2xhcmF0aW9uKSk7XG5cdFx0XHRcdFx0aWYgKG9yaWdpbikge1xuXHRcdFx0XHRcdFx0cmV0dXJuIG9yaWdpbjtcblx0XHRcdFx0XHR9XG5cdFx0XHRcdH0gZWxzZSBpZiAodHMuaXNCaW5kaW5nRWxlbWVudChkZWNsYXJhdGlvbikpIHtcblx0XHRcdFx0XHRjb25zdCBvcmlnaW4gPSBmcm9tQmluZGluZ0VsZW1lbnQoZGVjbGFyYXRpb24pO1xuXHRcdFx0XHRcdGlmIChvcmlnaW4pIHtcblx0XHRcdFx0XHRcdHJldHVybiBvcmlnaW47XG5cdFx0XHRcdFx0fVxuXHRcdFx0XHR9IGVsc2UgaWYgKHRzLmlzRXhwb3J0QXNzaWdubWVudChkZWNsYXJhdGlvbikpIHtcblx0XHRcdFx0XHRjb25zdCBvcmlnaW4gPSBmcm9tRXhwcmVzc2lvbihkZWNsYXJhdGlvbi5leHByZXNzaW9uKTtcblx0XHRcdFx0XHRpZiAob3JpZ2luKSB7XG5cdFx0XHRcdFx0XHRyZXR1cm4gb3JpZ2luO1xuXHRcdFx0XHRcdH1cblx0XHRcdFx0fSBlbHNlIGlmICh0cy5pc1BhcmFtZXRlcihkZWNsYXJhdGlvbikgJiYgZGVjbGFyYXRpb24udHlwZSAmJiB0cy5pc1R5cGVRdWVyeU5vZGUoZGVjbGFyYXRpb24udHlwZSkpIHtcblx0XHRcdFx0XHRjb25zdCBxdWVyaWVkID0gdGhpcy5jaGVja2VyLmdldFN5bWJvbEF0TG9jYXRpb24oZGVjbGFyYXRpb24udHlwZS5leHByTmFtZSk7XG5cdFx0XHRcdFx0Y29uc3Qgb3JpZ2luID0gZnJvbVN5bWJvbChxdWVyaWVkKTtcblx0XHRcdFx0XHRpZiAob3JpZ2luKSB7XG5cdFx0XHRcdFx0XHRyZXR1cm4gb3JpZ2luO1xuXHRcdFx0XHRcdH1cblx0XHRcdFx0fVxuXHRcdFx0fVxuXHRcdFx0cmV0dXJuIHVuZGVmaW5lZDtcblx0XHR9O1xuXHRcdGNvbnN0IGN1cnJlbnQgPSB0aGlzLnVud3JhcChub2RlKTtcblx0XHRjb25zdCBkaXJlY3QgPSBmcm9tRXhwcmVzc2lvbihjdXJyZW50KTtcblx0XHRpZiAoZGlyZWN0KSB7XG5cdFx0XHRyZXR1cm4gZGlyZWN0O1xuXHRcdH1cblx0XHRpZiAoIXRzLmlzSWRlbnRpZmllcihjdXJyZW50KSAmJiAhdHMuaXNQcm9wZXJ0eUFjY2Vzc0V4cHJlc3Npb24oY3VycmVudCkpIHtcblx0XHRcdHJldHVybiB1bmRlZmluZWQ7XG5cdFx0fVxuXHRcdGNvbnN0IHR5cGUgPSB0aGlzLmNoZWNrZXIuZ2V0VHlwZUF0TG9jYXRpb24oY3VycmVudCk7XG5cdFx0Y29uc3QgcmVzdWx0ID0gZnJvbVN5bWJvbCh0eXBlLnN5bWJvbCk7XG5cdFx0cmV0dXJuIHJlc3VsdDtcblx0fVxuXG5cdHByaXZhdGUgdGhlbmFibGUgKHR5cGU6IHRzLlR5cGUgfCB1bmRlZmluZWQpOiBib29sZWFuIHtcblx0XHRpZiAoIXR5cGUgfHwgdHlwZS5mbGFncyAmICh0cy5UeXBlRmxhZ3MuQW55IHwgdHMuVHlwZUZsYWdzLk5ldmVyIHwgdHMuVHlwZUZsYWdzLlVua25vd24pKSB7XG5cdFx0XHRyZXR1cm4gZmFsc2U7XG5cdFx0fVxuXHRcdGNvbnN0IHRoZW4gPSB0eXBlLmdldFByb3BlcnR5KCd0aGVuJyk7XG5cdFx0Y29uc3QgcmVzdWx0ID0gISF0aGVuICYmIHRoaXMuY2hlY2tlci5nZXRUeXBlT2ZTeW1ib2wodGhlbikuZ2V0Q2FsbFNpZ25hdHVyZXMoKS5sZW5ndGggPiAwO1xuXHRcdHJldHVybiByZXN1bHQ7XG5cdH1cblxuXHRwcml2YXRlIHJldHVybnNWYWx1ZSAoZm46IEZ1bmN0aW9uSGFuZGxlcik6IGJvb2xlYW4ge1xuXHRcdGlmIChmbi5ib2R5ICYmICF0cy5pc0Jsb2NrKGZuLmJvZHkpKSB7XG5cdFx0XHRyZXR1cm4gdHJ1ZTtcblx0XHR9XG5cdFx0bGV0IGZvdW5kID0gZmFsc2U7XG5cdFx0Y29uc3QgbG9vayA9IChub2RlOiB0cy5Ob2RlKTogdm9pZCA9PiB7XG5cdFx0XHRpZiAoZm91bmQgfHwgKHRzLmlzRnVuY3Rpb25MaWtlKG5vZGUpICYmIG5vZGUgIT09IGZuKSB8fCB0cy5pc0NsYXNzTGlrZShub2RlKSkge1xuXHRcdFx0XHRyZXR1cm47XG5cdFx0XHR9XG5cdFx0XHRpZiAodHMuaXNSZXR1cm5TdGF0ZW1lbnQobm9kZSkgJiYgbm9kZS5leHByZXNzaW9uKSB7XG5cdFx0XHRcdGZvdW5kID0gdHJ1ZTtcblx0XHRcdFx0cmV0dXJuO1xuXHRcdFx0fVxuXHRcdFx0dHMuZm9yRWFjaENoaWxkKG5vZGUsIGxvb2spO1xuXHRcdH07XG5cdFx0aWYgKGZuLmJvZHkpIHtcblx0XHRcdGxvb2soZm4uYm9keSk7XG5cdFx0fVxuXHRcdHJldHVybiBmb3VuZDtcblx0fVxuXG5cdHByaXZhdGUgcmV0dXJuZWRUeXBlIChmbjogRnVuY3Rpb25IYW5kbGVyLCBzaWduYXR1cmU6IHRzLlNpZ25hdHVyZSk6IHRzLlR5cGUgfCB1bmRlZmluZWQge1xuXHRcdGNvbnN0IHJldHVybmVkID0gdGhpcy5yZXR1cm5lZEV4cHJlc3Npb24oZm4pO1xuXHRcdGlmIChyZXR1cm5lZCAmJiB0cy5pc0NhbGxFeHByZXNzaW9uKHJldHVybmVkKSkge1xuXHRcdFx0Y29uc3QgZGVjbGFyZWQgPSB0aGlzLmRlY2xhcmVkUmV0dXJuVHlwZShyZXR1cm5lZCk7XG5cdFx0XHRpZiAoZGVjbGFyZWQpIHtcblx0XHRcdFx0cmV0dXJuIGRlY2xhcmVkO1xuXHRcdFx0fVxuXHRcdH1cblx0XHRjb25zdCByZXN1bHQgPSBzaWduYXR1cmUuZ2V0UmV0dXJuVHlwZSgpO1xuXHRcdHJldHVybiByZXN1bHQ7XG5cdH1cblxuXHQvLyBBc3luYyBkZXRlY3Rpb24gbXVzdCBub3QgcmVzb2x2ZSBhIHJldHVybmVkIGNhbGw6IGluZmVycmluZyB0aGVcblx0Ly8gY2FsbGVlJ3MgdHlwZSBhcmd1bWVudHMgZnJvbSBhIGRlZXAgdGhpcyBjaGFpbiBpcyBxdWFkcmF0aWMuIFRoZVxuXHQvLyBjYWxsZWUncyBkZWNsYXJlZCByZXR1cm4gdHlwZSBhbnN3ZXJzIHRoZW5hYmxlIHdpdGhvdXQgaW5mZXJlbmNlLlxuXHQvLyBBIHJldHVybiB0eXBlIHN0aWxsIHdyaXR0ZW4gaW4gdGVybXMgb2YgdGhlIGNhbGwncyB0eXBlIGFyZ3VtZW50c1xuXHQvLyAoYSBiYXJlIHR5cGUgcGFyYW1ldGVyLCBhIGNvbmRpdGlvbmFsLCBhbiBpbmRleGVkIGFjY2VzcywgYVxuXHQvLyBzdWJzdGl0dXRpb24sIG9yIGEgdW5pb24vaW50ZXJzZWN0aW9uIGNvbnRhaW5pbmcgYW55IG9mIHRob3NlKSBhbmRcblx0Ly8gb3ZlcmxvYWRzIHRoYXQgZGlzYWdyZWUgZmFsbCBiYWNrIHRvIHRoZSByZXNvbHZlZCB0eXBlICh1bmRlZmluZWQpLlxuXHRwcml2YXRlIGRlY2xhcmVkUmV0dXJuVHlwZSAoY2FsbDogdHMuQ2FsbEV4cHJlc3Npb24pOiB0cy5UeXBlIHwgdW5kZWZpbmVkIHtcblx0XHRjb25zdCBzeW1ib2wgPSB0aGlzLnJlYWwodGhpcy5jaGVja2VyLmdldFN5bWJvbEF0TG9jYXRpb24oY2FsbC5leHByZXNzaW9uKSk7XG5cdFx0aWYgKCFzeW1ib2wpIHtcblx0XHRcdHJldHVybiB1bmRlZmluZWQ7XG5cdFx0fVxuXHRcdGNvbnN0IHNpZ25hdHVyZXMgPSB0aGlzLmNoZWNrZXIuZ2V0VHlwZU9mU3ltYm9sKHN5bWJvbCkuZ2V0Q2FsbFNpZ25hdHVyZXMoKTtcblx0XHRsZXQgYWdyZWVkOiB0cy5UeXBlIHwgdW5kZWZpbmVkO1xuXHRcdGZvciAoY29uc3Qgc2lnbmF0dXJlIG9mIHNpZ25hdHVyZXMpIHtcblx0XHRcdGNvbnN0IGRlY2xhcmVkID0gc2lnbmF0dXJlLmdldFJldHVyblR5cGUoKTtcblx0XHRcdGlmICh0aGlzLm1lbnRpb25zQ2FsbFR5cGVBcmd1bWVudHMoZGVjbGFyZWQpKSB7XG5cdFx0XHRcdHJldHVybiB1bmRlZmluZWQ7XG5cdFx0XHR9XG5cdFx0XHRpZiAoYWdyZWVkICYmIGFncmVlZCAhPT0gZGVjbGFyZWQpIHtcblx0XHRcdFx0cmV0dXJuIHVuZGVmaW5lZDtcblx0XHRcdH1cblx0XHRcdGFncmVlZCA9IGRlY2xhcmVkO1xuXHRcdH1cblx0XHRyZXR1cm4gYWdyZWVkO1xuXHR9XG5cblx0cHJpdmF0ZSBtZW50aW9uc0NhbGxUeXBlQXJndW1lbnRzICh0eXBlOiB0cy5UeXBlKTogYm9vbGVhbiB7XG5cdFx0aWYgKHR5cGUuZmxhZ3MgJiB0cy5UeXBlRmxhZ3MuVHlwZVBhcmFtZXRlcikge1xuXHRcdFx0cmV0dXJuIHRydWU7XG5cdFx0fVxuXHRcdGlmICh0eXBlLmZsYWdzICYgKHRzLlR5cGVGbGFncy5Db25kaXRpb25hbCB8IHRzLlR5cGVGbGFncy5JbmRleGVkQWNjZXNzIHwgdHMuVHlwZUZsYWdzLlN1YnN0aXR1dGlvbikpIHtcblx0XHRcdHJldHVybiB0cnVlO1xuXHRcdH1cblx0XHRpZiAodHlwZS5pc1VuaW9uKCkgfHwgdHlwZS5pc0ludGVyc2VjdGlvbigpKSB7XG5cdFx0XHRjb25zdCByZXN1bHQgPSB0eXBlLnR5cGVzLnNvbWUoaXRlbSA9PiB0aGlzLm1lbnRpb25zQ2FsbFR5cGVBcmd1bWVudHMoaXRlbSkpO1xuXHRcdFx0cmV0dXJuIHJlc3VsdDtcblx0XHR9XG5cdFx0cmV0dXJuIGZhbHNlO1xuXHR9XG5cblx0cHJpdmF0ZSByZXR1cm5lZEV4cHJlc3Npb24gKGZuOiBGdW5jdGlvbkhhbmRsZXIpOiB0cy5FeHByZXNzaW9uIHwgdW5kZWZpbmVkIHtcblx0XHRpZiAoZm4uYm9keSAmJiAhdHMuaXNCbG9jayhmbi5ib2R5KSkge1xuXHRcdFx0cmV0dXJuIGZuLmJvZHk7XG5cdFx0fVxuXHRcdGNvbnN0IGZvdW5kOiB0cy5FeHByZXNzaW9uW10gPSBbXTtcblx0XHRjb25zdCBsb29rID0gKG5vZGU6IHRzLk5vZGUpOiB2b2lkID0+IHtcblx0XHRcdGlmIChmb3VuZC5sZW5ndGggPiAxIHx8ICh0cy5pc0Z1bmN0aW9uTGlrZShub2RlKSAmJiBub2RlICE9PSBmbikgfHwgdHMuaXNDbGFzc0xpa2Uobm9kZSkpIHtcblx0XHRcdFx0cmV0dXJuO1xuXHRcdFx0fVxuXHRcdFx0aWYgKHRzLmlzUmV0dXJuU3RhdGVtZW50KG5vZGUpICYmIG5vZGUuZXhwcmVzc2lvbikge1xuXHRcdFx0XHRmb3VuZC5wdXNoKG5vZGUuZXhwcmVzc2lvbik7XG5cdFx0XHRcdHJldHVybjtcblx0XHRcdH1cblx0XHRcdHRzLmZvckVhY2hDaGlsZChub2RlLCBsb29rKTtcblx0XHR9O1xuXHRcdGlmIChmbi5ib2R5KSB7XG5cdFx0XHRsb29rKGZuLmJvZHkpO1xuXHRcdH1cblx0XHRjb25zdCByZXN1bHQgPSBmb3VuZC5sZW5ndGggPT09IDEgPyBmb3VuZFsgMCBdIDogdW5kZWZpbmVkO1xuXHRcdHJldHVybiByZXN1bHQ7XG5cdH1cblxuXHRwcml2YXRlIGlubGluZUZ1bmN0aW9uSGFuZGxlciAoaGFuZGxlcjogQ29uc3RydWN0b3JIYW5kbGVyKTogYm9vbGVhbiB7XG5cdFx0aWYgKCF0cy5pc0Z1bmN0aW9uRXhwcmVzc2lvbihoYW5kbGVyKSAmJiAhdHMuaXNBcnJvd0Z1bmN0aW9uKGhhbmRsZXIpKSB7XG5cdFx0XHRyZXR1cm4gZmFsc2U7XG5cdFx0fVxuXHRcdGxldCBjdXJyZW50OiB0cy5Ob2RlID0gaGFuZGxlcjtcblx0XHR3aGlsZSAodHMuaXNQYXJlbnRoZXNpemVkRXhwcmVzc2lvbihjdXJyZW50LnBhcmVudCkgfHwgdHMuaXNBc0V4cHJlc3Npb24oY3VycmVudC5wYXJlbnQpIHx8XG5cdFx0XHR0cy5pc1NhdGlzZmllc0V4cHJlc3Npb24oY3VycmVudC5wYXJlbnQpIHx8IHRzLmlzTm9uTnVsbEV4cHJlc3Npb24oY3VycmVudC5wYXJlbnQpKSB7XG5cdFx0XHRjdXJyZW50ID0gY3VycmVudC5wYXJlbnQ7XG5cdFx0fVxuXHRcdGNvbnN0IHJlc3VsdCA9IHRzLmlzQ2FsbEV4cHJlc3Npb24oY3VycmVudC5wYXJlbnQpO1xuXHRcdHJldHVybiByZXN1bHQ7XG5cdH1cblxuXHRyZWFkSGFuZGxlciAoaGFuZGxlcjogQ29uc3RydWN0b3JIYW5kbGVyKTogQ2hlY2tlclJlYWRSZXN1bHQgfCB1bmRlZmluZWQge1xuXHRcdHRoaXMuZXhwYW5zaW9uV29yayA9IDA7XG5cdFx0dGhpcy53YXJuaW5ncyA9IFtdO1xuXHRcdGxldCBzaWduYXR1cmU6IHRzLlNpZ25hdHVyZSB8IHVuZGVmaW5lZDtcblx0XHRsZXQgb3duOiB0cy5UeXBlIHwgdW5kZWZpbmVkO1xuXHRcdGxldCBpc0FzeW5jID0gZmFsc2U7XG5cdFx0bGV0IHVzZUJvZHlSZWFkZXIgPSBmYWxzZTtcblx0XHRpZiAodHMuaXNGdW5jdGlvbkV4cHJlc3Npb24oaGFuZGxlcikgfHwgdHMuaXNBcnJvd0Z1bmN0aW9uKGhhbmRsZXIpIHx8IHRzLmlzRnVuY3Rpb25EZWNsYXJhdGlvbihoYW5kbGVyKSkge1xuXHRcdFx0c2lnbmF0dXJlID0gdGhpcy5jaGVja2VyLmdldFNpZ25hdHVyZUZyb21EZWNsYXJhdGlvbihoYW5kbGVyKTtcblx0XHRcdGlmICghc2lnbmF0dXJlKSB7XG5cdFx0XHRcdHJldHVybiB1bmRlZmluZWQ7XG5cdFx0XHR9XG5cdFx0XHRjb25zdCBhc3luY0Z1bmN0aW9uID0gISEodHMuZ2V0Q29tYmluZWRNb2RpZmllckZsYWdzKGhhbmRsZXIpICYgdHMuTW9kaWZpZXJGbGFncy5Bc3luYyk7XG5cdFx0XHRpZiAoYXN5bmNGdW5jdGlvbikge1xuXHRcdFx0XHRpc0FzeW5jID0gdHJ1ZTtcblx0XHRcdH0gZWxzZSBpZiAoaGFuZGxlci50eXBlKSB7XG5cdFx0XHRcdGlzQXN5bmMgPSB0aGlzLnRoZW5hYmxlKHRoaXMuY2hlY2tlci5nZXRUeXBlRnJvbVR5cGVOb2RlKGhhbmRsZXIudHlwZSkpO1xuXHRcdFx0fSBlbHNlIGlmICh0aGlzLnJldHVybnNWYWx1ZShoYW5kbGVyKSkge1xuXHRcdFx0XHRpc0FzeW5jID0gdGhpcy50aGVuYWJsZSh0aGlzLnJldHVybmVkVHlwZShoYW5kbGVyLCBzaWduYXR1cmUpKTtcblx0XHRcdH1cblx0XHRcdGlmIChzaWduYXR1cmUudGhpc1BhcmFtZXRlcikge1xuXHRcdFx0XHRvd24gPSB0aGlzLmNoZWNrZXIuZ2V0VHlwZU9mU3ltYm9sKHNpZ25hdHVyZS50aGlzUGFyYW1ldGVyKTtcblx0XHRcdH0gZWxzZSB7XG5cdFx0XHRcdHVzZUJvZHlSZWFkZXIgPSB0cnVlO1xuXHRcdFx0fVxuXHRcdH0gZWxzZSBpZiAodHMuaXNJZGVudGlmaWVyKGhhbmRsZXIpIHx8IHRzLmlzQ2xhc3NFeHByZXNzaW9uKGhhbmRsZXIpIHx8IHRzLmlzQ2xhc3NEZWNsYXJhdGlvbihoYW5kbGVyKSB8fFxuXHRcdFx0dHMuaXNQcm9wZXJ0eUFjY2Vzc0V4cHJlc3Npb24oaGFuZGxlcikpIHtcblx0XHRcdGxldCBzeW1ib2w6IHRzLlN5bWJvbCB8IHVuZGVmaW5lZDtcblx0XHRcdGlmICh0cy5pc0lkZW50aWZpZXIoaGFuZGxlcikgfHwgdHMuaXNQcm9wZXJ0eUFjY2Vzc0V4cHJlc3Npb24oaGFuZGxlcikpIHtcblx0XHRcdFx0c3ltYm9sID0gdGhpcy5yZWFsKHRoaXMuY2hlY2tlci5nZXRTeW1ib2xBdExvY2F0aW9uKGhhbmRsZXIpKTtcblx0XHRcdH0gZWxzZSBpZiAoaGFuZGxlci5uYW1lKSB7XG5cdFx0XHRcdHN5bWJvbCA9IHRoaXMucmVhbCh0aGlzLmNoZWNrZXIuZ2V0U3ltYm9sQXRMb2NhdGlvbihoYW5kbGVyLm5hbWUpKTtcblx0XHRcdH1cblx0XHRcdGNvbnN0IHR5cGUgPSBzeW1ib2wgPyB0aGlzLmNoZWNrZXIuZ2V0VHlwZU9mU3ltYm9sKHN5bWJvbCkgOiB0aGlzLmNoZWNrZXIuZ2V0VHlwZUF0TG9jYXRpb24oaGFuZGxlcik7XG5cdFx0XHRpZiAodHlwZS5mbGFncyAmIHRzLlR5cGVGbGFncy5BbnkpIHtcblx0XHRcdFx0cmV0dXJuIHVuZGVmaW5lZDtcblx0XHRcdH1cblx0XHRcdGNvbnN0IGNvbnN0cnVjdG9ycyA9IHR5cGUuZ2V0Q29uc3RydWN0U2lnbmF0dXJlcygpO1xuXHRcdFx0Y29uc3QgY2FsbHMgPSB0eXBlLmdldENhbGxTaWduYXR1cmVzKCk7XG5cdFx0XHRpZiAoY29uc3RydWN0b3JzLmxlbmd0aCA+IDApIHtcblx0XHRcdFx0c2lnbmF0dXJlID0gY29uc3RydWN0b3JzWyBjb25zdHJ1Y3RvcnMubGVuZ3RoIC0gMSBdO1xuXHRcdFx0XHRjb25zdCBtYWRlID0gc2lnbmF0dXJlLmdldFJldHVyblR5cGUoKTtcblx0XHRcdFx0aXNBc3luYyA9IHRoaXMudGhlbmFibGUobWFkZSk7XG5cdFx0XHRcdG93biA9IGlzQXN5bmMgPyB0aGlzLmNoZWNrZXIuZ2V0QXdhaXRlZFR5cGUobWFkZSkgOiBtYWRlO1xuXHRcdFx0fSBlbHNlIGlmIChjYWxscy5sZW5ndGggPiAwKSB7XG5cdFx0XHRcdHNpZ25hdHVyZSA9IGNhbGxzWyBjYWxscy5sZW5ndGggLSAxIF07XG5cdFx0XHRcdGlzQXN5bmMgPSB0aGlzLnRoZW5hYmxlKHNpZ25hdHVyZS5nZXRSZXR1cm5UeXBlKCkpO1xuXHRcdFx0XHRpZiAoc2lnbmF0dXJlLnRoaXNQYXJhbWV0ZXIpIHtcblx0XHRcdFx0XHRvd24gPSB0aGlzLmNoZWNrZXIuZ2V0VHlwZU9mU3ltYm9sKHNpZ25hdHVyZS50aGlzUGFyYW1ldGVyKTtcblx0XHRcdFx0fSBlbHNlIHtcblx0XHRcdFx0XHR1c2VCb2R5UmVhZGVyID0gdHJ1ZTtcblx0XHRcdFx0fVxuXHRcdFx0fSBlbHNlIHtcblx0XHRcdFx0cmV0dXJuIHVuZGVmaW5lZDtcblx0XHRcdH1cblx0XHR9IGVsc2Uge1xuXHRcdFx0cmV0dXJuIHVuZGVmaW5lZDtcblx0XHR9XG5cdFx0aWYgKCFzaWduYXR1cmUpIHtcblx0XHRcdHJldHVybiB1bmRlZmluZWQ7XG5cdFx0fVxuXHRcdGNvbnN0IHByb3BlcnRpZXMgPSBvd24gPyB0aGlzLmZpZWxkcyhvd24sIFsgb3duIF0pIDogbmV3IE1hcDxzdHJpbmcsIFByb3BlcnR5SW5mbz4oKTtcblx0XHRjb25zdCBjb25zdHJ1Y3RvclBhcmFtcyA9IHRoaXMucGFyYW1zKHNpZ25hdHVyZSwgW10sIHRydWUsIHRoaXMuaW5saW5lRnVuY3Rpb25IYW5kbGVyKGhhbmRsZXIpKTtcblx0XHRjb25zdCBpbnN0YW5jZVR5cGVPdmVycmlkZSA9IG93biAmJiBvd24uZmxhZ3MgJiB0cy5UeXBlRmxhZ3MuQW55ID8gJ2FueScgOiB1bmRlZmluZWQ7XG5cdFx0Y29uc3QgcmVzdWx0OiBDaGVja2VyUmVhZFJlc3VsdCA9IHtcblx0XHRcdHByb3BlcnRpZXMsXG5cdFx0XHRjb25zdHJ1Y3RvclBhcmFtcyxcblx0XHRcdGlzQXN5bmMsXG5cdFx0XHR1c2VCb2R5UmVhZGVyLFxuXHRcdFx0aW5zdGFuY2VUeXBlT3ZlcnJpZGUsXG5cdFx0XHR3YXJuaW5ncyA6IFsgLi4udGhpcy53YXJuaW5ncyBdLFxuXHRcdH07XG5cdFx0cmV0dXJuIHJlc3VsdDtcblx0fVxuXG5cdHByaXZhdGUgcmVsYXRpdmVNb2R1bGUgKGZpbGU6IHN0cmluZyk6IHN0cmluZyB7XG5cdFx0bGV0IHJlbGF0aXZlID0gbm9kZVBhdGgucmVsYXRpdmUodGhpcy5vdXREaXIsIGZpbGUpLnJlcGxhY2UoL1xcXFwvZywgJy8nKTtcblx0XHRpZiAodGhpcy5lc20pIHtcblx0XHRcdHJlbGF0aXZlID0gcmVsYXRpdmUucmVwbGFjZSgvKFxcLmQpP1xcLltjbV0/dHN4PyQvLCBleHRlbnNpb24gPT4ge1xuXHRcdFx0XHRsZXQgZXh0ZW5zaW9uUmVzdWx0ID0gJy5qcyc7XG5cdFx0XHRcdGlmIChleHRlbnNpb24gPT09ICcubXRzJyB8fCBleHRlbnNpb24gPT09ICcuZC5tdHMnKSB7XG5cdFx0XHRcdFx0ZXh0ZW5zaW9uUmVzdWx0ID0gJy5tanMnO1xuXHRcdFx0XHR9IGVsc2UgaWYgKGV4dGVuc2lvbiA9PT0gJy5jdHMnIHx8IGV4dGVuc2lvbiA9PT0gJy5kLmN0cycpIHtcblx0XHRcdFx0XHRleHRlbnNpb25SZXN1bHQgPSAnLmNqcyc7XG5cdFx0XHRcdH0gZWxzZSBpZiAoZXh0ZW5zaW9uID09PSAnLm1qcycgfHwgZXh0ZW5zaW9uID09PSAnLmNqcycgfHwgZXh0ZW5zaW9uID09PSAnLmpzJykge1xuXHRcdFx0XHRcdGV4dGVuc2lvblJlc3VsdCA9IGV4dGVuc2lvbjtcblx0XHRcdFx0fVxuXHRcdFx0XHRyZXR1cm4gZXh0ZW5zaW9uUmVzdWx0O1xuXHRcdFx0fSk7XG5cdFx0fSBlbHNlIHtcblx0XHRcdHJlbGF0aXZlID0gcmVsYXRpdmUucmVwbGFjZSgvKFxcLmQpP1xcLltjbV0/dHN4PyQvLCAnJyk7XG5cdFx0fVxuXHRcdGNvbnN0IHJlc3VsdCA9IHJlbGF0aXZlLnN0YXJ0c1dpdGgoJy4nKSA/IHJlbGF0aXZlIDogYC4vJHtyZWxhdGl2ZX1gO1xuXHRcdHJldHVybiByZXN1bHQ7XG5cdH1cblxuXHRwcml2YXRlIHBhY2thZ2VTcGVjaWZpZXIgKGZpbGU6IHN0cmluZyk6IHN0cmluZyB7XG5cdFx0Y29uc3QgbWFya2VyID0gJy9ub2RlX21vZHVsZXMvJztcblx0XHRjb25zdCBpbmRleCA9IGZpbGUubGFzdEluZGV4T2YobWFya2VyKTtcblx0XHRpZiAoaW5kZXggPCAwKSB7XG5cdFx0XHRyZXR1cm4gdGhpcy5yZWxhdGl2ZU1vZHVsZShmaWxlKTtcblx0XHR9XG5cdFx0Y29uc3QgcGFydHMgPSBmaWxlLnNsaWNlKGluZGV4ICsgbWFya2VyLmxlbmd0aCkuc3BsaXQoJy8nKTtcblx0XHRjb25zdCBwYWNrYWdlTmFtZSA9IHBhcnRzWyAwIF0gPT09ICdAdHlwZXMnXG5cdFx0XHQ/IHBhcnRzWyAxIF0uaW5jbHVkZXMoJ19fJykgPyBgQCR7cGFydHNbIDEgXS5yZXBsYWNlKCdfXycsICcvJyl9YCA6IHBhcnRzWyAxIF1cblx0XHRcdDogcGFydHNbIDAgXS5zdGFydHNXaXRoKCdAJylcblx0XHRcdFx0PyBgJHtwYXJ0c1sgMCBdfS8ke3BhcnRzWyAxIF19YFxuXHRcdFx0XHQ6IHBhcnRzWyAwIF07XG5cdFx0Y29uc3QgcmVzdCA9IHBhcnRzLnNsaWNlKHBhY2thZ2VOYW1lLnN0YXJ0c1dpdGgoJ0AnKSA/IDIgOiAxKS5qb2luKCcvJylcblx0XHRcdC5yZXBsYWNlKC9cXC5kXFwudHMkLywgJycpXG5cdFx0XHQucmVwbGFjZSgvXFwudHMkLywgJycpO1xuXHRcdGlmICghcmVzdCB8fCByZXN0ID09PSAnaW5kZXgnKSB7XG5cdFx0XHRyZXR1cm4gcGFja2FnZU5hbWU7XG5cdFx0fVxuXHRcdGNvbnN0IHJlc3VsdCA9IGAke3BhY2thZ2VOYW1lfS8ke3Jlc3R9YDtcblx0XHRyZXR1cm4gcmVzdWx0O1xuXHR9XG5cblx0cHJpdmF0ZSBpbXBvcnRSZXNvbHZlcyAoZnJvbTogc3RyaW5nLCBmaWxlOiBzdHJpbmcsIHN5bWJvbDogdHMuU3ltYm9sKTogYm9vbGVhbiB7XG5cdFx0Y29uc3QgcmVzb2x2ZWQgPSB0cy5yZXNvbHZlTW9kdWxlTmFtZShcblx0XHRcdGZyb20sXG5cdFx0XHRub2RlUGF0aC5qb2luKHRoaXMub3V0RGlyLCAndHlwZXMudHMnKSxcblx0XHRcdHRoaXMuY29tcGlsZXJPcHRpb25zLFxuXHRcdFx0dHMuc3lzXG5cdFx0KS5yZXNvbHZlZE1vZHVsZT8ucmVzb2x2ZWRGaWxlTmFtZTtcblx0XHRpZiAoIXJlc29sdmVkKSB7XG5cdFx0XHRyZXR1cm4gZmFsc2U7XG5cdFx0fVxuXHRcdGlmIChub2RlUGF0aC5yZXNvbHZlKHJlc29sdmVkKSA9PT0gbm9kZVBhdGgucmVzb2x2ZShmaWxlKSkge1xuXHRcdFx0cmV0dXJuIHRydWU7XG5cdFx0fVxuXHRcdGNvbnN0IHNvdXJjZSA9IHRoaXMucHJvZ3JhbS5nZXRTb3VyY2VGaWxlKHJlc29sdmVkKTtcblx0XHRjb25zdCBtb2R1bGVTeW1ib2wgPSBzb3VyY2UgPyB0aGlzLmNoZWNrZXIuZ2V0U3ltYm9sQXRMb2NhdGlvbihzb3VyY2UpIDogdW5kZWZpbmVkO1xuXHRcdGlmICghbW9kdWxlU3ltYm9sKSB7XG5cdFx0XHRyZXR1cm4gZmFsc2U7XG5cdFx0fVxuXHRcdGNvbnN0IHJlc3VsdCA9IHRoaXMuY2hlY2tlci5nZXRFeHBvcnRzT2ZNb2R1bGUobW9kdWxlU3ltYm9sKS5zb21lKGNhbmRpZGF0ZSA9PiB0aGlzLnJlYWwoY2FuZGlkYXRlKSA9PT0gc3ltYm9sKTtcblx0XHRyZXR1cm4gcmVzdWx0O1xuXHR9XG5cblx0LyoqIEhvdyBhIHN5bWJvbCBjYW4gYmUgbmFtZWQgZnJvbSB0aGUgZ2VuZXJhdGVkIGZpbGUsIGlmIGF0IGFsbC4gKi9cblx0cHJpdmF0ZSBuYW1lT2YgKHN5bWJvbDogdHMuU3ltYm9sKTogc3RyaW5nIHwgdW5kZWZpbmVkIHtcblx0XHRjb25zdCBkZWNsYXJhdGlvbiA9IHN5bWJvbC5kZWNsYXJhdGlvbnM/LlsgMCBdO1xuXHRcdGlmICghZGVjbGFyYXRpb24pIHtcblx0XHRcdHJldHVybiB1bmRlZmluZWQ7XG5cdFx0fVxuXHRcdGlmICh0cy5pc0VudW1NZW1iZXIoZGVjbGFyYXRpb24pKSB7XG5cdFx0XHRjb25zdCBlbnVtUGFyZW50ID0gdGhpcy5jaGVja2VyLmdldFN5bWJvbEF0TG9jYXRpb24oZGVjbGFyYXRpb24ucGFyZW50Lm5hbWUpO1xuXHRcdFx0Y29uc3QgcGFyZW50TmFtZSA9IGVudW1QYXJlbnQgPyB0aGlzLm5hbWVPZihlbnVtUGFyZW50KSA6IHVuZGVmaW5lZDtcblx0XHRcdGNvbnN0IGVudW1SZXN1bHQgPSBwYXJlbnROYW1lID8gYCR7cGFyZW50TmFtZX0uJHtzeW1ib2wubmFtZX1gIDogdW5kZWZpbmVkO1xuXHRcdFx0cmV0dXJuIGVudW1SZXN1bHQ7XG5cdFx0fVxuXHRcdGNvbnN0IGZpbGUgPSBkZWNsYXJhdGlvbi5nZXRTb3VyY2VGaWxlKCk7XG5cdFx0bGV0IHsgcGFyZW50IH0gPSBkZWNsYXJhdGlvbjtcblx0XHRjb25zdCBjaGFpbiA9IFsgc3ltYm9sLm5hbWUgXTtcblx0XHR3aGlsZSAocGFyZW50ICYmIHBhcmVudCAhPT0gZmlsZSkge1xuXHRcdFx0aWYgKHRzLmlzTW9kdWxlRGVjbGFyYXRpb24ocGFyZW50KSkge1xuXHRcdFx0XHRpZiAodHMuaXNTdHJpbmdMaXRlcmFsKHBhcmVudC5uYW1lKSkge1xuXHRcdFx0XHRcdGNvbnN0IG1vZHVsZVJlc3VsdCA9IGBpbXBvcnQoJyR7cGFyZW50Lm5hbWUudGV4dH0nKS4ke2NoYWluLmpvaW4oJy4nKX1gO1xuXHRcdFx0XHRcdHJldHVybiBtb2R1bGVSZXN1bHQ7XG5cdFx0XHRcdH1cblx0XHRcdFx0aWYgKHBhcmVudC5uYW1lLnRleHQgIT09ICdnbG9iYWwnKSB7XG5cdFx0XHRcdFx0Y2hhaW4udW5zaGlmdChwYXJlbnQubmFtZS50ZXh0KTtcblx0XHRcdFx0fVxuXHRcdFx0fVxuXHRcdFx0KHsgcGFyZW50IH0gPSBwYXJlbnQpO1xuXHRcdH1cblx0XHRpZiAoIXRzLmlzRXh0ZXJuYWxNb2R1bGUoZmlsZSkpIHtcblx0XHRcdGNvbnN0IGdsb2JhbFJlc3VsdCA9IGRlY2xhcmF0aW9uLnBhcmVudCA9PT0gZmlsZSB8fCB0cy5pc01vZHVsZUJsb2NrKGRlY2xhcmF0aW9uLnBhcmVudClcblx0XHRcdFx0PyB0aGlzLmNoZWNrZXIuc3ltYm9sVG9TdHJpbmcoc3ltYm9sKVxuXHRcdFx0XHQ6IHVuZGVmaW5lZDtcblx0XHRcdHJldHVybiBnbG9iYWxSZXN1bHQ7XG5cdFx0fVxuXHRcdGNvbnN0IG1vZHVsZVN5bWJvbCA9IHRoaXMuY2hlY2tlci5nZXRTeW1ib2xBdExvY2F0aW9uKGZpbGUpO1xuXHRcdGNvbnN0IGV4cG9ydGVkID0gbW9kdWxlU3ltYm9sICYmIHRoaXMuY2hlY2tlci5nZXRFeHBvcnRzT2ZNb2R1bGUobW9kdWxlU3ltYm9sKS5maW5kKGNhbmRpZGF0ZSA9PiB7XG5cdFx0XHRjb25zdCB0YXJnZXQgPSBjYW5kaWRhdGUuZmxhZ3MgJiB0cy5TeW1ib2xGbGFncy5BbGlhc1xuXHRcdFx0XHQ/IHRoaXMuY2hlY2tlci5nZXRBbGlhc2VkU3ltYm9sKGNhbmRpZGF0ZSlcblx0XHRcdFx0OiBjYW5kaWRhdGU7XG5cdFx0XHRyZXR1cm4gdGFyZ2V0ID09PSBzeW1ib2w7XG5cdFx0fSk7XG5cdFx0aWYgKCFleHBvcnRlZCkge1xuXHRcdFx0cmV0dXJuIHVuZGVmaW5lZDtcblx0XHR9XG5cdFx0aWYgKGZpbGUuZmlsZU5hbWUuc3RhcnRzV2l0aChgJHt0aGlzLm91dERpcn0ke25vZGVQYXRoLnNlcH1gKSkge1xuXHRcdFx0cmV0dXJuIHN5bWJvbC5uYW1lO1xuXHRcdH1cblx0XHRjb25zdCBmcm9tID0gdGhpcy5wYWNrYWdlU3BlY2lmaWVyKGZpbGUuZmlsZU5hbWUpO1xuXHRcdGNvbnN0IGNhbmRpZGF0ZXMgPSBbIGZyb20gXTtcblx0XHRpZiAoIWZyb20uc3RhcnRzV2l0aCgnLicpKSB7XG5cdFx0XHRjb25zdCBwYXJ0cyA9IGZyb20uc3BsaXQoJy8nKTtcblx0XHRcdGNvbnN0IHJvb3QgPSBwYXJ0c1sgMCBdLnN0YXJ0c1dpdGgoJ0AnKSA/IGAke3BhcnRzWyAwIF19LyR7cGFydHNbIDEgXX1gIDogcGFydHNbIDAgXTtcblx0XHRcdGlmIChyb290ICE9PSBmcm9tKSB7XG5cdFx0XHRcdGNhbmRpZGF0ZXMudW5zaGlmdChyb290KTtcblx0XHRcdH1cblx0XHR9XG5cdFx0Y29uc3QgcmVzb2x2ZWRGcm9tID0gY2FuZGlkYXRlcy5maW5kKGNhbmRpZGF0ZSA9PiB0aGlzLmltcG9ydFJlc29sdmVzKGNhbmRpZGF0ZSwgZmlsZS5maWxlTmFtZSwgc3ltYm9sKSk7XG5cdFx0aWYgKCFyZXNvbHZlZEZyb20pIHtcblx0XHRcdHJldHVybiB1bmRlZmluZWQ7XG5cdFx0fVxuXHRcdGNvbnN0IHJlc3VsdCA9IGBpbXBvcnQoJyR7cmVzb2x2ZWRGcm9tfScpLiR7ZXhwb3J0ZWQubmFtZX1gO1xuXHRcdHJldHVybiByZXN1bHQ7XG5cdH1cblxuXHRwcml2YXRlIGtleSAobmFtZTogc3RyaW5nKTogc3RyaW5nIHtcblx0XHRjb25zdCByZXN1bHQgPSAvXltBLVphLXpfJF1bXFx3JF0qJC8udGVzdChuYW1lKSA/IG5hbWUgOiBKU09OLnN0cmluZ2lmeShuYW1lKTtcblx0XHRyZXR1cm4gcmVzdWx0O1xuXHR9XG5cblx0cHJpdmF0ZSBhbGxvY2F0ZUxvY2FsTmFtZSAoKTogc3RyaW5nIHtcblx0XHRsZXQgaW5kZXggPSB0aGlzLmxvY2FsSW5kZXggKyAxO1xuXHRcdGxldCBuYW1lID0gYExvY2FsXyR7aW5kZXh9YDtcblx0XHR3aGlsZSAodGhpcy5yZXNlcnZlZFR5cGVOYW1lcy5oYXMobmFtZSkpIHtcblx0XHRcdGluZGV4ICs9IDE7XG5cdFx0XHRuYW1lID0gYExvY2FsXyR7aW5kZXh9YDtcblx0XHR9XG5cdFx0dGhpcy5sb2NhbEluZGV4ID0gaW5kZXg7XG5cdFx0dGhpcy5yZXNlcnZlZFR5cGVOYW1lcy5hZGQobmFtZSk7XG5cdFx0cmV0dXJuIG5hbWU7XG5cdH1cblxuXHRwcml2YXRlIHJldXNhYmxlRGVjbGFyYXRpb24gKHR5cGU6IHRzLlR5cGUpOiBSZXVzYWJsZURlY2xhcmF0aW9uIHwgdW5kZWZpbmVkIHtcblx0XHRjb25zdCBzeW1ib2wgPSB0eXBlLmFsaWFzU3ltYm9sID8/IHR5cGUuc3ltYm9sO1xuXHRcdGNvbnN0IGRlY2xhcmF0aW9uID0gc3ltYm9sPy5kZWNsYXJhdGlvbnM/LlsgMCBdO1xuXHRcdGlmICghc3ltYm9sIHx8ICFkZWNsYXJhdGlvbikge1xuXHRcdFx0cmV0dXJuIHVuZGVmaW5lZDtcblx0XHR9XG5cdFx0aWYgKCF0cy5pc0ludGVyZmFjZURlY2xhcmF0aW9uKGRlY2xhcmF0aW9uKSAmJiAhdHMuaXNDbGFzc0RlY2xhcmF0aW9uKGRlY2xhcmF0aW9uKSAmJlxuXHRcdFx0IXRzLmlzVHlwZUFsaWFzRGVjbGFyYXRpb24oZGVjbGFyYXRpb24pKSB7XG5cdFx0XHRyZXR1cm4gdW5kZWZpbmVkO1xuXHRcdH1cblx0XHRjb25zdCBjbGFzc1ZhbHVlID0gdHMuaXNDbGFzc0RlY2xhcmF0aW9uKGRlY2xhcmF0aW9uKSAmJiAhdHlwZS5pc0NsYXNzT3JJbnRlcmZhY2UoKSAmJlxuXHRcdFx0KCFpc09iamVjdFR5cGUodHlwZSkgfHwgISh0eXBlLm9iamVjdEZsYWdzICYgdHMuT2JqZWN0RmxhZ3MuUmVmZXJlbmNlKSk7XG5cdFx0aWYgKGNsYXNzVmFsdWUpIHtcblx0XHRcdHJldHVybiB1bmRlZmluZWQ7XG5cdFx0fVxuXHRcdGlmICh0aGlzLm5hbWVPZihzeW1ib2wpKSB7XG5cdFx0XHRyZXR1cm4gdW5kZWZpbmVkO1xuXHRcdH1cblx0XHRjb25zdCByZXN1bHQgPSB7IGRlY2xhcmF0aW9uLCBzeW1ib2wgfTtcblx0XHRyZXR1cm4gcmVzdWx0O1xuXHR9XG5cblx0cHJpdmF0ZSBkZWNsYXJhdGlvblR5cGVQYXJhbWV0ZXJzIChkZWNsYXJhdGlvbjogTmFtZWREZWNsYXJhdGlvbik6IHRzLlR5cGVQYXJhbWV0ZXJbXSB7XG5cdFx0Y29uc3QgcmVzdWx0OiB0cy5UeXBlUGFyYW1ldGVyW10gPSBbXTtcblx0XHRmb3IgKGNvbnN0IHBhcmFtZXRlciBvZiBkZWNsYXJhdGlvbi50eXBlUGFyYW1ldGVycyA/PyBbXSkge1xuXHRcdFx0Y29uc3QgdHlwZSA9IHRoaXMuY2hlY2tlci5nZXRUeXBlQXRMb2NhdGlvbihwYXJhbWV0ZXIubmFtZSk7XG5cdFx0XHRpZiAodHlwZS5pc1R5cGVQYXJhbWV0ZXIoKSkge1xuXHRcdFx0XHRyZXN1bHQucHVzaCh0eXBlKTtcblx0XHRcdH1cblx0XHR9XG5cdFx0cmV0dXJuIHJlc3VsdDtcblx0fVxuXG5cdHByaXZhdGUgZGVjbGFyYXRpb25Bcmd1bWVudHMgKHJldXNhYmxlOiBSZXVzYWJsZURlY2xhcmF0aW9uLCB0eXBlOiB0cy5UeXBlKTogc3RyaW5nIHtcblx0XHRjb25zdCB7IGRlY2xhcmF0aW9uLCBzeW1ib2wgfSA9IHJldXNhYmxlO1xuXHRcdGNvbnN0IHBhcmFtZXRlcnMgPSB0aGlzLmRlY2xhcmF0aW9uVHlwZVBhcmFtZXRlcnMoZGVjbGFyYXRpb24pO1xuXHRcdGlmIChwYXJhbWV0ZXJzLmxlbmd0aCA9PT0gMCkge1xuXHRcdFx0cmV0dXJuICcnO1xuXHRcdH1cblx0XHRjb25zdCBmcm9tQWxpYXMgPSB0eXBlLmFsaWFzU3ltYm9sID09PSBzeW1ib2wgPyB0eXBlLmFsaWFzVHlwZUFyZ3VtZW50cyA6IHVuZGVmaW5lZDtcblx0XHRjb25zdCBmcm9tUmVmZXJlbmNlID0gaXNUeXBlUmVmZXJlbmNlKHR5cGUpID8gdGhpcy5jaGVja2VyLmdldFR5cGVBcmd1bWVudHModHlwZSkgOiB1bmRlZmluZWQ7XG5cdFx0Y29uc3QgbGlzdCA9IFsgLi4uKGZyb21BbGlhcyA/PyBmcm9tUmVmZXJlbmNlID8/IFtdKSBdLnNsaWNlKC1wYXJhbWV0ZXJzLmxlbmd0aCk7XG5cdFx0d2hpbGUgKGxpc3QubGVuZ3RoID4gMCkge1xuXHRcdFx0Y29uc3QgZmFsbGJhY2sgPSB0aGlzLmNoZWNrZXIuZ2V0RGVmYXVsdEZyb21UeXBlUGFyYW1ldGVyKHBhcmFtZXRlcnNbIGxpc3QubGVuZ3RoIC0gMSBdKTtcblx0XHRcdGlmICghZmFsbGJhY2sgfHwgZmFsbGJhY2sgIT09IGxpc3RbIGxpc3QubGVuZ3RoIC0gMSBdKSB7XG5cdFx0XHRcdGJyZWFrO1xuXHRcdFx0fVxuXHRcdFx0bGlzdC5wb3AoKTtcblx0XHR9XG5cdFx0aWYgKGxpc3QubGVuZ3RoID09PSAwKSB7XG5cdFx0XHRyZXR1cm4gJyc7XG5cdFx0fVxuXHRcdGNvbnN0IHJlc3VsdCA9IGA8JHtsaXN0Lm1hcChpdGVtID0+IHRoaXMucHJpbnQoaXRlbSwgW10pKS5qb2luKCcsICcpfT5gO1xuXHRcdHJldHVybiByZXN1bHQ7XG5cdH1cblxuXHRwcml2YXRlIHJld3JpdGVUZXh0IChcblx0XHRyb290OiB0cy5Ob2RlLCBkZWNsYXJhdGlvbj86IE5hbWVkRGVjbGFyYXRpb24sIGFsaWFzTmFtZT86IHN0cmluZyxcblx0XHRib3VuZFBhcmFtZXRlcnM/OiBSZWFkb25seVNldDx0cy5TeW1ib2w+XG5cdCk6IHN0cmluZyB8IHVuZGVmaW5lZCB7XG5cdFx0Y29uc3Qgb3duUGFyYW1ldGVycyA9IG5ldyBTZXQ8dHMuU3ltYm9sPigpO1xuXHRcdGNvbnN0IHJlcGxhY2VtZW50czogVGV4dFJlcGxhY2VtZW50W10gPSBbXTtcblx0XHRsZXQgdW5zdXBwb3J0ZWQgPSBmYWxzZTtcblx0XHRjb25zdCBjb2xsZWN0ID0gKG5vZGU6IHRzLk5vZGUpOiB2b2lkID0+IHtcblx0XHRcdGlmICh0cy5pc1R5cGVQYXJhbWV0ZXJEZWNsYXJhdGlvbihub2RlKSkge1xuXHRcdFx0XHRjb25zdCBzeW1ib2wgPSB0aGlzLmNoZWNrZXIuZ2V0U3ltYm9sQXRMb2NhdGlvbihub2RlLm5hbWUpO1xuXHRcdFx0XHRpZiAoc3ltYm9sKSB7XG5cdFx0XHRcdFx0b3duUGFyYW1ldGVycy5hZGQoc3ltYm9sKTtcblx0XHRcdFx0fVxuXHRcdFx0fVxuXHRcdFx0dHMuZm9yRWFjaENoaWxkKG5vZGUsIGNvbGxlY3QpO1xuXHRcdH07XG5cdFx0Y29sbGVjdChyb290KTtcblx0XHRpZiAoZGVjbGFyYXRpb24gJiYgZGVjbGFyYXRpb24ubmFtZSAmJiBhbGlhc05hbWUpIHtcblx0XHRcdHJlcGxhY2VtZW50cy5wdXNoKHtcblx0XHRcdFx0c3RhcnQgOiBkZWNsYXJhdGlvbi5uYW1lLmdldFN0YXJ0KCksXG5cdFx0XHRcdGVuZCAgIDogZGVjbGFyYXRpb24ubmFtZS5nZXRFbmQoKSxcblx0XHRcdFx0dGV4dCAgOiBhbGlhc05hbWUsXG5cdFx0XHR9KTtcblx0XHR9XG5cdFx0Y29uc3QgdmlzaXQgPSAobm9kZTogdHMuTm9kZSk6IHZvaWQgPT4ge1xuXHRcdFx0Y29uc3QgcmV3cml0ZVJlZmVyZW5jZSA9ICh0eXBlTmFtZTogdHMuTm9kZSk6IHZvaWQgPT4ge1xuXHRcdFx0XHRjb25zdCB0eXBlID0gdGhpcy5jaGVja2VyLmdldFR5cGVBdExvY2F0aW9uKHR5cGVOYW1lKTtcblx0XHRcdFx0aWYgKHR5cGUuaXNUeXBlUGFyYW1ldGVyKCkpIHtcblx0XHRcdFx0XHRpZiAodHlwZS5zeW1ib2wgJiYgb3duUGFyYW1ldGVycy5oYXModHlwZS5zeW1ib2wpKSB7XG5cdFx0XHRcdFx0XHRyZXR1cm47XG5cdFx0XHRcdFx0fVxuXHRcdFx0XHRcdGlmIChib3VuZFBhcmFtZXRlcnMpIHtcblx0XHRcdFx0XHRcdC8vIGEgdHlwZSBwYXJhbWV0ZXIgYm91bmQgYnkgYW4gZW5jbG9zaW5nIGRlY2xhcmF0aW9uIGJlaW5nXG5cdFx0XHRcdFx0XHQvLyBwcmludGVkIHN0YXlzIGFzIHdyaXR0ZW47IGFuIHVuYm91bmQgb25lIChhIGdlbmVyaWNcblx0XHRcdFx0XHRcdC8vIGZhY3RvcnkncyBUKSBtYWtlcyB0aGUgY29waWVkIHRleHQgaW52YWxpZCwgc28gdGhlXG5cdFx0XHRcdFx0XHQvLyBjYWxsZXIgZmFsbHMgYmFjayB0byB0aGUgY2hlY2tlciwgd2hpY2gga25vd3MgdGhlXG5cdFx0XHRcdFx0XHQvLyBjb25jcmV0ZSB0eXBlIGF0IHRoZSB1c2Ugc2l0ZVxuXHRcdFx0XHRcdFx0aWYgKHR5cGUuc3ltYm9sICYmIGJvdW5kUGFyYW1ldGVycy5oYXModHlwZS5zeW1ib2wpKSB7XG5cdFx0XHRcdFx0XHRcdHJldHVybjtcblx0XHRcdFx0XHRcdH1cblx0XHRcdFx0XHRcdHVuc3VwcG9ydGVkID0gdHJ1ZTtcblx0XHRcdFx0XHRcdHJldHVybjtcblx0XHRcdFx0XHR9XG5cdFx0XHRcdFx0cmVwbGFjZW1lbnRzLnB1c2goe1xuXHRcdFx0XHRcdFx0c3RhcnQgOiB0eXBlTmFtZS5nZXRTdGFydCgpLFxuXHRcdFx0XHRcdFx0ZW5kICAgOiB0eXBlTmFtZS5nZXRFbmQoKSxcblx0XHRcdFx0XHRcdHRleHQgIDogdGhpcy5wcmludCh0eXBlLCBbXSksXG5cdFx0XHRcdFx0fSk7XG5cdFx0XHRcdFx0cmV0dXJuO1xuXHRcdFx0XHR9XG5cdFx0XHRcdGNvbnN0IHN5bWJvbCA9IHRoaXMucmVhbCh0aGlzLmNoZWNrZXIuZ2V0U3ltYm9sQXRMb2NhdGlvbih0eXBlTmFtZSkpO1xuXHRcdFx0XHRpZiAoIXN5bWJvbCkge1xuXHRcdFx0XHRcdHJldHVybjtcblx0XHRcdFx0fVxuXHRcdFx0XHRjb25zdCBuYW1lZCA9IHRoaXMubmFtZU9mKHN5bWJvbCk7XG5cdFx0XHRcdGlmIChuYW1lZCkge1xuXHRcdFx0XHRcdGlmIChuYW1lZC5zdGFydHNXaXRoKCdpbXBvcnQoJykpIHtcblx0XHRcdFx0XHRcdHJlcGxhY2VtZW50cy5wdXNoKHtcblx0XHRcdFx0XHRcdFx0c3RhcnQgOiB0eXBlTmFtZS5nZXRTdGFydCgpLFxuXHRcdFx0XHRcdFx0XHRlbmQgICA6IHR5cGVOYW1lLmdldEVuZCgpLFxuXHRcdFx0XHRcdFx0XHR0ZXh0ICA6IG5hbWVkLFxuXHRcdFx0XHRcdFx0fSk7XG5cdFx0XHRcdFx0fVxuXHRcdFx0XHRcdHJldHVybjtcblx0XHRcdFx0fVxuXHRcdFx0XHRjb25zdCBsb2NhbERlY2xhcmF0aW9uID0gc3ltYm9sLmRlY2xhcmF0aW9ucz8uWyAwIF07XG5cdFx0XHRcdGlmICghbG9jYWxEZWNsYXJhdGlvbikge1xuXHRcdFx0XHRcdHJldHVybjtcblx0XHRcdFx0fVxuXHRcdFx0XHRpZiAodHMuaXNFbnVtRGVjbGFyYXRpb24obG9jYWxEZWNsYXJhdGlvbikgfHwgdHMuaXNFbnVtTWVtYmVyKGxvY2FsRGVjbGFyYXRpb24pKSB7XG5cdFx0XHRcdFx0dW5zdXBwb3J0ZWQgPSB0cnVlO1xuXHRcdFx0XHRcdHJldHVybjtcblx0XHRcdFx0fVxuXHRcdFx0XHRpZiAoIXRzLmlzSW50ZXJmYWNlRGVjbGFyYXRpb24obG9jYWxEZWNsYXJhdGlvbikgJiYgIXRzLmlzQ2xhc3NEZWNsYXJhdGlvbihsb2NhbERlY2xhcmF0aW9uKSAmJlxuXHRcdFx0XHRcdCF0cy5pc1R5cGVBbGlhc0RlY2xhcmF0aW9uKGxvY2FsRGVjbGFyYXRpb24pKSB7XG5cdFx0XHRcdFx0cmV0dXJuO1xuXHRcdFx0XHR9XG5cdFx0XHRcdGNvbnN0IHJldXNhYmxlID0geyBkZWNsYXJhdGlvbiA6IGxvY2FsRGVjbGFyYXRpb24sIHN5bWJvbCB9O1xuXHRcdFx0XHRyZXBsYWNlbWVudHMucHVzaCh7XG5cdFx0XHRcdFx0c3RhcnQgOiB0eXBlTmFtZS5nZXRTdGFydCgpLFxuXHRcdFx0XHRcdGVuZCAgIDogdHlwZU5hbWUuZ2V0RW5kKCksXG5cdFx0XHRcdFx0dGV4dCAgOiB0aGlzLmRlY2xhcmF0aW9uTmFtZShyZXVzYWJsZSksXG5cdFx0XHRcdH0pO1xuXHRcdFx0fTtcblx0XHRcdGlmICh0cy5pc0ltcG9ydFR5cGVOb2RlKG5vZGUpICYmIHRzLmlzTGl0ZXJhbFR5cGVOb2RlKG5vZGUuYXJndW1lbnQpICYmXG5cdFx0XHRcdHRzLmlzU3RyaW5nTGl0ZXJhbChub2RlLmFyZ3VtZW50LmxpdGVyYWwpKSB7XG5cdFx0XHRcdGNvbnN0IHR5cGUgPSB0aGlzLmNoZWNrZXIuZ2V0VHlwZUF0TG9jYXRpb24obm9kZSk7XG5cdFx0XHRcdGNvbnN0IHN5bWJvbCA9IHRoaXMucmVhbCh0eXBlLnN5bWJvbCk7XG5cdFx0XHRcdGNvbnN0IG5hbWVkID0gc3ltYm9sID8gdGhpcy5uYW1lT2Yoc3ltYm9sKSA6IHVuZGVmaW5lZDtcblx0XHRcdFx0aWYgKG5hbWVkKSB7XG5cdFx0XHRcdFx0cmVwbGFjZW1lbnRzLnB1c2goe1xuXHRcdFx0XHRcdFx0c3RhcnQgOiBub2RlLmdldFN0YXJ0KCksXG5cdFx0XHRcdFx0XHRlbmQgICA6IG5vZGUuZ2V0RW5kKCksXG5cdFx0XHRcdFx0XHR0ZXh0ICA6IG5hbWVkLFxuXHRcdFx0XHRcdH0pO1xuXHRcdFx0XHRcdHJldHVybjtcblx0XHRcdFx0fVxuXHRcdFx0XHR1bnN1cHBvcnRlZCA9IHRydWU7XG5cdFx0XHRcdHJldHVybjtcblx0XHRcdH1cblx0XHRcdGlmICh0cy5pc1R5cGVRdWVyeU5vZGUobm9kZSkpIHtcblx0XHRcdFx0dW5zdXBwb3J0ZWQgPSB0cnVlO1xuXHRcdFx0XHRyZXR1cm47XG5cdFx0XHR9XG5cdFx0XHRpZiAodHMuaXNUeXBlUmVmZXJlbmNlTm9kZShub2RlKSkge1xuXHRcdFx0XHRyZXdyaXRlUmVmZXJlbmNlKG5vZGUudHlwZU5hbWUpO1xuXHRcdFx0XHR0cy5mb3JFYWNoQ2hpbGQobm9kZSwgdmlzaXQpO1xuXHRcdFx0XHRyZXR1cm47XG5cdFx0XHR9XG5cdFx0XHRpZiAodHMuaXNFeHByZXNzaW9uV2l0aFR5cGVBcmd1bWVudHMobm9kZSkpIHtcblx0XHRcdFx0cmV3cml0ZVJlZmVyZW5jZShub2RlLmV4cHJlc3Npb24pO1xuXHRcdFx0XHR0cy5mb3JFYWNoQ2hpbGQobm9kZSwgdmlzaXQpO1xuXHRcdFx0XHRyZXR1cm47XG5cdFx0XHR9XG5cdFx0XHR0cy5mb3JFYWNoQ2hpbGQobm9kZSwgdmlzaXQpO1xuXHRcdH07XG5cdFx0dmlzaXQocm9vdCk7XG5cdFx0aWYgKHVuc3VwcG9ydGVkKSB7XG5cdFx0XHRyZXR1cm4gdW5kZWZpbmVkO1xuXHRcdH1cblx0XHRyZXBsYWNlbWVudHMuc29ydCgoYSwgYikgPT4gYi5zdGFydCAtIGEuc3RhcnQpO1xuXHRcdGxldCB0ZXh0ID0gcm9vdC5nZXRUZXh0KCk7XG5cdFx0Zm9yIChjb25zdCByZXBsYWNlbWVudCBvZiByZXBsYWNlbWVudHMpIHtcblx0XHRcdGNvbnN0IHN0YXJ0ID0gcmVwbGFjZW1lbnQuc3RhcnQgLSByb290LmdldFN0YXJ0KCk7XG5cdFx0XHRjb25zdCBlbmQgPSByZXBsYWNlbWVudC5lbmQgLSByb290LmdldFN0YXJ0KCk7XG5cdFx0XHR0ZXh0ID0gdGV4dC5zbGljZSgwLCBzdGFydCkgKyByZXBsYWNlbWVudC50ZXh0ICsgdGV4dC5zbGljZShlbmQpO1xuXHRcdH1cblx0XHRpZiAoZGVjbGFyYXRpb24pIHtcblx0XHRcdGNvbnN0IGNsZWFuZWQgPSB0ZXh0LnJlcGxhY2UoL14oPzooPzpleHBvcnR8ZGVjbGFyZXxkZWZhdWx0KVxccyspKy8sICcnKTtcblx0XHRcdGNvbnN0IHJlc3VsdCA9IGBleHBvcnQgJHtjbGVhbmVkfWA7XG5cdFx0XHRyZXR1cm4gcmVzdWx0O1xuXHRcdH1cblx0XHRyZXR1cm4gdGV4dDtcblx0fVxuXG5cdHByaXZhdGUgd3JpdGVEZWNsYXJhdGlvbiAocmV1c2FibGU6IFJldXNhYmxlRGVjbGFyYXRpb24sIGVudHJ5OiBIb2lzdGVkVHlwZSk6IHZvaWQge1xuXHRcdGNvbnN0IHsgZGVjbGFyYXRpb24sIHN5bWJvbCB9ID0gcmV1c2FibGU7XG5cdFx0dGhpcy5nZW5lcmF0aW5nRGVjbGFyYXRpb25zLmFkZChkZWNsYXJhdGlvbik7XG5cdFx0aWYgKHRzLmlzSW50ZXJmYWNlRGVjbGFyYXRpb24oZGVjbGFyYXRpb24pIHx8IHRzLmlzVHlwZUFsaWFzRGVjbGFyYXRpb24oZGVjbGFyYXRpb24pKSB7XG5cdFx0XHRjb25zdCByZXdyaXR0ZW4gPSB0aGlzLnJld3JpdGVUZXh0KGRlY2xhcmF0aW9uLCBkZWNsYXJhdGlvbiwgZW50cnkubmFtZSk7XG5cdFx0XHRpZiAocmV3cml0dGVuICE9PSB1bmRlZmluZWQpIHtcblx0XHRcdFx0ZW50cnkuZGVjbGFyYXRpb24gPSByZXdyaXR0ZW47XG5cdFx0XHRcdGVudHJ5LnRleHQgPSAnJztcblx0XHRcdFx0ZW50cnkucGFyYW1ldGVycyA9IFtdO1xuXHRcdFx0XHR0aGlzLmdlbmVyYXRpbmdEZWNsYXJhdGlvbnMuZGVsZXRlKGRlY2xhcmF0aW9uKTtcblx0XHRcdFx0cmV0dXJuO1xuXHRcdFx0fVxuXHRcdH1cblx0XHRjb25zdCBkZWNsYXJlZCA9IHRoaXMuY2hlY2tlci5nZXREZWNsYXJlZFR5cGVPZlN5bWJvbChzeW1ib2wpO1xuXHRcdGNvbnN0IHR5cGVQYXJhbWV0ZXJzID0gdGhpcy5kZWNsYXJhdGlvblR5cGVQYXJhbWV0ZXJzKGRlY2xhcmF0aW9uKTtcblx0XHR0aGlzLnNpZ25hdHVyZVBhcmFtZXRlcnMucHVzaCh0eXBlUGFyYW1ldGVycyk7XG5cdFx0dHJ5IHtcblx0XHRcdGVudHJ5LnBhcmFtZXRlcnMgPSAoZGVjbGFyYXRpb24udHlwZVBhcmFtZXRlcnMgPz8gW10pLm1hcChwYXJhbWV0ZXIgPT4ge1xuXHRcdFx0XHRsZXQgeyB0ZXh0IH0gPSBwYXJhbWV0ZXIubmFtZTtcblx0XHRcdFx0aWYgKHBhcmFtZXRlci5jb25zdHJhaW50KSB7XG5cdFx0XHRcdFx0Y29uc3QgY29uc3RyYWludCA9IHRoaXMuY2hlY2tlci5nZXRUeXBlRnJvbVR5cGVOb2RlKHBhcmFtZXRlci5jb25zdHJhaW50KTtcblx0XHRcdFx0XHR0ZXh0ICs9IGAgZXh0ZW5kcyAke3RoaXMucHJpbnQoY29uc3RyYWludCwgW10pfWA7XG5cdFx0XHRcdH1cblx0XHRcdFx0aWYgKHBhcmFtZXRlci5kZWZhdWx0KSB7XG5cdFx0XHRcdFx0Y29uc3QgZmFsbGJhY2sgPSB0aGlzLmNoZWNrZXIuZ2V0VHlwZUZyb21UeXBlTm9kZShwYXJhbWV0ZXIuZGVmYXVsdCk7XG5cdFx0XHRcdFx0dGV4dCArPSBgID0gJHt0aGlzLnByaW50KGZhbGxiYWNrLCBbXSl9YDtcblx0XHRcdFx0fVxuXHRcdFx0XHRyZXR1cm4gdGV4dDtcblx0XHRcdH0pO1xuXHRcdFx0ZW50cnkudGV4dCA9IHRoaXMucHJpbnRJbm5lcihkZWNsYXJlZCwgW10pO1xuXHRcdFx0aWYgKHRzLmlzQ2xhc3NEZWNsYXJhdGlvbihkZWNsYXJhdGlvbikpIHtcblx0XHRcdFx0Y29uc3QgcGFyYW1ldGVycyA9IGVudHJ5LnBhcmFtZXRlcnMubGVuZ3RoID4gMCA/IGA8JHtlbnRyeS5wYXJhbWV0ZXJzLmpvaW4oJywgJyl9PmAgOiAnJztcblx0XHRcdFx0ZW50cnkuZGVjbGFyYXRpb24gPSBgZXhwb3J0IGludGVyZmFjZSAke2VudHJ5Lm5hbWV9JHtwYXJhbWV0ZXJzfSAke2VudHJ5LnRleHR9YDtcblx0XHRcdH1cblx0XHR9IGZpbmFsbHkge1xuXHRcdFx0dGhpcy5zaWduYXR1cmVQYXJhbWV0ZXJzLnBvcCgpO1xuXHRcdFx0dGhpcy5nZW5lcmF0aW5nRGVjbGFyYXRpb25zLmRlbGV0ZShkZWNsYXJhdGlvbik7XG5cdFx0fVxuXHR9XG5cblx0cHJpdmF0ZSBkZWNsYXJhdGlvbk5hbWUgKHJldXNhYmxlOiBSZXVzYWJsZURlY2xhcmF0aW9uKTogc3RyaW5nIHtcblx0XHRjb25zdCB7IGRlY2xhcmF0aW9uLCBzeW1ib2wgfSA9IHJldXNhYmxlO1xuXHRcdGxldCBlbnRyeSA9IHRoaXMuZGVjbGFyYXRpb25zLmdldChkZWNsYXJhdGlvbik7XG5cdFx0aWYgKCFlbnRyeSkge1xuXHRcdFx0Y29uc3QgZXhpc3RpbmcgPSBBcnJheS5mcm9tKHRoaXMuZGVjbGFyYXRpb25zLnZhbHVlcygpKS5maW5kKGNhbmRpZGF0ZSA9PiBjYW5kaWRhdGUuc3ltYm9sID09PSBzeW1ib2wpO1xuXHRcdFx0ZW50cnkgPSB7IG5hbWUgOiBleGlzdGluZz8ubmFtZSA/PyB0aGlzLmFsbG9jYXRlTG9jYWxOYW1lKCksIHN5bWJvbCB9O1xuXHRcdFx0dGhpcy5kZWNsYXJhdGlvbnMuc2V0KGRlY2xhcmF0aW9uLCBlbnRyeSk7XG5cdFx0fVxuXHRcdGlmIChlbnRyeS50ZXh0ID09PSB1bmRlZmluZWQgJiYgZW50cnkuZGVjbGFyYXRpb24gPT09IHVuZGVmaW5lZCAmJlxuXHRcdFx0IXRoaXMuZ2VuZXJhdGluZ0RlY2xhcmF0aW9ucy5oYXMoZGVjbGFyYXRpb24pKSB7XG5cdFx0XHR0aGlzLndyaXRlRGVjbGFyYXRpb24ocmV1c2FibGUsIGVudHJ5KTtcblx0XHR9XG5cdFx0Zm9yIChjb25zdCBtZXJnZWQgb2Ygc3ltYm9sLmRlY2xhcmF0aW9ucyA/PyBbXSkge1xuXHRcdFx0aWYgKG1lcmdlZCA9PT0gZGVjbGFyYXRpb24gfHwgIXRzLmlzSW50ZXJmYWNlRGVjbGFyYXRpb24obWVyZ2VkKSkge1xuXHRcdFx0XHRjb250aW51ZTtcblx0XHRcdH1cblx0XHRcdGxldCBtZXJnZWRFbnRyeSA9IHRoaXMuZGVjbGFyYXRpb25zLmdldChtZXJnZWQpO1xuXHRcdFx0aWYgKCFtZXJnZWRFbnRyeSkge1xuXHRcdFx0XHRtZXJnZWRFbnRyeSA9IHsgbmFtZSA6IGVudHJ5Lm5hbWUsIHN5bWJvbCB9O1xuXHRcdFx0XHR0aGlzLmRlY2xhcmF0aW9ucy5zZXQobWVyZ2VkLCBtZXJnZWRFbnRyeSk7XG5cdFx0XHR9XG5cdFx0XHRpZiAobWVyZ2VkRW50cnkudGV4dCA9PT0gdW5kZWZpbmVkICYmIG1lcmdlZEVudHJ5LmRlY2xhcmF0aW9uID09PSB1bmRlZmluZWQgJiZcblx0XHRcdFx0IXRoaXMuZ2VuZXJhdGluZ0RlY2xhcmF0aW9ucy5oYXMobWVyZ2VkKSkge1xuXHRcdFx0XHR0aGlzLndyaXRlRGVjbGFyYXRpb24oeyBkZWNsYXJhdGlvbiA6IG1lcmdlZCwgc3ltYm9sIH0sIG1lcmdlZEVudHJ5KTtcblx0XHRcdH1cblx0XHR9XG5cdFx0Y29uc3QgcmVzdWx0ID0gZW50cnkubmFtZTtcblx0XHRyZXR1cm4gcmVzdWx0O1xuXHR9XG5cblx0cHJpdmF0ZSBkZWNsYXJhdGlvblVzZSAocmV1c2FibGU6IFJldXNhYmxlRGVjbGFyYXRpb24sIHR5cGU6IHRzLlR5cGUpOiBzdHJpbmcge1xuXHRcdGNvbnN0IG5hbWUgPSB0aGlzLmRlY2xhcmF0aW9uTmFtZShyZXVzYWJsZSk7XG5cdFx0Y29uc3QgYXJncyA9IHRoaXMuZGVjbGFyYXRpb25Bcmd1bWVudHMocmV1c2FibGUsIHR5cGUpO1xuXHRcdGNvbnN0IHJlc3VsdCA9IGAke25hbWV9JHthcmdzfWA7XG5cdFx0cmV0dXJuIHJlc3VsdDtcblx0fVxuXG5cdHByaXZhdGUgZXhwYW5zaW9uVW5rbm93biAoKTogc3RyaW5nIHtcblx0XHRjb25zdCBrZXkgPSBgJHt0aGlzLmN1cnJlbnRUeXBlTmFtZX0uJHt0aGlzLmN1cnJlbnRGaWVsZH1gO1xuXHRcdGlmICghdGhpcy53YXJuZWRFeHBhbnNpb25zLmhhcyhrZXkpKSB7XG5cdFx0XHR0aGlzLndhcm5lZEV4cGFuc2lvbnMuYWRkKGtleSk7XG5cdFx0XHRjb25zdCBtZXNzYWdlID0gYEV4cGFuc2lvbiBsaW1pdCByZWFjaGVkIHdoaWxlIHdyaXRpbmcgZmllbGQgJyR7dGhpcy5jdXJyZW50RmllbGR9JyBgICtcblx0XHRcdFx0YG9mIHR5cGUgJyR7dGhpcy5jdXJyZW50VHlwZU5hbWV9Jzsgd3JvdGUgdW5rbm93bmA7XG5cdFx0XHR0aGlzLndhcm5pbmdzLnB1c2gobWVzc2FnZSk7XG5cdFx0fVxuXHRcdHJldHVybiAndW5rbm93bic7XG5cdH1cblxuXHRwcml2YXRlIHByaW50ICh0eXBlOiB0cy5UeXBlLCBzdGFjazogdHMuVHlwZVtdKTogc3RyaW5nIHtcblx0XHRjb25zdCByZXVzYWJsZSA9IHRoaXMucmV1c2FibGVEZWNsYXJhdGlvbih0eXBlKTtcblx0XHRpZiAocmV1c2FibGUpIHtcblx0XHRcdGNvbnN0IHVzZVJlc3VsdCA9IHRoaXMuZGVjbGFyYXRpb25Vc2UocmV1c2FibGUsIHR5cGUpO1xuXHRcdFx0cmV0dXJuIHVzZVJlc3VsdDtcblx0XHR9XG5cdFx0Y29uc3QgZXhwYW5kaW5nID0gIXN0YWNrLmluY2x1ZGVzKHR5cGUpICYmICh0eXBlLmFsaWFzU3ltYm9sIHx8IGlzVHlwZVJlZmVyZW5jZSh0eXBlKSkgJiZcblx0XHRcdCghdHlwZS5zeW1ib2wgfHwgIXRoaXMubmFtZU9mKHR5cGUuc3ltYm9sKSk7XG5cdFx0aWYgKGV4cGFuZGluZykge1xuXHRcdFx0aWYgKHRoaXMuZXhwYW5zaW9uV29yayA+PSA1MDApIHtcblx0XHRcdFx0Y29uc3QgbGltaXRSZXN1bHQgPSB0aGlzLmV4cGFuc2lvblVua25vd24oKTtcblx0XHRcdFx0cmV0dXJuIGxpbWl0UmVzdWx0O1xuXHRcdFx0fVxuXHRcdFx0dGhpcy5leHBhbnNpb25Xb3JrICs9IDE7XG5cdFx0fVxuXHRcdGNvbnN0IHRleHQgPSB0aGlzLnByaW50SW5uZXIodHlwZSwgc3RhY2spO1xuXHRcdGNvbnN0IGNsb3NlZCA9IHRoaXMuaG9pc3QuZ2V0KHR5cGUpO1xuXHRcdGlmIChjbG9zZWQ/LnRleHQgIT09IHVuZGVmaW5lZCkge1xuXHRcdFx0cmV0dXJuIGNsb3NlZC5uYW1lO1xuXHRcdH1cblx0XHRjb25zdCBwcmludFJlc3VsdCA9IHRoaXMuY2xvc2UodHlwZSwgdGV4dCk7XG5cdFx0cmV0dXJuIHByaW50UmVzdWx0O1xuXHR9XG5cblx0cHJpdmF0ZSBwcmludElubmVyICh0eXBlOiB0cy5UeXBlLCBzdGFjazogdHMuVHlwZVtdKTogc3RyaW5nIHtcblx0XHRjb25zdCBmbGFncyA9IHRzLlR5cGVGbGFncztcblx0XHRjb25zdCBhcmdzID0gKGxpc3Q6IHJlYWRvbmx5IHRzLlR5cGVbXSB8IHVuZGVmaW5lZCk6IHN0cmluZyA9PiB7XG5cdFx0XHRjb25zdCByZXN1bHQgPSBsaXN0ICYmIGxpc3QubGVuZ3RoID4gMCA/IGA8JHtsaXN0Lm1hcChpdGVtID0+IHRoaXMucHJpbnQoaXRlbSwgc3RhY2spKS5qb2luKCcsICcpfT5gIDogJyc7XG5cdFx0XHRyZXR1cm4gcmVzdWx0O1xuXHRcdH07XG5cdFx0aWYgKHR5cGUuYWxpYXNTeW1ib2wpIHtcblx0XHRcdGNvbnN0IG5hbWUgPSB0aGlzLm5hbWVPZih0eXBlLmFsaWFzU3ltYm9sKTtcblx0XHRcdGlmIChuYW1lKSB7XG5cdFx0XHRcdHJldHVybiBuYW1lICsgYXJncyh0eXBlLmFsaWFzVHlwZUFyZ3VtZW50cyk7XG5cdFx0XHR9XG5cdFx0fVxuXHRcdGlmICh0eXBlLmZsYWdzICYgZmxhZ3MuRW51bUxpa2UgJiYgdHlwZS5zeW1ib2wpIHtcblx0XHRcdGNvbnN0IG93biA9IHRoaXMubmFtZU9mKHR5cGUuc3ltYm9sKTtcblx0XHRcdGlmIChvd24pIHtcblx0XHRcdFx0cmV0dXJuIG93bjtcblx0XHRcdH1cblx0XHRcdGlmICh0eXBlLmlzVW5pb24oKSkge1xuXHRcdFx0XHRjb25zdCByZXN1bHQgPSB0eXBlLnR5cGVzLm1hcChpdGVtID0+IHRoaXMucHJpbnQoaXRlbSwgc3RhY2spKS5qb2luKCcgfCAnKTtcblx0XHRcdFx0cmV0dXJuIHJlc3VsdDtcblx0XHRcdH1cblx0XHRcdGlmICh0eXBlLmlzU3RyaW5nTGl0ZXJhbCgpKSB7XG5cdFx0XHRcdHJldHVybiBKU09OLnN0cmluZ2lmeSh0eXBlLnZhbHVlKTtcblx0XHRcdH1cblx0XHRcdGlmICh0eXBlLmlzTnVtYmVyTGl0ZXJhbCgpKSB7XG5cdFx0XHRcdHJldHVybiBTdHJpbmcodHlwZS52YWx1ZSk7XG5cdFx0XHR9XG5cdFx0fVxuXHRcdGlmICh0eXBlLmZsYWdzICYgKGZsYWdzLkFueSB8IGZsYWdzLlVua25vd24gfCBmbGFncy5OZXZlciB8IGZsYWdzLlZvaWQgfCBmbGFncy5VbmRlZmluZWQgfFxuXHRcdFx0ZmxhZ3MuTnVsbCB8IGZsYWdzLlN0cmluZ0xpa2UgfCBmbGFncy5OdW1iZXJMaWtlIHwgZmxhZ3MuQm9vbGVhbkxpa2UgfCBmbGFncy5CaWdJbnRMaWtlIHxcblx0XHRcdGZsYWdzLk5vblByaW1pdGl2ZSB8IGZsYWdzLkVTU3ltYm9sKSkge1xuXHRcdFx0Y29uc3QgcmVzdWx0ID0gdGhpcy5jaGVja2VyLnR5cGVUb1N0cmluZyh0eXBlLCB1bmRlZmluZWQsIHRzLlR5cGVGb3JtYXRGbGFncy5Ob1RydW5jYXRpb24pO1xuXHRcdFx0cmV0dXJuIHJlc3VsdDtcblx0XHR9XG5cdFx0aWYgKHR5cGUuZmxhZ3MgJiBmbGFncy5UeXBlUGFyYW1ldGVyKSB7XG5cdFx0XHRjb25zdCBvd25QYXJhbWV0ZXIgPSB0aGlzLnNpZ25hdHVyZVBhcmFtZXRlcnMuc29tZShwYXJhbWV0ZXJzID0+XG5cdFx0XHRcdHBhcmFtZXRlcnMuc29tZShwYXJhbWV0ZXIgPT4gcGFyYW1ldGVyID09PSB0eXBlKSk7XG5cdFx0XHRpZiAob3duUGFyYW1ldGVyKSB7XG5cdFx0XHRcdGNvbnN0IHJlc3VsdCA9IHRoaXMuY2hlY2tlci50eXBlVG9TdHJpbmcodHlwZSwgdW5kZWZpbmVkLCB0cy5UeXBlRm9ybWF0RmxhZ3MuTm9UcnVuY2F0aW9uKTtcblx0XHRcdFx0cmV0dXJuIHJlc3VsdDtcblx0XHRcdH1cblx0XHRcdGNvbnN0IGNvbnN0cmFpbnQgPSB0aGlzLmNoZWNrZXIuZ2V0QmFzZUNvbnN0cmFpbnRPZlR5cGUodHlwZSk7XG5cdFx0XHRpZiAoY29uc3RyYWludCAmJiBjb25zdHJhaW50ICE9PSB0eXBlKSB7XG5cdFx0XHRcdHJldHVybiB0aGlzLnByaW50KGNvbnN0cmFpbnQsIHN0YWNrKTtcblx0XHRcdH1cblx0XHRcdHJldHVybiAndW5rbm93bic7XG5cdFx0fVxuXHRcdC8vIEV4YWN0IHJlY3Vyc2lvbiBpcyBob2lzdGVkLiBPbmx5IHJlcGVhdGVkIGV4cGFuc2lvbiBvZiB0aGUgc2FtZVxuXHRcdC8vIGdlbmVyaWMgc3ltYm9sIGlzIGNhcHBlZDsgb3JkaW5hcnkgZGVlcCBuZXN0aW5nIGlzIG5vdCB0cnVuY2F0ZWQuXG5cdFx0aWYgKHN0YWNrLmluY2x1ZGVzKHR5cGUpKSB7XG5cdFx0XHRyZXR1cm4gdGhpcy5ob2lzdGVkKHR5cGUpO1xuXHRcdH1cblx0XHRjb25zdCBleHBhbnNpb25TeW1ib2wgPSB0eXBlLmFsaWFzU3ltYm9sID8/IChpc1R5cGVSZWZlcmVuY2UodHlwZSkgPyB0eXBlLnN5bWJvbCA6IHVuZGVmaW5lZCk7XG5cdFx0aWYgKGV4cGFuc2lvblN5bWJvbCkge1xuXHRcdFx0Y29uc3QgZXhwYW5zaW9ucyA9IHN0YWNrLmZpbHRlcihpdGVtID0+IHtcblx0XHRcdFx0Y29uc3QgaXRlbVN5bWJvbCA9IGl0ZW0uYWxpYXNTeW1ib2wgPz8gKGlzVHlwZVJlZmVyZW5jZShpdGVtKSA/IGl0ZW0uc3ltYm9sIDogdW5kZWZpbmVkKTtcblx0XHRcdFx0cmV0dXJuIGl0ZW1TeW1ib2wgPT09IGV4cGFuc2lvblN5bWJvbDtcblx0XHRcdH0pLmxlbmd0aDtcblx0XHRcdGlmIChleHBhbnNpb25zID4gMTIpIHtcblx0XHRcdFx0Y29uc3QgcmVzdWx0ID0gdGhpcy5leHBhbnNpb25Vbmtub3duKCk7XG5cdFx0XHRcdHJldHVybiByZXN1bHQ7XG5cdFx0XHR9XG5cdFx0fVxuXHRcdGlmICh0eXBlLmlzVW5pb24oKSkge1xuXHRcdFx0Y29uc3QgdW5pb25Jbm5lciA9IFsgLi4uc3RhY2ssIHR5cGUgXTtcblx0XHRcdGNvbnN0IHJlc3VsdCA9IFsgLi4ubmV3IFNldCh0eXBlLnR5cGVzLm1hcChpdGVtID0+IHtcblx0XHRcdFx0Y29uc3QgcHJpbnRlZCA9IHRoaXMucHJpbnQoaXRlbSwgdW5pb25Jbm5lcik7XG5cdFx0XHRcdHJldHVybiAvPT58Xm5ldyAvLnRlc3QocHJpbnRlZCkgPyBgKCR7cHJpbnRlZH0pYCA6IHByaW50ZWQ7XG5cdFx0XHR9KSkgXS5qb2luKCcgfCAnKS5yZXBsYWNlKC9cXGIoZmFsc2UgXFx8IHRydWV8dHJ1ZSBcXHwgZmFsc2UpXFxiLywgJ2Jvb2xlYW4nKTtcblx0XHRcdHJldHVybiB0aGlzLmNsb3NlKHR5cGUsIHJlc3VsdCk7XG5cdFx0fVxuXHRcdGlmICh0eXBlLmlzSW50ZXJzZWN0aW9uKCkpIHtcblx0XHRcdGNvbnN0IHJlc3VsdCA9IHR5cGUudHlwZXMubWFwKGl0ZW0gPT4ge1xuXHRcdFx0XHRjb25zdCBwcmludGVkID0gdGhpcy5wcmludChpdGVtLCBzdGFjayk7XG5cdFx0XHRcdHJldHVybiAvPT58XFx8Ly50ZXN0KHByaW50ZWQpID8gYCgke3ByaW50ZWR9KWAgOiBwcmludGVkO1xuXHRcdFx0fSkuam9pbignICYgJyk7XG5cdFx0XHRyZXR1cm4gcmVzdWx0O1xuXHRcdH1cblx0XHRpZiAoaXNJbmRleGVkQWNjZXNzKHR5cGUpKSB7XG5cdFx0XHRjb25zdCBvYmplY3RQcmludGVkID0gdGhpcy5wcmludCh0eXBlLm9iamVjdFR5cGUsIHN0YWNrKTtcblx0XHRcdGNvbnN0IG9iamVjdFRleHQgPSAvPT58XFx8Ly50ZXN0KG9iamVjdFByaW50ZWQpID8gYCgke29iamVjdFByaW50ZWR9KWAgOiBvYmplY3RQcmludGVkO1xuXHRcdFx0Y29uc3QgaW5kZXhUZXh0ID0gdGhpcy5wcmludCh0eXBlLmluZGV4VHlwZSwgc3RhY2spO1xuXHRcdFx0Y29uc3QgcmVzdWx0ID0gYCR7b2JqZWN0VGV4dH1bJHtpbmRleFRleHR9XWA7XG5cdFx0XHRyZXR1cm4gcmVzdWx0O1xuXHRcdH1cblx0XHRpZiAoaXNUdXBsZVR5cGUodGhpcy5jaGVja2VyLCB0eXBlKSkge1xuXHRcdFx0cmV0dXJuIHRoaXMudHVwbGUodHlwZSwgc3RhY2spO1xuXHRcdH1cblx0XHRpZiAodGhpcy5jaGVja2VyLmlzQXJyYXlUeXBlKHR5cGUpICYmIGlzVHlwZVJlZmVyZW5jZSh0eXBlKSkge1xuXHRcdFx0Y29uc3QgWyBlbGVtZW50IF0gPSB0aGlzLmNoZWNrZXIuZ2V0VHlwZUFyZ3VtZW50cyh0eXBlKTtcblx0XHRcdGNvbnN0IHByaW50ZWQgPSB0aGlzLnByaW50KGVsZW1lbnQsIHN0YWNrKTtcblx0XHRcdGNvbnN0IGVsZW1lbnRUeXBlID0gLz0+fFxcfC8udGVzdChwcmludGVkKSA/IGAoJHtwcmludGVkfSlgIDogcHJpbnRlZDtcblx0XHRcdGNvbnN0IGFycmF5TmFtZSA9IC9ecmVhZG9ubHl8XlJlYWRvbmx5Ly50ZXN0KHR5cGUuc3ltYm9sLm5hbWUpID8gJ3JlYWRvbmx5ICcgOiAnJztcblx0XHRcdGNvbnN0IHJlc3VsdCA9IGAke2FycmF5TmFtZX0ke2VsZW1lbnRUeXBlfVtdYDtcblx0XHRcdHJldHVybiByZXN1bHQ7XG5cdFx0fVxuXHRcdGlmICh0eXBlLnN5bWJvbCAmJiAhKHR5cGUuc3ltYm9sLmZsYWdzICYgKHRzLlN5bWJvbEZsYWdzLlR5cGVMaXRlcmFsIHwgdHMuU3ltYm9sRmxhZ3MuT2JqZWN0TGl0ZXJhbCB8XG5cdFx0XHR0cy5TeW1ib2xGbGFncy5GdW5jdGlvbiB8IHRzLlN5bWJvbEZsYWdzLk1ldGhvZCkpKSB7XG5cdFx0XHRjb25zdCBuYW1lID0gdGhpcy5uYW1lT2YodHlwZS5zeW1ib2wpO1xuXHRcdFx0Y29uc3QgaXNWYWx1ZSA9IHR5cGUuc3ltYm9sLmZsYWdzICYgdHMuU3ltYm9sRmxhZ3MuQ2xhc3MgJiYgIXR5cGUuaXNDbGFzc09ySW50ZXJmYWNlKCkgJiZcblx0XHRcdFx0KCFpc09iamVjdFR5cGUodHlwZSkgfHwgISh0eXBlLm9iamVjdEZsYWdzICYgdHMuT2JqZWN0RmxhZ3MuUmVmZXJlbmNlKSk7XG5cdFx0XHRpZiAobmFtZSAmJiAhaXNWYWx1ZSkge1xuXHRcdFx0XHRjb25zdCByZWZlcmVuY2UgPSBpc1R5cGVSZWZlcmVuY2UodHlwZSkgPyB0eXBlIDogdW5kZWZpbmVkO1xuXHRcdFx0XHRjb25zdCB0YXJnZXQgPSByZWZlcmVuY2U/LnRhcmdldDtcblx0XHRcdFx0Y29uc3QgbGlzdCA9IHJlZmVyZW5jZVxuXHRcdFx0XHRcdD8gWyAuLi50aGlzLmNoZWNrZXIuZ2V0VHlwZUFyZ3VtZW50cyhyZWZlcmVuY2UpIF0uc2xpY2UoMCwgKHRhcmdldD8udHlwZVBhcmFtZXRlcnMgfHwgW10pLmxlbmd0aClcblx0XHRcdFx0XHQ6IFtdO1xuXHRcdFx0XHRjb25zdCBwYXJhbWV0ZXJzID0gdGFyZ2V0Py50eXBlUGFyYW1ldGVycyA/PyBbXTtcblx0XHRcdFx0d2hpbGUgKGxpc3QubGVuZ3RoID4gMCkge1xuXHRcdFx0XHRcdGNvbnN0IGZhbGxiYWNrID0gdGhpcy5jaGVja2VyLmdldERlZmF1bHRGcm9tVHlwZVBhcmFtZXRlcihwYXJhbWV0ZXJzWyBsaXN0Lmxlbmd0aCAtIDEgXSk7XG5cdFx0XHRcdFx0aWYgKCFmYWxsYmFjayB8fCBmYWxsYmFjayAhPT0gbGlzdFsgbGlzdC5sZW5ndGggLSAxIF0pIHtcblx0XHRcdFx0XHRcdGJyZWFrO1xuXHRcdFx0XHRcdH1cblx0XHRcdFx0XHRsaXN0LnBvcCgpO1xuXHRcdFx0XHR9XG5cdFx0XHRcdHJldHVybiBuYW1lICsgYXJncyhsaXN0KTtcblx0XHRcdH1cblx0XHRcdGlmIChuYW1lICYmIGlzVmFsdWUpIHtcblx0XHRcdFx0cmV0dXJuIG5hbWUucmVwbGFjZSgvXmltcG9ydC8sICd0eXBlb2YgaW1wb3J0Jyk7XG5cdFx0XHR9XG5cdFx0fVxuXHRcdGNvbnN0IHNoYXBlSW5uZXIgPSBbIC4uLnN0YWNrLCB0eXBlIF07XG5cdFx0cmV0dXJuIHRoaXMuY2xvc2UodHlwZSwgdGhpcy5zaGFwZSh0eXBlLCBzaGFwZUlubmVyKSk7XG5cdH1cblxuXHRwcml2YXRlIGhvaXN0ZWQgKHR5cGU6IHRzLlR5cGUpOiBzdHJpbmcge1xuXHRcdGlmICghdGhpcy5ob2lzdC5oYXModHlwZSkpIHtcblx0XHRcdHRoaXMuaG9pc3Quc2V0KHR5cGUsIHsgbmFtZSA6IHRoaXMuYWxsb2NhdGVMb2NhbE5hbWUoKSwgcGFyYW1ldGVycyA6IFtdIH0pO1xuXHRcdH1cblx0XHRjb25zdCByZXN1bHQgPSB0aGlzLmhvaXN0LmdldCh0eXBlKSEubmFtZTtcblx0XHRyZXR1cm4gcmVzdWx0O1xuXHR9XG5cblx0cHJpdmF0ZSBjbG9zZSAodHlwZTogdHMuVHlwZSwgdGV4dDogc3RyaW5nKTogc3RyaW5nIHtcblx0XHRjb25zdCBob2lzdGVkID0gdGhpcy5ob2lzdC5nZXQodHlwZSk7XG5cdFx0aWYgKCFob2lzdGVkKSB7XG5cdFx0XHRyZXR1cm4gdGV4dDtcblx0XHR9XG5cdFx0aG9pc3RlZC50ZXh0ID0gdGV4dDtcblx0XHRyZXR1cm4gaG9pc3RlZC5uYW1lO1xuXHR9XG5cblx0cHJpdmF0ZSBzdHJpcFVuZGVmaW5lZCAodHlwZTogdHMuVHlwZSk6IHRzLlR5cGUge1xuXHRcdGlmICghdHlwZS5pc1VuaW9uKCkpIHtcblx0XHRcdHJldHVybiB0eXBlO1xuXHRcdH1cblx0XHRjb25zdCByZXN0ID0gdHlwZS50eXBlcy5maWx0ZXIoaXRlbSA9PiAhKGl0ZW0uZmxhZ3MgJiB0cy5UeXBlRmxhZ3MuVW5kZWZpbmVkKSk7XG5cdFx0aWYgKHJlc3QubGVuZ3RoID09PSB0eXBlLnR5cGVzLmxlbmd0aCkge1xuXHRcdFx0cmV0dXJuIHR5cGU7XG5cdFx0fVxuXHRcdGNvbnN0IG5vbk51bGxhYmxlID0gdGhpcy5jaGVja2VyLmdldE5vbk51bGxhYmxlVHlwZSh0eXBlKTtcblx0XHRjb25zdCBoYXNOdWxsID0gdHlwZS50eXBlcy5zb21lKGl0ZW0gPT4gaXRlbS5mbGFncyAmIHRzLlR5cGVGbGFncy5OdWxsKTtcblx0XHRyZXR1cm4gaGFzTnVsbCA/IHR5cGUgOiBub25OdWxsYWJsZTtcblx0fVxuXG5cdHByaXZhdGUgdHVwbGUgKHR5cGU6IHRzLlR1cGxlVHlwZSwgc3RhY2s6IHRzLlR5cGVbXSk6IHN0cmluZyB7XG5cdFx0Y29uc3QgeyB0YXJnZXQgfSA9IHR5cGU7XG5cdFx0aWYgKCFpc1R1cGxlVGFyZ2V0KHRhcmdldCkpIHtcblx0XHRcdHJldHVybiAndW5rbm93bic7XG5cdFx0fVxuXHRcdGNvbnN0IHtcblx0XHRcdGVsZW1lbnRGbGFncyxcblx0XHRcdGxhYmVsZWRFbGVtZW50RGVjbGFyYXRpb25zIDogbGFiZWxlZCxcblx0XHRcdHJlYWRvbmx5LFxuXHRcdH0gPSB0YXJnZXQ7XG5cdFx0Y29uc3QgaXRlbXMgPSB0aGlzLmNoZWNrZXIuZ2V0VHlwZUFyZ3VtZW50cyh0eXBlKS5tYXAoKGVsZW1lbnQsIGluZGV4KSA9PiB7XG5cdFx0XHRjb25zdCBmbGFnID0gZWxlbWVudEZsYWdzWyBpbmRleCBdID8/IHRzLkVsZW1lbnRGbGFncy5SZXF1aXJlZDtcblx0XHRcdGNvbnN0IGxhYmVsID0gbGFiZWxlZD8uWyBpbmRleCBdPy5uYW1lPy5nZXRUZXh0KCkgPz8gJyc7XG5cdFx0XHRjb25zdCBwcmludGVkID0gdGhpcy5wcmludChmbGFnICYgdHMuRWxlbWVudEZsYWdzLk9wdGlvbmFsXG5cdFx0XHRcdD8gdGhpcy5jaGVja2VyLmdldE5vbk51bGxhYmxlVHlwZShlbGVtZW50KSA9PT0gZWxlbWVudCA/IGVsZW1lbnQgOiB0aGlzLnN0cmlwVW5kZWZpbmVkKGVsZW1lbnQpXG5cdFx0XHRcdDogZWxlbWVudCwgc3RhY2spO1xuXHRcdFx0aWYgKGZsYWcgJiB0cy5FbGVtZW50RmxhZ3MuUmVzdCkge1xuXHRcdFx0XHRyZXR1cm4gYC4uLiR7bGFiZWwgPyBgJHtsYWJlbH06IGAgOiAnJ31BcnJheTwke3ByaW50ZWR9PmA7XG5cdFx0XHR9XG5cdFx0XHRpZiAoZmxhZyAmIHRzLkVsZW1lbnRGbGFncy5WYXJpYWRpYykge1xuXHRcdFx0XHRyZXR1cm4gYC4uLiR7bGFiZWwgPyBgJHtsYWJlbH06IGAgOiAnJ30ke3ByaW50ZWR9YDtcblx0XHRcdH1cblx0XHRcdGNvbnN0IG9wdGlvbmFsID0gZmxhZyAmIHRzLkVsZW1lbnRGbGFncy5PcHRpb25hbDtcblx0XHRcdGlmIChsYWJlbCkge1xuXHRcdFx0XHRyZXR1cm4gYCR7bGFiZWx9JHtvcHRpb25hbCA/ICc/JyA6ICcnfTogJHtwcmludGVkfWA7XG5cdFx0XHR9XG5cdFx0XHRyZXR1cm4gb3B0aW9uYWwgPyBgKCR7cHJpbnRlZH0pP2AgOiBwcmludGVkO1xuXHRcdH0pO1xuXHRcdGNvbnN0IHJlc3VsdCA9IGAke3JlYWRvbmx5ID8gJ3JlYWRvbmx5ICcgOiAnJ31bJHtpdGVtcy5qb2luKCcsICcpfV1gO1xuXHRcdHJldHVybiByZXN1bHQ7XG5cdH1cblxuXHRwcml2YXRlIHBhcmFtcyAoXG5cdFx0c2lnbmF0dXJlOiB0cy5TaWduYXR1cmUsXG5cdFx0c3RhY2s6IHRzLlR5cGVbXSxcblx0XHRoYW5kbGVyQXJndW1lbnRzID0gZmFsc2UsXG5cdFx0dW5rbm93blVud3JpdHRlbiA9IGZhbHNlXG5cdCk6IENvbnN0cnVjdG9yUGFyYW1JbmZvW10ge1xuXHRcdGNvbnN0IHJlc3VsdCA9IHNpZ25hdHVyZS5nZXRQYXJhbWV0ZXJzKCkubWFwKHBhcmFtZXRlciA9PiB7XG5cdFx0XHRjb25zdCBkZWNsYXJhdGlvbiA9IHBhcmFtZXRlci52YWx1ZURlY2xhcmF0aW9uO1xuXHRcdFx0Y29uc3QgdHlwZSA9IHRoaXMuY2hlY2tlci5nZXRUeXBlT2ZTeW1ib2wocGFyYW1ldGVyKTtcblx0XHRcdGNvbnN0IHJlc3QgPSBkZWNsYXJhdGlvbiAmJiB0cy5pc1BhcmFtZXRlcihkZWNsYXJhdGlvbikgJiYgZGVjbGFyYXRpb24uZG90RG90RG90VG9rZW4gIT09IHVuZGVmaW5lZDtcblx0XHRcdGNvbnN0IG9wdGlvbmFsID0gZGVjbGFyYXRpb24gJiYgdHMuaXNQYXJhbWV0ZXIoZGVjbGFyYXRpb24pICYmXG5cdFx0XHRcdHRoaXMuY2hlY2tlci5pc09wdGlvbmFsUGFyYW1ldGVyKGRlY2xhcmF0aW9uKTtcblx0XHRcdGNvbnN0IHR5cGVUZXh0ID0gdGhpcy5jaGVja2VyLnR5cGVUb1N0cmluZyh0eXBlKTtcblx0XHRcdGNvbnN0IHVud3JpdHRlbiA9IGRlY2xhcmF0aW9uICYmIHRzLmlzUGFyYW1ldGVyKGRlY2xhcmF0aW9uKSAmJiBkZWNsYXJhdGlvbi50eXBlID09PSB1bmRlZmluZWQgJiZcblx0XHRcdFx0dHMuaXNJZGVudGlmaWVyKGRlY2xhcmF0aW9uLm5hbWUpO1xuXHRcdFx0bGV0IHByaW50ZWQ6IHN0cmluZztcblx0XHRcdGlmICh1bndyaXR0ZW4gJiYgdW5rbm93blVud3JpdHRlbikge1xuXHRcdFx0XHRwcmludGVkID0gcmVzdCA/ICd1bmtub3duW10nIDogJ3Vua25vd24nO1xuXHRcdFx0fSBlbHNlIGlmIChoYW5kbGVyQXJndW1lbnRzICYmIHJlc3QgJiYgdHlwZVRleHQgPT09ICdhbnlbXScpIHtcblx0XHRcdFx0cHJpbnRlZCA9ICd1bmtub3duW10nO1xuXHRcdFx0fSBlbHNlIGlmIChoYW5kbGVyQXJndW1lbnRzICYmIHR5cGUuZmxhZ3MgJiB0cy5UeXBlRmxhZ3MuQW55KSB7XG5cdFx0XHRcdHByaW50ZWQgPSAndW5rbm93bic7XG5cdFx0XHR9IGVsc2Uge1xuXHRcdFx0XHRwcmludGVkID0gdGhpcy5wcmludChvcHRpb25hbCAmJiAhcmVzdCA/IHRoaXMuc3RyaXBVbmRlZmluZWQodHlwZSkgOiB0eXBlLCBzdGFjayk7XG5cdFx0XHR9XG5cdFx0XHRjb25zdCBpbmZvOiBDb25zdHJ1Y3RvclBhcmFtSW5mbyA9IHtcblx0XHRcdFx0bmFtZSAgICAgOiAvXlxcdyskLy50ZXN0KHBhcmFtZXRlci5uYW1lKSA/IHBhcmFtZXRlci5uYW1lIDogJ2FyZycsXG5cdFx0XHRcdHR5cGUgICAgIDogcHJpbnRlZCxcblx0XHRcdFx0b3B0aW9uYWwgOiBvcHRpb25hbCAmJiAhcmVzdCA/IHRydWUgOiBmYWxzZSxcblx0XHRcdFx0a2luZCAgICAgOiByZXN0ID8gJ3Jlc3QnIDogdW5kZWZpbmVkLFxuXHRcdFx0fTtcblx0XHRcdHJldHVybiBpbmZvO1xuXHRcdH0pO1xuXHRcdHJldHVybiByZXN1bHQ7XG5cdH1cblxuXHRwcml2YXRlIGNvcGllZFNpZ25hdHVyZVRleHQgKFxuXHRcdGRlY2xhcmF0aW9uOiB0cy5TaWduYXR1cmVEZWNsYXJhdGlvbiB8IHRzLkpTRG9jU2lnbmF0dXJlLFxuXHRcdGJvdW5kUGFyYW1ldGVyczogUmVhZG9ubHlTZXQ8dHMuU3ltYm9sPlxuXHQpOiBDb3BpZWRTaWduYXR1cmUgfCB1bmRlZmluZWQge1xuXHRcdGNvbnN0IGdlbmVyaWNzOiBzdHJpbmdbXSA9IFtdO1xuXHRcdGZvciAoY29uc3QgcGFyYW1ldGVyIG9mIGRlY2xhcmF0aW9uLnR5cGVQYXJhbWV0ZXJzID8/IFtdKSB7XG5cdFx0XHRjb25zdCB0ZXh0ID0gdGhpcy5yZXdyaXRlVGV4dChwYXJhbWV0ZXIsIHVuZGVmaW5lZCwgdW5kZWZpbmVkLCBib3VuZFBhcmFtZXRlcnMpO1xuXHRcdFx0aWYgKHRleHQgPT09IHVuZGVmaW5lZCkge1xuXHRcdFx0XHRyZXR1cm4gdW5kZWZpbmVkO1xuXHRcdFx0fVxuXHRcdFx0Z2VuZXJpY3MucHVzaCh0ZXh0KTtcblx0XHR9XG5cdFx0Y29uc3QgcGFyYW1zID0gbmV3IE1hcDx0cy5QYXJhbWV0ZXJEZWNsYXJhdGlvbiwgc3RyaW5nPigpO1xuXHRcdGZvciAoY29uc3QgcGFyYW1ldGVyIG9mIGRlY2xhcmF0aW9uLnBhcmFtZXRlcnMpIHtcblx0XHRcdGlmICghdHMuaXNQYXJhbWV0ZXIocGFyYW1ldGVyKSB8fCAhcGFyYW1ldGVyLnR5cGUpIHtcblx0XHRcdFx0Y29udGludWU7XG5cdFx0XHR9XG5cdFx0XHRjb25zdCB0ZXh0ID0gdGhpcy5yZXdyaXRlVGV4dChwYXJhbWV0ZXIudHlwZSwgdW5kZWZpbmVkLCB1bmRlZmluZWQsIGJvdW5kUGFyYW1ldGVycyk7XG5cdFx0XHRpZiAodGV4dCA9PT0gdW5kZWZpbmVkKSB7XG5cdFx0XHRcdHJldHVybiB1bmRlZmluZWQ7XG5cdFx0XHR9XG5cdFx0XHRwYXJhbXMuc2V0KHBhcmFtZXRlciwgdGV4dCk7XG5cdFx0fVxuXHRcdGxldCByZXR1cm5lZDogc3RyaW5nIHwgdW5kZWZpbmVkO1xuXHRcdGlmIChkZWNsYXJhdGlvbi50eXBlICYmICF0cy5pc1RoaXNUeXBlTm9kZShkZWNsYXJhdGlvbi50eXBlKSkge1xuXHRcdFx0cmV0dXJuZWQgPSB0aGlzLnJld3JpdGVUZXh0KGRlY2xhcmF0aW9uLnR5cGUsIHVuZGVmaW5lZCwgdW5kZWZpbmVkLCBib3VuZFBhcmFtZXRlcnMpO1xuXHRcdFx0aWYgKHJldHVybmVkID09PSB1bmRlZmluZWQpIHtcblx0XHRcdFx0cmV0dXJuIHVuZGVmaW5lZDtcblx0XHRcdH1cblx0XHR9XG5cdFx0Y29uc3QgcmVzdWx0OiBDb3BpZWRTaWduYXR1cmUgPSB7XG5cdFx0XHRnZW5lcmljcyA6IGA8JHtnZW5lcmljcy5qb2luKCcsICcpfT5gLFxuXHRcdFx0cGFyYW1zLFxuXHRcdFx0cmV0dXJuZWQsXG5cdFx0fTtcblx0XHRyZXR1cm4gcmVzdWx0O1xuXHR9XG5cblx0cHJpdmF0ZSBwcmludGVkVHlwZVBhcmFtZXRlcnMgKHNpZ25hdHVyZTogdHMuU2lnbmF0dXJlLCBzdGFjazogdHMuVHlwZVtdKTogc3RyaW5nIHtcblx0XHRjb25zdCBwYXJhbWV0ZXJzID0gc2lnbmF0dXJlLnR5cGVQYXJhbWV0ZXJzID8/IFtdO1xuXHRcdGlmIChwYXJhbWV0ZXJzLmxlbmd0aCA9PT0gMCkge1xuXHRcdFx0cmV0dXJuICcnO1xuXHRcdH1cblx0XHRjb25zdCBwYXJ0cyA9IHBhcmFtZXRlcnMubWFwKHBhcmFtZXRlciA9PiB7XG5cdFx0XHRsZXQgdGV4dCA9IHRoaXMuY2hlY2tlci50eXBlVG9TdHJpbmcocGFyYW1ldGVyKTtcblx0XHRcdGNvbnN0IGNvbnN0cmFpbnQgPSB0aGlzLmNoZWNrZXIuZ2V0QmFzZUNvbnN0cmFpbnRPZlR5cGUocGFyYW1ldGVyKTtcblx0XHRcdGlmIChjb25zdHJhaW50KSB7XG5cdFx0XHRcdHRleHQgKz0gYCBleHRlbmRzICR7dGhpcy5wcmludChjb25zdHJhaW50LCBzdGFjayl9YDtcblx0XHRcdH1cblx0XHRcdGNvbnN0IGZhbGxiYWNrID0gdGhpcy5jaGVja2VyLmdldERlZmF1bHRGcm9tVHlwZVBhcmFtZXRlcihwYXJhbWV0ZXIpO1xuXHRcdFx0aWYgKGZhbGxiYWNrKSB7XG5cdFx0XHRcdHRleHQgKz0gYCA9ICR7dGhpcy5wcmludChmYWxsYmFjaywgc3RhY2spfWA7XG5cdFx0XHR9XG5cdFx0XHRyZXR1cm4gdGV4dDtcblx0XHR9KTtcblx0XHRjb25zdCByZXN1bHQgPSBgPCR7cGFydHMuam9pbignLCAnKX0+YDtcblx0XHRyZXR1cm4gcmVzdWx0O1xuXHR9XG5cblx0cHJpdmF0ZSBzaWduYXR1cmUgKHNpZ25hdHVyZTogdHMuU2lnbmF0dXJlLCBzdGFjazogdHMuVHlwZVtdLCBzZXBhcmF0b3I6IHN0cmluZyk6IHN0cmluZyB7XG5cdFx0dGhpcy5zaWduYXR1cmVQYXJhbWV0ZXJzLnB1c2goc2lnbmF0dXJlLnR5cGVQYXJhbWV0ZXJzID8/IFtdKTtcblx0XHR0cnkge1xuXHRcdFx0Y29uc3QgeyBkZWNsYXJhdGlvbiB9ID0gc2lnbmF0dXJlO1xuXHRcdFx0Y29uc3QgcHJlZGljYXRlID0gdGhpcy5jaGVja2VyLmdldFR5cGVQcmVkaWNhdGVPZlNpZ25hdHVyZShzaWduYXR1cmUpO1xuXHRcdFx0bGV0IG9uID0gJ3RoaXMnO1xuXHRcdFx0aWYgKHByZWRpY2F0ZSAmJiAocHJlZGljYXRlLmtpbmQgPT09IHRzLlR5cGVQcmVkaWNhdGVLaW5kLklkZW50aWZpZXIgfHxcblx0XHRcdFx0cHJlZGljYXRlLmtpbmQgPT09IHRzLlR5cGVQcmVkaWNhdGVLaW5kLkFzc2VydHNJZGVudGlmaWVyKSkge1xuXHRcdFx0XHRvbiA9IHByZWRpY2F0ZS5wYXJhbWV0ZXJOYW1lO1xuXHRcdFx0fVxuXHRcdFx0Y29uc3QgYXNzZXJ0cyA9IHByZWRpY2F0ZSAmJiAocHJlZGljYXRlLmtpbmQgPT09IHRzLlR5cGVQcmVkaWNhdGVLaW5kLkFzc2VydHNJZGVudGlmaWVyIHx8XG5cdFx0XHRcdHByZWRpY2F0ZS5raW5kID09PSB0cy5UeXBlUHJlZGljYXRlS2luZC5Bc3NlcnRzVGhpcykgPyAnYXNzZXJ0cyAnIDogJyc7XG5cdFx0XHRjb25zdCBwcmVkaWNhdGVSZXR1cm4gPSBwcmVkaWNhdGU/LnR5cGUgPyBgIGlzICR7dGhpcy5wcmludChwcmVkaWNhdGUudHlwZSwgc3RhY2spfWAgOiAnJztcblx0XHRcdGNvbnN0IG93bkdlbmVyaWMgPSAoZGVjbGFyYXRpb24/LnR5cGVQYXJhbWV0ZXJzPy5sZW5ndGggPz8gMCkgPiAwO1xuXHRcdFx0Y29uc3QgdGhpc1JldHVybiA9IGRlY2xhcmF0aW9uPy50eXBlICYmIHRzLmlzVGhpc1R5cGVOb2RlKGRlY2xhcmF0aW9uLnR5cGUpID8gJ3RoaXMnIDogdW5kZWZpbmVkO1xuXHRcdFx0Ly8gdGhlIHdyaXR0ZW4gdGV4dCBpcyBjb3BpZWQgb25seSB3aGVuIGV2ZXJ5IHBpZWNlIHJld3JpdGVzXG5cdFx0XHQvLyBjbGVhbmx5OyBhIHNpZ25hdHVyZSB3aG9zZSB0ZXh0IG5hbWVzIGFuIHVuYm91bmQgb3V0ZXIgdHlwZVxuXHRcdFx0Ly8gcGFyYW1ldGVyIG9yIGEgdmFsdWUgKHR5cGVvZikgaXMgcHJpbnRlZCBieSB0aGUgY2hlY2tlciBpbnN0ZWFkXG5cdFx0XHRsZXQgY29waWVkOiBDb3BpZWRTaWduYXR1cmUgfCB1bmRlZmluZWQ7XG5cdFx0XHRpZiAob3duR2VuZXJpYyAmJiBkZWNsYXJhdGlvbikge1xuXHRcdFx0XHRjb25zdCBib3VuZFBhcmFtZXRlcnMgPSBuZXcgU2V0PHRzLlN5bWJvbD4oKTtcblx0XHRcdFx0Zm9yIChjb25zdCBwYXJhbWV0ZXJzIG9mIHRoaXMuc2lnbmF0dXJlUGFyYW1ldGVycykge1xuXHRcdFx0XHRcdGZvciAoY29uc3QgcGFyYW1ldGVyIG9mIHBhcmFtZXRlcnMpIHtcblx0XHRcdFx0XHRcdGlmIChwYXJhbWV0ZXIuc3ltYm9sKSB7XG5cdFx0XHRcdFx0XHRcdGJvdW5kUGFyYW1ldGVycy5hZGQocGFyYW1ldGVyLnN5bWJvbCk7XG5cdFx0XHRcdFx0XHR9XG5cdFx0XHRcdFx0fVxuXHRcdFx0XHR9XG5cdFx0XHRcdGNvcGllZCA9IHRoaXMuY29waWVkU2lnbmF0dXJlVGV4dChkZWNsYXJhdGlvbiwgYm91bmRQYXJhbWV0ZXJzKTtcblx0XHRcdH1cblx0XHRcdGNvbnN0IHdyaXR0ZW5SZXR1cm4gPSB0aGlzUmV0dXJuID8/IChkZWNsYXJhdGlvbj8udHlwZSA/IGNvcGllZD8ucmV0dXJuZWQgOiB1bmRlZmluZWQpO1xuXHRcdFx0Y29uc3QgcmV0dXJuZWQgPSBwcmVkaWNhdGVcblx0XHRcdFx0PyBgJHthc3NlcnRzfSR7b259JHtwcmVkaWNhdGVSZXR1cm59YFxuXHRcdFx0XHQ6IHdyaXR0ZW5SZXR1cm4gPz8gdGhpcy5wcmludChzaWduYXR1cmUuZ2V0UmV0dXJuVHlwZSgpLCBzdGFjayk7XG5cdFx0XHRjb25zdCBnZW5lcmljcyA9IGNvcGllZFxuXHRcdFx0XHQ/IGNvcGllZC5nZW5lcmljc1xuXHRcdFx0XHQ6IHRoaXMucHJpbnRlZFR5cGVQYXJhbWV0ZXJzKHNpZ25hdHVyZSwgc3RhY2spO1xuXHRcdFx0Y29uc3QgcGFyYW1ldGVyRGVjbGFyYXRpb25zID0gZGVjbGFyYXRpb24/LnBhcmFtZXRlcnM7XG5cdFx0XHRjb25zdCBwYXJhbXMgPSB0aGlzLnBhcmFtcyhzaWduYXR1cmUsIHN0YWNrKS5tYXAoKHBhcmFtZXRlciwgaW5kZXgpID0+IHtcblx0XHRcdFx0Y29uc3QgcmVzdCA9IHBhcmFtZXRlci5raW5kID09PSAncmVzdCcgPyAnLi4uJyA6ICcnO1xuXHRcdFx0XHRjb25zdCBvcHRpb25hbCA9IHBhcmFtZXRlci5vcHRpb25hbCA/ICc/JyA6ICcnO1xuXHRcdFx0XHRjb25zdCBwYXJhbWV0ZXJEZWNsYXJhdGlvbiA9IHBhcmFtZXRlckRlY2xhcmF0aW9ucz8uWyBpbmRleCArIChzaWduYXR1cmUudGhpc1BhcmFtZXRlciA/IDEgOiAwKSBdO1xuXHRcdFx0XHRjb25zdCB3cml0dGVuID0gcGFyYW1ldGVyRGVjbGFyYXRpb24gJiYgdHMuaXNQYXJhbWV0ZXIocGFyYW1ldGVyRGVjbGFyYXRpb24pXG5cdFx0XHRcdFx0PyBjb3BpZWQ/LnBhcmFtcy5nZXQocGFyYW1ldGVyRGVjbGFyYXRpb24pXG5cdFx0XHRcdFx0OiB1bmRlZmluZWQ7XG5cdFx0XHRcdGNvbnN0IHR5cGUgPSB3cml0dGVuID8/IHBhcmFtZXRlci50eXBlO1xuXHRcdFx0XHRyZXR1cm4gYCR7cmVzdH0ke3BhcmFtZXRlci5uYW1lfSR7b3B0aW9uYWx9OiAke3R5cGV9YDtcblx0XHRcdH0pO1xuXHRcdFx0aWYgKHNpZ25hdHVyZS50aGlzUGFyYW1ldGVyKSB7XG5cdFx0XHRcdGNvbnN0IHRoaXNEZWNsYXJhdGlvbiA9IHBhcmFtZXRlckRlY2xhcmF0aW9ucz8uWyAwIF07XG5cdFx0XHRcdGNvbnN0IHdyaXR0ZW4gPSB0aGlzRGVjbGFyYXRpb24gJiYgdHMuaXNQYXJhbWV0ZXIodGhpc0RlY2xhcmF0aW9uKVxuXHRcdFx0XHRcdD8gY29waWVkPy5wYXJhbXMuZ2V0KHRoaXNEZWNsYXJhdGlvbilcblx0XHRcdFx0XHQ6IHVuZGVmaW5lZDtcblx0XHRcdFx0Y29uc3QgdHlwZSA9IHdyaXR0ZW4gPz8gdGhpcy5wcmludCh0aGlzLmNoZWNrZXIuZ2V0VHlwZU9mU3ltYm9sKHNpZ25hdHVyZS50aGlzUGFyYW1ldGVyKSwgc3RhY2spO1xuXHRcdFx0XHRwYXJhbXMudW5zaGlmdChgdGhpczogJHt0eXBlfWApO1xuXHRcdFx0fVxuXHRcdFx0Y29uc3QgcmVzdWx0ID0gYCR7Z2VuZXJpY3N9KCR7cGFyYW1zLmpvaW4oJywgJyl9KSR7c2VwYXJhdG9yfSR7cmV0dXJuZWR9YDtcblx0XHRcdHJldHVybiByZXN1bHQ7XG5cdFx0fSBmaW5hbGx5IHtcblx0XHRcdHRoaXMuc2lnbmF0dXJlUGFyYW1ldGVycy5wb3AoKTtcblx0XHR9XG5cdH1cblxuXHRwcml2YXRlIGFic3RyYWN0U2lnbmF0dXJlIChzaWduYXR1cmU6IHRzLlNpZ25hdHVyZSk6IGJvb2xlYW4ge1xuXHRcdGNvbnN0IHsgZGVjbGFyYXRpb24gfSA9IHNpZ25hdHVyZTtcblx0XHRjb25zdCByZXN1bHQgPSAhIWRlY2xhcmF0aW9uICYmICEhKHRzLmdldENvbWJpbmVkTW9kaWZpZXJGbGFncyhkZWNsYXJhdGlvbikgJiB0cy5Nb2RpZmllckZsYWdzLkFic3RyYWN0KTtcblx0XHRyZXR1cm4gcmVzdWx0O1xuXHR9XG5cblx0cHJpdmF0ZSBzaGFwZSAodHlwZTogdHMuVHlwZSwgc3RhY2s6IHRzLlR5cGVbXSk6IHN0cmluZyB7XG5cdFx0Y29uc3QgY2FsbHMgPSB0eXBlLmdldENhbGxTaWduYXR1cmVzKCk7XG5cdFx0Y29uc3QgY29uc3RydWN0b3JzID0gdHlwZS5nZXRDb25zdHJ1Y3RTaWduYXR1cmVzKCk7XG5cdFx0Y29uc3QgZmllbGRzID0gdGhpcy5maWVsZHModHlwZSwgc3RhY2spO1xuXHRcdGlmIChmaWVsZHMuc2l6ZSA9PT0gMCAmJiBjYWxscy5sZW5ndGggPT09IDEgJiYgY29uc3RydWN0b3JzLmxlbmd0aCA9PT0gMCkge1xuXHRcdFx0cmV0dXJuIHRoaXMuc2lnbmF0dXJlKGNhbGxzWyAwIF0sIHN0YWNrLCAnID0+ICcpO1xuXHRcdH1cblx0XHRpZiAoZmllbGRzLnNpemUgPT09IDAgJiYgY29uc3RydWN0b3JzLmxlbmd0aCA9PT0gMSAmJiBjYWxscy5sZW5ndGggPT09IDApIHtcblx0XHRcdGNvbnN0IGFic3RyYWN0ID0gdGhpcy5hYnN0cmFjdFNpZ25hdHVyZShjb25zdHJ1Y3RvcnNbIDAgXSkgPyAnYWJzdHJhY3QgJyA6ICcnO1xuXHRcdFx0cmV0dXJuIGAke2Fic3RyYWN0fW5ldyAke3RoaXMuc2lnbmF0dXJlKGNvbnN0cnVjdG9yc1sgMCBdLCBzdGFjaywgJyA9PiAnKX1gO1xuXHRcdH1cblx0XHRjb25zdCBtZW1iZXJzID0gW1xuXHRcdFx0Li4uY2FsbHMubWFwKGl0ZW0gPT4gdGhpcy5zaWduYXR1cmUoaXRlbSwgc3RhY2ssICc6ICcpKSxcblx0XHRcdC4uLmNvbnN0cnVjdG9ycy5tYXAoaXRlbSA9PiB7XG5cdFx0XHRcdGNvbnN0IGFic3RyYWN0ID0gdGhpcy5hYnN0cmFjdFNpZ25hdHVyZShpdGVtKSA/ICdhYnN0cmFjdCAnIDogJyc7XG5cdFx0XHRcdHJldHVybiBgJHthYnN0cmFjdH1uZXcgJHt0aGlzLnNpZ25hdHVyZShpdGVtLCBzdGFjaywgJzogJyl9YDtcblx0XHRcdH0pLFxuXHRcdFx0Li4udGhpcy5jaGVja2VyLmdldEluZGV4SW5mb3NPZlR5cGUodHlwZSkubWFwKGluZm8gPT4ge1xuXHRcdFx0XHRjb25zdCByZWFkb25seSA9IGluZm8uaXNSZWFkb25seSA/ICdyZWFkb25seSAnIDogJyc7XG5cdFx0XHRcdHJldHVybiBgJHtyZWFkb25seX1ba2V5OiAke3RoaXMucHJpbnQoaW5mby5rZXlUeXBlLCBzdGFjayl9XTogJHt0aGlzLnByaW50KGluZm8udHlwZSwgc3RhY2spfWA7XG5cdFx0XHR9KSxcblx0XHRcdC4uLkFycmF5LmZyb20oZmllbGRzLnZhbHVlcygpLCBmaWVsZCA9PiAoZmllbGQubWV0aG9kXG5cdFx0XHRcdD8gZmllbGQudHlwZVxuXHRcdFx0XHQ6IGAke2ZpZWxkLm5hbWV9JHtmaWVsZC5vcHRpb25hbCA/ICc/JyA6ICcnfTogJHtmaWVsZC50eXBlfWApKSxcblx0XHRdO1xuXHRcdGNvbnN0IHJlc3VsdCA9IG1lbWJlcnMubGVuZ3RoID4gMCA/IGB7ICR7bWVtYmVycy5qb2luKCc7ICcpfSB9YCA6ICd7fSc7XG5cdFx0cmV0dXJuIHJlc3VsdDtcblx0fVxuXG5cdHByaXZhdGUgZmllbGRzICh0eXBlOiB0cy5UeXBlLCBzdGFjazogdHMuVHlwZVtdKTogTWFwPHN0cmluZywgUHJvcGVydHlJbmZvPiB7XG5cdFx0Y29uc3QgcmVzdWx0ID0gbmV3IE1hcDxzdHJpbmcsIFByb3BlcnR5SW5mbz4oKTtcblx0XHRjb25zdCBwcm9wZXJ0aWVzID0gWyAuLi50aGlzLmNoZWNrZXIuZ2V0UHJvcGVydGllc09mVHlwZSh0eXBlKSBdLnNvcnQoKGEsIGIpID0+IHtcblx0XHRcdGNvbnN0IGRlY2xhcmF0aW9uQSA9IGEudmFsdWVEZWNsYXJhdGlvbiB8fCBhLmRlY2xhcmF0aW9ucz8uWyAwIF07XG5cdFx0XHRjb25zdCBkZWNsYXJhdGlvbkIgPSBiLnZhbHVlRGVjbGFyYXRpb24gfHwgYi5kZWNsYXJhdGlvbnM/LlsgMCBdO1xuXHRcdFx0Y29uc3QgZmlsZUEgPSBkZWNsYXJhdGlvbkE/LmdldFNvdXJjZUZpbGUoKS5maWxlTmFtZSA/PyAnJztcblx0XHRcdGNvbnN0IGZpbGVCID0gZGVjbGFyYXRpb25CPy5nZXRTb3VyY2VGaWxlKCkuZmlsZU5hbWUgPz8gJyc7XG5cdFx0XHRpZiAoZmlsZUEgIT09IGZpbGVCKSB7XG5cdFx0XHRcdHJldHVybiBmaWxlQS5sb2NhbGVDb21wYXJlKGZpbGVCKTtcblx0XHRcdH1cblx0XHRcdGNvbnN0IHN0YXJ0QSA9IGRlY2xhcmF0aW9uQT8uZ2V0U3RhcnQoKSA/PyBOdW1iZXIuTUFYX1NBRkVfSU5URUdFUjtcblx0XHRcdGNvbnN0IHN0YXJ0QiA9IGRlY2xhcmF0aW9uQj8uZ2V0U3RhcnQoKSA/PyBOdW1iZXIuTUFYX1NBRkVfSU5URUdFUjtcblx0XHRcdHJldHVybiBzdGFydEEgLSBzdGFydEI7XG5cdFx0fSk7XG5cdFx0Zm9yIChjb25zdCBwcm9wZXJ0eSBvZiBwcm9wZXJ0aWVzKSB7XG5cdFx0XHRjb25zdCBkZWNsYXJhdGlvbiA9IHByb3BlcnR5LnZhbHVlRGVjbGFyYXRpb24gfHwgcHJvcGVydHkuZGVjbGFyYXRpb25zPy5bIDAgXTtcblx0XHRcdGNvbnN0IGtub3duID0gL15fX0AoXFx3KylALy5leGVjKHByb3BlcnR5Lm5hbWUpO1xuXHRcdFx0aWYgKHByb3BlcnR5Lm5hbWUuc3RhcnRzV2l0aCgnIycpIHx8IHByb3BlcnR5Lm5hbWUuc3RhcnRzV2l0aCgnX18jJykgfHxcblx0XHRcdFx0KHByb3BlcnR5Lm5hbWUuc3RhcnRzV2l0aCgnX19AJykgJiYgIWtub3duKSkge1xuXHRcdFx0XHRjb250aW51ZTtcblx0XHRcdH1cblx0XHRcdGNvbnN0IG1vZGlmaWVycyA9IGRlY2xhcmF0aW9uID8gdHMuZ2V0Q29tYmluZWRNb2RpZmllckZsYWdzKGRlY2xhcmF0aW9uKSA6IDA7XG5cdFx0XHRpZiAobW9kaWZpZXJzICYgKHRzLk1vZGlmaWVyRmxhZ3MuUHJpdmF0ZSB8IHRzLk1vZGlmaWVyRmxhZ3MuUHJvdGVjdGVkKSkge1xuXHRcdFx0XHRjb250aW51ZTtcblx0XHRcdH1cblx0XHRcdGNvbnN0IG9wdGlvbmFsID0gISEocHJvcGVydHkuZmxhZ3MgJiB0cy5TeW1ib2xGbGFncy5PcHRpb25hbCk7XG5cdFx0XHRjb25zdCBwcm9wZXJ0eVR5cGUgPSB0aGlzLmNoZWNrZXIuZ2V0VHlwZU9mU3ltYm9sKHByb3BlcnR5KTtcblx0XHRcdGNvbnN0IHJlYWRvbmx5ID0gbW9kaWZpZXJzICYgdHMuTW9kaWZpZXJGbGFncy5SZWFkb25seTtcblx0XHRcdGNvbnN0IG5hbWUgPSBrbm93biA/IGBbU3ltYm9sLiR7a25vd25bIDEgXX1dYCA6IHRoaXMua2V5KHByb3BlcnR5Lm5hbWUpO1xuXHRcdFx0Y29uc3QgY2FsbHMgPSBwcm9wZXJ0eVR5cGUuZ2V0Q2FsbFNpZ25hdHVyZXMoKTtcblx0XHRcdGNvbnN0IG1ldGhvZCA9ICEhZGVjbGFyYXRpb24gJiZcblx0XHRcdFx0KHRzLmlzTWV0aG9kU2lnbmF0dXJlKGRlY2xhcmF0aW9uKSB8fCB0cy5pc01ldGhvZERlY2xhcmF0aW9uKGRlY2xhcmF0aW9uKSkgJiZcblx0XHRcdFx0Y2FsbHMubGVuZ3RoID09PSAxO1xuXHRcdFx0Y29uc3QgcHJldmlvdXNGaWVsZCA9IHRoaXMuY3VycmVudEZpZWxkO1xuXHRcdFx0dGhpcy5jdXJyZW50RmllbGQgPSBwcm9wZXJ0eS5uYW1lO1xuXHRcdFx0bGV0IHByaW50ZWQ6IHN0cmluZztcblx0XHRcdHRyeSB7XG5cdFx0XHRcdHByaW50ZWQgPSBtZXRob2Rcblx0XHRcdFx0XHQ/IGAke25hbWV9JHtvcHRpb25hbCA/ICc/JyA6ICcnfSR7dGhpcy5zaWduYXR1cmUoY2FsbHNbIDAgXSwgc3RhY2ssICc6ICcpfWBcblx0XHRcdFx0XHQ6IHRoaXMucHJpbnQob3B0aW9uYWwgPyB0aGlzLnN0cmlwVW5kZWZpbmVkKHByb3BlcnR5VHlwZSkgOiBwcm9wZXJ0eVR5cGUsIHN0YWNrKTtcblx0XHRcdH0gZmluYWxseSB7XG5cdFx0XHRcdHRoaXMuY3VycmVudEZpZWxkID0gcHJldmlvdXNGaWVsZDtcblx0XHRcdH1cblx0XHRcdGNvbnN0IGluZm86IFByb3BlcnR5SW5mbyA9IHtcblx0XHRcdFx0bmFtZSxcblx0XHRcdFx0dHlwZSAgICAgOiBwcmludGVkLFxuXHRcdFx0XHRvcHRpb25hbCxcblx0XHRcdFx0cmVhZG9ubHkgOiByZWFkb25seSAmJiAhbWV0aG9kID8gdHJ1ZSA6IHVuZGVmaW5lZCxcblx0XHRcdFx0bWV0aG9kICAgOiBtZXRob2QgPyB0cnVlIDogdW5kZWZpbmVkLFxuXHRcdFx0fTtcblx0XHRcdHJlc3VsdC5zZXQobmFtZSwgaW5mbyk7XG5cdFx0fVxuXHRcdHJldHVybiByZXN1bHQ7XG5cdH1cbn1cbiJdfQ==