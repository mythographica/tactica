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
exports.LocalScopeWalker = void 0;
const path = __importStar(require("path"));
const ts = __importStar(require("typescript"));
const ASSIGNMENT_OPERATORS = new Set([
    ts.SyntaxKind.EqualsToken,
    ts.SyntaxKind.PlusEqualsToken,
    ts.SyntaxKind.MinusEqualsToken,
    ts.SyntaxKind.AsteriskEqualsToken,
    ts.SyntaxKind.AsteriskAsteriskEqualsToken,
    ts.SyntaxKind.SlashEqualsToken,
    ts.SyntaxKind.PercentEqualsToken,
    ts.SyntaxKind.LessThanLessThanEqualsToken,
    ts.SyntaxKind.GreaterThanGreaterThanEqualsToken,
    ts.SyntaxKind.GreaterThanGreaterThanGreaterThanEqualsToken,
    ts.SyntaxKind.AmpersandEqualsToken,
    ts.SyntaxKind.BarEqualsToken,
    ts.SyntaxKind.CaretEqualsToken,
    ts.SyntaxKind.AmpersandAmpersandEqualsToken,
    ts.SyntaxKind.BarBarEqualsToken,
    ts.SyntaxKind.QuestionQuestionEqualsToken,
]);
/**
 * Local-scope walker (instrumentation walker plan, Phase 2).
 *
 * Tracks function/method/arrow scopes ONLY (decision 5: no block scopes),
 * plus one synthetic 'module' scope per file — the plan requires module-scope
 * instance creations to be labeled, not dropped. Variables carry isMutable
 * (const vs let/var/parameter) and `reassignments`: each reassignment site of
 * a mutable binding is a flow-termination point (decision 6) — downstream the
 * walker stops following that binding there.
 *
 * Usage: addFile() per source file, then build(resolver) once definitions are
 * known. findHolderScopeId(location) maps a usage location string to the
 * innermost scope containing it (usages.json holderScopeId).
 */
class LocalScopeWalker {
    constructor() {
        this.scopes = new Map();
        this.spans = new Map();
        this.variables = new Map();
        this.pending = [];
        /**
         * Arrow/function-expression node -> name it is bound to (`const f = () => …`,
         * `{ handler: () => … }`, class properties). Program source files can be
         * UNBOUND (no node.parent pointers), so binding names travel through this
         * map instead of parent lookups.
         */
        this.boundNames = new Map();
    }
    /**
     * Track one source file. Re-adding the same file replaces its records,
     * so a walker may safely be reused across passes.
     */
    addFile(sourceFile) {
        const filePath = path.resolve(sourceFile.fileName);
        this.dropFile(filePath);
        const moduleScope = {
            scopeId: filePath,
            name: filePath,
            kind: 'module',
            filePath,
            location: `${filePath}:1:1`,
        };
        this.scopes.set(moduleScope.scopeId, moduleScope);
        const spans = [];
        this.spans.set(filePath, spans);
        spans.push(this.spanOf(sourceFile, sourceFile, moduleScope.scopeId));
        const scopeStack = [moduleScope.scopeId];
        const classStack = [];
        this.visitNode(sourceFile, sourceFile, filePath, scopeStack, classStack, spans);
    }
    /**
     * Resolve pending typePaths and return the analysis.
     */
    build(resolver) {
        if (resolver) {
            for (const entry of this.pending) {
                const typePath = this.resolveVariableTypePath(entry, resolver);
                if (typePath) {
                    entry.variable.typePath = typePath;
                }
            }
        }
        const analysis = {
            scopes: this.scopes,
            variables: this.variables,
        };
        return analysis;
    }
    /**
     * Map a usage location string ('abs/file.ts:line:col') to the innermost
     * scope containing it. Module scope is the fallback, so every location
     * inside a tracked file resolves to some scope.
     */
    findHolderScopeId(location) {
        const lastColon = location.lastIndexOf(':');
        const prevColon = location.lastIndexOf(':', lastColon - 1);
        if (lastColon < 0 || prevColon < 0) {
            return undefined;
        }
        const filePath = path.resolve(location.slice(0, prevColon));
        const line = Number(location.slice(prevColon + 1, lastColon));
        const col = Number(location.slice(lastColon + 1));
        if (!Number.isFinite(line) || !Number.isFinite(col)) {
            return undefined;
        }
        const spans = this.spans.get(filePath);
        if (!spans) {
            return undefined;
        }
        let best;
        for (const span of spans) {
            const startsBefore = span.startLine < line || (span.startLine === line && span.startCol <= col);
            const endsAfter = span.endLine > line || (span.endLine === line && span.endCol >= col);
            if (!startsBefore || !endsAfter) {
                continue;
            }
            // Innermost = smallest containing span
            if (best && (best.startLine < span.startLine ||
                (best.startLine === span.startLine && best.startCol <= span.startCol))) {
                best = span;
                continue;
            }
            if (!best) {
                best = span;
            }
        }
        const result = best?.scopeId;
        return result;
    }
    /**
     * Remove every record belonging to one file (re-add support).
     */
    dropFile(filePath) {
        for (const [scopeId, scope] of this.scopes) {
            if (scope.filePath === filePath) {
                this.scopes.delete(scopeId);
            }
        }
        for (const key of Array.from(this.variables.keys())) {
            if (key.startsWith(`${filePath}#`) || key.startsWith(`${filePath}:`)) {
                this.variables.delete(key);
            }
        }
        this.pending = this.pending.filter(entry => !entry.variable.declaration.startsWith(`${filePath}:`));
        this.spans.delete(filePath);
    }
    /**
     * Attach holderScopeId to every usage whose location falls inside a
     * tracked scope. Additive on UsageInfo; usages outside tracked files
     * are left untouched.
     */
    static attachHolderScopeIds(usages, walker) {
        for (const usageList of usages.values()) {
            for (const usage of usageList) {
                const scopeId = walker.findHolderScopeId(usage.location);
                if (scopeId) {
                    usage.holderScopeId = scopeId;
                }
            }
        }
    }
    visitNode(node, sourceFile, filePath, scopeStack, classStack, spans) {
        const scopeKind = LocalScopeWalker.scopeKindOf(node);
        let entered = false;
        if (scopeKind && this.hasBody(node)) {
            this.enterScope(node, scopeKind, sourceFile, filePath, scopeStack, classStack, spans);
            entered = true;
        }
        const isClass = ts.isClassDeclaration(node) || ts.isClassExpression(node);
        if (isClass) {
            classStack.push(node.name?.text ?? '');
        }
        this.collectBoundName(node);
        this.collectVariableDeclarationList(node, sourceFile, scopeStack);
        this.collectReassignment(node, sourceFile, scopeStack);
        ts.forEachChild(node, child => {
            this.visitNode(child, sourceFile, filePath, scopeStack, classStack, spans);
        });
        if (isClass) {
            classStack.pop();
        }
        if (entered) {
            scopeStack.pop();
        }
    }
    static scopeKindOf(node) {
        if (ts.isMethodDeclaration(node) || ts.isGetAccessorDeclaration(node) ||
            ts.isSetAccessorDeclaration(node) || ts.isConstructorDeclaration(node)) {
            return 'method';
        }
        if (ts.isFunctionDeclaration(node) || ts.isFunctionExpression(node)) {
            return 'function';
        }
        if (ts.isArrowFunction(node)) {
            return 'arrow';
        }
        return undefined;
    }
    hasBody(node) {
        const bodyHolder = node;
        const result = bodyHolder.body !== undefined;
        return result;
    }
    enterScope(node, kind, sourceFile, filePath, scopeStack, classStack, spans) {
        const { line, character } = sourceFile.getLineAndCharacterOfPosition(node.getStart(sourceFile));
        const scopeId = `${filePath}:${line + 1}:${character + 1}`;
        const parentScopeId = scopeStack[scopeStack.length - 1];
        const scope = {
            scopeId,
            name: this.scopeName(node, kind, filePath, line + 1, classStack),
            kind,
            parentScopeId,
            filePath,
            location: scopeId,
        };
        this.scopes.set(scopeId, scope);
        spans.push(this.spanOf(node, sourceFile, scopeId));
        scopeStack.push(scopeId);
        // Parameters are variables of the scope; they are reassignable, so
        // isMutable: true — a parameter reassignment terminates the flow too
        const fn = node;
        for (const param of fn.parameters ?? []) {
            if (!ts.isIdentifier(param.name)) {
                // Skip destructured parameters (analyzer precedent)
                continue;
            }
            this.recordVariable(param.name.text, param.name, sourceFile, scopeStack, {
                isParameter: true,
                // `this` parameters (mnemonica handlers) are never reassignable
                isMutable: param.name.text !== 'this',
                annotation: param.type?.getText(sourceFile),
            });
        }
    }
    /**
     * Decision 8 labeling: functions by name; methods as Class.method;
     * arrows/functions bound to a variable or property take that name;
     * anonymous holders are labeled file:line.
     */
    scopeName(node, kind, filePath, line, classStack) {
        const named = node;
        if (kind === 'method') {
            const methodName = named.name ? named.name.getText() : 'anonymous';
            const className = classStack[classStack.length - 1];
            const ctor = ts.isConstructorDeclaration(node) ? 'constructor' : methodName;
            const methodScopeName = className ? `${className}.${ctor}` : ctor;
            return methodScopeName;
        }
        if (named.name && ts.isIdentifier(named.name)) {
            const declaredName = named.name.text;
            return declaredName;
        }
        // Bound names come from the boundNames map — program files may be
        // unbound, so node.parent is not a reliable path to the variable name
        const bound = this.boundNames.get(node);
        if (bound) {
            return bound;
        }
        const result = `${filePath}:${line}`;
        return result;
    }
    spanOf(node, sourceFile, scopeId) {
        const start = sourceFile.getLineAndCharacterOfPosition(node.getStart(sourceFile));
        const end = sourceFile.getLineAndCharacterOfPosition(node.getEnd());
        const span = {
            scopeId,
            startLine: start.line + 1,
            startCol: start.character + 1,
            endLine: end.line + 1,
            endCol: end.character + 1,
        };
        return span;
    }
    /**
     * Record the name an arrow/function-expression is bound to, without
     * relying on node.parent (unbound program files): `const f = () => …`,
     * `{ handler: () => … }`, `class C { run = () => … }`.
     */
    collectBoundName(node) {
        if (ts.isVariableDeclaration(node) && ts.isIdentifier(node.name) && node.initializer &&
            (ts.isArrowFunction(node.initializer) || ts.isFunctionExpression(node.initializer))) {
            this.boundNames.set(node.initializer, node.name.text);
            return;
        }
        if ((ts.isPropertyAssignment(node) || ts.isPropertyDeclaration(node)) &&
            ts.isIdentifier(node.name) && node.initializer &&
            (ts.isArrowFunction(node.initializer) || ts.isFunctionExpression(node.initializer))) {
            this.boundNames.set(node.initializer, node.name.text);
        }
    }
    collectVariableDeclarationList(node, sourceFile, scopeStack) {
        if (!ts.isVariableDeclarationList(node)) {
            return;
        }
        // Flags live on the list itself — no parent walk needed (the list's
        // parent may be unset on unbound program files)
        const isConst = (node.flags & ts.NodeFlags.Const) !== 0;
        for (const decl of node.declarations) {
            // Destructuring declarations are skipped: only plain
            // `const/let/var x = …` has an identifier name
            if (!ts.isIdentifier(decl.name)) {
                continue;
            }
            this.recordVariable(decl.name.text, decl.name, sourceFile, scopeStack, {
                isParameter: false,
                isMutable: !isConst,
                annotation: decl.type?.getText(sourceFile),
                initializer: decl.initializer,
            });
        }
    }
    recordVariable(name, node, sourceFile, scopeStack, options) {
        const scopeId = scopeStack[scopeStack.length - 1];
        const { line, character } = sourceFile.getLineAndCharacterOfPosition(node.getStart(sourceFile));
        const filePath = path.resolve(sourceFile.fileName);
        const variable = {
            name,
            scopeId,
            declaration: `${filePath}:${line + 1}:${character + 1}`,
            isParameter: options.isParameter,
            isMutable: options.isMutable,
            reassignments: [],
        };
        const inferred = options.annotation ?? (options.initializer ? LocalScopeWalker.inferInitializerKind(options.initializer) : undefined);
        if (inferred) {
            variable.inferredType = inferred;
        }
        const pendingEntry = {
            variable,
            scopeChain: [...scopeStack].reverse(),
            annotation: options.annotation,
        };
        const { initializer } = options;
        if (initializer && ts.isNewExpression(initializer)) {
            const { expression } = initializer;
            if (ts.isIdentifier(expression)) {
                pendingEntry.newName = expression.text;
            }
            else if (ts.isPropertyAccessExpression(expression)) {
                const chain = LocalScopeWalker.unwrapPropertyAccess(expression);
                if (chain.length > 1) {
                    const [root, ...rest] = chain;
                    pendingEntry.newChainRoot = root;
                    pendingEntry.newChainRest = rest;
                }
            }
        }
        if (initializer && ts.isCallExpression(initializer)) {
            const lookup = LocalScopeWalker.unwrapLookupCall(initializer);
            if (lookup) {
                pendingEntry.lookupPath = lookup.path;
                pendingEntry.lookupReceiver = lookup.receiver;
                pendingEntry.lookupCall = initializer;
            }
        }
        this.pending.push(pendingEntry);
        this.variables.set(`${scopeId}#${name}`, variable);
    }
    /**
     * `a.b.c` → ['a', 'b', 'c'] (left-to-right); undefined-safe for
     * non-identifier roots.
     */
    static unwrapPropertyAccess(expression) {
        const chain = [];
        let current = expression;
        while (ts.isPropertyAccessExpression(current)) {
            chain.unshift(current.name.text);
            current = current.expression;
        }
        if (ts.isIdentifier(current)) {
            chain.unshift(current.text);
        }
        return chain;
    }
    /**
     * `lookup('A.B')`, `App.lookup('A.B')`, `lookup.call(this, 'A.B')` → the
     * string-literal path plus the receiver's root identifier when there is
     * one. Only literal paths are tracked: a computed path is data the static
     * walker cannot follow, so it is skipped (the analyzer's usage pass still
     * records the lookup call itself).
     */
    static unwrapLookupCall(call) {
        const { expression } = call;
        const [firstArg, secondArg] = call.arguments;
        const isCallForm = ts.isPropertyAccessExpression(expression) &&
            expression.name.text === 'call' &&
            ts.isIdentifier(expression.expression) &&
            expression.expression.text === 'lookup';
        if (isCallForm) {
            if (firstArg && ts.isIdentifier(firstArg) && secondArg && ts.isStringLiteralLike(secondArg)) {
                const result = { path: secondArg.text, receiver: firstArg.text };
                return result;
            }
            return undefined;
        }
        if (ts.isIdentifier(expression)) {
            if (expression.text !== 'lookup') {
                return undefined;
            }
            // lookup('A.B')
            if (firstArg && ts.isStringLiteralLike(firstArg)) {
                const result = { path: firstArg.text };
                return result;
            }
            return undefined;
        }
        if (ts.isPropertyAccessExpression(expression) && expression.name.text === 'lookup') {
            if (!firstArg || !ts.isStringLiteralLike(firstArg)) {
                return undefined;
            }
            const chain = LocalScopeWalker.unwrapPropertyAccess(expression);
            // chain < 2 means no identifier receiver (e.g. this.lookup('A.B'))
            if (chain.length < 2) {
                const pathOnly = { path: firstArg.text };
                return pathOnly;
            }
            const [receiver] = chain;
            const result = { path: firstArg.text, receiver };
            return result;
        }
        return undefined;
    }
    /**
     * Cheap initializer classification for inferredType. Deliberately tiny:
     * literal kinds and `new X` constructor names; everything else undefined.
     */
    static inferInitializerKind(initializer) {
        if (ts.isStringLiteralLike(initializer) || ts.isTemplateExpression(initializer)) {
            return 'string';
        }
        if (ts.isNumericLiteral(initializer)) {
            return 'number';
        }
        if (initializer.kind === ts.SyntaxKind.TrueKeyword || initializer.kind === ts.SyntaxKind.FalseKeyword) {
            return 'boolean';
        }
        if (ts.isArrowFunction(initializer) || ts.isFunctionExpression(initializer)) {
            return 'function';
        }
        if (ts.isArrayLiteralExpression(initializer)) {
            return 'Array<unknown>';
        }
        if (ts.isNewExpression(initializer) && ts.isIdentifier(initializer.expression)) {
            const result = initializer.expression.text;
            return result;
        }
        return undefined;
    }
    /**
     * Reassignment of a let/var/parameter binding: a flow-termination point
     * (decision 6). Recorded on the variable so the Phase 3 walker stops
     * following that binding there.
     */
    collectReassignment(node, sourceFile, scopeStack) {
        let target;
        if (ts.isBinaryExpression(node) &&
            ASSIGNMENT_OPERATORS.has(node.operatorToken.kind) &&
            ts.isIdentifier(node.left)) {
            target = node.left;
        }
        if ((ts.isPrefixUnaryExpression(node) || ts.isPostfixUnaryExpression(node)) &&
            (node.operator === ts.SyntaxKind.PlusPlusToken || node.operator === ts.SyntaxKind.MinusMinusToken) &&
            ts.isIdentifier(node.operand)) {
            target = node.operand;
        }
        if (!target) {
            return;
        }
        // Note: a declaration initializer (`let x = 5`) is a VariableDeclaration,
        // never a BinaryExpression, so it cannot reach this path as a "reassignment"
        const variable = this.findVariable(target.text, scopeStack);
        if (!variable) {
            return;
        }
        const filePath = path.resolve(sourceFile.fileName);
        const { line, character } = sourceFile.getLineAndCharacterOfPosition(target.getStart(sourceFile));
        variable.reassignments.push(`${filePath}:${line + 1}:${character + 1}`);
    }
    /**
     * Find a variable by name walking the scope chain outward.
     */
    findVariable(name, scopeStack) {
        for (let i = scopeStack.length - 1; i >= 0; i--) {
            const variable = this.variables.get(`${scopeStack[i]}#${name}`);
            if (variable) {
                return variable;
            }
        }
        return undefined;
    }
    resolveVariableTypePath(entry, resolver) {
        // `new SomeType(...)` — bare constructor name
        if (entry.newName) {
            const resolved = resolver.resolveByName(entry.newName);
            if (resolved) {
                return resolved;
            }
        }
        // `new instance.Sub.Type(...)` — chain off a tracked variable's typePath
        if (entry.newChainRoot && entry.newChainRest && entry.newChainRest.length > 0) {
            for (const scopeId of entry.scopeChain) {
                const rootVariable = this.variables.get(`${scopeId}#${entry.newChainRoot}`);
                if (!rootVariable?.typePath) {
                    continue;
                }
                const candidate = [rootVariable.typePath, ...entry.newChainRest].join('.');
                if (resolver.hasPath(candidate)) {
                    return candidate;
                }
            }
        }
        // `lookup('A.B')` / `receiver.lookup('A.B')` initializers
        if (entry.lookupPath) {
            // Receiver-relative first: `user.lookup('AdminEntity')` resolves
            // against the receiver variable's typePath when that yields a
            // known path (value-scope tier — innermost binding wins)
            if (entry.lookupReceiver) {
                for (const scopeId of entry.scopeChain) {
                    const receiverVariable = this.variables.get(`${scopeId}#${entry.lookupReceiver}`);
                    if (!receiverVariable?.typePath) {
                        continue;
                    }
                    const candidate = `${receiverVariable.typePath}.${entry.lookupPath}`;
                    if (resolver.hasPath(candidate)) {
                        return candidate;
                    }
                }
            }
            // The analyzer's tier law above value scope (import scope,
            // source-relative, root): an imported `Holder.lookup('Token')`
            // or `lookup(App, 'Crate')` resolves exactly as the usages pass
            // resolved it, so scopes.json agrees with the hard-fail verdicts
            if (resolver.resolveLookup && entry.lookupCall) {
                const resolved = resolver.resolveLookup(entry.lookupCall);
                if (resolved && resolver.hasPath(resolved)) {
                    return resolved;
                }
            }
            if (resolver.hasPath(entry.lookupPath)) {
                return entry.lookupPath;
            }
            const byName = resolver.resolveByName(entry.lookupPath);
            if (byName) {
                return byName;
            }
        }
        // Type annotation: 'UserEntity_UserResponse' (tactica types.ts naming)
        // → dotted path, or a bare known type name
        if (entry.annotation) {
            const dotted = entry.annotation.replace(/_/g, '.');
            if (dotted.includes('.') && resolver.hasPath(dotted)) {
                return dotted;
            }
            const byName = resolver.resolveByName(entry.annotation);
            if (byName) {
                return byName;
            }
        }
        return undefined;
    }
}
exports.LocalScopeWalker = LocalScopeWalker;
//# sourceMappingURL=data:application/json;base64,eyJ2ZXJzaW9uIjozLCJmaWxlIjoic2NvcGVzLmpzIiwic291cmNlUm9vdCI6IiIsInNvdXJjZXMiOlsiLi4vc3JjL3Njb3Blcy50cyJdLCJuYW1lcyI6W10sIm1hcHBpbmdzIjoiQUFBQSxZQUFZLENBQUM7Ozs7Ozs7Ozs7Ozs7Ozs7Ozs7Ozs7Ozs7Ozs7Ozs7Ozs7OztBQUViLDJDQUE2QjtBQUM3QiwrQ0FBaUM7QUE0RGpDLE1BQU0sb0JBQW9CLEdBQUcsSUFBSSxHQUFHLENBQWdCO0lBQ25ELEVBQUUsQ0FBQyxVQUFVLENBQUMsV0FBVztJQUN6QixFQUFFLENBQUMsVUFBVSxDQUFDLGVBQWU7SUFDN0IsRUFBRSxDQUFDLFVBQVUsQ0FBQyxnQkFBZ0I7SUFDOUIsRUFBRSxDQUFDLFVBQVUsQ0FBQyxtQkFBbUI7SUFDakMsRUFBRSxDQUFDLFVBQVUsQ0FBQywyQkFBMkI7SUFDekMsRUFBRSxDQUFDLFVBQVUsQ0FBQyxnQkFBZ0I7SUFDOUIsRUFBRSxDQUFDLFVBQVUsQ0FBQyxrQkFBa0I7SUFDaEMsRUFBRSxDQUFDLFVBQVUsQ0FBQywyQkFBMkI7SUFDekMsRUFBRSxDQUFDLFVBQVUsQ0FBQyxpQ0FBaUM7SUFDL0MsRUFBRSxDQUFDLFVBQVUsQ0FBQyw0Q0FBNEM7SUFDMUQsRUFBRSxDQUFDLFVBQVUsQ0FBQyxvQkFBb0I7SUFDbEMsRUFBRSxDQUFDLFVBQVUsQ0FBQyxjQUFjO0lBQzVCLEVBQUUsQ0FBQyxVQUFVLENBQUMsZ0JBQWdCO0lBQzlCLEVBQUUsQ0FBQyxVQUFVLENBQUMsNkJBQTZCO0lBQzNDLEVBQUUsQ0FBQyxVQUFVLENBQUMsaUJBQWlCO0lBQy9CLEVBQUUsQ0FBQyxVQUFVLENBQUMsMkJBQTJCO0NBQ3pDLENBQUMsQ0FBQztBQUVIOzs7Ozs7Ozs7Ozs7O0dBYUc7QUFDSCxNQUFhLGdCQUFnQjtJQUE3QjtRQUNTLFdBQU0sR0FBRyxJQUFJLEdBQUcsRUFBcUIsQ0FBQztRQUN0QyxVQUFLLEdBQUcsSUFBSSxHQUFHLEVBQXVCLENBQUM7UUFDdkMsY0FBUyxHQUFHLElBQUksR0FBRyxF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O1lBQ0QsTUFBTSxNQUFNLEdBQUcsUUFBUSxDQUFDLGFBQWEsQ0FBQyxLQUFLLENBQUMsVUFBVSxDQUFDLENBQUM7WUFDeEQsSUFBSSxNQUFNLEVBQUUsQ0FBQztnQkFDWixPQUFPLE1BQU0sQ0FBQztZQUNmLENBQUM7UUFDRixDQUFDO1FBRUQsdUVBQXVFO1FBQ3ZFLDJDQUEyQztRQUMzQyxJQUFJLEtBQUssQ0FBQyxVQUFVLEVBQUUsQ0FBQztZQUN0QixNQUFNLE1BQU0sR0FBRyxLQUFLLENBQUMsVUFBVSxDQUFDLE9BQU8sQ0FBQyxJQUFJLEVBQUUsR0FBRyxDQUFDLENBQUM7WUFDbkQsSUFBSSxNQUFNLENBQUMsUUFBUSxDQUFDLEdBQUcsQ0FBQyxJQUFJLFFBQVEsQ0FBQyxPQUFPLENBQUMsTUFBTSxDQUFDLEVBQUUsQ0FBQztnQkFDdEQsT0FBTyxNQUFNLENBQUM7WUFDZixDQUFDO1lBQ0QsTUFBTSxNQUFNLEdBQUcsUUFBUSxDQUFDLGFBQWEsQ0FBQyxLQUFLLENBQUMsVUFBVSxDQUFDLENBQUM7WUFDeEQsSUFBSSxNQUFNLEVBQUUsQ0FBQztnQkFDWixPQUFPLE1BQU0sQ0FBQztZQUNmLENBQUM7UUFDRixDQUFDO1FBRUQsT0FBTyxTQUFTLENBQUM7SUFDbEIsQ0FBQztDQUNEO0FBcm1CRCw0Q0FxbUJDIiwic291cmNlc0NvbnRlbnQiOlsiJ3VzZSBzdHJpY3QnO1xuXG5pbXBvcnQgKiBhcyBwYXRoIGZyb20gJ3BhdGgnO1xuaW1wb3J0ICogYXMgdHMgZnJvbSAndHlwZXNjcmlwdCc7XG5pbXBvcnQge1xuXHRTY29wZUFuYWx5c2lzLCBTY29wZUluZm8sIFNjb3BlS2luZCwgU2NvcGVWYXJpYWJsZSwgVXNhZ2VJbmZvXG59IGZyb20gJy4vdHlwZXMnO1xuXG4vKipcbiAqIENvbXBpbGUtdGltZSB2aWV3IG92ZXIgdGhlIGFuYWx5emVyJ3MgZGVmaW5pdGlvbnMsIHVzZWQgdG8gYXR0YWNoIG1uZW1vbmljYVxuICogdHlwZSBwYXRocyB0byB2YXJpYWJsZXMuIE5hbWUtYmFzZWQgaGV1cmlzdGljcyBvbmx5IOKAlCB0aGUgbm8tZ2V0VHlwZUNoZWNrZXIoKVxuICogcHJlY2VkZW50IHN0YXlzLlxuICovXG5leHBvcnQgaW50ZXJmYWNlIFNjb3BlVHlwZVJlc29sdmVyIHtcblx0LyoqIFJlc29sdmUgYSBiYXJlIGNvbnN0cnVjdG9yL3R5cGUgbmFtZSB0byBhIG1uZW1vbmljYSBmdWxsUGF0aCAodW5kZWZpbmVkIHdoZW4gdW5rbm93biBvciBhbWJpZ3VvdXMpICovXG5cdHJlc29sdmVCeU5hbWUobmFtZTogc3RyaW5nKTogc3RyaW5nIHwgdW5kZWZpbmVkO1xuXHQvKiogVHJ1ZSB3aGVuIHRoZSBkb3R0ZWQgcGF0aCBpcyBhIGtub3duIG1uZW1vbmljYSB0eXBlICovXG5cdGhhc1BhdGgoZnVsbFBhdGg6IHN0cmluZyk6IGJvb2xlYW47XG5cdC8qKlxuXHQgKiBPcHRpb25hbCBsb29rdXAtbGF3IGRlbGVnYXRlOiByZXNvbHZlIGEgYGxvb2t1cCgpYCBpbml0aWFsaXplciBjYWxsXG5cdCAqIHRocm91Z2ggdGhlIGFuYWx5emVyJ3MgZnVsbCB0aWVyIGxhdyAodmFsdWUgc2NvcGUsIGltcG9ydCBzY29wZSxcblx0ICogc291cmNlLXJlbGF0aXZlLCByb290KS4gVGhlIHdhbGtlciBydW5zIGl0cyBvd24gc2NvcGUtY2hhaW5cblx0ICogdmFsdWUtc2NvcGUgdGllciBmaXJzdDsgdGhpcyBiYWNrcyB0aGUgdGllcnMgYWJvdmUgaXQgc28gc2NvcGVzLmpzb25cblx0ICogdHlwZVBhdGhzIGFncmVlIHdpdGggdGhlIGFuYWx5emVyJ3MgKGhhcmQtZmFpbCkgdmVyZGljdHMuXG5cdCAqL1xuXHRyZXNvbHZlTG9va3VwPyhjYWxsOiB0cy5DYWxsRXhwcmVzc2lvbik6IHN0cmluZyB8IHVuZGVmaW5lZDtcbn1cblxuLyoqXG4gKiBJbnRlcm5hbCBzY29wZSByZWNvcmQ6IG51bWVyaWMgc3BhbiAoMS1iYXNlZCBsaW5lL2NvbCkga2VwdCBmb3JcbiAqIGZpbmRIb2xkZXJTY29wZUlkKCkgY29udGFpbm1lbnQgbWF0Y2hpbmc7IFNjb3BlSW5mbyBpdHNlbGYgY2FycmllcyBzdHJpbmdzLlxuICovXG5pbnRlcmZhY2UgU2NvcGVTcGFuIHtcblx0c2NvcGVJZDogc3RyaW5nO1xuXHRzdGFydExpbmU6IG51bWJlcjtcblx0c3RhcnRDb2w6IG51bWJlcjtcblx0ZW5kTGluZTogbnVtYmVyO1xuXHRlbmRDb2w6IG51bWJlcjtcbn1cblxuLyoqXG4gKiBSYXcgdmFyaWFibGUgcmVjb3JkIGNvbGxlY3RlZCBkdXJpbmcgdGhlIEFTVCB3YWxrLiB0eXBlUGF0aCBpcyByZXNvbHZlZFxuICogbGF0ZXIgaW4gYnVpbGQoKSwgb25jZSBkZWZpbml0aW9ucyBhcmUga25vd24uXG4gKi9cbmludGVyZmFjZSBQZW5kaW5nVmFyaWFibGUge1xuXHR2YXJpYWJsZTogU2NvcGVWYXJpYWJsZTtcblx0LyoqIEJhcmUgY29uc3RydWN0b3IgbmFtZSBmb3IgYG5ldyBYKC4uLilgIGluaXRpYWxpemVycyAqL1xuXHRuZXdOYW1lPzogc3RyaW5nO1xuXHQvKiogUm9vdCBpZGVudGlmaWVyICsgcHJvcGVydHkgY2hhaW4gZm9yIGBuZXcgYS5iLkMoLi4uKWAgaW5pdGlhbGl6ZXJzICovXG5cdG5ld0NoYWluUm9vdD86IHN0cmluZztcblx0bmV3Q2hhaW5SZXN0Pzogc3RyaW5nW107XG5cdC8qKiBTdHJpbmctbGl0ZXJhbCBwYXRoIG9mIGEgYGxvb2t1cCgnQS5CJylgIGluaXRpYWxpemVyICovXG5cdGxvb2t1cFBhdGg/OiBzdHJpbmc7XG5cdC8qKiBSb290IGlkZW50aWZpZXIgb2YgdGhlIHJlY2VpdmVyIGZvciBgcmVjZWl2ZXIubG9va3VwKCdBLkInKWAgLyBgbG9va3VwLmNhbGwodGhpcywgJ0EuQicpYCAqL1xuXHRsb29rdXBSZWNlaXZlcj86IHN0cmluZztcblx0LyoqIFRoZSBsb29rdXAoKSBjYWxsIG5vZGUgaXRzZWxmIOKAlCBoYW5kZWQgdG8gdGhlIHJlc29sdmVyJ3MgbG9va3VwLWxhdyBkZWxlZ2F0ZSAqL1xuXHRsb29rdXBDYWxsPzogdHMuQ2FsbEV4cHJlc3Npb247XG5cdC8qKiBSYXcgdHlwZSBhbm5vdGF0aW9uIHRleHQgKGUuZy4gJ1VzZXJFbnRpdHlfVXNlclJlc3BvbnNlJykgKi9cblx0YW5ub3RhdGlvbj86IHN0cmluZztcblx0LyoqIFNjb3BlIGNoYWluIGZyb20gZGVjbGFyYXRpb24gc2l0ZSBvdXR3YXJkLCBmb3IgY2hhaW4tcm9vdCBsb29rdXAgKi9cblx0c2NvcGVDaGFpbjogc3RyaW5nW107XG59XG5cbmNvbnN0IEFTU0lHTk1FTlRfT1BFUkFUT1JTID0gbmV3IFNldDx0cy5TeW50YXhLaW5kPihbXG5cdHRzLlN5bnRheEtpbmQuRXF1YWxzVG9rZW4sXG5cdHRzLlN5bnRheEtpbmQuUGx1c0VxdWFsc1Rva2VuLFxuXHR0cy5TeW50YXhLaW5kLk1pbnVzRXF1YWxzVG9rZW4sXG5cdHRzLlN5bnRheEtpbmQuQXN0ZXJpc2tFcXVhbHNUb2tlbixcblx0dHMuU3ludGF4S2luZC5Bc3Rlcmlza0FzdGVyaXNrRXF1YWxzVG9rZW4sXG5cdHRzLlN5bnRheEtpbmQuU2xhc2hFcXVhbHNUb2tlbixcblx0dHMuU3ludGF4S2luZC5QZXJjZW50RXF1YWxzVG9rZW4sXG5cdHRzLlN5bnRheEtpbmQuTGVzc1RoYW5MZXNzVGhhbkVxdWFsc1Rva2VuLFxuXHR0cy5TeW50YXhLaW5kLkdyZWF0ZXJUaGFuR3JlYXRlclRoYW5FcXVhbHNUb2tlbixcblx0dHMuU3ludGF4S2luZC5HcmVhdGVyVGhhbkdyZWF0ZXJUaGFuR3JlYXRlclRoYW5FcXVhbHNUb2tlbixcblx0dHMuU3ludGF4S2luZC5BbXBlcnNhbmRFcXVhbHNUb2tlbixcblx0dHMuU3ludGF4S2luZC5CYXJFcXVhbHNUb2tlbixcblx0dHMuU3ludGF4S2luZC5DYXJldEVxdWFsc1Rva2VuLFxuXHR0cy5TeW50YXhLaW5kLkFtcGVyc2FuZEFtcGVyc2FuZEVxdWFsc1Rva2VuLFxuXHR0cy5TeW50YXhLaW5kLkJhckJhckVxdWFsc1Rva2VuLFxuXHR0cy5TeW50YXhLaW5kLlF1ZXN0aW9uUXVlc3Rpb25FcXVhbHNUb2tlbixcbl0pO1xuXG4vKipcbiAqIExvY2FsLXNjb3BlIHdhbGtlciAoaW5zdHJ1bWVudGF0aW9uIHdhbGtlciBwbGFuLCBQaGFzZSAyKS5cbiAqXG4gKiBUcmFja3MgZnVuY3Rpb24vbWV0aG9kL2Fycm93IHNjb3BlcyBPTkxZIChkZWNpc2lvbiA1OiBubyBibG9jayBzY29wZXMpLFxuICogcGx1cyBvbmUgc3ludGhldGljICdtb2R1bGUnIHNjb3BlIHBlciBmaWxlIOKAlCB0aGUgcGxhbiByZXF1aXJlcyBtb2R1bGUtc2NvcGVcbiAqIGluc3RhbmNlIGNyZWF0aW9ucyB0byBiZSBsYWJlbGVkLCBub3QgZHJvcHBlZC4gVmFyaWFibGVzIGNhcnJ5IGlzTXV0YWJsZVxuICogKGNvbnN0IHZzIGxldC92YXIvcGFyYW1ldGVyKSBhbmQgYHJlYXNzaWdubWVudHNgOiBlYWNoIHJlYXNzaWdubWVudCBzaXRlIG9mXG4gKiBhIG11dGFibGUgYmluZGluZyBpcyBhIGZsb3ctdGVybWluYXRpb24gcG9pbnQgKGRlY2lzaW9uIDYpIOKAlCBkb3duc3RyZWFtIHRoZVxuICogd2Fsa2VyIHN0b3BzIGZvbGxvd2luZyB0aGF0IGJpbmRpbmcgdGhlcmUuXG4gKlxuICogVXNhZ2U6IGFkZEZpbGUoKSBwZXIgc291cmNlIGZpbGUsIHRoZW4gYnVpbGQocmVzb2x2ZXIpIG9uY2UgZGVmaW5pdGlvbnMgYXJlXG4gKiBrbm93bi4gZmluZEhvbGRlclNjb3BlSWQobG9jYXRpb24pIG1hcHMgYSB1c2FnZSBsb2NhdGlvbiBzdHJpbmcgdG8gdGhlXG4gKiBpbm5lcm1vc3Qgc2NvcGUgY29udGFpbmluZyBpdCAodXNhZ2VzLmpzb24gaG9sZGVyU2NvcGVJZCkuXG4gKi9cbmV4cG9ydCBjbGFzcyBMb2NhbFNjb3BlV2Fsa2VyIHtcblx0cHJpdmF0ZSBzY29wZXMgPSBuZXcgTWFwPHN0cmluZywgU2NvcGVJbmZvPigpO1xuXHRwcml2YXRlIHNwYW5zID0gbmV3IE1hcDxzdHJpbmcsIFNjb3BlU3BhbltdPigpO1xuXHRwcml2YXRlIHZhcmlhYmxlcyA9IG5ldyBNYXA8c3RyaW5nLCBTY29wZVZhcmlhYmxlPigpO1xuXHRwcml2YXRlIHBlbmRpbmc6IFBlbmRpbmdWYXJpYWJsZVtdID0gW107XG5cdC8qKlxuXHQgKiBBcnJvdy9mdW5jdGlvbi1leHByZXNzaW9uIG5vZGUgLT4gbmFtZSBpdCBpcyBib3VuZCB0byAoYGNvbnN0IGYgPSAoKSA9PiDigKZgLFxuXHQgKiBgeyBoYW5kbGVyOiAoKSA9PiDigKYgfWAsIGNsYXNzIHByb3BlcnRpZXMpLiBQcm9ncmFtIHNvdXJjZSBmaWxlcyBjYW4gYmVcblx0ICogVU5CT1VORCAobm8gbm9kZS5wYXJlbnQgcG9pbnRlcnMpLCBzbyBiaW5kaW5nIG5hbWVzIHRyYXZlbCB0aHJvdWdoIHRoaXNcblx0ICogbWFwIGluc3RlYWQgb2YgcGFyZW50IGxvb2t1cHMuXG5cdCAqL1xuXHRwcml2YXRlIGJvdW5kTmFtZXMgPSBuZXcgTWFwPHRzLk5vZGUsIHN0cmluZz4oKTtcblxuXHQvKipcblx0ICogVHJhY2sgb25lIHNvdXJjZSBmaWxlLiBSZS1hZGRpbmcgdGhlIHNhbWUgZmlsZSByZXBsYWNlcyBpdHMgcmVjb3Jkcyxcblx0ICogc28gYSB3YWxrZXIgbWF5IHNhZmVseSBiZSByZXVzZWQgYWNyb3NzIHBhc3Nlcy5cblx0ICovXG5cdGFkZEZpbGUgKHNvdXJjZUZpbGU6IHRzLlNvdXJjZUZpbGUpOiB2b2lkIHtcblx0XHRjb25zdCBmaWxlUGF0aCA9IHBhdGgucmVzb2x2ZShzb3VyY2VGaWxlLmZpbGVOYW1lKTtcblx0XHR0aGlzLmRyb3BGaWxlKGZpbGVQYXRoKTtcblxuXHRcdGNvbnN0IG1vZHVsZVNjb3BlOiBTY29wZUluZm8gPSB7XG5cdFx0XHRzY29wZUlkICA6IGZpbGVQYXRoLFxuXHRcdFx0bmFtZSAgICAgOiBmaWxlUGF0aCxcblx0XHRcdGtpbmQgICAgIDogJ21vZHVsZScsXG5cdFx0XHRmaWxlUGF0aCxcblx0XHRcdGxvY2F0aW9uIDogYCR7ZmlsZVBhdGh9OjE6MWAsXG5cdFx0fTtcblx0XHR0aGlzLnNjb3Blcy5zZXQobW9kdWxlU2NvcGUuc2NvcGVJZCwgbW9kdWxlU2NvcGUpO1xuXG5cdFx0Y29uc3Qgc3BhbnM6IFNjb3BlU3BhbltdID0gW107XG5cdFx0dGhpcy5zcGFucy5zZXQoZmlsZVBhdGgsIHNwYW5zKTtcblx0XHRzcGFucy5wdXNoKHRoaXMuc3Bhbk9mKHNvdXJjZUZpbGUsIHNvdXJjZUZpbGUsIG1vZHVsZVNjb3BlLnNjb3BlSWQpKTtcblxuXHRcdGNvbnN0IHNjb3BlU3RhY2s6IHN0cmluZ1tdID0gWyBtb2R1bGVTY29wZS5zY29wZUlkIF07XG5cdFx0Y29uc3QgY2xhc3NTdGFjazogc3RyaW5nW10gPSBbXTtcblx0XHR0aGlzLnZpc2l0Tm9kZShzb3VyY2VGaWxlLCBzb3VyY2VGaWxlLCBmaWxlUGF0aCwgc2NvcGVTdGFjaywgY2xhc3NTdGFjaywgc3BhbnMpO1xuXHR9XG5cblx0LyoqXG5cdCAqIFJlc29sdmUgcGVuZGluZyB0eXBlUGF0aHMgYW5kIHJldHVybiB0aGUgYW5hbHlzaXMuXG5cdCAqL1xuXHRidWlsZCAocmVzb2x2ZXI/OiBTY29wZVR5cGVSZXNvbHZlcik6IFNjb3BlQW5hbHlzaXMge1xuXHRcdGlmIChyZXNvbHZlcikge1xuXHRcdFx0Zm9yIChjb25zdCBlbnRyeSBvZiB0aGlzLnBlbmRpbmcpIHtcblx0XHRcdFx0Y29uc3QgdHlwZVBhdGggPSB0aGlzLnJlc29sdmVWYXJpYWJsZVR5cGVQYXRoKGVudHJ5LCByZXNvbHZlcik7XG5cdFx0XHRcdGlmICh0eXBlUGF0aCkge1xuXHRcdFx0XHRcdGVudHJ5LnZhcmlhYmxlLnR5cGVQYXRoID0gdHlwZVBhdGg7XG5cdFx0XHRcdH1cblx0XHRcdH1cblx0XHR9XG5cblx0XHRjb25zdCBhbmFseXNpczogU2NvcGVBbmFseXNpcyA9IHtcblx0XHRcdHNjb3BlcyAgICA6IHRoaXMuc2NvcGVzLFxuXHRcdFx0dmFyaWFibGVzIDogdGhpcy52YXJpYWJsZXMsXG5cdFx0fTtcblx0XHRyZXR1cm4gYW5hbHlzaXM7XG5cdH1cblxuXHQvKipcblx0ICogTWFwIGEgdXNhZ2UgbG9jYXRpb24gc3RyaW5nICgnYWJzL2ZpbGUudHM6bGluZTpjb2wnKSB0byB0aGUgaW5uZXJtb3N0XG5cdCAqIHNjb3BlIGNvbnRhaW5pbmcgaXQuIE1vZHVsZSBzY29wZSBpcyB0aGUgZmFsbGJhY2ssIHNvIGV2ZXJ5IGxvY2F0aW9uXG5cdCAqIGluc2lkZSBhIHRyYWNrZWQgZmlsZSByZXNvbHZlcyB0byBzb21lIHNjb3BlLlxuXHQgKi9cblx0ZmluZEhvbGRlclNjb3BlSWQgKGxvY2F0aW9uOiBzdHJpbmcpOiBzdHJpbmcgfCB1bmRlZmluZWQge1xuXHRcdGNvbnN0IGxhc3RDb2xvbiA9IGxvY2F0aW9uLmxhc3RJbmRleE9mKCc6Jyk7XG5cdFx0Y29uc3QgcHJldkNvbG9uID0gbG9jYXRpb24ubGFzdEluZGV4T2YoJzonLCBsYXN0Q29sb24gLSAxKTtcblx0XHRpZiAobGFzdENvbG9uIDwgMCB8fCBwcmV2Q29sb24gPCAwKSB7XG5cdFx0XHRyZXR1cm4gdW5kZWZpbmVkO1xuXHRcdH1cblx0XHRjb25zdCBmaWxlUGF0aCA9IHBhdGgucmVzb2x2ZShsb2NhdGlvbi5zbGljZSgwLCBwcmV2Q29sb24pKTtcblx0XHRjb25zdCBsaW5lID0gTnVtYmVyKGxvY2F0aW9uLnNsaWNlKHByZXZDb2xvbiArIDEsIGxhc3RDb2xvbikpO1xuXHRcdGNvbnN0IGNvbCA9IE51bWJlcihsb2NhdGlvbi5zbGljZShsYXN0Q29sb24gKyAxKSk7XG5cdFx0aWYgKCFOdW1iZXIuaXNGaW5pdGUobGluZSkgfHwgIU51bWJlci5pc0Zpbml0ZShjb2wpKSB7XG5cdFx0XHRyZXR1cm4gdW5kZWZpbmVkO1xuXHRcdH1cblxuXHRcdGNvbnN0IHNwYW5zID0gdGhpcy5zcGFucy5nZXQoZmlsZVBhdGgpO1xuXHRcdGlmICghc3BhbnMpIHtcblx0XHRcdHJldHVybiB1bmRlZmluZWQ7XG5cdFx0fVxuXG5cdFx0bGV0IGJlc3Q6IFNjb3BlU3BhbiB8IHVuZGVmaW5lZDtcblx0XHRmb3IgKGNvbnN0IHNwYW4gb2Ygc3BhbnMpIHtcblx0XHRcdGNvbnN0IHN0YXJ0c0JlZm9yZSA9IHNwYW4uc3RhcnRMaW5lIDwgbGluZSB8fCAoc3Bhbi5zdGFydExpbmUgPT09IGxpbmUgJiYgc3Bhbi5zdGFydENvbCA8PSBjb2wpO1xuXHRcdFx0Y29uc3QgZW5kc0FmdGVyID0gc3Bhbi5lbmRMaW5lID4gbGluZSB8fCAoc3Bhbi5lbmRMaW5lID09PSBsaW5lICYmIHNwYW4uZW5kQ29sID49IGNvbCk7XG5cdFx0XHRpZiAoIXN0YXJ0c0JlZm9yZSB8fCAhZW5kc0FmdGVyKSB7XG5cdFx0XHRcdGNvbnRpbnVlO1xuXHRcdFx0fVxuXHRcdFx0Ly8gSW5uZXJtb3N0ID0gc21hbGxlc3QgY29udGFpbmluZyBzcGFuXG5cdFx0XHRpZiAoYmVzdCAmJiAoYmVzdC5zdGFydExpbmUgPCBzcGFuLnN0YXJ0TGluZSB8fFxuXHRcdFx0XHQoYmVzdC5zdGFydExpbmUgPT09IHNwYW4uc3RhcnRMaW5lICYmIGJlc3Quc3RhcnRDb2wgPD0gc3Bhbi5zdGFydENvbCkpKSB7XG5cdFx0XHRcdGJlc3QgPSBzcGFuO1xuXHRcdFx0XHRjb250aW51ZTtcblx0XHRcdH1cblx0XHRcdGlmICghYmVzdCkge1xuXHRcdFx0XHRiZXN0ID0gc3Bhbjtcblx0XHRcdH1cblx0XHR9XG5cdFx0Y29uc3QgcmVzdWx0ID0gYmVzdD8uc2NvcGVJZDtcblx0XHRyZXR1cm4gcmVzdWx0O1xuXHR9XG5cblx0LyoqXG5cdCAqIFJlbW92ZSBldmVyeSByZWNvcmQgYmVsb25naW5nIHRvIG9uZSBmaWxlIChyZS1hZGQgc3VwcG9ydCkuXG5cdCAqL1xuXHRwcml2YXRlIGRyb3BGaWxlIChmaWxlUGF0aDogc3RyaW5nKTogdm9pZCB7XG5cdFx0Zm9yIChjb25zdCBbIHNjb3BlSWQsIHNjb3BlIF0gb2YgdGhpcy5zY29wZXMpIHtcblx0XHRcdGlmIChzY29wZS5maWxlUGF0aCA9PT0gZmlsZVBhdGgpIHtcblx0XHRcdFx0dGhpcy5zY29wZXMuZGVsZXRlKHNjb3BlSWQpO1xuXHRcdFx0fVxuXHRcdH1cblx0XHRmb3IgKGNvbnN0IGtleSBvZiBBcnJheS5mcm9tKHRoaXMudmFyaWFibGVzLmtleXMoKSkpIHtcblx0XHRcdGlmIChrZXkuc3RhcnRzV2l0aChgJHtmaWxlUGF0aH0jYCkgfHwga2V5LnN0YXJ0c1dpdGgoYCR7ZmlsZVBhdGh9OmApKSB7XG5cdFx0XHRcdHRoaXMudmFyaWFibGVzLmRlbGV0ZShrZXkpO1xuXHRcdFx0fVxuXHRcdH1cblx0XHR0aGlzLnBlbmRpbmcgPSB0aGlzLnBlbmRpbmcuZmlsdGVyKGVudHJ5ID0+XG5cdFx0XHQhZW50cnkudmFyaWFibGUuZGVjbGFyYXRpb24uc3RhcnRzV2l0aChgJHtmaWxlUGF0aH06YCkpO1xuXHRcdHRoaXMuc3BhbnMuZGVsZXRlKGZpbGVQYXRoKTtcblx0fVxuXG5cdC8qKlxuXHQgKiBBdHRhY2ggaG9sZGVyU2NvcGVJZCB0byBldmVyeSB1c2FnZSB3aG9zZSBsb2NhdGlvbiBmYWxscyBpbnNpZGUgYVxuXHQgKiB0cmFja2VkIHNjb3BlLiBBZGRpdGl2ZSBvbiBVc2FnZUluZm87IHVzYWdlcyBvdXRzaWRlIHRyYWNrZWQgZmlsZXNcblx0ICogYXJlIGxlZnQgdW50b3VjaGVkLlxuXHQgKi9cblx0c3RhdGljIGF0dGFjaEhvbGRlclNjb3BlSWRzICh1c2FnZXM6IE1hcDxzdHJpbmcsIFVzYWdlSW5mb1tdPiwgd2Fsa2VyOiBMb2NhbFNjb3BlV2Fsa2VyKTogdm9pZCB7XG5cdFx0Zm9yIChjb25zdCB1c2FnZUxpc3Qgb2YgdXNhZ2VzLnZhbHVlcygpKSB7XG5cdFx0XHRmb3IgKGNvbnN0IHVzYWdlIG9mIHVzYWdlTGlzdCkge1xuXHRcdFx0XHRjb25zdCBzY29wZUlkID0gd2Fsa2VyLmZpbmRIb2xkZXJTY29wZUlkKHVzYWdlLmxvY2F0aW9uKTtcblx0XHRcdFx0aWYgKHNjb3BlSWQpIHtcblx0XHRcdFx0XHR1c2FnZS5ob2xkZXJTY29wZUlkID0gc2NvcGVJZDtcblx0XHRcdFx0fVxuXHRcdFx0fVxuXHRcdH1cblx0fVxuXG5cdHByaXZhdGUgdmlzaXROb2RlIChcblx0XHRub2RlOiB0cy5Ob2RlLFxuXHRcdHNvdXJjZUZpbGU6IHRzLlNvdXJjZUZpbGUsXG5cdFx0ZmlsZVBhdGg6IHN0cmluZyxcblx0XHRzY29wZVN0YWNrOiBzdHJpbmdbXSxcblx0XHRjbGFzc1N0YWNrOiBzdHJpbmdbXSxcblx0XHRzcGFuczogU2NvcGVTcGFuW11cblx0KTogdm9pZCB7XG5cdFx0Y29uc3Qgc2NvcGVLaW5kID0gTG9jYWxTY29wZVdhbGtlci5zY29wZUtpbmRPZihub2RlKTtcblx0XHRsZXQgZW50ZXJlZCA9IGZhbHNlO1xuXHRcdGlmIChzY29wZUtpbmQgJiYgdGhpcy5oYXNCb2R5KG5vZGUpKSB7XG5cdFx0XHR0aGlzLmVudGVyU2NvcGUobm9kZSwgc2NvcGVLaW5kLCBzb3VyY2VGaWxlLCBmaWxlUGF0aCwgc2NvcGVTdGFjaywgY2xhc3NTdGFjaywgc3BhbnMpO1xuXHRcdFx0ZW50ZXJlZCA9IHRydWU7XG5cdFx0fVxuXG5cdFx0Y29uc3QgaXNDbGFzcyA9IHRzLmlzQ2xhc3NEZWNsYXJhdGlvbihub2RlKSB8fCB0cy5pc0NsYXNzRXhwcmVzc2lvbihub2RlKTtcblx0XHRpZiAoaXNDbGFzcykge1xuXHRcdFx0Y2xhc3NTdGFjay5wdXNoKG5vZGUubmFtZT8udGV4dCA/PyAnJyk7XG5cdFx0fVxuXG5cdFx0dGhpcy5jb2xsZWN0Qm91bmROYW1lKG5vZGUpO1xuXHRcdHRoaXMuY29sbGVjdFZhcmlhYmxlRGVjbGFyYXRpb25MaXN0KG5vZGUsIHNvdXJjZUZpbGUsIHNjb3BlU3RhY2spO1xuXHRcdHRoaXMuY29sbGVjdFJlYXNzaWdubWVudChub2RlLCBzb3VyY2VGaWxlLCBzY29wZVN0YWNrKTtcblxuXHRcdHRzLmZvckVhY2hDaGlsZChub2RlLCBjaGlsZCA9PiB7XG5cdFx0XHR0aGlzLnZpc2l0Tm9kZShjaGlsZCwgc291cmNlRmlsZSwgZmlsZVBhdGgsIHNjb3BlU3RhY2ssIGNsYXNzU3RhY2ssIHNwYW5zKTtcblx0XHR9KTtcblxuXHRcdGlmIChpc0NsYXNzKSB7XG5cdFx0XHRjbGFzc1N0YWNrLnBvcCgpO1xuXHRcdH1cblx0XHRpZiAoZW50ZXJlZCkge1xuXHRcdFx0c2NvcGVTdGFjay5wb3AoKTtcblx0XHR9XG5cdH1cblxuXHRwcml2YXRlIHN0YXRpYyBzY29wZUtpbmRPZiAobm9kZTogdHMuTm9kZSk6IFNjb3BlS2luZCB8IHVuZGVmaW5lZCB7XG5cdFx0aWYgKHRzLmlzTWV0aG9kRGVjbGFyYXRpb24obm9kZSkgfHwgdHMuaXNHZXRBY2Nlc3NvckRlY2xhcmF0aW9uKG5vZGUpIHx8XG5cdFx0XHR0cy5pc1NldEFjY2Vzc29yRGVjbGFyYXRpb24obm9kZSkgfHwgdHMuaXNDb25zdHJ1Y3RvckRlY2xhcmF0aW9uKG5vZGUpKSB7XG5cdFx0XHRyZXR1cm4gJ21ldGhvZCc7XG5cdFx0fVxuXHRcdGlmICh0cy5pc0Z1bmN0aW9uRGVjbGFyYXRpb24obm9kZSkgfHwgdHMuaXNGdW5jdGlvbkV4cHJlc3Npb24obm9kZSkpIHtcblx0XHRcdHJldHVybiAnZnVuY3Rpb24nO1xuXHRcdH1cblx0XHRpZiAodHMuaXNBcnJvd0Z1bmN0aW9uKG5vZGUpKSB7XG5cdFx0XHRyZXR1cm4gJ2Fycm93Jztcblx0XHR9XG5cdFx0cmV0dXJuIHVuZGVmaW5lZDtcblx0fVxuXG5cdHByaXZhdGUgaGFzQm9keSAobm9kZTogdHMuTm9kZSk6IGJvb2xlYW4ge1xuXHRcdGNvbnN0IGJvZHlIb2xkZXIgPSBub2RlIGFzIHRzLkZ1bmN0aW9uTGlrZURlY2xhcmF0aW9uO1xuXHRcdGNvbnN0IHJlc3VsdCA9IGJvZHlIb2xkZXIuYm9keSAhPT0gdW5kZWZpbmVkO1xuXHRcdHJldHVybiByZXN1bHQ7XG5cdH1cblxuXHRwcml2YXRlIGVudGVyU2NvcGUgKFxuXHRcdG5vZGU6IHRzLk5vZGUsXG5cdFx0a2luZDogU2NvcGVLaW5kLFxuXHRcdHNvdXJjZUZpbGU6IHRzLlNvdXJjZUZpbGUsXG5cdFx0ZmlsZVBhdGg6IHN0cmluZyxcblx0XHRzY29wZVN0YWNrOiBzdHJpbmdbXSxcblx0XHRjbGFzc1N0YWNrOiBzdHJpbmdbXSxcblx0XHRzcGFuczogU2NvcGVTcGFuW11cblx0KTogdm9pZCB7XG5cdFx0Y29uc3QgeyBsaW5lLCBjaGFyYWN0ZXIgfSA9IHNvdXJjZUZpbGUuZ2V0TGluZUFuZENoYXJhY3Rlck9mUG9zaXRpb24obm9kZS5nZXRTdGFydChzb3VyY2VGaWxlKSk7XG5cdFx0Y29uc3Qgc2NvcGVJZCA9IGAke2ZpbGVQYXRofToke2xpbmUgKyAxfToke2NoYXJhY3RlciArIDF9YDtcblx0XHRjb25zdCBwYXJlbnRTY29wZUlkID0gc2NvcGVTdGFja1sgc2NvcGVTdGFjay5sZW5ndGggLSAxIF07XG5cblx0XHRjb25zdCBzY29wZTogU2NvcGVJbmZvID0ge1xuXHRcdFx0c2NvcGVJZCxcblx0XHRcdG5hbWUgICAgIDogdGhpcy5zY29wZU5hbWUobm9kZSwga2luZCwgZmlsZVBhdGgsIGxpbmUgKyAxLCBjbGFzc1N0YWNrKSxcblx0XHRcdGtpbmQsXG5cdFx0XHRwYXJlbnRTY29wZUlkLFxuXHRcdFx0ZmlsZVBhdGgsXG5cdFx0XHRsb2NhdGlvbiA6IHNjb3BlSWQsXG5cdFx0fTtcblx0XHR0aGlzLnNjb3Blcy5zZXQoc2NvcGVJZCwgc2NvcGUpO1xuXHRcdHNwYW5zLnB1c2godGhpcy5zcGFuT2Yobm9kZSwgc291cmNlRmlsZSwgc2NvcGVJZCkpO1xuXHRcdHNjb3BlU3RhY2sucHVzaChzY29wZUlkKTtcblxuXHRcdC8vIFBhcmFtZXRlcnMgYXJlIHZhcmlhYmxlcyBvZiB0aGUgc2NvcGU7IHRoZXkgYXJlIHJlYXNzaWduYWJsZSwgc29cblx0XHQvLyBpc011dGFibGU6IHRydWUg4oCUIGEgcGFyYW1ldGVyIHJlYXNzaWdubWVudCB0ZXJtaW5hdGVzIHRoZSBmbG93IHRvb1xuXHRcdGNvbnN0IGZuID0gbm9kZSBhcyB0cy5GdW5jdGlvbkxpa2VEZWNsYXJhdGlvbjtcblx0XHRmb3IgKGNvbnN0IHBhcmFtIG9mIGZuLnBhcmFtZXRlcnMgPz8gW10pIHtcblx0XHRcdGlmICghdHMuaXNJZGVudGlmaWVyKHBhcmFtLm5hbWUpKSB7XG5cdFx0XHRcdC8vIFNraXAgZGVzdHJ1Y3R1cmVkIHBhcmFtZXRlcnMgKGFuYWx5emVyIHByZWNlZGVudClcblx0XHRcdFx0Y29udGludWU7XG5cdFx0XHR9XG5cdFx0XHR0aGlzLnJlY29yZFZhcmlhYmxlKHBhcmFtLm5hbWUudGV4dCwgcGFyYW0ubmFtZSwgc291cmNlRmlsZSwgc2NvcGVTdGFjaywge1xuXHRcdFx0XHRpc1BhcmFtZXRlciA6IHRydWUsXG5cdFx0XHRcdC8vIGB0aGlzYCBwYXJhbWV0ZXJzIChtbmVtb25pY2EgaGFuZGxlcnMpIGFyZSBuZXZlciByZWFzc2lnbmFibGVcblx0XHRcdFx0aXNNdXRhYmxlICAgOiBwYXJhbS5uYW1lLnRleHQgIT09ICd0aGlzJyxcblx0XHRcdFx0YW5ub3RhdGlvbiAgOiBwYXJhbS50eXBlPy5nZXRUZXh0KHNvdXJjZUZpbGUpLFxuXHRcdFx0fSk7XG5cdFx0fVxuXHR9XG5cblx0LyoqXG5cdCAqIERlY2lzaW9uIDggbGFiZWxpbmc6IGZ1bmN0aW9ucyBieSBuYW1lOyBtZXRob2RzIGFzIENsYXNzLm1ldGhvZDtcblx0ICogYXJyb3dzL2Z1bmN0aW9ucyBib3VuZCB0byBhIHZhcmlhYmxlIG9yIHByb3BlcnR5IHRha2UgdGhhdCBuYW1lO1xuXHQgKiBhbm9ueW1vdXMgaG9sZGVycyBhcmUgbGFiZWxlZCBmaWxlOmxpbmUuXG5cdCAqL1xuXHRwcml2YXRlIHNjb3BlTmFtZSAoXG5cdFx0bm9kZTogdHMuTm9kZSxcblx0XHRraW5kOiBTY29wZUtpbmQsXG5cdFx0ZmlsZVBhdGg6IHN0cmluZyxcblx0XHRsaW5lOiBudW1iZXIsXG5cdFx0Y2xhc3NTdGFjazogc3RyaW5nW11cblx0KTogc3RyaW5nIHtcblx0XHRjb25zdCBuYW1lZCA9IG5vZGUgYXMgdHMuTmFtZWREZWNsYXJhdGlvbjtcblx0XHRpZiAoa2luZCA9PT0gJ21ldGhvZCcpIHtcblx0XHRcdGNvbnN0IG1ldGhvZE5hbWUgPSBuYW1lZC5uYW1lID8gbmFtZWQubmFtZS5nZXRUZXh0KCkgOiAnYW5vbnltb3VzJztcblx0XHRcdGNvbnN0IGNsYXNzTmFtZSA9IGNsYXNzU3RhY2tbIGNsYXNzU3RhY2subGVuZ3RoIC0gMSBdO1xuXHRcdFx0Y29uc3QgY3RvciA9IHRzLmlzQ29uc3RydWN0b3JEZWNsYXJhdGlvbihub2RlKSA/ICdjb25zdHJ1Y3RvcicgOiBtZXRob2ROYW1lO1xuXHRcdFx0Y29uc3QgbWV0aG9kU2NvcGVOYW1lID0gY2xhc3NOYW1lID8gYCR7Y2xhc3NOYW1lfS4ke2N0b3J9YCA6IGN0b3I7XG5cdFx0XHRyZXR1cm4gbWV0aG9kU2NvcGVOYW1lO1xuXHRcdH1cblx0XHRpZiAobmFtZWQubmFtZSAmJiB0cy5pc0lkZW50aWZpZXIobmFtZWQubmFtZSkpIHtcblx0XHRcdGNvbnN0IGRlY2xhcmVkTmFtZSA9IG5hbWVkLm5hbWUudGV4dDtcblx0XHRcdHJldHVybiBkZWNsYXJlZE5hbWU7XG5cdFx0fVxuXHRcdC8vIEJvdW5kIG5hbWVzIGNvbWUgZnJvbSB0aGUgYm91bmROYW1lcyBtYXAg4oCUIHByb2dyYW0gZmlsZXMgbWF5IGJlXG5cdFx0Ly8gdW5ib3VuZCwgc28gbm9kZS5wYXJlbnQgaXMgbm90IGEgcmVsaWFibGUgcGF0aCB0byB0aGUgdmFyaWFibGUgbmFtZVxuXHRcdGNvbnN0IGJvdW5kID0gdGhpcy5ib3VuZE5hbWVzLmdldChub2RlKTtcblx0XHRpZiAoYm91bmQpIHtcblx0XHRcdHJldHVybiBib3VuZDtcblx0XHR9XG5cdFx0Y29uc3QgcmVzdWx0ID0gYCR7ZmlsZVBhdGh9OiR7bGluZX1gO1xuXHRcdHJldHVybiByZXN1bHQ7XG5cdH1cblxuXHRwcml2YXRlIHNwYW5PZiAoXG5cdFx0bm9kZTogdHMuTm9kZSxcblx0XHRzb3VyY2VGaWxlOiB0cy5Tb3VyY2VGaWxlLFxuXHRcdHNjb3BlSWQ6IHN0cmluZ1xuXHQpOiBTY29wZVNwYW4ge1xuXHRcdGNvbnN0IHN0YXJ0ID0gc291cmNlRmlsZS5nZXRMaW5lQW5kQ2hhcmFjdGVyT2ZQb3NpdGlvbihub2RlLmdldFN0YXJ0KHNvdXJjZUZpbGUpKTtcblx0XHRjb25zdCBlbmQgPSBzb3VyY2VGaWxlLmdldExpbmVBbmRDaGFyYWN0ZXJPZlBvc2l0aW9uKG5vZGUuZ2V0RW5kKCkpO1xuXHRcdGNvbnN0IHNwYW46IFNjb3BlU3BhbiA9IHtcblx0XHRcdHNjb3BlSWQsXG5cdFx0XHRzdGFydExpbmUgOiBzdGFydC5saW5lICsgMSxcblx0XHRcdHN0YXJ0Q29sICA6IHN0YXJ0LmNoYXJhY3RlciArIDEsXG5cdFx0XHRlbmRMaW5lICAgOiBlbmQubGluZSArIDEsXG5cdFx0XHRlbmRDb2wgICAgOiBlbmQuY2hhcmFjdGVyICsgMSxcblx0XHR9O1xuXHRcdHJldHVybiBzcGFuO1xuXHR9XG5cblx0LyoqXG5cdCAqIFJlY29yZCB0aGUgbmFtZSBhbiBhcnJvdy9mdW5jdGlvbi1leHByZXNzaW9uIGlzIGJvdW5kIHRvLCB3aXRob3V0XG5cdCAqIHJlbHlpbmcgb24gbm9kZS5wYXJlbnQgKHVuYm91bmQgcHJvZ3JhbSBmaWxlcyk6IGBjb25zdCBmID0gKCkgPT4g4oCmYCxcblx0ICogYHsgaGFuZGxlcjogKCkgPT4g4oCmIH1gLCBgY2xhc3MgQyB7IHJ1biA9ICgpID0+IOKApiB9YC5cblx0ICovXG5cdHByaXZhdGUgY29sbGVjdEJvdW5kTmFtZSAobm9kZTogdHMuTm9kZSk6IHZvaWQge1xuXHRcdGlmICh0cy5pc1ZhcmlhYmxlRGVjbGFyYXRpb24obm9kZSkgJiYgdHMuaXNJZGVudGlmaWVyKG5vZGUubmFtZSkgJiYgbm9kZS5pbml0aWFsaXplciAmJlxuXHRcdFx0KHRzLmlzQXJyb3dGdW5jdGlvbihub2RlLmluaXRpYWxpemVyKSB8fCB0cy5pc0Z1bmN0aW9uRXhwcmVzc2lvbihub2RlLmluaXRpYWxpemVyKSkpIHtcblx0XHRcdHRoaXMuYm91bmROYW1lcy5zZXQobm9kZS5pbml0aWFsaXplciwgbm9kZS5uYW1lLnRleHQpO1xuXHRcdFx0cmV0dXJuO1xuXHRcdH1cblx0XHRpZiAoKHRzLmlzUHJvcGVydHlBc3NpZ25tZW50KG5vZGUpIHx8IHRzLmlzUHJvcGVydHlEZWNsYXJhdGlvbihub2RlKSkgJiZcblx0XHRcdHRzLmlzSWRlbnRpZmllcihub2RlLm5hbWUpICYmIG5vZGUuaW5pdGlhbGl6ZXIgJiZcblx0XHRcdCh0cy5pc0Fycm93RnVuY3Rpb24obm9kZS5pbml0aWFsaXplcikgfHwgdHMuaXNGdW5jdGlvbkV4cHJlc3Npb24obm9kZS5pbml0aWFsaXplcikpKSB7XG5cdFx0XHR0aGlzLmJvdW5kTmFtZXMuc2V0KG5vZGUuaW5pdGlhbGl6ZXIsIG5vZGUubmFtZS50ZXh0KTtcblx0XHR9XG5cdH1cblxuXHRwcml2YXRlIGNvbGxlY3RWYXJpYWJsZURlY2xhcmF0aW9uTGlzdCAoXG5cdFx0bm9kZTogdHMuTm9kZSxcblx0XHRzb3VyY2VGaWxlOiB0cy5Tb3VyY2VGaWxlLFxuXHRcdHNjb3BlU3RhY2s6IHN0cmluZ1tdXG5cdCk6IHZvaWQge1xuXHRcdGlmICghdHMuaXNWYXJpYWJsZURlY2xhcmF0aW9uTGlzdChub2RlKSkge1xuXHRcdFx0cmV0dXJuO1xuXHRcdH1cblx0XHQvLyBGbGFncyBsaXZlIG9uIHRoZSBsaXN0IGl0c2VsZiDigJQgbm8gcGFyZW50IHdhbGsgbmVlZGVkICh0aGUgbGlzdCdzXG5cdFx0Ly8gcGFyZW50IG1heSBiZSB1bnNldCBvbiB1bmJvdW5kIHByb2dyYW0gZmlsZXMpXG5cdFx0Y29uc3QgaXNDb25zdCA9IChub2RlLmZsYWdzICYgdHMuTm9kZUZsYWdzLkNvbnN0KSAhPT0gMDtcblx0XHRmb3IgKGNvbnN0IGRlY2wgb2Ygbm9kZS5kZWNsYXJhdGlvbnMpIHtcblx0XHRcdC8vIERlc3RydWN0dXJpbmcgZGVjbGFyYXRpb25zIGFyZSBza2lwcGVkOiBvbmx5IHBsYWluXG5cdFx0XHQvLyBgY29uc3QvbGV0L3ZhciB4ID0g4oCmYCBoYXMgYW4gaWRlbnRpZmllciBuYW1lXG5cdFx0XHRpZiAoIXRzLmlzSWRlbnRpZmllcihkZWNsLm5hbWUpKSB7XG5cdFx0XHRcdGNvbnRpbnVlO1xuXHRcdFx0fVxuXHRcdFx0dGhpcy5yZWNvcmRWYXJpYWJsZShkZWNsLm5hbWUudGV4dCwgZGVjbC5uYW1lLCBzb3VyY2VGaWxlLCBzY29wZVN0YWNrLCB7XG5cdFx0XHRcdGlzUGFyYW1ldGVyIDogZmFsc2UsXG5cdFx0XHRcdGlzTXV0YWJsZSAgIDogIWlzQ29uc3QsXG5cdFx0XHRcdGFubm90YXRpb24gIDogZGVjbC50eXBlPy5nZXRUZXh0KHNvdXJjZUZpbGUpLFxuXHRcdFx0XHRpbml0aWFsaXplciA6IGRlY2wuaW5pdGlhbGl6ZXIsXG5cdFx0XHR9KTtcblx0XHR9XG5cdH1cblxuXHRwcml2YXRlIHJlY29yZFZhcmlhYmxlIChcblx0XHRuYW1lOiBzdHJpbmcsXG5cdFx0bm9kZTogdHMuTm9kZSxcblx0XHRzb3VyY2VGaWxlOiB0cy5Tb3VyY2VGaWxlLFxuXHRcdHNjb3BlU3RhY2s6IHN0cmluZ1tdLFxuXHRcdG9wdGlvbnM6IHtcblx0XHRcdGlzUGFyYW1ldGVyOiBib29sZWFuO1xuXHRcdFx0aXNNdXRhYmxlOiBib29sZWFuO1xuXHRcdFx0YW5ub3RhdGlvbj86IHN0cmluZztcblx0XHRcdGluaXRpYWxpemVyPzogdHMuRXhwcmVzc2lvbjtcblx0XHR9XG5cdCk6IHZvaWQge1xuXHRcdGNvbnN0IHNjb3BlSWQgPSBzY29wZVN0YWNrWyBzY29wZVN0YWNrLmxlbmd0aCAtIDEgXTtcblx0XHRjb25zdCB7IGxpbmUsIGNoYXJhY3RlciB9ID0gc291cmNlRmlsZS5nZXRMaW5lQW5kQ2hhcmFjdGVyT2ZQb3NpdGlvbihub2RlLmdldFN0YXJ0KHNvdXJjZUZpbGUpKTtcblx0XHRjb25zdCBmaWxlUGF0aCA9IHBhdGgucmVzb2x2ZShzb3VyY2VGaWxlLmZpbGVOYW1lKTtcblxuXHRcdGNvbnN0IHZhcmlhYmxlOiBTY29wZVZhcmlhYmxlID0ge1xuXHRcdFx0bmFtZSxcblx0XHRcdHNjb3BlSWQsXG5cdFx0XHRkZWNsYXJhdGlvbiAgIDogYCR7ZmlsZVBhdGh9OiR7bGluZSArIDF9OiR7Y2hhcmFjdGVyICsgMX1gLFxuXHRcdFx0aXNQYXJhbWV0ZXIgICA6IG9wdGlvbnMuaXNQYXJhbWV0ZXIsXG5cdFx0XHRpc011dGFibGUgICAgIDogb3B0aW9ucy5pc011dGFibGUsXG5cdFx0XHRyZWFzc2lnbm1lbnRzIDogW10sXG5cdFx0fTtcblx0XHRjb25zdCBpbmZlcnJlZCA9IG9wdGlvbnMuYW5ub3RhdGlvbiA/PyAoXG5cdFx0XHRvcHRpb25zLmluaXRpYWxpemVyID8gTG9jYWxTY29wZVdhbGtlci5pbmZlckluaXRpYWxpemVyS2luZChvcHRpb25zLmluaXRpYWxpemVyKSA6IHVuZGVmaW5lZFxuXHRcdCk7XG5cdFx0aWYgKGluZmVycmVkKSB7XG5cdFx0XHR2YXJpYWJsZS5pbmZlcnJlZFR5cGUgPSBpbmZlcnJlZDtcblx0XHR9XG5cblx0XHRjb25zdCBwZW5kaW5nRW50cnk6IFBlbmRpbmdWYXJpYWJsZSA9IHtcblx0XHRcdHZhcmlhYmxlLFxuXHRcdFx0c2NvcGVDaGFpbiA6IFsgLi4uc2NvcGVTdGFjayBdLnJldmVyc2UoKSxcblx0XHRcdGFubm90YXRpb24gOiBvcHRpb25zLmFubm90YXRpb24sXG5cdFx0fTtcblx0XHRjb25zdCB7IGluaXRpYWxpemVyIH0gPSBvcHRpb25zO1xuXHRcdGlmIChpbml0aWFsaXplciAmJiB0cy5pc05ld0V4cHJlc3Npb24oaW5pdGlhbGl6ZXIpKSB7XG5cdFx0XHRjb25zdCB7IGV4cHJlc3Npb24gfSA9IGluaXRpYWxpemVyO1xuXHRcdFx0aWYgKHRzLmlzSWRlbnRpZmllcihleHByZXNzaW9uKSkge1xuXHRcdFx0XHRwZW5kaW5nRW50cnkubmV3TmFtZSA9IGV4cHJlc3Npb24udGV4dDtcblx0XHRcdH0gZWxzZSBpZiAodHMuaXNQcm9wZXJ0eUFjY2Vzc0V4cHJlc3Npb24oZXhwcmVzc2lvbikpIHtcblx0XHRcdFx0Y29uc3QgY2hhaW4gPSBMb2NhbFNjb3BlV2Fsa2VyLnVud3JhcFByb3BlcnR5QWNjZXNzKGV4cHJlc3Npb24pO1xuXHRcdFx0XHRpZiAoY2hhaW4ubGVuZ3RoID4gMSkge1xuXHRcdFx0XHRcdGNvbnN0IFsgcm9vdCwgLi4ucmVzdCBdID0gY2hhaW47XG5cdFx0XHRcdFx0cGVuZGluZ0VudHJ5Lm5ld0NoYWluUm9vdCA9IHJvb3Q7XG5cdFx0XHRcdFx0cGVuZGluZ0VudHJ5Lm5ld0NoYWluUmVzdCA9IHJlc3Q7XG5cdFx0XHRcdH1cblx0XHRcdH1cblx0XHR9XG5cdFx0aWYgKGluaXRpYWxpemVyICYmIHRzLmlzQ2FsbEV4cHJlc3Npb24oaW5pdGlhbGl6ZXIpKSB7XG5cdFx0XHRjb25zdCBsb29rdXAgPSBMb2NhbFNjb3BlV2Fsa2VyLnVud3JhcExvb2t1cENhbGwoaW5pdGlhbGl6ZXIpO1xuXHRcdFx0aWYgKGxvb2t1cCkge1xuXHRcdFx0XHRwZW5kaW5nRW50cnkubG9va3VwUGF0aCA9IGxvb2t1cC5wYXRoO1xuXHRcdFx0XHRwZW5kaW5nRW50cnkubG9va3VwUmVjZWl2ZXIgPSBsb29rdXAucmVjZWl2ZXI7XG5cdFx0XHRcdHBlbmRpbmdFbnRyeS5sb29rdXBDYWxsID0gaW5pdGlhbGl6ZXI7XG5cdFx0XHR9XG5cdFx0fVxuXHRcdHRoaXMucGVuZGluZy5wdXNoKHBlbmRpbmdFbnRyeSk7XG5cdFx0dGhpcy52YXJpYWJsZXMuc2V0KGAke3Njb3BlSWR9IyR7bmFtZX1gLCB2YXJpYWJsZSk7XG5cdH1cblxuXHQvKipcblx0ICogYGEuYi5jYCDihpIgWydhJywgJ2InLCAnYyddIChsZWZ0LXRvLXJpZ2h0KTsgdW5kZWZpbmVkLXNhZmUgZm9yXG5cdCAqIG5vbi1pZGVudGlmaWVyIHJvb3RzLlxuXHQgKi9cblx0cHJpdmF0ZSBzdGF0aWMgdW53cmFwUHJvcGVydHlBY2Nlc3MgKGV4cHJlc3Npb246IHRzLlByb3BlcnR5QWNjZXNzRXhwcmVzc2lvbik6IHN0cmluZ1tdIHtcblx0XHRjb25zdCBjaGFpbjogc3RyaW5nW10gPSBbXTtcblx0XHRsZXQgY3VycmVudDogdHMuRXhwcmVzc2lvbiA9IGV4cHJlc3Npb247XG5cdFx0d2hpbGUgKHRzLmlzUHJvcGVydHlBY2Nlc3NFeHByZXNzaW9uKGN1cnJlbnQpKSB7XG5cdFx0XHRjaGFpbi51bnNoaWZ0KGN1cnJlbnQubmFtZS50ZXh0KTtcblx0XHRcdGN1cnJlbnQgPSBjdXJyZW50LmV4cHJlc3Npb247XG5cdFx0fVxuXHRcdGlmICh0cy5pc0lkZW50aWZpZXIoY3VycmVudCkpIHtcblx0XHRcdGNoYWluLnVuc2hpZnQoY3VycmVudC50ZXh0KTtcblx0XHR9XG5cdFx0cmV0dXJuIGNoYWluO1xuXHR9XG5cblx0LyoqXG5cdCAqIGBsb29rdXAoJ0EuQicpYCwgYEFwcC5sb29rdXAoJ0EuQicpYCwgYGxvb2t1cC5jYWxsKHRoaXMsICdBLkInKWAg4oaSIHRoZVxuXHQgKiBzdHJpbmctbGl0ZXJhbCBwYXRoIHBsdXMgdGhlIHJlY2VpdmVyJ3Mgcm9vdCBpZGVudGlmaWVyIHdoZW4gdGhlcmUgaXNcblx0ICogb25lLiBPbmx5IGxpdGVyYWwgcGF0aHMgYXJlIHRyYWNrZWQ6IGEgY29tcHV0ZWQgcGF0aCBpcyBkYXRhIHRoZSBzdGF0aWNcblx0ICogd2Fsa2VyIGNhbm5vdCBmb2xsb3csIHNvIGl0IGlzIHNraXBwZWQgKHRoZSBhbmFseXplcidzIHVzYWdlIHBhc3Mgc3RpbGxcblx0ICogcmVjb3JkcyB0aGUgbG9va3VwIGNhbGwgaXRzZWxmKS5cblx0ICovXG5cdHByaXZhdGUgc3RhdGljIHVud3JhcExvb2t1cENhbGwgKGNhbGw6IHRzLkNhbGxFeHByZXNzaW9uKTogeyBwYXRoOiBzdHJpbmc7IHJlY2VpdmVyPzogc3RyaW5nIH0gfCB1bmRlZmluZWQge1xuXHRcdGNvbnN0IHsgZXhwcmVzc2lvbiB9ID0gY2FsbDtcblx0XHRjb25zdCBbIGZpcnN0QXJnLCBzZWNvbmRBcmcgXSA9IGNhbGwuYXJndW1lbnRzO1xuXHRcdGNvbnN0IGlzQ2FsbEZvcm0gPSB0cy5pc1Byb3BlcnR5QWNjZXNzRXhwcmVzc2lvbihleHByZXNzaW9uKSAmJlxuXHRcdFx0ZXhwcmVzc2lvbi5uYW1lLnRleHQgPT09ICdjYWxsJyAmJlxuXHRcdFx0dHMuaXNJZGVudGlmaWVyKGV4cHJlc3Npb24uZXhwcmVzc2lvbikgJiZcblx0XHRcdGV4cHJlc3Npb24uZXhwcmVzc2lvbi50ZXh0ID09PSAnbG9va3VwJztcblxuXHRcdGlmIChpc0NhbGxGb3JtKSB7XG5cdFx0XHRpZiAoZmlyc3RBcmcgJiYgdHMuaXNJZGVudGlmaWVyKGZpcnN0QXJnKSAmJiBzZWNvbmRBcmcgJiYgdHMuaXNTdHJpbmdMaXRlcmFsTGlrZShzZWNvbmRBcmcpKSB7XG5cdFx0XHRcdGNvbnN0IHJlc3VsdCA9IHsgcGF0aCA6IHNlY29uZEFyZy50ZXh0LCByZWNlaXZlciA6IGZpcnN0QXJnLnRleHQgfTtcblx0XHRcdFx0cmV0dXJuIHJlc3VsdDtcblx0XHRcdH1cblx0XHRcdHJldHVybiB1bmRlZmluZWQ7XG5cdFx0fVxuXG5cdFx0aWYgKHRzLmlzSWRlbnRpZmllcihleHByZXNzaW9uKSkge1xuXHRcdFx0aWYgKGV4cHJlc3Npb24udGV4dCAhPT0gJ2xvb2t1cCcpIHtcblx0XHRcdFx0cmV0dXJuIHVuZGVmaW5lZDtcblx0XHRcdH1cblx0XHRcdC8vIGxvb2t1cCgnQS5CJylcblx0XHRcdGlmIChmaXJzdEFyZyAmJiB0cy5pc1N0cmluZ0xpdGVyYWxMaWtlKGZpcnN0QXJnKSkge1xuXHRcdFx0XHRjb25zdCByZXN1bHQgPSB7IHBhdGggOiBmaXJzdEFyZy50ZXh0IH07XG5cdFx0XHRcdHJldHVybiByZXN1bHQ7XG5cdFx0XHR9XG5cdFx0XHRyZXR1cm4gdW5kZWZpbmVkO1xuXHRcdH1cblxuXHRcdGlmICh0cy5pc1Byb3BlcnR5QWNjZXNzRXhwcmVzc2lvbihleHByZXNzaW9uKSAmJiBleHByZXNzaW9uLm5hbWUudGV4dCA9PT0gJ2xvb2t1cCcpIHtcblx0XHRcdGlmICghZmlyc3RBcmcgfHwgIXRzLmlzU3RyaW5nTGl0ZXJhbExpa2UoZmlyc3RBcmcpKSB7XG5cdFx0XHRcdHJldHVybiB1bmRlZmluZWQ7XG5cdFx0XHR9XG5cdFx0XHRjb25zdCBjaGFpbiA9IExvY2FsU2NvcGVXYWxrZXIudW53cmFwUHJvcGVydHlBY2Nlc3MoZXhwcmVzc2lvbik7XG5cdFx0XHQvLyBjaGFpbiA8IDIgbWVhbnMgbm8gaWRlbnRpZmllciByZWNlaXZlciAoZS5nLiB0aGlzLmxvb2t1cCgnQS5CJykpXG5cdFx0XHRpZiAoY2hhaW4ubGVuZ3RoIDwgMikge1xuXHRcdFx0XHRjb25zdCBwYXRoT25seSA9IHsgcGF0aCA6IGZpcnN0QXJnLnRleHQgfTtcblx0XHRcdFx0cmV0dXJuIHBhdGhPbmx5O1xuXHRcdFx0fVxuXHRcdFx0Y29uc3QgWyByZWNlaXZlciBdID0gY2hhaW47XG5cdFx0XHRjb25zdCByZXN1bHQgPSB7IHBhdGggOiBmaXJzdEFyZy50ZXh0LCByZWNlaXZlciB9O1xuXHRcdFx0cmV0dXJuIHJlc3VsdDtcblx0XHR9XG5cblx0XHRyZXR1cm4gdW5kZWZpbmVkO1xuXHR9XG5cblx0LyoqXG5cdCAqIENoZWFwIGluaXRpYWxpemVyIGNsYXNzaWZpY2F0aW9uIGZvciBpbmZlcnJlZFR5cGUuIERlbGliZXJhdGVseSB0aW55OlxuXHQgKiBsaXRlcmFsIGtpbmRzIGFuZCBgbmV3IFhgIGNvbnN0cnVjdG9yIG5hbWVzOyBldmVyeXRoaW5nIGVsc2UgdW5kZWZpbmVkLlxuXHQgKi9cblx0cHJpdmF0ZSBzdGF0aWMgaW5mZXJJbml0aWFsaXplcktpbmQgKGluaXRpYWxpemVyOiB0cy5FeHByZXNzaW9uKTogc3RyaW5nIHwgdW5kZWZpbmVkIHtcblx0XHRpZiAodHMuaXNTdHJpbmdMaXRlcmFsTGlrZShpbml0aWFsaXplcikgfHwgdHMuaXNUZW1wbGF0ZUV4cHJlc3Npb24oaW5pdGlhbGl6ZXIpKSB7XG5cdFx0XHRyZXR1cm4gJ3N0cmluZyc7XG5cdFx0fVxuXHRcdGlmICh0cy5pc051bWVyaWNMaXRlcmFsKGluaXRpYWxpemVyKSkge1xuXHRcdFx0cmV0dXJuICdudW1iZXInO1xuXHRcdH1cblx0XHRpZiAoaW5pdGlhbGl6ZXIua2luZCA9PT0gdHMuU3ludGF4S2luZC5UcnVlS2V5d29yZCB8fCBpbml0aWFsaXplci5raW5kID09PSB0cy5TeW50YXhLaW5kLkZhbHNlS2V5d29yZCkge1xuXHRcdFx0cmV0dXJuICdib29sZWFuJztcblx0XHR9XG5cdFx0aWYgKHRzLmlzQXJyb3dGdW5jdGlvbihpbml0aWFsaXplcikgfHwgdHMuaXNGdW5jdGlvbkV4cHJlc3Npb24oaW5pdGlhbGl6ZXIpKSB7XG5cdFx0XHRyZXR1cm4gJ2Z1bmN0aW9uJztcblx0XHR9XG5cdFx0aWYgKHRzLmlzQXJyYXlMaXRlcmFsRXhwcmVzc2lvbihpbml0aWFsaXplcikpIHtcblx0XHRcdHJldHVybiAnQXJyYXk8dW5rbm93bj4nO1xuXHRcdH1cblx0XHRpZiAodHMuaXNOZXdFeHByZXNzaW9uKGluaXRpYWxpemVyKSAmJiB0cy5pc0lkZW50aWZpZXIoaW5pdGlhbGl6ZXIuZXhwcmVzc2lvbikpIHtcblx0XHRcdGNvbnN0IHJlc3VsdCA9IGluaXRpYWxpemVyLmV4cHJlc3Npb24udGV4dDtcblx0XHRcdHJldHVybiByZXN1bHQ7XG5cdFx0fVxuXHRcdHJldHVybiB1bmRlZmluZWQ7XG5cdH1cblxuXHQvKipcblx0ICogUmVhc3NpZ25tZW50IG9mIGEgbGV0L3Zhci9wYXJhbWV0ZXIgYmluZGluZzogYSBmbG93LXRlcm1pbmF0aW9uIHBvaW50XG5cdCAqIChkZWNpc2lvbiA2KS4gUmVjb3JkZWQgb24gdGhlIHZhcmlhYmxlIHNvIHRoZSBQaGFzZSAzIHdhbGtlciBzdG9wc1xuXHQgKiBmb2xsb3dpbmcgdGhhdCBiaW5kaW5nIHRoZXJlLlxuXHQgKi9cblx0cHJpdmF0ZSBjb2xsZWN0UmVhc3NpZ25tZW50IChcblx0XHRub2RlOiB0cy5Ob2RlLFxuXHRcdHNvdXJjZUZpbGU6IHRzLlNvdXJjZUZpbGUsXG5cdFx0c2NvcGVTdGFjazogc3RyaW5nW11cblx0KTogdm9pZCB7XG5cdFx0bGV0IHRhcmdldDogdHMuSWRlbnRpZmllciB8IHVuZGVmaW5lZDtcblx0XHRpZiAodHMuaXNCaW5hcnlFeHByZXNzaW9uKG5vZGUpICYmXG5cdFx0XHRBU1NJR05NRU5UX09QRVJBVE9SUy5oYXMobm9kZS5vcGVyYXRvclRva2VuLmtpbmQpICYmXG5cdFx0XHR0cy5pc0lkZW50aWZpZXIobm9kZS5sZWZ0KSkge1xuXHRcdFx0dGFyZ2V0ID0gbm9kZS5sZWZ0O1xuXHRcdH1cblx0XHRpZiAoKHRzLmlzUHJlZml4VW5hcnlFeHByZXNzaW9uKG5vZGUpIHx8IHRzLmlzUG9zdGZpeFVuYXJ5RXhwcmVzc2lvbihub2RlKSkgJiZcblx0XHRcdChub2RlLm9wZXJhdG9yID09PSB0cy5TeW50YXhLaW5kLlBsdXNQbHVzVG9rZW4gfHwgbm9kZS5vcGVyYXRvciA9PT0gdHMuU3ludGF4S2luZC5NaW51c01pbnVzVG9rZW4pICYmXG5cdFx0XHR0cy5pc0lkZW50aWZpZXIobm9kZS5vcGVyYW5kKSkge1xuXHRcdFx0dGFyZ2V0ID0gbm9kZS5vcGVyYW5kO1xuXHRcdH1cblx0XHRpZiAoIXRhcmdldCkge1xuXHRcdFx0cmV0dXJuO1xuXHRcdH1cblx0XHQvLyBOb3RlOiBhIGRlY2xhcmF0aW9uIGluaXRpYWxpemVyIChgbGV0IHggPSA1YCkgaXMgYSBWYXJpYWJsZURlY2xhcmF0aW9uLFxuXHRcdC8vIG5ldmVyIGEgQmluYXJ5RXhwcmVzc2lvbiwgc28gaXQgY2Fubm90IHJlYWNoIHRoaXMgcGF0aCBhcyBhIFwicmVhc3NpZ25tZW50XCJcblxuXHRcdGNvbnN0IHZhcmlhYmxlID0gdGhpcy5maW5kVmFyaWFibGUodGFyZ2V0LnRleHQsIHNjb3BlU3RhY2spO1xuXHRcdGlmICghdmFyaWFibGUpIHtcblx0XHRcdHJldHVybjtcblx0XHR9XG5cdFx0Y29uc3QgZmlsZVBhdGggPSBwYXRoLnJlc29sdmUoc291cmNlRmlsZS5maWxlTmFtZSk7XG5cdFx0Y29uc3QgeyBsaW5lLCBjaGFyYWN0ZXIgfSA9IHNvdXJjZUZpbGUuZ2V0TGluZUFuZENoYXJhY3Rlck9mUG9zaXRpb24odGFyZ2V0LmdldFN0YXJ0KHNvdXJjZUZpbGUpKTtcblx0XHR2YXJpYWJsZS5yZWFzc2lnbm1lbnRzLnB1c2goYCR7ZmlsZVBhdGh9OiR7bGluZSArIDF9OiR7Y2hhcmFjdGVyICsgMX1gKTtcblx0fVxuXG5cdC8qKlxuXHQgKiBGaW5kIGEgdmFyaWFibGUgYnkgbmFtZSB3YWxraW5nIHRoZSBzY29wZSBjaGFpbiBvdXR3YXJkLlxuXHQgKi9cblx0cHJpdmF0ZSBmaW5kVmFyaWFibGUgKG5hbWU6IHN0cmluZywgc2NvcGVTdGFjazogc3RyaW5nW10pOiBTY29wZVZhcmlhYmxlIHwgdW5kZWZpbmVkIHtcblx0XHRmb3IgKGxldCBpID0gc2NvcGVTdGFjay5sZW5ndGggLSAxOyBpID49IDA7IGktLSkge1xuXHRcdFx0Y29uc3QgdmFyaWFibGUgPSB0aGlzLnZhcmlhYmxlcy5nZXQoYCR7c2NvcGVTdGFja1sgaSBdfSMke25hbWV9YCk7XG5cdFx0XHRpZiAodmFyaWFibGUpIHtcblx0XHRcdFx0cmV0dXJuIHZhcmlhYmxlO1xuXHRcdFx0fVxuXHRcdH1cblx0XHRyZXR1cm4gdW5kZWZpbmVkO1xuXHR9XG5cblx0cHJpdmF0ZSByZXNvbHZlVmFyaWFibGVUeXBlUGF0aCAoZW50cnk6IFBlbmRpbmdWYXJpYWJsZSwgcmVzb2x2ZXI6IFNjb3BlVHlwZVJlc29sdmVyKTogc3RyaW5nIHwgdW5kZWZpbmVkIHtcblx0XHQvLyBgbmV3IFNvbWVUeXBlKC4uLilgIOKAlCBiYXJlIGNvbnN0cnVjdG9yIG5hbWVcblx0XHRpZiAoZW50cnkubmV3TmFtZSkge1xuXHRcdFx0Y29uc3QgcmVzb2x2ZWQgPSByZXNvbHZlci5yZXNvbHZlQnlOYW1lKGVudHJ5Lm5ld05hbWUpO1xuXHRcdFx0aWYgKHJlc29sdmVkKSB7XG5cdFx0XHRcdHJldHVybiByZXNvbHZlZDtcblx0XHRcdH1cblx0XHR9XG5cblx0XHQvLyBgbmV3IGluc3RhbmNlLlN1Yi5UeXBlKC4uLilgIOKAlCBjaGFpbiBvZmYgYSB0cmFja2VkIHZhcmlhYmxlJ3MgdHlwZVBhdGhcblx0XHRpZiAoZW50cnkubmV3Q2hhaW5Sb290ICYmIGVudHJ5Lm5ld0NoYWluUmVzdCAmJiBlbnRyeS5uZXdDaGFpblJlc3QubGVuZ3RoID4gMCkge1xuXHRcdFx0Zm9yIChjb25zdCBzY29wZUlkIG9mIGVudHJ5LnNjb3BlQ2hhaW4pIHtcblx0XHRcdFx0Y29uc3Qgcm9vdFZhcmlhYmxlID0gdGhpcy52YXJpYWJsZXMuZ2V0KGAke3Njb3BlSWR9IyR7ZW50cnkubmV3Q2hhaW5Sb290fWApO1xuXHRcdFx0XHRpZiAoIXJvb3RWYXJpYWJsZT8udHlwZVBhdGgpIHtcblx0XHRcdFx0XHRjb250aW51ZTtcblx0XHRcdFx0fVxuXHRcdFx0XHRjb25zdCBjYW5kaWRhdGUgPSBbIHJvb3RWYXJpYWJsZS50eXBlUGF0aCwgLi4uZW50cnkubmV3Q2hhaW5SZXN0IF0uam9pbignLicpO1xuXHRcdFx0XHRpZiAocmVzb2x2ZXIuaGFzUGF0aChjYW5kaWRhdGUpKSB7XG5cdFx0XHRcdFx0cmV0dXJuIGNhbmRpZGF0ZTtcblx0XHRcdFx0fVxuXHRcdFx0fVxuXHRcdH1cblxuXHRcdC8vIGBsb29rdXAoJ0EuQicpYCAvIGByZWNlaXZlci5sb29rdXAoJ0EuQicpYCBpbml0aWFsaXplcnNcblx0XHRpZiAoZW50cnkubG9va3VwUGF0aCkge1xuXHRcdFx0Ly8gUmVjZWl2ZXItcmVsYXRpdmUgZmlyc3Q6IGB1c2VyLmxvb2t1cCgnQWRtaW5FbnRpdHknKWAgcmVzb2x2ZXNcblx0XHRcdC8vIGFnYWluc3QgdGhlIHJlY2VpdmVyIHZhcmlhYmxlJ3MgdHlwZVBhdGggd2hlbiB0aGF0IHlpZWxkcyBhXG5cdFx0XHQvLyBrbm93biBwYXRoICh2YWx1ZS1zY29wZSB0aWVyIOKAlCBpbm5lcm1vc3QgYmluZGluZyB3aW5zKVxuXHRcdFx0aWYgKGVudHJ5Lmxvb2t1cFJlY2VpdmVyKSB7XG5cdFx0XHRcdGZvciAoY29uc3Qgc2NvcGVJZCBvZiBlbnRyeS5zY29wZUNoYWluKSB7XG5cdFx0XHRcdFx0Y29uc3QgcmVjZWl2ZXJWYXJpYWJsZSA9IHRoaXMudmFyaWFibGVzLmdldChgJHtzY29wZUlkfSMke2VudHJ5Lmxvb2t1cFJlY2VpdmVyfWApO1xuXHRcdFx0XHRcdGlmICghcmVjZWl2ZXJWYXJpYWJsZT8udHlwZVBhdGgpIHtcblx0XHRcdFx0XHRcdGNvbnRpbnVlO1xuXHRcdFx0XHRcdH1cblx0XHRcdFx0XHRjb25zdCBjYW5kaWRhdGUgPSBgJHtyZWNlaXZlclZhcmlhYmxlLnR5cGVQYXRofS4ke2VudHJ5Lmxvb2t1cFBhdGh9YDtcblx0XHRcdFx0XHRpZiAocmVzb2x2ZXIuaGFzUGF0aChjYW5kaWRhdGUpKSB7XG5cdFx0XHRcdFx0XHRyZXR1cm4gY2FuZGlkYXRlO1xuXHRcdFx0XHRcdH1cblx0XHRcdFx0fVxuXHRcdFx0fVxuXHRcdFx0Ly8gVGhlIGFuYWx5emVyJ3MgdGllciBsYXcgYWJvdmUgdmFsdWUgc2NvcGUgKGltcG9ydCBzY29wZSxcblx0XHRcdC8vIHNvdXJjZS1yZWxhdGl2ZSwgcm9vdCk6IGFuIGltcG9ydGVkIGBIb2xkZXIubG9va3VwKCdUb2tlbicpYFxuXHRcdFx0Ly8gb3IgYGxvb2t1cChBcHAsICdDcmF0ZScpYCByZXNvbHZlcyBleGFjdGx5IGFzIHRoZSB1c2FnZXMgcGFzc1xuXHRcdFx0Ly8gcmVzb2x2ZWQgaXQsIHNvIHNjb3Blcy5qc29uIGFncmVlcyB3aXRoIHRoZSBoYXJkLWZhaWwgdmVyZGljdHNcblx0XHRcdGlmIChyZXNvbHZlci5yZXNvbHZlTG9va3VwICYmIGVudHJ5Lmxvb2t1cENhbGwpIHtcblx0XHRcdFx0Y29uc3QgcmVzb2x2ZWQgPSByZXNvbHZlci5yZXNvbHZlTG9va3VwKGVudHJ5Lmxvb2t1cENhbGwpO1xuXHRcdFx0XHRpZiAocmVzb2x2ZWQgJiYgcmVzb2x2ZXIuaGFzUGF0aChyZXNvbHZlZCkpIHtcblx0XHRcdFx0XHRyZXR1cm4gcmVzb2x2ZWQ7XG5cdFx0XHRcdH1cblx0XHRcdH1cblx0XHRcdGlmIChyZXNvbHZlci5oYXNQYXRoKGVudHJ5Lmxvb2t1cFBhdGgpKSB7XG5cdFx0XHRcdHJldHVybiBlbnRyeS5sb29rdXBQYXRoO1xuXHRcdFx0fVxuXHRcdFx0Y29uc3QgYnlOYW1lID0gcmVzb2x2ZXIucmVzb2x2ZUJ5TmFtZShlbnRyeS5sb29rdXBQYXRoKTtcblx0XHRcdGlmIChieU5hbWUpIHtcblx0XHRcdFx0cmV0dXJuIGJ5TmFtZTtcblx0XHRcdH1cblx0XHR9XG5cblx0XHQvLyBUeXBlIGFubm90YXRpb246ICdVc2VyRW50aXR5X1VzZXJSZXNwb25zZScgKHRhY3RpY2EgdHlwZXMudHMgbmFtaW5nKVxuXHRcdC8vIOKGkiBkb3R0ZWQgcGF0aCwgb3IgYSBiYXJlIGtub3duIHR5cGUgbmFtZVxuXHRcdGlmIChlbnRyeS5hbm5vdGF0aW9uKSB7XG5cdFx0XHRjb25zdCBkb3R0ZWQgPSBlbnRyeS5hbm5vdGF0aW9uLnJlcGxhY2UoL18vZywgJy4nKTtcblx0XHRcdGlmIChkb3R0ZWQuaW5jbHVkZXMoJy4nKSAmJiByZXNvbHZlci5oYXNQYXRoKGRvdHRlZCkpIHtcblx0XHRcdFx0cmV0dXJuIGRvdHRlZDtcblx0XHRcdH1cblx0XHRcdGNvbnN0IGJ5TmFtZSA9IHJlc29sdmVyLnJlc29sdmVCeU5hbWUoZW50cnkuYW5ub3RhdGlvbik7XG5cdFx0XHRpZiAoYnlOYW1lKSB7XG5cdFx0XHRcdHJldHVybiBieU5hbWU7XG5cdFx0XHR9XG5cdFx0fVxuXG5cdFx0cmV0dXJuIHVuZGVmaW5lZDtcblx0fVxufVxuIl19