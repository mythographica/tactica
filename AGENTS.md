# AGENTS.md

Guidance for AI agents working in this repository. Keep responses tight, prefer code over prose.

## What tactica is (and isn't)

**Is:** a CLI tool + Node library that statically analyzes TypeScript/JavaScript source and generates type definitions plus navigation metadata for Mnemonica's dynamic types. Output lives in `.tactica/`.

**Isn't:** a TypeScript Language Service Plugin. There is no `create(info)` factory, nothing for `tsserver` to load. IDE features (Go to Definition, Find References, graph visualization) are provided by the **mnemographica** VS Code extension, which consumes tactica's `.tactica/*.json` output. If you find docs or tests that imply a plugin exists in this repo, they are stale — please correct them.

## Role in the ecosystem

```
┌───────────────────────────────────────┐
│   User code (TS/JS using mnemonica)   │
└────────────────┬──────────────────────┘
                 │ parsed by
                 ▼
┌───────────────────────────────────────┐
│            tactica (this repo)        │
│   CLI + library — code generator      │
└────────────────┬──────────────────────┘
                 │ writes to disk
                 ▼
┌───────────────────────────────────────┐
│   .tactica/  output (contract below)  │
└───┬─────────────────┬─────────────────┘
    │                 │
    │ imported by tsc │ read by mnemographica (VS Code extension)
    ▼                 ▼
typed mnemonica   Go to Def · Find Refs · Graph view
```

## Build / Test

```bash
npm run build              # rm -rf lib && tsc && chmod +x lib/cli.js
npm test                   # mocha + chai
npm run test:coverage      # nyc text + text-summary
npm run test:coverage:html # nyc html report
npm run watch              # tsc -w
npm run lint               # eslint --fix src
```

Local-vs-public dependency switching:

```bash
npm run use:public  # peer/dev/dep → 'latest' from npm
npm run use:local   # peer/dev/dep → file:../core, file:../typeomatica
```

`use:public` is the right state for any release work. `use:local` is for ecosystem-wide development.

## TypeScript dependency strategy

Tactica pins `typescript` as a regular **dependency** (6.x — the last classic-API line), not a peer dependency. TypeScript 7's npm package exposes only `lib/version.cjs` at the root; the real API moved to `typescript/unstable/*` (snapshot/handle/client paradigms, no `resolveModuleName`), so the analyzer cannot run on a host-provided TS7. Bundling 6.x keeps tactica working in any host project (TS5, TS6, or TS7) because 6.x and 7 are the same language. Corollary: user tsconfigs may carry options the bundled compiler marks deprecated (e.g. `baseUrl` → TS5101 under TS6). `loadProgram` in `src/cli.ts` force-sets `ignoreDeprecations: '6.0'` on the parsed config — analysis never emits user code, so deprecation errors are about the user's build pipeline, not analyzability. Regression pinned by `test/fixtures/cli-baseurl/`.

## Source layout

```
src/
├── index.ts                # public exports (analyzer, generator, writer, CLI, types)
├── types.ts                # all interface / type definitions
├── analyzer.ts             # AST analyzer for define()/decorate() + usage/EDS/flow collection
├── checker.ts              # Checker-light handler names, written types, Promise results, recursive type printing
├── module-graph.ts         # Module-scope walker: import/export bindings, resolution, cycles → modules.json
├── scopes.ts               # Local-scope walker: function/method/arrow scopes, variables, reassignments → scopes.json
├── creation-graph.ts       # Inside-out creation walker: instantiation anchors → caller chains → starters → instrumentation.json creationGraph
├── plugins.ts              # TacticaPlugin interface + mergeTacticaPlugins — framework instrumentation vocabulary
├── topologica-analyzer.ts  # AST analyzer for Topologica directory structures
├── graph.ts                # Trie-based TypeGraphImpl
├── generator.ts            # generates types.ts / registry.ts
├── writer.ts               # writes .tactica/* files
└── cli.ts                  # CLI entry point, parseArgs, run, watch, main
```

## Framework vocabulary is plugin-supplied

Tactica core is **framework-blind**: it ships no instrumentation vocabulary of its own. The analyzer's five detection channels (heritage interfaces, decorator sites, decorator-arg factory calls, provider tokens, middleware wiring) read a merged plugin vocabulary (`src/plugins.ts`); with no plugins loaded, `instrumentation.json` carries `points: []`. Framework adapter packages ship a plugin; projects enable it via a `.tactica.js` / `tactica.config.js` config file next to their tsconfig (`module.exports = { plugins: [ 'adapter-package/tactica' ] }` — string specifiers are required relative to the config file; inline objects also work). The CLI appends config plugins after programmatic `run({ plugins })` entries. Never hardcode framework identifier names into `src/` — they belong in adapter packages.

## Code style

- **Tabs** for indentation, size 4.
- **Space before `(`** in function declarations: `function foo ()`, not `function foo()`.
- TypeScript strict mode is on (`noUnusedLocals`, `noUnusedParameters`, `isolatedModules`).
- Prefer intermediate variables before return for debuggability:
  ```ts
  const result = this.service.doSomething();
  return result;
  ```

## The no-cast law

Tactica exists to eliminate manual casts. In any project whose types come
from `.tactica/`, **every `as` cast is a straightforward error** — the cast
says the registry doesn't know something it should, so the fix is upstream:
regenerate, correct the `define()` call, or extend the analyzer — never
silence the compiler. An agent that meets a type error in tactica-typed
code must FIRST refresh what tactica knows (regenerate, then re-read the
generated types — they may already say the thing the cast was faking) and
only then re-derive. A cast added to make an error go away is a bug planted.

Two sanctioned exceptions, both one-spot and commented, at container
boundaries: narrowing a deliberately-loose accessor return
(`getNode(id): object | undefined` → the concrete subtype at the call
site), and re-grounding `this` inside a model-definition class body that
cannot see its runtime-installed subtype constructor. They are boundaries,
not a pattern to imitate.

## Output contract (consumed by downstream tools)

Tactica writes to `--output` (default `.tactica/`). The contract below is what **mnemographica** and other consumers depend on. Do not break these field names or the file naming without coordinated changes in mnemographica.

**One run, one write:** the CLI opens a writer run (`begin()`), and `commit()` writes every file, or none when each matches the disk except its top-level `generatedAt`. Stamps across files therefore always come from one run. mnemographica's stale guard depends on that: an `eds.json`/`control.json` older than `definitions.json` is skipped, so never rewrite a subset of the files.

**Path form:** every file path in these JSON files — locations, scopeIds, filePaths, map keys, edge endpoints — is emitted **project-relative**, anchored at the tsconfig directory, so `.tactica` output is portable across machines and checkouts. Paths outside the project root stay absolute (they are genuinely machine-specific). Consumers resolve relative entries against the directory that holds `.tactica`; output from earlier tactica versions used absolute paths throughout, so consumers must accept both.

### `types.ts` (default mode)

```ts
import type { ProtoFlat, LookedUpConstructor, LookedUpInstance } from 'mnemonica';
import type { TypeRegistry } from './registry';

export type User = LookedUpInstance<TypeRegistry, 'User'>;      // derived

export type UserType = {                                        // extracted
    name: string;
    AdminType: LookedUpConstructor<TypeRegistry, 'UserType.AdminType', true>;
};

export type UserType_AdminType = ProtoFlat<UserType, {
    role: string;
    AdminType?: undefined;
}>;
```

- One `export type` per discovered type, named `<DottedPath>` with `.` → `_`.
- Derived types (exported default-collection builder values; see README "Derived and extracted types") are `LookedUpInstance<TypeRegistry, 'Path'>` aliases. Extracted types are written out, in core's shape.
- Extracted child constructor fields are `LookedUpConstructor<TypeRegistry, 'Path', true>`, so extracted and derived instances and constructors cross both ways.
- Nested types use `ProtoFlat<Parent, Self>` so overridden parent properties are excluded.
- Instance-type inheritance is transitive by construction: `ProtoFlat` keeps every non-overridden parent key, and each parent instance type is itself a `ProtoFlat` over its own parent — the ROOT's own constructor-arg fields are present on descendant instance types at any depth (F19 verdict: the law, not a gap; a stale `.tactica` is the usual cause when a root field looks missing).
- Each nested type emits its own constructor name, and its siblings', as optional `undefined`: at runtime they are `undefined` on the child, and the marker overrides the constructor field `ProtoFlat` would otherwise inherit from the parent.
- Checker-light reading (`src/checker.ts`) asks the checker for written types and named handlers, never for a whole `define()` call. An inline handler's inferred return type is read only when it returns a value with no `async` and no written return type; writing `async` or an explicit return type avoids that inference and is faster. Names require an exact string literal outside closed computed-key loops; parent symbols are followed to their exact defining call node (default exports, re-exports, namespaces, object properties, and `typeof` parameters), direct chains use call identity, and const aliases/destructured properties are followed with cycle guards. Symbol lookup precedes names, so shadowed locals and duplicate child keys are correct. Object properties are followed only for const owners without reassignment; `let` aliases and cyclic consts are never parents. Unknown parents are skipped by a named warning. Generic constraints survive while unbounded/defaulted parameters become `unknown`; only a signature's own type parameters keep their names. Own-generic signatures use written text; other signatures use the checker's concrete instantiated type, with `this` preserved. Unwritten parameters become `unknown`/`unknown[]` only for inline function handlers; named functions/classes and field methods keep declared/default-inferred types, field-function `any` stays `any`, and methods appear exactly once. Exported field types are imported only when resolvable from the output folder (package-root re-exports, package subpaths and scoped `@types` included). Interfaces and aliases copy written text once per declaration with local names rewritten, leaving formulas unevaluated; classes use checker-produced interfaces, and merged interfaces are all emitted. Finite fields are never capped; only actual endless growth writes `unknown` plus a type/field warning. ESM relative imports carry `.js`/`.mjs`/`.cjs`; generated types stay bare in output and definitions. An `any` handler's arguments are `unknown[]`.
- An annotated `this` is the instance type (`this: any` gives `any`); assignments beyond it add nothing. Handlers without a `this` annotation, and handlers whose `this` is a generated `.tactica` type or names the define's own graph type, are typed from their bodies.
- Async function/arrow handlers (`async function`, async arrow — detected syntactically by the async modifier, stored as `TypeNode.isAsync`): the registry entry is `AsyncRegistryEntry<X, …>`, so construction is typed `Promise<X>`; the instance type itself is never wrapped. A class constructor returning a Promise is rejected by TypeScript itself (TS2409), so async classes stay Promise-free.
- Looped defines (computed names over a closed const-object key set) are metadata only: no `types.ts` or `registry.ts` entries.
- Source: `TypesGenerator.generateTypesFile()` → `TypesWriter.writeTypesFile()`.

### `registry.ts` (default mode)

```ts
import type { App } from '../src/app';
type FromBuilder = RegistryOf<typeof App>;

import type { UserType, UserType_AdminType } from './types';

declare module 'mnemonica' {
    interface TypeRegistry extends FromBuilder {
        'UserType': RegistryEntry<UserType, 'UserType', object, [data: { name: string }]>;
        'UserType.AdminType': RegistryEntry<UserType_AdminType, 'UserType.AdminType', UserType, [data: { role: string }]>;
    }
}

import type { RegistryEntry, RegistryOf, TypeRegistry } from 'mnemonica';
export type { TypeRegistry };
```

- Module augmentation of `mnemonica.TypeRegistry`.
- `FromBuilder` is the intersection of `RegistryOf<typeof X>` over the exported default-collection builder values. A value on a free chain (`isFreeChainHop`: any direct free `define`/`lazy`, every `.call` hop, a free `lookup` chain, or a subtype of a free-chain type) is never a builder value: core types `.call` with the global `TypeRegistry` whatever `this` is, so it is extracted. Values extracted for self-reference, and values whose chain passes through them, are not in it.
- Keys are full dotted paths (`'A.B.C'`); extracted values are core's `RegistryEntry<Instance, 'Path', ParentInstance, [args]>` (`AsyncRegistryEntry` for async handlers; roots have `object` as parent).
- `RegistryOf`, `RegistryEntry` and `AsyncRegistryEntry` are imported only when used, so an empty registry imports none of them (`noUnusedLocals`).
- Source: `TypesGenerator.generateTypeRegistry()` → `TypesWriter.writeTo('registry.ts', …)`.

### `index.ts` (default mode)

```ts
export * from './types';
export * from './registry';
```

In ESM mode (`--esm`) the imports gain `.js` extensions.

### `hierarchy.json` (always)

```json
{
    "version": "1.0",
    "generatedAt": "2026-05-22T…",
    "roots": [
        {
            "name": "UserType",
            "fullPath": "UserType",
            "location": "src/users.ts:10:7",
            "children": [
                {
                    "name": "AdminType",
                    "fullPath": "UserType.AdminType",
                    "location": "src/users.ts:20:7",
                    "children": []
                }
            ]
        }
    ]
}
```

- Structured Trie representation of the type graph. Each node carries the same `name`, `fullPath`, and `location` data as `definitions.json`, but organized as parent/children.
- Custom-collection roots carry the `collectionId::` prefix on `fullPath` (`collection_1::Vehicle`); nested fullPaths inherit it from the parent (`collection_1::Vehicle.Axle`). The `name` field always stays unprefixed.
- **Consumed by:** downstream graph visualizations and by agents that need to understand the mnemonica hierarchy without parsing ASCII art.
- Source: `TypeGraphImpl.toHierarchy()` → `TypesWriter.writeHierarchyFile()`.

### `hierarchy.txt` (always)

ASCII tree rendering of the same Trie that `cli.ts` prints under `--verbose`. Saved to disk so it can be read, diffed, or committed independently of terminal output. Display-only: siblings are sorted by fullPath at render time (code-unit order — default-collection roots land before `collection_N::`-prefixed ones); the graph and `hierarchy.json` keep discovery order.

### `collections.json` (always)

```json
{
    "version": "1.2",
    "generatedAt": "2026-09-22T…",
    "collections": [
        { "id": null, "name": "defaultTypes", "location": null, "language": "typescript" },
        { "id": "collection_1", "name": "Fleet", "location": "src/collections.ts:5:7", "language": "typescript" }
    ]
}
```

Format 1.2: `version` is **required** and is `"1.2"` in all seven
contract files (`hierarchy`, `definitions`, `collections`, `usages`,
`flow`, `eds`, `control`); the schemas accept nothing else — an older
`.tactica/` is regenerated, not read. `modules`/`scopes` keep their own
versioning. `language` is required (`"typescript"` on every entry tactica
writes). The registry interface is NOT part of the manifest — it is a
TypeScript-only concern; the registry-prefixed aliases in
`types.ts`/`registry.ts` come from the in-memory
`TypeNode.registryInterfaceName`. The schemas themselves ship in
`@mnemonica/lethe` (`tactica/*.schema.json`) and tactica's output is
validated against them in `test/lethe-validation.test.ts`.

The collection manifest: one entry per minted collection, in minting order. `name` is the variable holding the `createTypesCollection()` result; `location` its call site. The **default-collection entry comes first whenever default-collection types exist** — it has no call site, so `id`/`location` stay `null` (unprefixed fullPaths are its identity). The `id` is the join key for the `collectionId::` prefix on the graph outputs (hierarchy/definitions/usages/flow/eds/control). Source: `MnemonicaAnalyzer.getCollectionsManifest()` → `TypesWriter.writeCollectionsFile()`.

### `definitions.json` (always)

```json
{
    "version": "1.0",
    "generatedAt": "2026-05-22T…",
    "definitions": {
        "UserType": {
            "name": "UserType",
            "location": "src/users.ts:10:7",
            "kind": "define",
            "parent": null,
            "strictChain": true,
            "blockErrors": false
        },
        "UserType.AdminType": { … }
    }
}
```

- `kind` is `"define" | "decorate"`.
- `location` is `<file>:<1-based-line>:<1-based-column>`.
- `parent` is the parent's full path or `null` for root types.
- Custom-collection types key the map with the `collectionId::` prefix (`collection_1::Vehicle.Axle`), and `parent` carries the prefixed path.
- `fields` (always present when the CLI writes the file): the type's own fields in declaration order, `{ name, type, optional }` — from `TypeNode.properties`, the same source `types.ts` renders. An empty array means the type has no fields.
- `args` (present when the constructor parameters were extracted): the constructor's parameters in declaration order, `{ name, type, optional?, kind? }` — from `TypeNode.constructorParams`. The `this` receiver is never listed; a rest parameter carries `kind: "rest"` and no `optional`. Absent means not recorded; an empty array means the constructor takes none.
- **Consumed by:** `mnemographica/src/providers/definitionProvider.ts` (Go to Definition), `mnemographica/src/models/Registry.ts` (registry view).

### `usages.json` (always)

```json
{
    "version": "1.0",
    "generatedAt": "2026-05-22T…",
    "usages": {
        "UserType": [
            { "location": "src/main.ts:3:7", "kind": "instantiation", "code": "new UserType({…})" },
            { "location": "src/main.ts:5:9", "kind": "propertyAccess", "code": "user.AdminType" }
        ]
    }
}
```

- `kind` is one of `'instantiation' | 'typeAnnotation' | 'propertyAccess' | 'lookup' | 'reference'`. `instantiation` includes construction-shape calls beyond `new` — chain tips (`new R().A()`), bare subtype calls on a known receiver (`instance.Sub()`), mnemonica `call`/`apply(entity, Ctor, …)`, plugin decorator-arg factories flagged `instantiation: true` (`@Body(mvp.forType(Entity, Dto))` — the target argument is the constructed type), and `fork`/`clone`/`merge` sites (owner decision 2026-09: fork re-runs construction) — all byte-indistinguishable from `new` until the deferred mechanism-kind revision; `constructorText` carries the callee/Ctor expression text to keep sites readable.
- Attribution (`resolveUsageTypePaths`): a `receiver.Sub` site is recorded for the exact path, else the receiver's value binding, else the generated types the receiver's declared type names (parameter or annotated variable; aliases, unions, intersections, interface `extends`, across files, import renames read back — one record per owner), else every namesake `*.Sub`. Never the first namesake only: a type left without usages reads downstream as never constructed. One record per site: a `new` callee, a chain tip or a bare subtype call is not also a `propertyAccess`.
- Keys are fullPaths — custom-collection types keep their `collectionId::` prefix here, and in `flow.json` and `eds.json` as well.
- `holderScopeId` (optional, additive) is the innermost local scope holding the usage — the scopeId from `scopes.json` (module scope = file path; function scopes = file:line:col). Present for every usage inside a tracked file.
- `constructorText` (optional, additive; instantiations only) is the constructor expression text actually used (`'Thing'`, `'user.AdminEntity'`, a lookup alias name) — feeds the creation graph's anchors.
- **Consumed by:** `mnemographica/src/providers/referenceProvider.ts` (Find All References).

### `flow.json` (always)

Native-instance flow patterns (property reads/writes, method calls, destructures, returns, spreads, reassignments, instantiations, conditional and element access). Same shape as `usages.json` but keyed by `FlowKind`.

### `eds.json` (when EDS enabled)

```json
{
    "version": "1.0",
    "generatedAt": "2026-05-22T…",
    "eds": {
        "UserEntity": [
            { "location": "src/queue.ts:45:12", "kind": "wrap", "code": "wrap(process)", "targetType": "UserEntity" }
        ]
    }
}
```

`kind ∈ 'wrap' | 'contextConsume' | 'hookAttach'`. Auto-enabled when `@mnemonica/dive` is in `package.json` dependencies; `--eds` / `--no-eds` override.

`wrap` entries also carry the wrappers-graph join fields (all optional, additive): `label` (the string-literal label arg), `callbackScopeId` (the wrapped callback's own scopeId — the preferred creation-graph join), `instanceArg` (the instance/context identifier text), `scopeId` (the scope holding the wrap call site — fallback join), `wrapsTypePath` (the instance argument's mnemonica fullPath, resolved through the scope-variable chain — innermost binding wins, untyped shadowing stays untyped), `via` (the enclosing wrap site's location for textually nested wraps and function-valued returns — the generation chain), and `fn` (the wrap-family function name — `wrap`/`wrapConstructorArg`/`upgradeConstructorArg`/`wrapInstanceMethods`; return-chain entries are `fn: 'wrap'` — joins the call site to dive's engine knot in graph consumers). `scope` attribution is lexical first (owning `define()`/`lazy()` handler or decorated class); wrap sites outside any handler are attributed through the instance/context argument (tracked assignment, else the enclosing parameter's type annotation through the graph law, else a `let`/`var`/`const` declaration with an EXPLICIT type annotation — declaration-site typing only, no flow analysis: the annotation may be the type name (`FlowUpdate`) or the GENERATED nested-type alias (`FlowRun_SomeStep`, underscore→dotted naming law); an UNANNOTATED let still buckets `unknown`), and the wrap CALLEE identifier follows a `let`/`var` binding to its first statically-visible in-scope assignment — the catch-guard pattern (`let fn; try { fn = new T(…) } catch { return } wrap(fn, …)`) attributes as `T`, while closure-only assignments and never-assigned bindings stay `unknown` (function/class boundaries are not crossed). Tier order for BOTH wrap arguments is one discipline — assignment evidence (a tracked binding or a resolvable in-scope assignment) beats an explicit annotation claim (`let fn: T`, or a wrapper arriving as an annotated parameter), which beats `unknown`; an annotation pins the type only when the assignment is not resolvable (e.g. a userland call return) — a direct `new`/`call`-shaped callee resolves through the same tiers. Nested sites inherit the causing site's scope down the `via` chain — only attributable-to-nothing sites stay under `unknown`. `scopeId`/`wrapsTypePath` are a CLI post-pass (`attachWrapJoinData` in `src/cli.ts`); the rest come from the analyzer's wrap branch.

### `instrumentation.json` (always)

```json
{
    "version": 2,
    "generatedAt": "2026-09-04T…",
    "points": [
        {
            "kind": "pipe",
            "className": "ValidationPipe",
            "location": "src/user.controller.ts:49:2",
            "code": "@UsePipes(new ValidationPipe({ transform: true }))",
            "scope": "method:UserController.createUser",
            "targets": ["UserController"]
        }
    ],
    "creationGraph": {
        "nodes": [
            {
                "scopeId": "src/main.ts",
                "name": "src/main.ts",
                "kind": "module",
                "filePath": "src/main.ts",
                "location": "src/main.ts:1:1",
                "starter": true
            }
        ],
        "edges": [
            { "caller": "src/main.ts", "callee": "src/user.service.ts:26:2" }
        ],
        "anchors": [
            {
                "location": "src/user.service.ts:29:24",
                "holderScopeId": "src/user.service.ts:26:2",
                "typePath": "UserEntity.UserResponse",
                "constructorText": "user.UserResponse",
                "variable": "userResponse"
            }
        ]
    }
}
```

- **Points (v1 contract, unchanged):** framework lifecycle crossroads detected syntactically, driven by the merged plugin vocabulary: heritage (`implements` a plugin-listed interface), decorator sites (plugin-listed decorators on classes, methods, and method parameters — parameter sites take the enclosing `method:Class.method` scope — incl. `new X(...)` args and plugin-listed factory calls in decorator args, `@UsePipes(mvp.forType(Dto))` / `@Body(mvp.forType(Entity, Dto))` via `decoratorArgFactories: { forType: { kind, targetArg?, instantiation? } }`, target class at `targetArg`, default 0; `instantiation: true` additionally records the call as the target type's `instantiation` usage), provider-token object literals (`{ provide: TOKEN, useClass: X }`, scope `global`), and `consumer.apply(Mw).forRoutes(...)` inside `configure()` (scope `module`; requires a plugin with `middlewareWiring: true`). No plugins → `points: []`.
- `scope` ∈ `'global' | 'module' | 'controller:<Name>' | 'method:<Class>.<method>'`; a bare heritage declaration carries scope `'module'` (attachment statically unknown).
- Points referencing a class declared in the analyzed project resolve `location`/`code` to the class declaration; external classes keep the registration site. Deduped by `(kind, className, location, scope)` with `targets` merged — heritage + decorator for the same class yields separate entries per scope (documented on `InstrumentationPoint` in `src/types.ts`).
- **`creationGraph` (v2, always present from the CLI):** the inside-out walk — anchors are the `instantiation` usages (each pinned to its `holderScopeId`), edges point `caller → callee` (callee closer to the creation site), nodes with no discovered callers are `starter: true`. Module-scope creations are `rooted: true` anchors (labeled, not policed). Module scopes end the invocation walk, but a terminal module gains its IMPORTERS as callers (the exports-and-usage bridge): entry modules hand classes to frameworks as values — a bootstrap call receiving the root module — which no call-walk can see, so the import relation connects them to the center instead. `constructorText` records the constructor expression actually used (decision 1: `strictChain: false` permits non-linear construction); `variable`/`terminatedAt` come from the same-line variable heuristic, `terminatedAt` being the first reassignment site (decision 6 flow termination). Deliberate approximations: namespace imports count any alias reference; method holders bind to their class name; any non-declaration identifier counts as a reference; export wiring alone creates no edge.
- **Consumed by:** mnemographica's creation graph layer — holder scopes render as diamond knots tangent to their created type's sphere (the v1-points diamond rendering was reverted; diamonds carry creation semantics now). `loadInstrumentation()` ignores `version` and unknown top-level keys, so v2 is backward compatible.
- Source: points from `MnemonicaAnalyzer.getInstrumentationPoints()`, creation graph from `CreationGraphBuilder` (`src/creation-graph.ts`) → `TypesWriter.writeInstrumentationFile(points, creationGraph)`.

### `control.json` (always)

```json
{
    "version": "1.2",
    "generatedAt": "2026-10-10T…",
    "callers": { "nodes": [ … ], "edges": [ … ], "anchors": [ … ] },
    "points": [ … ]
}
```

The lethe cross-language rendering of the instrumentation data: `callers` is exactly the creation graph `instrumentation.json` v2 carries under `creationGraph`, `points` exactly the same instrumentation points — only the envelope differs, so the lethe contract can consume control flow without the mnemographica-shaped v2 wrapper. `instrumentation.json` itself stays unchanged (mnemographica reads it). Source: `TypesWriter.writeControlFile(points, creationGraph)`, wired in the CLI right after `writeInstrumentationFile`.

### `modules.json` (always)

```json
{
    "version": "1.0",
    "generatedAt": "2026-09-03T…",
    "modules": {
        "src/fake-queue.ts": {
            "filePath": "src/fake-queue.ts",
            "definedTypes": [],
            "exportedBindings": [
                { "name": "consumeMessage", "kind": "function", "sourceModule": "src/fake-queue.ts", "isReExport": false }
            ],
            "importedBindings": [
                { "name": "Thing", "kind": "class", "sourceModule": "src/defs.ts", "importKind": "named", "isReExport": false }
            ],
            "dependencies": ["src/defs.ts"],
            "unresolvedSpecifiers": []
        }
    },
    "edges": [
        { "typePath": "Thing", "definitionModule": "src/defs.ts", "usageModule": "src/consumer.ts", "usageLocation": "src/consumer.ts:1:10" }
    ],
    "cycles": [["src/a.ts", "src/b.ts"]]
}
```

- Module-scope graph: every module's **generic** import/export wiring — functions, classes, consts, types — not only mnemonica types. Function bindings (`kind: "function"`) are the holder-function wiring the inside-out walker follows.
- `definedTypes` holds the mnemonica type fullPaths defined in that module; `edges` records cross-module usages of those types (import binding chased through re-export barrels to the origin module).
- `sourceModule` on imports is resolved via `ts.resolveModuleName` with the program's compilerOptions (tsconfig `paths`, extensionless imports, index files) — module resolution only, not a checker query.
- **Node.js builtins are skipped entirely** (both `'path'` and `'node:path'` forms, matched against `node:module`'s `builtinModules`): no bindings, no dependencies, no edges — they appear only in the module's `builtinSpecifiers: string[]` honesty list.
- **External packages** (specifiers resolved with `isExternalLibraryImport`, i.e. node_modules) keep their resolved `.d.ts` path in `sourceModule` and are marked `external: true` on the binding; they never enter `dependencies` (project-internal only) and are never walked. Genuinely unresolvable specifiers stay raw in `sourceModule` and are listed in `unresolvedSpecifiers`.
- `cycles` records circular import chains as data — never an error (mnemonica `strictChain: false` permits non-linear construction; the walker must not assume a linear Trie). Unused-export detection is internal only — nothing about it is emitted (linter territory).
- Source: `ModuleGraphBuilder` (`src/module-graph.ts`; `addFile()` during the CLI definitions pass, `build(definedTypesByFile)` after) → `TypesWriter.writeModulesFile()`.

### `scopes.json` (always)

```json
{
    "version": "1.0",
    "generatedAt": "2026-09-03T…",
    "scopes": {
        "src/fake-queue.ts": {
            "scopeId": "src/fake-queue.ts",
            "name": "src/fake-queue.ts",
            "kind": "module",
            "filePath": "src/fake-queue.ts",
            "location": "src/fake-queue.ts:1:1"
        },
        "src/fake-queue.ts:30:1": {
            "scopeId": "src/fake-queue.ts:30:1",
            "name": "consumeMessage",
            "kind": "function",
            "parentScopeId": "src/fake-queue.ts",
            "filePath": "src/fake-queue.ts",
            "location": "src/fake-queue.ts:30:1"
        }
    },
    "variables": [
        {
            "name": "early",
            "scopeId": "src/fake-queue.ts:30:1",
            "typePath": "UserEntity",
            "inferredType": "UserEntity",
            "declaration": "src/fake-queue.ts:32:8",
            "isParameter": false,
            "isMutable": false,
            "reassignments": []
        }
    ]
}
```

- Local-scope graph: **function/method/arrow scopes ONLY — no block scopes** (decision: block-level granularity rejected after the module PoC showed function-granular holders suffice). One synthetic `kind: "module"` scope per file roots the tree, so module-level instance creations are labeled as rooted instances instead of disappearing.
- Scope labeling: functions by name, methods as `Class.method`, arrows/function-expressions take the variable or property they are bound to, anonymous holders are labeled `file:line`.
- Variables carry `isParameter`, `isMutable` (`const` = false; `let`/`var` and parameters = true — parameters are reassignable; `this` parameters of mnemonica handlers are recorded as immutable), and `reassignments`: every reassignment site of the binding. A reassignment is a **flow-termination point** — the inside-out walker stops following that binding there. Property writes (`x.prop = …`) are not reassignments; only rebindings (all assignment operators plus `++`/`--`).
- `typePath` is the mnemonica fullPath when statically knowable: `new KnownType(…)`, `new instance.Sub.Type(…)` chained through a tracked variable's typePath, an underscore annotation (`UserEntity_UserResponse` → dotted), or a `lookup('Path')` initializer (literal paths only). Lookup initializers run the same tier law as the analyzer: the scope chain's receiver binding first (value scope, innermost wins), then the resolver's delegate — `src/cli.ts` wires it to `MnemonicaAnalyzer.resolveLookupCallPath()`, so import-anchored and chain-relative lookups (`Holder.lookup('Token')` with an imported `Holder`) land the same fullPath the usages pass resolved; only graph-known results are accepted, and ambiguous names resolve to nothing rather than guessing.
- Implementation detail: program source files can be unbound (no `node.parent`); the walker never relies on parent pointers (declaration-list flags and a bound-name map instead).
- Source: `LocalScopeWalker` (`src/scopes.ts`; `addFile()` per file, `build(resolver)` once definitions are known) → `TypesWriter.writeScopesFile()`. `LocalScopeWalker.attachHolderScopeIds(usages, walker)` decorates usages before `usages.json` is written.

## Key classes (quick reference)

### `MnemonicaAnalyzer`

Parses TS/JS source via the TS compiler API; populates a `TypeGraphImpl` and four usage maps.

- `analyzeFile(sourceFile)` — analyze one `ts.SourceFile`.
- `analyzeSource(code, fileName?)` — analyze a string of source code.
- `resetUsages()` — clear usage/EDS/flow maps before the second pass (the CLI runs definitions first, then usages).
- `addTopologicaType(fullPath, node)` — inject a topologica-discovered type into the graph + definitions.
- Getters: `getGraph`, `getDefinitions`, `getUsages`, `getEDSUsages`, `getFlowUsages`, `getInstrumentationPoints`, `getResolutionErrors` (fatal duplicate/ambiguous graph references, unresolved literal `lookup()` paths, and ambiguous plain-TS references per the hard-fail law).

JavaScript files work when `allowJs: true` is in the user's `tsconfig.json`. The same AST visitors run on JS — type inference is naturally weaker without annotations.

### `TopologicaAnalyzer`

Scans a directory tree where each subdirectory represents a type and `index.ts` / `index.js` / `index.mjs` exports a handler function. Extracts properties from `this.x = …` assignments and `Object.assign(this, …)` patterns, with a small literal-type inference table.

- `analyzeDirectory(path)` → `{ types: Map<string, TypeNode>, errors: string[] }`.
- `getGraph()`, `getErrors()`.

### `TypeGraphImpl`

Trie-based hierarchy. `roots` (top-level) and `allTypes` (by full dotted path). Helpers: `addRoot`, `addChild`, `findType`, `findTypeByName`, `getAllTypes`, `clear`, `*bfs()`, `*dfs()`, and the static `createNode(name, parent, sourceFile, line, column)` factory.

### `TypesGenerator`

- `generateTypesFile()` → `types.ts` content.
- `generateTypeRegistry()` → `registry.ts` content.
- `generateSingleType(node)` → one type's text.
- Constructor takes `(graph, esm = false)`; `esm: true` appends `.js` to relative imports.

### `TypesWriter`

Thin filesystem wrapper. One method per output file:

- `writeTypesFile`, `writeDefinitionsFile`, `writeUsagesFile`, `writeEDSFile`, `writeFlowFile`, `writeInstrumentationFile`, `writeControlFile`, `writeModulesFile`, `writeScopesFile`, `writeHierarchyFile`, `writeTo(filename, content)`.
- `write(generated)` is a legacy alias for `writeTypesFile`.
- `clean()` empties the output directory; `getOutputDir()` returns the configured path.

### `CreationGraphBuilder`

Inside-out creation walker (instrumentation walker plan, Phase 3).

- Constructor: `(moduleGraph, scopeAnalysis, scopeWalker, sourceFilesByPath)` — the BUILT module graph, the BUILT scope analysis, the walker (for `findHolderScopeId`), and program source files keyed by `path.resolve(fileName)`.
- `build(usages)` → `CreationGraph` (nodes / edges / anchors; empty arrays when nothing instantiates a tracked type). Expects `holderScopeId` already attached (`LocalScopeWalker.attachHolderScopeIds`).
- Caller search is parent-pointer-free (program files can be unbound): identifier references are bucketed per file with a NODE skip-set for import/export specifiers, declaration names, property-access `.name`, and property-assignment keys. Shorthand properties count as references.
- Cross-file chase mirrors `ModuleGraphBuilder.resolveOrigin` (barrels, `export *`, aliases), run over the built graph.

## CLI options

```
-w, --watch                 Watch mode
-p, --project <path>        Path to tsconfig.json (default: nearest ancestor)
-o, --output <dir>          Output directory (default: .tactica)
-i, --include <patterns>    Comma-separated include patterns
-e, --exclude <patterns>    Comma-separated exclude patterns
-t, --topologica <dirs>     Comma-separated Topologica directories
    --esm                   Append .js to relative imports (NodeNext ESM)
    --eds                   Force-enable EDS tracking
    --no-eds                Force-disable EDS tracking
-v, --verbose               Verbose logging
-h, --help                  Show help
```

**Output behavior:** writes `types.ts` + `registry.ts` + `index.ts` (always + `definitions.json`, `usages.json`, `flow.json`, `instrumentation.json`, `control.json`, `modules.json`, `scopes.json`, `hierarchy.json`, `hierarchy.txt`, `collections.json`; optional `eds.json`).

**Exclusion behavior:** the project-conventional `.tactica/` directory (next to the tsconfig) is ALWAYS excluded from analysis, even when `--output` points elsewhere — generated files are never project source. When `--output` is used, that output directory is excluded too. No env variable; the flag is enough.

**Analyzer errors are warnings, not failures:** they print once each as `tactica: <file>:<line>:<column> <message>` on stderr (never `--verbose`-gated, deduped across the definitions/usages passes), the offending call is skipped, and the exit code stays 0. Only the graph identity law (resolution failures) aborts the run.

## Testing

Mocha + chai, files in `test/**/*.test.ts`. `tsconfig.test.json` extends the main tsconfig but disables `noUnusedLocals/noUnusedParameters` and sets `noEmit`.

**Hard rule:** never use `node -e`. Write a real test file in `test/` and run with `npm test` or `node /tmp/foo.js`. `node -e` blocks waiting for stdin in automation.

After changing analyzer behavior:

1. Run `npm test` and `npm run test:coverage`.
2. Re-read the "What Gets Analyzed" / "Property Type Inference" sections of `README.md`.
3. If new capabilities or new limitations exist, update both README and this file in the same commit.

## Supported patterns (the analyzer recognizes these)

- `define('TypeName', handler)` — root or nested via `Parent.define(…)` or chained `define(…).define(…)`. A const holding a multi-hop initializer binds the LAST hop (`const Branch = Root.define('A', …).define('B', …)` → `Branch` denotes `Root.A.B` — define() returns the defined type's constructor), so children land where the runtime nests them.
- **Self-referencing root ctor annotation (recommended call-site pattern):** the handler's `this` may be annotated with the generated instance alias, commonly an intersection (`type TWidgetInstance = TWidgetArgs & TGeneratedRootInstance`, imported from the generated types file). The annotation is ergonomic-only — never emitted (no circularity), members never expanded — so the root's fields must be carried by the constructor body (`Object.assign(this, args)` or explicit assignments); a root-level child then sees them through the ProtoFlat chain (F21). Gives zero-cast assignability of `new (lookup('Widget'))(args)` to the instance type.
- `lazy('TypeName', getter)` — all named forms: free `lazy('Name', getter)`, method `Type.lazy('Name', getter)`, chained `define('A').lazy('B', getter)`, and `lazy.call(this, 'Name', getter)`. The name is required (the runtime throws `TYPENAME_MUST_BE_A_STRING` without it), so the unnamed forms (`lazy(getter)`, `Type.lazy(getter)`, `lazy.call(this, getter)`) are reported as analyzer errors naming the call site, and no type is generated for them. The getter is followed and the returned constructor is analyzed like a direct `define()` handler (properties and constructor parameters extracted).
- Builder pattern on the imported `mnemonica` module object: `mnemonica.define('A').define('B')`, `const App = mnemonica; App.define('C')`, `App.lookup('A').define('D')`. Module object aliases from imports (`import { mnemonica as m }`, `import * as mnemonica`, default import) and variable aliases are tracked.
- `.call` APIs: `define.call(this, 'TypeName', handler)`, `lazy.call(this, 'TypeName', getter)` and `lookup.call(this, 'TypeName')`, where `this` is a module object, custom collection, or type variable.
- Exported builder values on the default collection are **derived**: their types come from the value through `RegistryOf<typeof X>`, not from extraction. Free-chain values — every direct free `define`/`lazy`, every `.call` result, free `lookup` chains (also reached as `ns.define`/`ns.lookup` on a namespace or default import, which is the module: only `ns.mnemonica` is the builder object), and every subtype defined on a free-chain type, exported or not — are **extracted**: core types `.call` with the global `TypeRegistry` whatever `this` is, so deriving any of these makes `TypeRegistry` its own base (TS2456/TS2310). A `this` annotated with an intersection alias carries every member's fields (inline literals, named aliases resolved import-aware, parentheses; an unresolved member adds nothing). Every export form is followed (direct, re-export, aliased, later `export { X }`, default). A handler that uses a generated `.tactica` type anywhere in its signature is extracted instead (self-reference, decided syntactically), and so is every exported value whose chain passes through it. An import is generated when its specifier resolves (with the project's compilerOptions, tsconfig `paths` included, as if the output existed) into the output directory or the conventional `.tactica`; type aliases, interfaces and `extends` clauses on the way are followed across files. Exclusion is sticky across the two passes: a pass-1 candidate stays excluded once pass 2 finds the self-reference.
- Looped defines with computed names: a helper parameter typed `keyof typeof Data` (inline or via a local alias), or a `for…of Object.keys(Data)` variable, where `Data` is a const object literal. One node per key, in declaration order, under the define's parent; metadata only (hierarchy, definitions). Anything not a closed const-object key set keeps the "Could not extract type name" warning.
- Custom collections: `createTypesCollection()` results are tracked. Types defined on a collection live in the graph under a `collectionId::`-prefixed full path; they are **not** emitted in `.tactica/types.ts` and **not** added to the global `TypeRegistry` augmentation unless the collection declares a registry interface (Option B, `createTypesCollection<Registry>()`) — then they emit prefixed with the interface name plus a per-collection augmentation. The augmentation targets the module holding the `createTypesCollection<Registry>()` call (the interface is confirmed declared there), so multi-file collections share one augmented interface no matter how many modules define types. Subtypes inherit the collection from their parent. Constructor-relative lookups on variables bound to a collection type resolve relative-first within that collection (the type's own subtypes, then the collection root) — the runtime lookup law, same as for default-collection types.
- `@decorate()`, `@decorate(Parent)`, `@decorate({…options})`, `@decorate(Parent, {…options})`.
  - `Parent` is resolved through the variable map, so aliases work: `const User = define('UserEntity', …); @decorate(User)` produces `UserEntity.<ClassName>`.
  - Options are reflected in `definitions.json` (`strictChain`, `blockErrors`).
  - Constructor parameters are extracted from decorated classes and emitted in `registry.ts` / `types.ts` signatures.
- Checker-light reading covers class/function names (including imported handlers and const computed names), written fields/args, and Promise results. `define(() => class X {})` is deliberately not named. Unknown parents are skipped with a warning, never attached to another file's type or to root. Exported types are imported, unexported types structural, recursive types hoisted.
- An annotated `this` is the instance type, as a class is typed by its declared fields; `this: any` gives `any`. The body patterns below type only handlers without a `this` annotation, or whose `this` is a generated `.tactica` type / the define's own graph name.
- `Object.assign(this, data)` (extracts from `data`'s type annotation — inline literal or named alias/interface/class).
- Direct parameter access (`this.name = name`) and one-level data access (`this.id = data.id`), where the data parameter may be an inline literal or a NAMED alias/interface/class — named params decompose through the same import-aware referenced-type machinery as constructor signatures (inherited members included), and a bare `this.x = data` keeps the full expanded shape. Inference never overwrites a known annotation with `unknown` (`Record<string, unknown>` counts as known — exact whole-type match, not a substring) and never drops an optionality modifier.
- Arithmetic, template literals, built-in calls (`Date.now`, `parseInt`, `String`, …), `new` expressions on built-ins, ternary, logical-OR fallback. Generic built-ins keep their explicit type arguments (`new Map<string, number>()` → `Map<string, number>`); without arguments a known generic global emits unknown-filled parameters (`Map<unknown, unknown>`, `Set<unknown>`) — a bare generic name is never emitted (TS2314).
- Construction shapes beyond plain `new` (recognized within the existing output contract — `instantiation` kind + value-scope bindings, no new fields; `await` is transparent throughout): chain construction (`new R().A()`, `await new R().A().B()` — the tip call records the `instantiation` and the result var binds to the TIP type); bare subtype calls (`instance.Sub()` on a value-bound or annotation-typed receiver — `instantiation`, and `const x = instance.Sub()` binds x to the subtype); `instance.fork()`/`instance.clone()` in BOTH call and property forms (`entry.clone`, core: `readonly clone: this`) — result var binds to the source type AND records an `instantiation` at the site (fork re-runs construction: hooks fire, a distinct instance on a distinct line — owner's decision; byte-indistinguishable from `new` until the deferred mechanism-kind revision); `utils.merge(a, b)` / curried `utils.fork(instance)(...)` — result binds to arg 0's type (documented approximation: a's lineage over b's context) and records an `instantiation` for a's type (curried: at the invocation site, plus the inner binding line); mnemonica `call`/`apply(entity, Ctor, …)` — import-aware (actual `'mnemonica'` imports or module-object members only), the Ctor arg records the `instantiation` and the result var binds to the Ctor type; `@decorate()`-ed classes resolve as the Ctor through the graph tiers, undecorated plain classes bind nothing (no graph entry — never a bare name), free-call `decorate(Class)` is not tracked (decorator syntax only); `bind(entity, Ctor)` — no usage, the bound var binds to the Ctor type (invoking the bound fn, incl. `await f(...)`, is not followed). Bindings surface lexically after the binding statement, and a construction nested inside a class/function body of the initializer binds nothing — scope boundaries are not crossed (`define('X', class { m = new Map() })` keeps X bound to X, never to `Map`); consumers counting constructions should expect fork/merge sites among the `instantiation` entries — the mechanism distinction (new vs fork vs call) is NOT in the outputs until the deferred contract revision.
- Async constructor functions.
- Identifier-held handlers: const function/class expressions, function/class declarations, and imported handlers resolve to their declarations and extract exactly like inline handlers, including through `lazy()`, `Type.define()`, and chained `define()`. `as TypeConstructor<{…}>` (and `as ConstructorFunction<{…}>` legacy alias) is unwrapped to the function inside; the cast's type argument is not used for extraction. Unresolvable identifiers keep empty extraction.
- Typeomatica `@Strict` decorator alongside `@decorate`; `Object.setPrototypeOf(MyType.prototype, new BaseClass(…))`.

Falls back to `unknown` when inference fails.

## Known limitations

- Rest/tuple parameters, deep nested property access, and `exposeInstanceMethods` parsing — see README.md.
- Same-name roots in different custom collections are fully isolated (graph roots are keyed by the `collectionId::`-prefixed full path; fixed 2026-08 — they used to collide and silently drop a subtree from generation and hierarchy output).

## Common contribution patterns

### Add a new analyzer feature

```ts
// In analyzer.ts visitNode():
if (this.isNewPattern(node)) {
    this.processNewPattern(node as ts.CallExpression, sourceFile);
}

private isNewPattern (node: ts.Node): boolean { /* detection */ }
private processNewPattern (call: ts.CallExpression, sf: ts.SourceFile): void { /* extract + add to graph */ }
```

### Work with the type graph

```ts
const graph = new TypeGraphImpl();
const root  = TypeGraphImpl.createNode('UserType', undefined, 'file.ts', 1, 1);
graph.addRoot(root);

const child = TypeGraphImpl.createNode('AdminType', root, 'file.ts', 5, 1);
graph.addChild(root, child);

for (const node of graph.bfs()) {
    console.log(node.fullPath);
}
```

### Generate output

```ts
const generator = new TypesGenerator(graph);
const writer    = new TypesWriter('.tactica');

writer.writeTypesFile(generator.generateTypesFile());
writer.writeTo('registry.ts', generator.generateTypeRegistry().content);
```

## Known limitations

- **Rest/tuple parameters** — `...args: [Data, ...unknown[]]` and then `args[0]` is not tracked. Use a direct named parameter.
- **Multi-level property access** — `this.x = data.profile.name` resolves `this.x` to `unknown`. Flatten or use a direct parameter.
- **Checker-light boundaries** — referenced types in constructor signatures resolve through the importing file's own imports (relative + tsconfig-paths, barrels chased), then locals, then a unique program-wide declaration; failure (ghost names, unextractable constructs) emits `unknown`, never a bare name (generated types.ts has no imports). Whole `define()` calls are never resolved. The body reader stays in use for unannotated or generated `this`. Ambiguity — several project-source files declaring the name with no import in the referencing file to disambiguate — is FATAL like the graph law: the reference site plus every declaration site is printed, the CLI exits non-zero, and no output is written. Package-declared same-named types never count (a user-local declaration always wins; `.d.ts`/`node_modules` files are excluded from both resolution and the law), and same-file interface merging is not ambiguity (one declaration kept per name per file, last wins). Referenced-type expansion walks class/interface `extends` chains (depth-capped, cycle-guarded, through the same import-aware machinery; external or mixin bases are not followed — their inherited fields stay absent), and `typeof` fields resolve only against module const arrays with statically visible literal elements (any assertion spelling — `as const` / `satisfies` / `<const>[…]`; signed numerics keep their sign; the index suffix is consumed entirely — `typeof arr[number]` emits exactly the union, never `'last'[number]`). The value-level twin — element access over a const-asserted literal array (`(<const>[…])[0]`, `([…] as const)[1]`, tracked `x[0]`) — infers the element literal under the same rules (non-numeric/out-of-range/spread/non-literal elements and general `<T>` assertions stay `unknown`). Every other typeof source — or any indexed-access target that fails to resolve — degrades the whole expression to `unknown`; an index suffix on a fallback type (`unknown[number]`) is invalid TypeScript and is never emitted. **Return-annotation emission law (0.2.0 restored):** in method/member return annotations, inner type arguments resolving to graph types emit the generated aliases; `InstanceType<typeof X>` (directly or via a local alias) drops the wrapper and emits the generated alias — X unresolvable degrades the WHOLE expression to `unknown`, never `InstanceType<unknown>` (invalid TS, TS2344); a non-graph outer generic that is ambient/lib (not declared in any analyzed project file — `MapIterator`, lib helpers) emits verbatim with inner aliases resolved; a project-local non-graph name stays `unknown` (self-contained types.ts carries no imports; same-named ambiguity is the fatal class). Constructor-signature parameters keep their accepted mirror policy and are NOT covered by this law. Name-based heuristics, not the real symbol table. Qualified namespace references (`models.Type`, `holders.Inner.Crate`, `barrel.Deep.Gadget`) resolve one segment at a time — namespace declarations, `export * as ns from '…'` barrels, and named namespace re-exports are followed; ambient string-named modules and field-less type constructs are not. Mnemonica-graph references are the exception: they resolve path-aware (value scope, imports, relative-first chain, collection roots, program-wide-unique) and ambiguity or same-namespace duplicates are fatal — the CLI prints every location, exits non-zero, and writes no output. Literal `lookup()` paths join the same law: a path matching no graph type is what the runtime answers with `undefined`, so it is fatal as well (with same-named off-root types listed as candidates); non-literal arguments stay best-effort. Resolution is authoritative from the usages pass: `resetUsages()` clears `processedCalls` so pass 2 re-extracts every constructor against the complete graph (pass 1 sees forward references as soft `none`).
- **Unexported private classes and enums** — an unexported class with a private member and an unexported enum cannot be named faithfully in generated types. Export them when that exact field type is required.
- **`exposeInstanceMethods` is not parsed** from `define()` options. Mnemonica accepts it at runtime; tactica ignores it.

## Related projects

- **mnemonica** (`../core`) — the inheritance runtime tactica targets.
- **typeomatica** (`../typeomatica`) — companion runtime type guards.
- **topologica** — filesystem-based type discovery (tactica's `--topologica` flag consumes this convention).
- **mnemographica** (`../mnemographica`) — VS Code extension; consumes `.tactica/*.json`.

## Resources

- [TypeScript Compiler API](https://github.com/microsoft/TypeScript/wiki/Using-the-Compiler-API)
- mnemonica README: `../core/README.md`
- mnemographica README: `../mnemographica/README.md`
