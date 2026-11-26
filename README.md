# @mnemonica/tactica

**Type definition generator for Mnemonica.**

Tactica is a CLI tool and Node library that statically analyzes TypeScript / JavaScript source code and generates type definitions, navigation metadata, and runtime-flow data for projects that use [mnemonica](https://github.com/wentout/mnemonica) — the instance-inheritance system that creates types dynamically at runtime through `define()` and `decorate()` calls.

Output lives in `.tactica/` and is consumed by:

- **`tsc`** — so TypeScript can understand `user.AdminType` after `UserType.define('AdminType', …)`.
- **`mnemonica.lookup<K>()`** — type-safe runtime lookup via the generated `TypeRegistry` module augmentation.
- **[mnemographica](https://github.com/mythographica/mnemographica)** (VS Code extension) — for Go to Definition, Find References, and the type-hierarchy graph view.

## The Problem

Mnemonica enables instance-level inheritance:

```ts
const UserType = define('UserType', function (this: { name: string }) {
    this.name = '';
});

const AdminType = UserType.define('AdminType', function (this: { role: string }) {
    this.role = 'admin';
});

const user = new UserType();
const admin = new user.AdminType(); // works at runtime
```

TypeScript can't infer that `user.AdminType` exists, because `UserType.define()` is a runtime operation.

## The Solution

Tactica parses your source, builds the type hierarchy, and emits `.tactica/types.ts` + `.tactica/registry.ts`. Once those files are part of your `tsc` compilation, TypeScript understands the full hierarchy — without runtime changes.

> Emitting `define()` results directly instead of using tactica (or the
> builder pattern) breaks TypeScript 6 declaration emit with a TS2883
> error. That failure is the guard rail, not a missing export — the full
> story and the available paths:
> [mnemonica docs/typed-lookup.md — Declaration emit on TypeScript 6](https://github.com/wentout/mnemonica/blob/master/docs/typed-lookup.md#declaration-emit-on-typescript-6-the-ts2883-symptom).

## Installation

```bash
npm install --save-dev @mnemonica/tactica
```

`mnemonica` is a peer dependency (`^1.4.8`): the generated types use its `LookedUpConstructor` and `RegistryEntry` vocabulary, and 1.4.8 keeps TypeScript's check of looked-up constructors cheap on large registries.

Tactica bundles its own TypeScript compiler (6.x) as a regular dependency, so it installs and runs regardless of the TypeScript version your project uses — including TypeScript 7, whose npm package no longer exposes the classic compiler API. Your `tsconfig.json` is only ever *parsed* (never emitted), so TS5-era options like `baseUrl` keep working even though TS6 marks them deprecated.

## Usage

### CLI

```bash
# One-shot generation
npx tactica

# Watch mode (regenerate on file changes)
npx tactica --watch

# Custom output directory
npx tactica --output ./types/mnemonica

# Custom tsconfig
npx tactica --project ./src/tsconfig.json
```

### Library

```ts
import { MnemonicaAnalyzer, TypesGenerator, TypesWriter } from '@mnemonica/tactica';
import * as ts from 'typescript';

const program = ts.createProgram(['./src/index.ts'], {});
const analyzer = new MnemonicaAnalyzer(program);

for (const sourceFile of program.getSourceFiles()) {
    if (!sourceFile.isDeclarationFile) {
        analyzer.analyzeFile(sourceFile);
    }
}

const generator = new TypesGenerator(analyzer.getGraph());
const writer    = new TypesWriter('.tactica');

// Default mode — exportable type aliases in types.ts + a TypeRegistry augmentation in registry.ts.
writer.writeTypesFile(generator.generateTypesFile());
writer.writeTo('registry.ts', generator.generateTypeRegistry().content);
```

### Project setup

After running `npx tactica`, add `.tactica` to your `tsconfig.json` so the generated files are part of the compilation:

```json
{
  "compilerOptions": {
    "paths": {
      "~tactica/*": ["./.tactica/*"]
    }
  },
  "include": ["src/**/*.ts", ".tactica/**/*.ts"]
}
```

Then use `lookup` for type-safe access (see "Type-Safe Lookup" below).

You should commit `.tactica/` if you want type information to flow through CI without re-running tactica; alternatively, add `.tactica/` to `.gitignore` and regenerate as part of your build. Tactica does **not** modify `.gitignore` for you.

## CLI Options

| Option | Short | Description |
|---|---|---|
| `--watch` | `-w` | Watch mode — one run at start, then one per changed or added source file; the output directory is never watched |
| `--project <path>` | `-p` | Path to `tsconfig.json` (default: nearest ancestor) |
| `--output <dir>` | `-o` | Output directory (default: `.tactica`) |
| `--include <patterns>` | `-i` | Comma-separated include patterns |
| `--exclude <patterns>` | `-e` | Comma-separated exclude patterns |
| `--topologica <dirs>` | `-t` | Comma-separated Topologica directories to scan |
| `--esm` |  | Append `.js` extensions to relative imports in generated files (for ESM / NodeNext module resolution) |
| `--eds` |  | Force-enable EDS (Execution Data Storage) tracking |
| `--no-eds` |  | Force-disable EDS tracking |
| `--verbose` | `-v` | Verbose logging |
| `--help` | `-h` | Show help |

EDS tracking is **auto-enabled** when `@mnemonica/dive` is present in `package.json` dependencies; otherwise it is off. `--eds` / `--no-eds` override the auto-detection.

Analyzer errors (for example the unnamed `lazy()` form, which the runtime rejects with `TYPENAME_MUST_BE_A_STRING`) never abort the run: the offending call is skipped, each error prints once as a `tactica: <file>:<line>:<column> <message>` warning on stderr (not `--verbose`-gated), and the exit code stays 0.

## Generated Files

Tactica writes everything under the `--output` directory (default `.tactica/`). All file paths inside the JSON files are emitted **project-relative** (anchored at the tsconfig directory) so the output is portable across machines; consumers resolve them against the directory holding `.tactica`. Earlier versions emitted absolute paths, so consumers should accept both.

| File | When | Purpose |
|---|---|---|
| `types.ts` | default mode | Exportable type aliases — one per discovered type. Uses `ProtoFlat<Parent, Self>` for nested types. |
| `registry.ts` | default mode | `declare module 'mnemonica' { interface TypeRegistry { … } }` augmentation — powers `lookup<K>()`. |
| `index.ts` | default mode | Re-exports everything from `types.ts` and `registry.ts`. |
| `definitions.json` | always | One entry per discovered type: `{ name, location, kind: 'define'\|'decorate', parent, strictChain, blockErrors }`, plus `fields` (the type's own fields in declaration order, `{ name, type, optional }`) and `args` (the constructor's parameters in declaration order, `{ name, type, optional?, kind? }` — a rest parameter carries `kind: 'rest'` and no `optional`). Consumed by `mnemographica`'s Go to Definition. |
| `usages.json` | always | One entry per type, value is an array of `{ location, kind, code, holderScopeId?, constructorText? }` records — where each type is instantiated, referenced, accessed, or looked up. `holderScopeId` points into `scopes.json` (the innermost scope holding the usage); `constructorText` (instantiations only) is the constructor expression text actually used. Consumed by `mnemographica`'s Find References. |
| `flow.json` | always | Native instance-flow patterns (property reads/writes, method calls, destructuring, returns, spreads, etc.) per type. |
| `instrumentation.json` | always | v2 envelope. `points`: framework lifecycle crossroads (interceptors, guards, pipes, filters, middleware) detected via **plugin-supplied vocabulary** — heritage declarations, decorator sites, provider-token registrations, `consumer.apply()` wiring. Syntactic only — no dive dependency; with no plugins loaded, `points` is `[]`. `creationGraph`: the inside-out walk from every instantiation site out to the starters — see "Creation graph" below. |
| `control.json` | always | The lethe cross-language rendering of the same data: `callers` is the instrumentation `creationGraph`, `points` the same instrumentation points. `instrumentation.json` stays unchanged for `mnemographica`. |
| `modules.json` | always | Module-scope graph: every module's `exportedBindings`/`importedBindings` (functions, classes, consts, types — not only mnemonica types), project-internal `dependencies`, `builtinSpecifiers` (Node builtins are skipped entirely — both `'path'` and `'node:path'` forms), `unresolvedSpecifiers`, circular-import `cycles`, and cross-module mnemonica-type `edges`. Resolution uses `ts.resolveModuleName` with the project's compilerOptions (tsconfig `paths`, extensionless imports, index files) — module resolution only, not a checker query. Bindings resolved into `node_modules` are marked `external: true` and never enter `dependencies`. |
| `scopes.json` | always | Local-scope graph: function/method/arrow scopes only (no block scopes) plus one module scope per file; variables with `typePath` (mnemonica type when known), `isParameter`, `isMutable`, and `reassignments` — each reassignment of a mutable binding is a flow-termination point. `lookup()` initializers resolve through the same tier law as the analyzer (scope-chain receiver first, then the analyzer's source-relative/root law), so scopes metadata never disagrees with the hard-fail verdicts. |
| `eds.json` | when EDS enabled | Execution-flow patterns (`wrap`, `current`, `getFlow`, `attachHooks` lifecycle wiring). Consumed by tools that visualize execution chains. |

A run writes its files together or not at all. When every file would match the one on disk except for its `generatedAt` stamp, nothing is written, and the CLI says `(unchanged, nothing written)`: no new stamps, no file events for watchers, no diff. Any other difference rewrites every file with fresh stamps, so the stamps across files always come from one run.

### Default mode (types.ts + registry.ts)

```ts
// .tactica/registry.ts
import type { App } from '../src/app';
type FromBuilder = RegistryOf<typeof App>;

import type { Gadget, Gadget_Part } from './types';

declare module 'mnemonica' {
    interface TypeRegistry extends FromBuilder {
        'Gadget': RegistryEntry<Gadget, 'Gadget', object, [g: string]>;
        'Gadget.Part': RegistryEntry<Gadget_Part, 'Gadget.Part', Gadget, [data: { size: number }]>;
    }
}

import type { RegistryEntry, RegistryOf, TypeRegistry } from 'mnemonica';
export type { TypeRegistry };
```

```ts
// .tactica/types.ts
import type { ProtoFlat, LookedUpConstructor, LookedUpInstance } from 'mnemonica';
import type { TypeRegistry } from './registry';

export type User = LookedUpInstance<TypeRegistry, 'User'>;          // derived from App
export type User_Admin = LookedUpInstance<TypeRegistry, 'User.Admin'>;

export type Gadget = {                                              // extracted
    g: string;
    Part: LookedUpConstructor<TypeRegistry, 'Gadget.Part', true>;
};

export type Gadget_Part = ProtoFlat<Gadget, {
    size: number;
    Part?: undefined;
}>;
```

Types held by an exported builder value (`App` above) are **derived**: the registry extends the value's own `RegistryOf<…>` and the aliases read the instances back, so tactica's type and the builder's type are the same type. Everything else is **extracted** from source, written in core's own vocabulary (`RegistryEntry`, `LookedUpConstructor`), so extracted and derived instances and constructors are assignable to each other in both directions. See [Derived and extracted types](#derived-and-extracted-types).

A child's own name and its siblings' names are emitted as optional `undefined` (`Part?: undefined`) on the child's instance type: at runtime `part.Part` is `undefined` and `new part.Part()` throws, and the marker keeps the parent's constructor field from being inherited through `ProtoFlat`.

**Recommended for new projects.** Explicit imports, better tree-shaking, no global namespace pollution.

**Async constructors.** When the construct handler is an `async function` (or async arrow), `new` resolves to a Promise at runtime. An extracted async type's registry entry is `AsyncRegistryEntry<X, 'Path', Parent, [args]>` (core's async counterpart of `RegistryEntry`), so `new` on it, and on the subtype field of its parent, is typed `Promise<X>`, and `await` yields `X`, with its own subtypes. Derived async types get the same typing from core's builder. A class constructor that returns a Promise cannot be written in typed code (TypeScript rejects it with TS2409), so async classes stay typed as the plain instance.

**Avoid arrow handlers — use the ESLint plugin.** Construct handlers must be regular functions or classes so the instance can be substituted as `this`. Core rejects sync arrows at `define()` time, but async arrows cannot be detected at runtime and never receive the instance — the failure surfaces far from the cause. The early guard is [`eslint-plugin-no-arrow-this`](https://www.npmjs.com/package/eslint-plugin-no-arrow-this), which flags `this` inside arrow functions before the code runs:

```javascript
plugins: ['eslint-plugin-no-arrow-this'],
rules: {
	// default: warn on `this` inside ANY arrow function
	'no-arrow-this/no-arrow-this': 'warn',
	// or restrict to the global/window capture case:
	// 'no-arrow-this/no-arrow-this': ['warn', { onlyGlobals: true }],
},
```

Recommended in every mnemonica project.

**Instance-type inheritance.** Nested instance types flatten the WHOLE ancestor chain: each nested type is `ProtoFlat<ParentInstance, Self>` (mnemonica's `ProtoFlat` keeps every parent key except the ones `Self` overrides), and the parent instance type is itself a `ProtoFlat` over its own parent — so the ROOT's own constructor-arg fields (`serial` in `WidgetRoot`) are directly present on every descendant instance type, at any depth, alongside intermediate ancestors' fields. If a root field appears missing on a nested type, the usual cause is a stale `.tactica` — regenerate; the composition itself is transitive by construction.

## Type-Safe Lookup with `lookup()`

Mnemonica core exposes `lookup<K>()` against an empty `TypeRegistry` interface. Tactica's `registry.ts` augments that interface with all of your discovered types:

```ts
// .tactica/registry.ts  (generated)
declare module 'mnemonica' {
    interface TypeRegistry {
        'UserType': RegistryEntry<UserType, 'UserType', object, [data: { name: string; email: string }]>;
        'UserType.AdminType': RegistryEntry<UserType_AdminType, 'UserType.AdminType', UserType, [data: { role: string }]>;
    }
}
```

Once `registry.ts` is in your `tsc` compilation, the lookup is fully typed:

```ts
import { lookup } from 'mnemonica';
import './.tactica/registry'; // or via tsconfig "include"

const UserType  = lookup('UserType');
const AdminType = lookup('UserType.AdminType');

const user  = new UserType({ name: 'John', email: 'j@x.dev' });
const admin = new user.AdminType({ role: 'admin' });
```

No `as unknown as` casts required. See [`docs/lookup-pattern.md`](docs/lookup-pattern.md) for the consumer-side guide.

## Derived and extracted types

A project may use both of mnemonica's typing paths: builder values and tactica. For the same runtime type both give TypeScript the same type, on TypeScript 6 and 7. Tactica takes every type a builder value already carries and extracts only what the builder cannot type.

**Derived** (the type comes from the value itself):

- builder chains held in an exported value on the default collection: `export const App = mnemonica.define(…).define(…)`, and `export const Sessions = App.lookup('User').define('Session', …)`. Every exported value is included, so a subtype defined in a later statement is in the registry; `registry.ts` extends the intersection of their `RegistryOf<typeof X>`.

Aliases in `types.ts` read derived instances back with `LookedUpInstance<TypeRegistry, 'Path'>`.

**Extracted** (tactica reads the source):

- every direct free `define`/`lazy` and every `define.call`/`lazy.call` result, exported or not: core types `.call` with the global `TypeRegistry` whatever `this` is. This includes the free `define('Widget', …)`, `define(function Widget() {})`, `define(() => class Widget {})`, a subtype defined on a free-chain type (`Widget.define('Part', …)`), and chains starting at the free `define` or `lookup` (`define('A').define('B')`, `lookup('A').define('B')`). A namespace or default import of `'mnemonica'` (`import * as ns`, `import mn`) is the module, so `ns.define(…)` is the free `define` too; only its `ns.mnemonica` member is the builder. Such a value carries the global `TypeRegistry` itself; deriving it would make the registry its own base;
- `@decorate` (and typeomatica's `@Strict` beside it), topologica directory types, Option B collections;
- a handler that uses a type from the generated `.tactica` anywhere in its signature (`this`, a parameter, the return type), and every exported value whose chain passes through such a handler. Deriving those would be circular: the value's type would depend on the registry it is part of. The generated type counts however it is reached: imported by a relative path, a tsconfig `paths` alias or from a custom `--output` directory, named directly or through your own type aliases and interfaces (followed across files and `extends` clauses).

```ts
// extracted: the handler takes a generated type, so typeof Notes depends on TypeRegistry
export const Notes = Sessions.lookup('User').define('Note', function (this: { text: string }, author: User) {
	this.text = author.name;
});
```

Here tactica extracts `User.Note`, while code holding `Notes` keeps the builder's own type for it; the two cross both ways.

Custom collections without Option B are never in the global `TypeRegistry`: the free `lookup()` resolves only the default collection at runtime.

Hierarchy, definitions, usages and the creation graph come from tactica for every type, derived or extracted.

## What Gets Analyzed

### `define()` calls

```ts
const UserType  = define('UserType', function (this: { name: string }) {
    this.name = '';
});

const AdminType = UserType.define('AdminType', function (this: { role: string }) {
    this.role = 'admin';
});
```

Chained calls (`define('A').define('B')`) and nested calls via variable references (`const A = define('A', …); A.define('B', …)`) are both supported. A const holding a multi-hop initializer binds the LAST hop — `define()` returns the defined type's constructor, so `const Branch = Root.define('A', …).define('B', …)` makes `Branch` denote `Root.A.B` and `Branch.define('C', …)` nests C under B, exactly as the runtime does.

**Call-site ergonomics (recommended pattern):** annotate the root constructor's `this` with the generated instance type alias — `define('Widget', function (this: TWidgetInstance, data: …) {…})`, with `TWidgetInstance` imported from the generated types file. The common form is an intersection — `type TWidgetInstance = TWidgetArgs & TGeneratedRootInstance`. Tactica tolerates the self-reference: the annotation is never emitted into the generated type (so no circularity can form), and it is **ergonomic-only** — its members are never expanded, so the root's fields must be carried by the constructor body: `Object.assign(this, args)` (the identifier form extracts every field from the named args type) or explicit `this.x = …` assignments. Property extraction falls back to the body / data parameter whenever the alias is not analyzable (it lives in the excluded `.tactica/`). With the generated `types.ts`/`registry.ts` in place, `new (lookup('Widget'))(args)` — and `new Widget(args)` where the const merges with the generated type — is directly assignable to the instance type at call sites, zero casts. Regenerate `.tactica` after adding the annotation.

### `lazy()` definitions

```ts
const AdminType = UserType.lazy('AdminType', () => class AdminType {
    role: string;
    constructor (role: string) {
        this.role = role;
    }
});
```

The name is required — the runtime throws `TYPENAME_MUST_BE_A_STRING` for the unnamed forms (`lazy(getter)`, `Type.lazy(getter)`, `lazy.call(this, getter)`), so tactica reports them as analyzer errors naming the call site and generates no type for them. The named forms are all recognized: free `lazy('Name', getter)`, method `Type.lazy('Name', getter)`, chained `define('A').lazy('B', getter)`, and `lazy.call(this, 'Name', getter)`. The getter is followed, and the returned constructor is analyzed like a direct `define()` handler — properties and constructor parameters are extracted and emitted in `types.ts` / `registry.ts` like any other type.

### Construction shapes beyond plain `new`

These usage shapes are recognized and attributed within the existing output contract (the `instantiation` usage kind and value-scope bindings — no new output fields):

- **Chain construction** — `new Root(...).Child(...)` and the single-await form `await new Root(...).A(...).B(...)`: the chain-tip call records an `instantiation` of the tip type (`Root.A.B`), supplying the creation-graph anchor, and the result variable binds to the TIP's type, not the root's. `await` is transparent everywhere on this page — `await call(...)`, `await apply(...)`, `await entry.fork(...)`, and async `bind` recognition all work identically.
- **Bare subtype call** — `instance.Sub(...)` without `new` constructs, as the chain tip does: it records an `instantiation` of the subtype when the receiver is known (a value binding, or a declared type naming generated types — see the next item), and a `const x = instance.Sub(...)` binds `x` to the subtype. A call on a receiver tactica cannot see stays a `propertyAccess`: an uppercase method name alone is not a construction. One record per site — the chain tip and the bare call are not recorded again as `propertyAccess`.
- **Receivers typed by annotation** — `new receiver.Sub()` where `receiver` is a parameter or an annotated `const`/`let`/`var` is attributed by the receiver's declared type: a generated instance alias (`gadget: Beta_Gadget` → `Beta.Gadget.Sub`), a union or intersection of them (one usage per named owner), an alias or interface `extends` leading to them, followed across files, with import renames read back. Read from the annotation, without a TypeChecker. A receiver that is neither bound nor typed this way (structural types, `unknown`, no annotation, undeclared) records the usage on **every** type named `Sub`, never on the first one only; the same-file preference (a type's own subtype accessed in its file) still picks one.
- **`instance.fork(...)` / `instance.clone()`** (call forms) and **`instance.clone`** (the property form — core types it `readonly clone: this`) — runtime returns `this`, so the result variable binds to the source instance's type. Fork re-runs construction (hooks fire, a distinct instance on a distinct line), so these record an **`instantiation` usage** at the site — byte-indistinguishable from `new` until the deferred mechanism-kind revision; the result binding and the generic `methodCall`/`propertyRead` flow entries stay.
- **`utils.merge(a, b, ...)`** (also the direct named import, and the curried `utils.fork(instance)(...)`) — the result binds to **arg 0's type**: the runtime answer is a's lineage over b's context, and a's fullPath is the honest approximation within the contract. Merge is `fork(a)` over b's context, so it records an `instantiation` for a's type too; the curried `utils.fork` records at the invocation site, and the inner `utils.fork(instance)` binding line records its own entry — one per distinct source line.
- **`call(entity, Ctor, ...)` / `apply(entity, Ctor, args)`** — the mnemonica construction exports (import-aware: only actual `'mnemonica'` imports or members of a tracked module-object alias match; userland `call`/`apply` never do). The Ctor argument (arg 1) records an `instantiation`, and the result variable binds to the Ctor's type (runtime `InstanceResult<Merge<E, T>>` approximated by T). **Decorated classes resolve as the Ctor** through the same graph tiers — `@decorate() class C` is a known type, so `call(parent, C)` records and binds; an undecorated plain class has no graph entry, so the call binds nothing and records no usage (never a bare name). The free-call `decorate(Class)` form is not tracked (tactica recognizes the `@decorate` decorator syntax only).
- **`bind(entity, Ctor)`** — records no usage (it constructs nothing); the bound variable binds to the Ctor's type. Invoking the bound function later (`f(...)`, including `await f(...)`) is not followed.

Three boundaries stay deliberate: bindings surface only for references lexically AFTER the binding statement (a binding made inside a constructor body is not yet visible to that same handler's property extraction); a construction nested inside a class or function body of the initializer does not bind the outer variable (`const X = define('X', class { m = new Map() })` binds X to the defined type, never to `Map` — scope boundaries are not crossed); and the mechanism distinction (`new` vs fork vs call) is not carried in the outputs — fork/clone/merge record as plain `instantiation` entries, byte-indistinguishable from `new`, until the deferred mechanism-kind contract revision lands. Consumers counting constructions should expect fork sites among them.

### Builder pattern on the imported module object

The analyzer also recognizes the chainable `mnemonica` module object and aliases of it:

```ts
import { mnemonica } from 'mnemonica';

const App = mnemonica
    .define('UserType', function (this: { name: string }) {
        this.name = '';
    })
    .define('AdminType', function (this: { role: string }) {
        this.role = 'admin';
    });

// Builder .lookup() results are followed
App.lookup('UserType').define('GuestType', function (this: { token: string }) {
    this.token = '';
});
```

It also recognizes the `.call` APIs, where the first argument supplies `this`:

```ts
import { define, lookup } from 'mnemonica';

const AdminType = define.call(UserType, 'AdminType', function (this: { role: string }) {
    this.role = 'admin';
});

const AdminCtor = lookup.call(App, 'UserType.AdminType');
```

### Looped defines with computed names

A define whose name ranges over a const object's keys is recognized when the set of names is closed: a helper parameter typed `keyof typeof Data` (directly or through a local alias), or a `for…of Object.keys(Data)` variable used as the name.

```ts
const Data = { Prepare: { step: 1 }, Produce: { step: 2 } };
type PhaseName = keyof typeof Data;

const definePhase = (name: PhaseName) => {
	const result = Run.define(name, holder<typeof Data[typeof name]>());
	return result;
};
for (const key of Object.keys(Data)) {
	if (isPhaseName(key)) Phase.set(key, definePhase(key));
}
```

`Run.Prepare` and `Run.Produce` enter `hierarchy.json` and `definitions.json` under `Run`, in declaration order, sharing the define site's location. They get no `registry.ts` or `types.ts` entries in any collection: their TypeScript types are the builder value's (`Phase.get(…)`). A name that is not a closed const-object key set (a plain `string`, a computed key, an unresolved alias) is still reported with "Could not extract type name" and skipped.

### Custom collections via `createTypesCollection()`

Types defined on a collection created with `createTypesCollection()` are tracked by the analyzer. By default they are **not** emitted in `.tactica/types.ts` and are **not** added to the global `mnemonica.TypeRegistry` augmentation because they live in an isolated runtime collection. Use the collection variable directly in your own code to get typed constructors.

All common import styles are recognized:

```ts
import { createTypesCollection } from 'mnemonica';

const AppCollection = createTypesCollection();

AppCollection.define('UserType', function (this: { name: string }) {
    this.name = '';
});
```

```ts
import { mnemonica } from 'mnemonica';

const AppCollection = mnemonica.createTypesCollection();
```

```ts
import * as mnemonica from 'mnemonica';

const AppCollection = mnemonica.createTypesCollection();
```

```ts
import { createTypesCollection as ctc } from 'mnemonica';

const AppCollection = ctc();
```

Subtypes defined from a collection type inherit the same collection membership:

```ts
const UserType = AppCollection.define('UserType', function (this: { name: string }) {
    this.name = '';
});

UserType.define('AdminType', function (this: { role: string }) {
    this.role = 'admin';
});
```

Two independent collections may define root types with the same name without colliding in the analyzer graph.

#### Option B — user-provided registry interface

To get fully typed `.lookup()` and `.decorate()` for a custom collection, export an empty interface and pass it to `createTypesCollection<Registry>()`:

```ts
import { createTypesCollection } from 'mnemonica';

export interface AppCollectionRegistry {}

const AppCollection = createTypesCollection<AppCollectionRegistry>();

const UserType = AppCollection.define('UserType', function (this: { name: string }) {
    this.name = '';
});

UserType.define('AdminType', function (this: { role: string }) {
    this.role = 'admin';
});
```

Tactica then emits:

- Prefixed instance types in `.tactica/types.ts`, e.g. `AppCollectionRegistry_UserType` and `AppCollectionRegistry_UserType_AdminType`.
- A `declare module '<relative path to this file>'` block in `.tactica/registry.ts` that augments `AppCollectionRegistry` with `'UserType'` and `'UserType.AdminType'` entries.

Once `.tactica/registry.ts` is part of your `tsc` compilation, `AppCollection.lookup('UserType')` and `AppCollection.lookup('UserType.AdminType')` are fully typed. Constructor-relative lookups resolve too: a variable bound to `AppCollection.lookup('UserType')` resolves `.lookup('AdminType')` relative-first (the type's own subtypes, then the collection root) — the same law as for default-collection types.

Custom collections also support `decorate()` for root types:

```ts
@AppCollection.decorate()
class UserType {
    name: string = '';
}
```

Decorated root types are included in the same per-collection augmentation.

```ts
@decorate()
class User {
    name: string = '';
}

@decorate(User)
class Admin {
    role: string = 'admin';
}

@decorate({ blockErrors: true, strictChain: false })
class Configurable {
    value: string = '';
}
```

Decorate-class instances need a cast to the generated instance type to access nested constructors at the type level:

```ts
const gadget = new Gadget() as Gadget_EnhancedGadget; // … or whatever your generated alias is
const sub   = new gadget.EnhancedGadget();
```

### `Object.assign(this, data)` pattern

```ts
// a handler without a `this` annotation
const UserType = define('UserType', function (data: { name: string }) {
    Object.assign(this, data); // properties inferred from `data`'s type
});
```

In a handler with a `this` annotation the annotation is the type (see [Property Type Inference](#property-type-inference)); `Object.assign` then adds nothing beyond it.

### `TypeConstructor` casting (from mnemonica)

```ts
import { define } from 'mnemonica';
import type { TypeConstructor } from 'mnemonica';

const MyFn = function (this: { field: number }) {
    this.field = 123;
} as TypeConstructor<{ field: number }>;

const MyFnType = define('MyFnType', MyFn);   // MyFnType: { field: number }
```

The analyzer follows `MyFn` to its function expression and extracts it exactly like an inline handler. The `TypeConstructor` type argument is not used as a substitute for the function body; the annotated-`this` rule applies, so `this: { field: number }` gives `{ field: number }` (and `this: any` would give `any`). Const-held function and class expressions, function and class declarations, and imported handlers are followed through their identifiers, including through `lazy()`, `Type.define()`, and chained `define()` calls. An identifier whose declaration cannot be resolved keeps the previous empty extraction.

(In older mnemonica documentation this helper was called `ConstructorFunction`; the analyzer still recognizes that name in source code for back-compat.)

### Typeomatica integration

Tactica recognizes [typeomatica](https://github.com/wentout/typeomatica) patterns alongside mnemonica:

```ts
import { decorate } from 'mnemonica';
import { Strict, BaseClass } from 'typeomatica';

@decorate()
@Strict({ someProp: 123 })
class StrictDecorated {
    someProp!: number;
}

@decorate()
class MyBaseClass {
    base_field = 555;
}

Object.setPrototypeOf(MyBaseClass.prototype, new BaseClass({ strict: true }));
```

### Topologica directory structures

[Topologica](https://github.com/mythographica/topologica)-style directory hierarchies are scanned for handler files, and a type tree is built from the directory layout:

```
ai-types/
├── Sentience/
│   ├── index.ts            // exports SentienceHandler(this, data)
│   └── Consciousness/
│       └── index.ts        // exports ConsciousnessHandler(this, data)
```

Auto-discovered directories (relative to `tsconfig.json`): `./ai-types`, `./types`, `./topologica-types`, plus the same names under `./src/`.

Add custom directories with `--topologica`:

```bash
npx tactica --topologica ./src/ai-types,./custom/topologica
```

## Property Type Inference

With a `ts.Program`, tactica uses the type checker **lightly**: it reads written types and named handlers, and never resolves a whole `define()` call. An inline handler's inferred return type is read only when it returns a value, has no `async` modifier, and has no written return type. Writing `async` or an explicit return type is therefore faster: no return-type inference is needed. The body reader still handles a handler without a `this` annotation and a handler whose `this` is its own generated type. An `any` handler's arguments are `unknown[]`; an unwritten parameter of an inline function handler is `unknown`, or `unknown[]` for rest. Named functions, classes, and methods in field types keep TypeScript's declared or default-inferred types, and `any` inside a field's function type stays `any`. Construct-handler generic parameters print their constraint or `unknown`, with defaults erased as core's builder does; only a signature's own type parameters keep their names. Signatures with their own generic parameters use written text, while other signatures use the checker's concrete instantiated type (`get(): number`, not an unresolved generic); `this` returns stay `this`.

Outside the closed computed-key loop support, a name argument must have one exact string-literal type: a wide string or union is skipped with a warning, and a variable's own name counts only when its value is a function or class. Parent values resolve symbol-first through default exports, re-export aliases, namespaces, object properties, and `typeof` parameter annotations, then map by the exact call node that created the type — never by scope-shadowed short names or foreign methods named `define`. Direct define chains use the same call identity. Const aliases and const-destructured properties are followed with cycle guards; an object property is followed only when its containing object is const and the property is never reassigned. `let` bindings and cyclic consts stay unknown, as do same-named child constructor keys emitted only once. An unknown parent skips the named subtype with a warning rather than attaching it to root or another file's type.

Exported field types are imported only when the specifier resolves to that declaration from the output folder, including package-root re-exports, package subpaths and scoped `@types` names; otherwise they are written structurally. Non-importable interfaces and type aliases copy their written text once per declaration, renaming only local references, so mapped, conditional, indexed, and other formulas remain unevaluated. Interfaces stay interfaces, merged declarations are all emitted, and classes use checker-produced interface shapes for inferred members and `this` types. Each use instantiates its `Local_n` with arguments, preserving own type parameters, constraints, and defaults. Method declarations appear exactly once. Finite fields never count toward an expansion bound; only actual endless growth can write `unknown`, always with a warning naming the mnemonica type and field. Under `--esm`, relative type imports use the source's `.js`, `.mjs`, or `.cjs` extension. Existing generated types are written bare in both `types.ts` and `definitions.json`.

Two field-type limits remain: an unexported class with a private member and an unexported enum cannot be named faithfully from the generated file. Export the class or enum when you need that exact type. A class instance with a private parameter property is nominal, so a generated class or interface cannot be made mutually assignable with it; preserve it by export.

**An annotated `this` is the type.** A handler is used as a constructor, so its `this` annotation states the instance, the way a class is typed by its declared fields. Assignments beyond the annotation add nothing:

```ts
interface PackData { data?: Record<string, unknown> }

define('Pack', function (this: PackData, files: PackFiles, meta: PackMeta) {
	this.header = files.header;   // not in PackData: not typed
	this.data = files.extra;
});
// Pack is PackData: { data?: Record<string, unknown> }
```

Declare the fields in the annotation to have them typed. `this: any` is respected the same way: the instance type is `any`. Two cases keep reading the body: a handler without a `this` annotation, and a handler whose `this` is a type from the generated `.tactica` (the [call-site ergonomics](#define-calls) pattern), since that annotation is tactica's own output.

For handlers without a `this` annotation, the analyzer infers property types from constructor bodies and class members. Supported expression patterns:

| Pattern | Inferred type |
|---|---|
| `this.x = 'foo'` | `string` |
| `this.x = 123` | `number` |
| `this.x = true` | `boolean` |
| `this.x = []` / `new Array()` | `Array<…>` |
| `this.x = {}` | `object` |
| `this.x = new Date()` | `Date` |
| `this.x = new Map()` / `new Set()` | `Map<unknown, unknown>` / `Set<unknown>` — a bare generic is never emitted (TS2314); explicit arguments survive: `new Map<string, number>()` → `Map<string, number>` |
| `this.x = Date.now()` | `number` |
| `this.x = parseInt(…)` / `parseFloat(…)` | `number` |
| `this.x = String(…)` / `Number(…)` / `Boolean(…)` | `string` / `number` / `boolean` |
| `this.x = a + b` (where `a, b: number`) | `number` |
| `` this.x = `${a} ${b}` `` | `string` |
| `this.x = data.field` | type of `data.field` from the parameter annotation |
| `this.x = data.field` where `data: SomeNamedType` (alias/interface/class) | type of the field from the resolved declaration — import-aware, inherited members included; a bare `this.x = data` keeps the full expanded shape |
| `this.x = data.field \|\| []` | type of the fallback expression |
| `this.x = data.field ? a : b` | type of the truthy branch |
| `this.x = (<const>['a', 'b'])[0]` / `this.x = ([…] as const)[1]` / `this.x = trackedList[2]` | the element's literal type (`'a'`) — const-asserted literal arrays either spelling, or a tracked module const array (`const trackedList = <const>[…]`); non-numeric/out-of-range/spread/non-literal elements and general `<T>` assertions stay `unknown` |
| `Object.assign(this, data)` | all fields of `data`'s type annotation — inline literal or named alias/interface/class, resolved import-aware (F14 machinery) |
| `this.x = boundVar` where `boundVar` holds a construction result (`new`/`lookup()`/chain/fork/merge/call) | the bound type's instance type (value-scope binding) — bindings surface lexically AFTER the binding statement; within the same constructor body a fresh binding is not yet visible to the handler's own extraction |
| async / sync constructor functions | same rules |

An existing annotation always beats a weaker inference: `unknown` (and `unknown`-bearing guesses like `Array<unknown>`) never overwrites a known type — `Record<string, unknown>` IS a known type — and an overwrite never drops an optionality modifier.

**Method/member return annotations** follow an emission law (0.2.0 behavior, restored after the F10 bare-name ban overshot): an annotation — or any type argument inside it — that resolves to a mnemonica graph type emits the generated alias (`SomeEntry[]` → `Array<EDSRoot_SomeEntry>`; generated-alias spellings resolve via the underscore→dotted law). `InstanceType<typeof X>` — directly or through a local alias (`XInstance = InstanceType<typeof X>`) — drops the wrapper and emits the generated alias (`Definitions_DefinitionEntry`), since the alias already IS the instance type; when X does not resolve to a graph type the WHOLE expression degrades to `unknown` — `InstanceType<unknown>` is invalid TypeScript (TS2344) and is never emitted. An outer generic that is a non-graph **ambient/lib** construct (`MapIterator`, lib helpers — not declared in any analyzed project file) is emitted **verbatim** with inner graph aliases resolved, since it needs no import in the generated file. A **project-local** non-graph name stays `unknown` — the self-contained `types.ts` can carry neither the bare name nor an import (ambiguity between same-named project declarations is the fatal class, as elsewhere). This law covers method/member return annotations; constructor-signature parameters keep their accepted mirror policy.

When inference fails the property's type falls back to `unknown` (or `any` in some Topologica paths) — safe, and you can refine manually.

### Referenced types in constructor signatures

A constructor parameter that references a named type (`record: SharedShape`) resolves **through the importing file's own import statements** — relative and tsconfig-paths imports are followed to the declaration (chasing re-export barrels), and imported classes/interfaces/type aliases with extractable fields are expanded inline, **inherited members included**: `extends` chains are walked (depth-bounded, cycle-guarded) and parent fields merge with the declaration's own fields overriding on name clash. A field typed by a `typeof` query over a module-level const array (`status?: typeof statusList[number]`) expands to the element literal union (`status?: 'active' | 'closed'`); the value-level twin — element access over a const-asserted literal array (`(<const>['active', 'not_active', 'hold'])[0]`, `([…] as const)[1]`, or a tracked module const used as `x[0]`) — infers the element's literal type the same way; any other `typeof` source degrades that field to `unknown` — a bare `typeof name` is never emitted, since the generated file has no imports to resolve it against. An import is never shadowed by a same-named declaration elsewhere in the program. A reference that resolves not at all (a ghost name, declared nowhere) emits `unknown` — generated `.tactica/types.ts` carries no import statements of its own, so a bare unresolvable name is never emitted. A reference that resolves *ambiguously* — several of your project's files declare the name and no import chooses between them — is **fatal** like the mnemonica-graph identity law below: tactica prints the reference site and every declaration site, exits non-zero, and writes no output. An import anchoring the reference is never ambiguity (the import wins, duplicate declarations or not), and package-declared same-named types never count — a user-local declaration always wins over a node_modules `.d.ts`. Two same-named interfaces in one file are legal TypeScript merging, not ambiguity (see Known Limitations for the last-wins caveat).

**Ambiguous plain-TypeScript reference — fails, and how to fix it.** Two plain interfaces named `SharedShape` exist in different files, and a third file references a bare `SharedShape` with nothing anchoring it:

```ts
// a.ts                              // b.ts
export interface SharedShape {      export interface SharedShape {
	a: string;                       	b: number;
}                                    }

// consumer.ts — FATAL: which SharedShape?
import { define } from 'mnemonica';

export const Crate = define('Crate', function (this: Crate, data: SharedShape) {
	this.item = data;
});
```

```
tactica: Ambiguous reference to type 'SharedShape': 2 declarations share the name and no import disambiguates — import the one you mean
  at src/consumer.ts:6:67
  at /abs/path/src/a.ts:1:1
  at /abs/path/src/b.ts:1:1
tactica: aborting — 1 resolution failure(s); no .tactica output written
```

Fix it by importing the declaration you mean — the file's own import wins over every other tier:

```ts
// consumer.ts — OK: the import anchors SharedShape → a.ts
import { define } from 'mnemonica';
import { SharedShape } from './a';

export const Crate = define('Crate', function (this: Crate, data: SharedShape) {
	this.item = data; // item: { a: string }
});
```

Qualified references through a namespace import resolve one level per segment: `models.SharedShape` finds the declaration in the namespace import's module; multi-level paths (`holders.Inner.Crate`, `barrel.Deep.Gadget`) descend through namespace declarations, `export * as ns from '…'` barrels, and named re-exports of namespaces — each segment disambiguates, so two namespaces may declare the same name without colliding. What is *not* followed: ambient string-named modules (`declare module '…'`), default-export shapes behind a namespace segment, and type-only constructs with no extractable fields (unions of literals, mapped types) — those emit `unknown` like any other unresolvable reference.

References to **mnemonica graph types** (types declared via `define()`, as opposed to plain TypeScript declarations) follow the runtime lookup law instead: the file's own value bindings and imports anchor the name first, then the defining type's own chain relative-first, then its collection's roots, then a program-wide search that must be unique. Same-namespace duplicate definitions (which the mnemonica runtime rejects with `ALREADY_DECLARED`) and graph references that stay ambiguous or unresolved are fatal: tactica prints every location, exits non-zero, and writes no `.tactica` output at all.

**Ambiguous reference — fails, and how to fix it.** Two types named `Token` exist under different parents, and a third file references a bare `Token` with nothing anchoring it:

```ts
// defs.ts
export const Holder = define('Holder', function (this: Holder) { /* … */ });
export const Token = Holder.define('Token', function (this: Token, data: { mark: string }) { /* … */ });

// other.ts
export const Other = define('Other', function (this: Other) { /* … */ });
Other.define('Token', function (this: Token, data: { hue: string }) { /* … */ });

// consumer.ts — FATAL: which Token?
export const Crate = define('Crate', function (this: Crate, data: Token) {
	this.item = data;
});
```

```
tactica: Ambiguous reference to mnemonica type 'Token': 2 types share the name and neither the parent chain nor the imports disambiguate
  at src/consumer.ts:7:67
  at src/defs.ts:8:29
  at src/other.ts:9:7
tactica: aborting — 1 resolution failure(s); no .tactica output written
```

Fix it by anchoring the reference — either import the constructor you mean (the import wins over every other tier), or use the full generated name:

```ts
// consumer.ts — OK: the import anchors Token → Holder.Token
import { Token } from './defs';
export const Crate = define('Crate', function (this: Crate, data: Token) {
	this.item = data;
});

// or — OK: fully-qualified generated type name
export const Crate = define('Crate', function (this: Crate, data: Holder_Token) {
	this.item = data;
});
```

**Duplicate in one namespace — fails, and there is only one fix.** Two types with the same name under the same parent (or two same-named roots) are what the mnemonica runtime rejects with `ALREADY_DECLARED`; tactica fails the generation instead of emitting a wrong graph:

```ts
// dup-a.ts                     // dup-b.ts
export const A = define(        export const B = define(
	'DupRoot', …);              	'DupRoot', …);
```

```
tactica: Duplicate definition of 'DupRoot' in one namespace — the mnemonica runtime would throw ALREADY_DECLARED
  at src/dup-a.ts:3:22
  at src/dup-b.ts:6:23
tactica: aborting — 1 resolution failure(s); no .tactica output written
```

Rename one of them. Same-named types under **different** parents (`User.Address` and `Company.Address`) are legal mnemonica and never reported.

**Unresolved `lookup()` path — fails, with a did-you-mean.** Literal `lookup()` paths are validated against the complete graph after analysis. A path matching no type is what the runtime answers with `undefined` — the `TypeError` arrives one line later at the `new` — so it is fatal too, and same-named types elsewhere in the graph are listed as candidates:

```ts
// consumer.ts — FATAL: no root 'Token'; Holder.Token and Other.Token exist
const TokenCtor = lookup('Token');
export const instance = new TokenCtor({ mark: 'x' });
```

```
tactica: Unresolved lookup of mnemonica type 'Token': the runtime would return undefined — 2 graph type(s) carry the name off-root (Holder.Token, Other.Token); use the full dotted path
  at src/consumer.ts:6:19
  at src/defs.ts:8:29
  at src/other.ts:9:7
tactica: aborting — 1 resolution failure(s); no .tactica output written
```

```ts
// OK: dotted absolute path, or receiver-relative resolution
const ByPath     = lookup('Holder.Token');
const ByReceiver = Holder.lookup('Token');
```

Non-literal lookup arguments (computed strings) stay best-effort and are not validated.

## API Reference

### `MnemonicaAnalyzer`

```ts
class MnemonicaAnalyzer {
    constructor(program?: ts.Program, plugins?: TacticaPlugin[]);

    analyzeFile(sourceFile: ts.SourceFile): AnalyzeResult;
    analyzeSource(sourceCode: string, fileName?: string): AnalyzeResult;

    resetUsages(): void;                    // call between definition pass and usage pass
    addTopologicaType(fullPath: string, node: TypeNode): void;

    getGraph(): TypeGraphImpl;
    getDefinitions(): Map<string, DefinitionInfo>;
    getUsages():      Map<string, UsageInfo[]>;
    getEDSUsages():   Map<string, EDSInfo[]>;
    getFlowUsages():  Map<string, FlowInfo[]>;
    getInstrumentationPoints(): InstrumentationPoint[];
    getResolutionErrors(): ResolutionError[];  // fatal duplicate/ambiguous graph + plain-TS references (hard-fail law)
}
```

### `TopologicaAnalyzer`

```ts
class TopologicaAnalyzer {
    analyzeDirectory(directoryPath: string): { types: Map<string, TypeNode>; errors: string[] };
    getGraph(): TypeGraphImpl;
    getErrors(): string[];
}
```

### `TypeGraphImpl`

```ts
class TypeGraphImpl implements TypeGraph {
    roots:    Map<string, TypeNode>;
    allTypes: Map<string, TypeNode>;

    addRoot(node: TypeNode): void;
    addChild(parent: TypeNode, child: TypeNode): void;
    findType(fullPath: string): TypeNode | undefined;
    findTypeByName(name: string): TypeNode | undefined;
    getAllTypes(): TypeNode[];
    clear(): void;

    *bfs(): Generator<TypeNode>;
    *dfs(node?: TypeNode): Generator<TypeNode>;

    static createNode(name, parent, sourceFile, line, column, collectionId?): TypeNode;
}
```

### `TypesGenerator`

```ts
class TypesGenerator {
    constructor(graph: TypeGraphImpl, esm?: boolean);

    generateTypesFile():           GeneratedTypes; // default mode → types.ts
    generateTypeRegistry():        GeneratedTypes; // default mode → registry.ts
    generateSingleType(node: TypeNode): string;
}
```

### `ModuleGraphBuilder`

Module-scope walker. Tracks every export/import binding of every module —
generically, not only mnemonica types — and resolves specifiers with
`ts.resolveModuleName` driven by the program's compilerOptions
(module resolution only, not a checker query).

```ts
class ModuleGraphBuilder {
    constructor(program?: ts.Program, compilerOptions?: ts.CompilerOptions);

    addFile(sourceFile: ts.SourceFile): ModuleInfo;   // call per file (definitions pass)
    build(definedTypesByFile?: Map<string, string[]>): ModuleGraph;
}
```

`ModuleGraph` = `{ modules: Map<absPath, ModuleInfo>, edges: CrossModuleUsage[], cycles: string[][] }`.
Each `ModuleBinding` carries `{ name, kind: 'function'|'class'|'const'|'type'|'unknown',
sourceModule (resolved project-relative path), importKind?, importAlias?, isReExport, external? }`.
Node.js builtins (`'path'`, `'node:fs'`, …) are skipped entirely and recorded
only in the module's `builtinSpecifiers`; bindings resolved into `node_modules`
carry `external: true` and never enter `dependencies`. Re-export chains
(barrels, `export * from`) are chased to the origin module when producing
`edges`; circular imports are recorded in `cycles`, never treated as errors.
Unused-export detection is internal only — nothing about it is emitted.

### `LocalScopeWalker`

Local-scope walker. Tracks function/method/arrow scopes only (no block
scopes), plus one synthetic module scope per file. Variables carry
`isParameter`, `isMutable` (const vs let/var; `this` parameters are
immutable), and `reassignments` — every reassignment site of a mutable
binding is a flow-termination point where downstream walking stops.

```ts
class LocalScopeWalker {
    addFile(sourceFile: ts.SourceFile): void;         // call per file
    build(resolver?: ScopeTypeResolver): ScopeAnalysis;
    findHolderScopeId(location: string): string | undefined;

    static attachHolderScopeIds(usages: Map<string, UsageInfo[]>, walker: LocalScopeWalker): void;
}

interface ScopeTypeResolver {
    resolveByName(name: string): string | undefined;  // bare name → mnemonica fullPath
    hasPath(fullPath: string): boolean;
}
```

`ScopeAnalysis` = `{ scopes: Map<scopeId, ScopeInfo>, variables: Map<'scopeId#name', ScopeVariable> }`.
Scope ids: module scope = file path; function scopes = `file:line:col`.
Labels: functions by name, methods as `Class.method`, arrows by the binding
they are assigned to, anonymous holders as `file:line`. Never relies on
`node.parent` (program files can be unbound).

### `TypesWriter`

```ts
class TypesWriter {
    constructor(outputDir?: string);

    writeTypesFile(generated: GeneratedTypes): string;          // → outputDir/types.ts
    writeTo(filename: string, content: string): string;         // → outputDir/<filename>

    writeDefinitionsFile(map: Map<string, DefinitionInfo>, graph?: TypeGraph): string; // → outputDir/definitions.json (graph adds fields/args)
    writeUsagesFile     (map: Map<string, UsageInfo[]>):    string; // → outputDir/usages.json
    writeEDSFile        (map: Map<string, EDSInfo[]>):      string; // → outputDir/eds.json
    writeFlowFile       (map: Map<string, FlowInfo[]>):     string; // → outputDir/flow.json
    writeInstrumentationFile(points: InstrumentationPoint[], creationGraph?: CreationGraph): string; // → outputDir/instrumentation.json
    writeControlFile      (points: InstrumentationPoint[], callers: CreationGraph): string; // → outputDir/control.json
    writeModulesFile      (graph: ModuleGraph):             string; // → outputDir/modules.json
    writeScopesFile       (analysis: ScopeAnalysis):        string; // → outputDir/scopes.json

    write(generated: GeneratedTypes): string; // legacy alias for writeTypesFile
    begin(): void;     // open a run: the write methods hold their files
    commit(): boolean; // write them all, or none when only generatedAt differs; true when written
    clean(): void;
    getOutputDir(): string;
}
```

### Types

`TacticaConfig`, `TypeNode`, `TypeGraph`, `PropertyInfo`, `ConstructorParamInfo`, `AnalyzeResult`, `AnalyzeError`, `GeneratedTypes`, `DefinitionInfo`, `DefinitionField`, `DefinitionArg`, `UsageInfo`, `UsagesJson`, `DefinitionsJson`, `EDSInfo`, `EDSJson`, `EDSKind`, `FlowInfo`, `FlowJson`, `FlowKind`, `InstrumentationKind`, `InstrumentationScope`, `InstrumentationPoint`, `InstrumentationJson`, `ControlJson`, `ModuleBindingKind`, `ModuleImportKind`, `ModuleBinding`, `ModuleInfo`, `CrossModuleUsage`, `ModuleGraph`, `ModulesJson`, `ScopeKind`, `ScopeInfo`, `ScopeVariable`, `ScopeAnalysis`, `ScopesJson`, `CreationGraphNode`, `CreationGraphEdge`, `CreationAnchor`, `CreationGraph`, `TacticaPlugin`, `InstrumentationVocabulary` — all exported from `@mnemonica/tactica`. See [`src/types.ts`](src/types.ts) for the full schema. The `mergeTacticaPlugins(plugins)` helper merges plugin vocabulary the same way the analyzer does.

## EDS (Execution Data Storage) Tracking

When enabled, tactica detects execution-flow patterns alongside type definitions. Each detection emits a record into `.tactica/eds.json`.

| Function | EDS kind | Description |
|---|---|---|
| `wrap(fn)`, `wrapConstructorArg(fn, parent)`, `upgradeConstructorArg(arg, inst)`, `wrapInstanceMethods(obj)` | `wrap` | Wrap a function / constructor argument / instance methods for context propagation and tracing (`@mnemonica/dive`) |
| `current()`, `getErrorInstance(err)`, `getFlow(target?)` | `contextConsume` | Read the current context, the error-pinned instance, or the recorded flow (`@mnemonica/dive`) |
| `attachHooks(collection)` | `hookAttach` | Wire a TypesCollection to dive's lifecycle tracing (`@mnemonica/otel`) |

`eds.json` structure:

```json
{
    "version": "1.0",
    "generatedAt": "2026-05-22T…",
    "eds": {
        "UserEntity": [
            {
                "location": "src/queue.ts:45:12",
                "kind": "wrap",
                "code": "wrap(process)",
                "targetType": "UserEntity"
            }
        ]
    }
}
```

`wrap` entries additionally carry graph-join fields (all optional, additive):

- `label` — the label string literal of `wrap(fn, …, 'label')` when statically visible.
- `callbackScopeId` — the scopeId (scopes.json) of the wrapped callback's own scope; the callback is what the wrapper runs, so graph consumers join on it first.
- `instanceArg` — the identifier passed as the instance/context argument (`user` in `wrap(fn, user)`), when it is one.
- `scopeId` — the scopeId of the scope holding the wrap call site (fallback join).
- `wrapsTypePath` — the mnemonica fullPath of the instance argument, resolved through the scope-variable chain (innermost binding wins; an untyped local shadows a typed outer one rather than being guessed).
- `via` — the location of the enclosing wrap site when the call is nested inside another wrapped body (or returns a function): the wrappers-graph generation chain is built from it.
- `scope` — the enclosing mnemonica type path. Lexical scoping (the owning `define()`/`lazy()` handler or `@decorate()`-ed class) wins; a wrap site outside any handler — the fire-and-forget-wrapper shape — is attributed through its instance/context argument (a tracked assignment like `const holder = new Holder(…)`, the enclosing function's parameter annotation resolved through the graph law, or a `let`/`var`/`const` declaration with an EXPLICIT type annotation like `let updateCommitted: LedgerUpdate;` — declaration-site typing only, no flow analysis; the annotation may be the type name or the generated nested-type alias (`UpdatePay_SomeTerminal`, mapped by the underscore→dotted naming law)); the wrap CALLEE identifier also follows a `let`/`var` binding to its first statically-visible in-scope assignment — the catch-guard pattern (`let fn; try { fn = new T(…) } catch { return } wrap(fn, …)`) attributes as `T`, while closure-only assignments and never-assigned bindings stay `unknown` (function/class boundaries are not crossed). One discipline covers both wrap arguments: assignment evidence beats an explicit annotation claim (`let fn: T`, or a wrapper arriving as an annotated parameter) beats `unknown` — the annotation pins the type only when the assignment is not resolvable (a userland call return, say). Nested sites (function-valued returns, lexically nested wraps) inherit the causing wrap site's scope down the `via` chain. An UNANNOTATED `let`/`var` still buckets under `unknown` (the analyzer does not track assignments flow-sensitively) — a `const` with an analyzable initializer stays the recommended discipline. Sites attributable to nothing stay under the `unknown` key with `scope` absent.

## Instrumentation Points

Tactica statically detects framework lifecycle crossroads — interceptors, guards, pipes, exception filters, middleware — through plugin-supplied vocabulary, and always emits `.tactica/instrumentation.json`. **Tactica core ships no framework vocabulary**: detection is driven entirely by plugins, so with no plugins loaded `points` is `[]`. Framework adapters ship a plugin; projects enable it through a `.tactica.js` (or `tactica.config.js`) config file next to `tsconfig.json`:

```js
// .tactica.js
module.exports = {
    plugins: [ '@mnemonica/example-adapter/tactica' ],
};
```

Plugin entries are module specifiers (required relative to the config file) or inline plugin objects. A plugin is a plain object:

```ts
interface TacticaPlugin {
    name?: string;
    // `implements X` heritage matches: interface identifier -> kind
    instrumentationInterfaces?: Record<string, InstrumentationKind>;
    // `@X(Impl)` decorator sites: decorator identifier -> kind
    useDecorators?: Record<string, InstrumentationKind>;
    // `{ provide: TOKEN, useClass: Impl }` registrations: token identifier -> kind
    appTokens?: Record<string, InstrumentationKind>;
    // factory calls inside listed decorators' args: factory method name ->
    // kind + which factory-call argument holds the target class (default 0)
    // + whether the factory constructs that target (instantiation)
    decoratorArgFactories?: Record<string, { kind: InstrumentationKind; targetArg?: number; instantiation?: boolean }>;
    // opt in to shape-based `consumer.apply(Mw).forRoutes(...)` detection
    middlewareWiring?: boolean;
}
```

Programmatic callers pass plugins directly: `new MnemonicaAnalyzer(program, plugins)` or `run({ …, plugins })`; config-file plugins append after programmatic ones, and later plugins override earlier ones on the same identifier key. Detection covers:

- **Heritage** — `class X implements <plugin-listed interface>` (matched by interface identifier name). Bare declarations carry scope `module` (attachment statically unknown).
- **Decorator sites** — plugin-listed decorators on classes, methods, or method parameters, including inline instances (`@Register(new Impl(…))`). One point per referenced class; scope is `controller:<Name>` or `method:<Class>.<method>` (parameter-decorated sites take the enclosing method's scope — the attachment is the handler, not the argument name).
- **Decorator-arg factories** — a `CallExpression` argument of the form `<anything>.<factory>(…)` inside a listed decorator's args (class, method, or parameter position), e.g. `@UsePipes(mvp.forType(Dto))` and the parameter form `@Body(mvp.forType(Entity, Dto))`: when `<factory>` is plugin-listed, a point of the configured `kind` is emitted with the class in `targetArg` (default 0) as the target. Factory calls whose method name is not listed are ignored, as are listed factories whose configured position is not an identifier. Points resolve `location`/`code` to the target's declaration and dedupe exactly like other decorator sites. With `instantiation: true` the plugin declares that the factory constructs its target on the caller's behalf (a pipe running `new Target(body)` per request): when the target argument resolves to a defined type — a `lookup()` alias, a type name, or a type path — the factory call is also recorded in `usages.json` and `flow.json` as an `instantiation` of that type, `constructorText` being the argument text.
- **Global providers** — `{ provide: <plugin-listed token>, useClass: X }` object literals → scope `global`. `useExisting`/`useFactory` without `useClass` are skipped.
- **Middleware wiring** — `consumer.apply(Mw).forRoutes(...)` inside a class's `configure()` method → scope `module`, targets from `forRoutes` arguments when statically readable. Requires `middlewareWiring: true` from any loaded plugin.

When a referenced class is declared in the analyzed project, the point's `location`/`code` resolve to the class declaration; external classes keep the registration site. Points are deduped by `(kind, className, location, scope)` with `targets` merged — a class seen via both heritage and a decorator yields separate entries per scope, with the bare declaration carrying scope `module`.

`instrumentation.json` structure (v2):

```json
{
    "version": 2,
    "generatedAt": "2026-09-04T…",
    "points": [
        {
            "kind": "pipe",
            "className": "PayloadPipe",
            "location": "src/user.controller.ts:49:2",
            "code": "@RegisterPipe(new PayloadPipe({ transform: true }))",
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

## Creation graph (inside-out walk)

The `creationGraph` key is the third phase of the instrumentation walker: it starts at the certain points — every `usages.json` `instantiation` entry (each carries a `holderScopeId` into `scopes.json`) — and walks **outward**: who invokes or references the holder function, crossing files through `modules.json` (re-export barrels chased to the origin module), until no callers remain. Terminals are the **starters** (application entry points); the walk never assumes a linear type Trie (mnemonica `strictChain: false` permits cycles and out-of-order construction), so traversal is cycle-guarded and every anchor records the constructor expression actually used.

- **Nodes** are scopes (`module` / `function` / `method` / `arrow`), labeled like `scopes.json`; `starter: true` marks nodes with no discovered callers.
- **Edges** point `caller → callee`, where the callee is closer to the creation site.
- **Anchors** pin each creation site to its holder scope: `typePath`, the `constructorText` used, `rooted: true` for module-scope creations (a legitimate root or a developer error — labeled, not policed), and a `variable`/`terminatedAt` pair from a documented heuristic: the variable declared in the holder scope on the same line as the creation (typePath must match when known), with `terminatedAt` being that variable's first reassignment site — the flow-termination point where the walk stops following the binding.

Deliberate approximations (name-based): namespace imports count any reference to the alias once the namespace's module exposes the holder's export; method holders bind to their **class** name (that is what callers reference); any non-declaration identifier counts as a reference. Export wiring alone (`export { f }`, `export default f`) is not a caller — an importer's usage creates the edge.

## How It Works

1. **Parse** — load `tsconfig.json`, build a `ts.Program`, walk each source file's AST.
2. **Detect** — find `define()` and `@decorate()` calls, plus `lookup` lookups, `new` expressions, and EDS / flow patterns.
3. **Graph** — build a Trie of types in `TypeGraphImpl`, with parent links via the chain of `.define()` calls and `@decorate(Parent)` references.
4. **Generate** — emit `types.ts`, `registry.ts`, `index.ts`, plus `definitions.json`, `usages.json` (with `holderScopeId`), `flow.json`, `instrumentation.json`, `control.json`, `modules.json`, `scopes.json`, `hierarchy.json`/`hierarchy.txt`, `collections.json`, and optionally `eds.json`.
5. **Write** — files land in the output directory (default `.tactica/`).

```
Type Hierarchy (Trie)
├── UserType
│   ├── properties: { name: string }
│   └── AdminType
│       ├── properties: { role: string }
│       └── SuperAdminType
│           └── properties: { permissions: string[] }
└── JobType
    └── properties: { tasks: Task[] }
```

## Known Limitations

### Rest / spread parameters with tuple types

The analyzer cannot extract property types from rest parameters that use tuple types:

```ts
// ❌ Property types resolve to unknown
export const UserEntity = define('UserEntity', function (
    this: UserEntityInstance,
    ...args: [{ id: string; email: string; name: string }, ...unknown[]]
) {
    const data = args[0];
    Object.assign(this, data);
});
```

**Workaround:** use a direct parameter with the same type annotation.

### Deep nested property access

Multi-level property access in constructors falls back to `unknown`:

```ts
// ⚠️ this.name's inferred type is unknown
const UserType = define('UserType', function (data: { profile: { name: string } }) {
    this.name = data.profile.name;
});
```

**Workaround:** flatten the data structure or use a direct parameter.

### `exposeInstanceMethods` is not parsed

Mnemonica accepts the `exposeInstanceMethods` option at runtime, but tactica's `extractConfig()` only parses `strictChain` and `blockErrors` from `define()` options today. The runtime behavior is unaffected.

### Light checker use and fallback resolution

The checker-light reader handles written handler types and Promise results without resolving whole `define()` calls. Plain TypeScript references in constructor signatures resolve through the importing file's import statements first, then its local declarations, and only then a unique same-named declaration across the scanned files — so a reference whose name is genuinely absent (or lives behind unresolvable specifiers) resolves to `unknown`, while a name several of your own files declare with no import to disambiguate fails hard (see above). References to mnemonica graph types follow the path-aware lookup law described above and fail hard instead of degrading to `unknown`.

Two expansion boundaries stay name-based and deliberate: **heritage** — `extends` chains are walked through the same import-aware machinery (depth-capped, cycle-guarded), but bases that resolve to an external/node_modules declaration or to a non-identifier expression (mixin calls like `extends mixin(X)`) are not followed — their inherited fields simply stay absent, same as before the walk existed. And **`typeof` fields** — only module-level const arrays with statically visible literal elements expand to the literal union, with the index suffix consumed entirely (`typeof statusList[number]` emits exactly `'active' | 'not_active' | 'hold'`, never `'hold'[number]`). The value-level twin — element access over a const-asserted literal array (`(<const>[…])[0]`, `([…] as const)[1]`, tracked `x[0]`) — infers the element literal under the same rules; non-numeric, out-of-range, spread, or non-literal elements and general `<T>` assertions (as opposed to `<const>`) stay `unknown`. Any assertion spelling is tracked (`[…] as const`, `satisfies`, `<const>[…]`), and signed numeric literals keep their sign (`-1 | 1`). Cross-file only when the const is imported by the declaring file. Every other `typeof` source — and any indexed-access target that fails to resolve — degrades the whole expression to `unknown`: an index suffix glued onto a fallback type (`unknown[number]`) is invalid TypeScript and is never emitted. A sibling emission law governs method/member return annotations (0.2.0 behavior restored after the F10 bare-name ban overshot): inner type arguments resolving to graph types emit the generated aliases; `InstanceType<typeof X>` (directly or via a local alias) drops the wrapper and emits the alias — X unresolvable degrades the WHOLE expression to `unknown`, never `InstanceType<unknown>` (invalid TS, TS2344); a non-graph **ambient/lib** outer generic (`MapIterator`, lib helpers — not declared in any analyzed project file) emits verbatim with inner aliases resolved; a **project-local** non-graph name stays `unknown` (no imports in the generated file; same-named ambiguity is the fatal class). Constructor-signature parameters keep their accepted mirror policy and are not covered.

### Same-file interface merging is last-wins

Two same-named interfaces in ONE module are legal TypeScript declaration merging, and tactica does not treat them as ambiguity (the fatal class is same-named declarations across several files, unanchored by an import). Resolution keeps a single declaration per name per file, and it is the last one — members from earlier declarations are not combined:

```ts
// merged.ts — resolves to { b: number }; the `a: string` member is not picked up
export interface SharedShape { a: string; }
export interface SharedShape { b: number; }
```

**Workaround:** declare the merged shape once, or split the interfaces under distinct names and import the one you mean.

### Subtypes assigned on a constructor are not typed

At runtime, assigning a function to a constructor's property declares a subtype: `Root.Sub = function () {…}` is `Root.define('Sub', function () {…})`. Tactica does not detect the assignment form. In TypeScript it does not compile anyway — `define()`'s result has no `Sub` property (TS2339) — so it occurs only in JavaScript model files. Use `Root.define('Sub', …)` there for a typed subtype.

### Custom collection name conflicts

Custom collection types are isolated in the analyzer by their collection identity: each collection root lives under a `collectionId::`-prefixed full path, so two collections may both define a root type with the same name (e.g., both defining `'User'`) without overwriting each other — in the graph, in traversal, in `hierarchy.json`, and in generated output. By default custom-collection types are not emitted in `.tactica/types.ts` at all; with Option B they are emitted prefixed by their registry interface name, so they stay distinct there too.

## Troubleshooting

**Generated types are missing properties** — with a `this:` annotation, the annotation is the type: declare the missing fields there. Without one, make sure the data parameter has an inline / aliased type (`{ id: string }` or `Foo` where `type Foo = { id: string }`); property inference walks one level of indirection. For a derived type (an exported builder value), the fields are whatever the builder's own type carries.

**`new user.AdminType()` shows red squiggles** — confirm `.tactica/types.ts` is in your `tsconfig.json` `include`. If you use `lookup`, also import `.tactica/registry.ts` somewhere.

**`mnemographica` (VS Code extension) shows no graph** — confirm `.tactica/definitions.json` and `.tactica/types.ts` exist; run `npx tactica --verbose` to see what was discovered.

**`@mnemonica/dive` users**: EDS data should appear in `.tactica/eds.json`. If it's missing, run with `--eds --verbose` to force-enable and check the log.

## Testing

```bash
npm test                  # mocha + chai, all suites
npm run test:coverage     # nyc text report
npm run test:coverage:html  # nyc html report
```

## Related Projects

- [mnemonica](https://github.com/wentout/mnemonica) — the instance-inheritance runtime that this generator targets
- [typeomatica](https://github.com/wentout/typeomatica) — companion runtime type guards (`@Strict`, `BaseClass`)
- [@mnemonica/topologica](https://github.com/mythographica/topologica) — filesystem-based type discovery (consumed by tactica's `--topologica` mode)
- [mnemographica](https://github.com/mythographica/mnemographica) — VS Code extension that consumes tactica's `.tactica/` output for IDE features

## License

MIT
