import { expect } from 'chai';
import * as fs from 'fs';
import * as os from 'os';
import * as path from 'path';
import * as ts from 'typescript';
import { MnemonicaAnalyzer } from '../src/analyzer';
import { TypesGenerator } from '../src/generator';

describe('MnemonicaAnalyzer', () => {
	let analyzer: MnemonicaAnalyzer;

	beforeEach(() => {
		analyzer = new MnemonicaAnalyzer();
	});


	describe('define() calls', () => {
		it('should detect simple define() call', () => {
			const source = `
				const UserType = define('UserType', function () {
					this.name = '';
				});
			`;

			const result = analyzer.analyzeSource(source);

			expect(result.errors).to.have.length(0);
			expect(result.types).to.have.length(1);
			expect(result.types[ 0 ].name).to.equal('UserType');
		});

		it('should detect nested define() calls', () => {
			const source = `
				const ParentType = define('ParentType', function () {});
				const ChildType = ParentType.define('ChildType', function () {});
			`;

			const result = analyzer.analyzeSource(source);

			expect(result.errors).to.have.length(0);
			expect(result.types).to.have.length(2);
			expect(result.types[ 0 ].name).to.equal('ParentType');
			expect(result.types[ 1 ].name).to.equal('ChildType');
		});

		it('should handle variable name different from type name', () => {
			// This tests the fix for: const User = define('UserEntity', ...)
			// User.define('UserResponse', ...) should create UserEntity.UserResponse
			const source = `
				const User = define('UserEntity', function (data: { id: string }) {
					this.id = data.id;
				});
				
				const UserResponse = User.define('UserResponse', function (data: { id: string; type: string }) {
					this.id = data.id;
					this.type = data.type;
				});
			`;

			const result = analyzer.analyzeSource(source);

			expect(result.errors).to.have.length(0);
			expect(result.types).to.have.length(2);
			
			// Find the types by full path
			const userEntity = result.types.find(t => t.fullPath === 'UserEntity');
			const userResponse = result.types.find(t => t.fullPath === 'UserEntity.UserResponse');
			
			expect(userEntity).to.exist;
			expect(userResponse).to.exist;
			expect(userEntity?.name).to.equal('UserEntity');
			expect(userResponse?.name).to.equal('UserResponse');
		});

		it('should extract properties from constructor', () => {
			// Test that types are created for define calls with properties
			const source = `
				const UserType = define('UserType', function (data: any) {
					Object.assign(this, data);
				});
			`;

			const result = analyzer.analyzeSource(source);

			expect(result.types).to.have.length(1);
			const [ userType ] = result.types;
			expect(userType.name).to.equal('UserType');
		});

		it('should detect Object.assign pattern', () => {
			const source = `
				const UserType = define('UserType', function (data: any) {
					Object.assign(this, data);
				});
			`;

			const result = analyzer.analyzeSource(source);

			expect(result.types).to.have.length(1);
			expect(result.types[ 0 ].name).to.equal('UserType');
		});

		describe('object field type extraction', () => {
			it('should extract property types from inline object type in data parameter', () => {
				const source = `
					const UserType = define('UserType', function (data: { id: string; email: string; age: number }) {
						this.id = data.id;
						this.email = data.email;
						this.age = data.age;
					});
				`;

				const result = analyzer.analyzeSource(source);

				expect(result.types).to.have.length(1);
				const [ userType ] = result.types;
				expect(userType.properties.get('id')?.type).to.equal('string');
				expect(userType.properties.get('email')?.type).to.equal('string');
				expect(userType.properties.get('age')?.type).to.equal('number');
			});

			it('should extract array types from inline object type', () => {
				const source = `
					const UserType = define('UserType', function (data: { permissions: string[] }) {
						this.permissions = data.permissions;
					});
				`;

				const result = analyzer.analyzeSource(source);

				expect(result.types).to.have.length(1);
				const [ userType ] = result.types;
				expect(userType.properties.get('permissions')?.type).to.equal('Array<string>');
			});

			it('should fallback to initializer inference when data property type not found', () => {
				const source = `
					const UserType = define('UserType', function (data: { id: string }) {
						this.id = data.id;
						this.name = 'default';
					});
				`;

				const result = analyzer.analyzeSource(source);

				expect(result.types).to.have.length(1);
				const [ userType ] = result.types;
				expect(userType.properties.get('id')?.type).to.equal('string');
				expect(userType.properties.get('name')?.type).to.equal('string');
			});

			it('should not overwrite an annotated array-of-literal with an empty-array initializer inference', () => {
				// `this.items = []` infers 'Array<unknown>' — an unknown-bearing
				// type must not clobber the `this` annotation's
				// 'Array<{ id: number }>' (mnemographica Main.traceBuffer case)
				const source = `
					const ItemType = define('ItemType', function (this: { items: Array<{ id: number; parentId: number | null }> }, v: string) {
						this.items = [];
					});
				`;

				const result = analyzer.analyzeSource(source);

				expect(result.types).to.have.length(1);
				const [ itemType ] = result.types;
				expect(itemType.properties.get('items')?.type).to.equal('Array<{ id: number; parentId: number | null }>');
			});
		});

		describe('multiple parameters with different names', () => {
			it('should handle renamed data parameter', () => {
				const source = `
					const UserType = define('UserType', function (dataRenamed: { id: string; email: string }) {
						this.id = dataRenamed.id;
						this.email = dataRenamed.email;
					});
				`;

				const result = analyzer.analyzeSource(source);

				expect(result.types).to.have.length(1);
				const [ userType ] = result.types;
				expect(userType.properties.get('id')?.type).to.equal('string');
				expect(userType.properties.get('email')?.type).to.equal('string');
			});

			it('should handle 2 parameters with different names', () => {
				const source = `
					const UserType = define('UserType', function (first: { id: string }, second: { email: string }) {
						this.id = first.id;
						this.email = second.email;
					});
				`;

				const result = analyzer.analyzeSource(source);

				expect(result.types).to.have.length(1);
				const [ userType ] = result.types;
				expect(userType.properties.get('id')?.type).to.equal('string');
				expect(userType.properties.get('email')?.type).to.equal('string');
			});

			it('should handle 3 parameters with different names', () => {
				const source = `
					const UserType = define('UserType', function (a: { id: string }, b: { name: string }, c: { age: number }) {
						this.id = a.id;
						this.name = b.name;
						this.age = c.age;
					});
				`;

				const result = analyzer.analyzeSource(source);

				expect(result.types).to.have.length(1);
				const [ userType ] = result.types;
				expect(userType.properties.get('id')?.type).to.equal('string');
				expect(userType.properties.get('name')?.type).to.equal('string');
				expect(userType.properties.get('age')?.type).to.equal('number');
			});

			it('should handle parameters with underscore prefix', () => {
				const source = `
					const UserType = define('UserType', function (_data: { id: string; _private: boolean }) {
						this.id = _data.id;
						this._private = _data._private;
					});
				`;

				const result = analyzer.analyzeSource(source);

				expect(result.types).to.have.length(1);
				const [ userType ] = result.types;
				expect(userType.properties.get('id')?.type).to.equal('string');
				expect(userType.properties.get('_private')?.type).to.equal('boolean');
			});

			it('should handle fallback pattern (data.prop || [])', () => {
				const source = `
					const UserType = define('UserType', function (data: { permissions: string[] }) {
						this.permissions = data.permissions || [];
					});
				`;

				const result = analyzer.analyzeSource(source);

				expect(result.types).to.have.length(1);
				const [ userType ] = result.types;
				expect(userType.properties.get('permissions')?.type).to.equal('Array<string>');
			});
		});
	});

	describe('lazy() calls', () => {
		it('should detect named root lazy() call with class getter', () => {
			const source = `
				const LazyType = lazy('LazyType', () => class LazyType {
					value: number = 1;
				});
			`;

			const result = analyzer.analyzeSource(source);

			expect(result.errors).to.have.length(0);
			expect(result.types).to.have.length(1);
			const [ type ] = result.types;
			expect(type.name).to.equal('LazyType');
			expect(type.fullPath).to.equal('LazyType');
			expect(type.properties.get('value')?.type).to.equal('number');
		});

		it('should reject the unnamed root lazy() form with an analyzer error', () => {
			const source = `
				const MyType = lazy(() => function MyType(data: { id: string }) {
					this.id = data.id;
				});
			`;

			const result = analyzer.analyzeSource(source);

			// the runtime throws TYPENAME_MUST_BE_A_STRING for the unnamed
			// form — tactica generates no type for code that crashes
			expect(result.types).to.have.length(0);
			expect(result.errors).to.have.length(1);
			const [ error ] = result.errors;
			expect(error.message).to.equal('lazy() requires a type name: lazy(\'Name\', getter)');
			expect(error.line).to.equal(2);
			expect(error.column).to.equal(20);
		});

		it('should reject the unnamed method lazy() form (Type.lazy(getter))', () => {
			const source = `
				const Parent = define('Parent', function () {});
				const Child = Parent.lazy(() => class Child {});
			`;

			const result = analyzer.analyzeSource(source);

			// only the named Parent is generated
			expect(result.types.map(t => t.fullPath)).to.deep.equal([ 'Parent' ]);
			expect(result.errors).to.have.length(1);
			expect(result.errors[ 0 ].message).to.equal('lazy() requires a type name: lazy(\'Name\', getter)');
		});

		it('should reject the unnamed lazy.call() form (lazy.call(this, getter))', () => {
			const source = `
				const Parent = define('Parent', function () {});
				const Child = lazy.call(Parent, () => class Child {});
			`;

			const result = analyzer.analyzeSource(source);

			expect(result.types.map(t => t.fullPath)).to.deep.equal([ 'Parent' ]);
			expect(result.errors).to.have.length(1);
			expect(result.errors[ 0 ].message).to.equal('lazy() requires a type name: lazy(\'Name\', getter)');
		});

		it('should detect method lazy() call on a parent type', () => {
			const source = `
				const Parent = define('Parent', function () {});
				const Child = Parent.lazy('Child', () => class Child {
					name: string = '';
				});
			`;

			const result = analyzer.analyzeSource(source);

			expect(result.errors).to.have.length(0);
			expect(result.types).to.have.length(2);
			const child = result.types.find(t => t.fullPath === 'Parent.Child');
			expect(child).to.exist;
			expect(child?.name).to.equal('Child');
			expect(child?.properties.get('name')?.type).to.equal('string');
		});

		it('should detect mnemonica.lazy() call', () => {
			const source = `
				import { mnemonica } from 'mnemonica';
				const Root = mnemonica.lazy('Root', () => class Root {
					x: number = 0;
				});
			`;

			const result = analyzer.analyzeSource(source);

			expect(result.errors).to.have.length(0);
			expect(result.types).to.have.length(1);
			const [ type ] = result.types;
			expect(type.name).to.equal('Root');
			expect(type.fullPath).to.equal('Root');
			expect(type.properties.get('x')?.type).to.equal('number');
		});

		it('should detect lazy.call() with fields and config', () => {
			const source = `
				const Parent = define('Parent', function () {});
				const Child = lazy.call(Parent, 'Child', () => class Child {
					age: number = 0;
				}, { strictChain: false, blockErrors: true });
			`;

			const result = analyzer.analyzeSource(source);

			expect(result.errors).to.have.length(0);
			expect(result.types).to.have.length(2);
			const child = result.types.find(t => t.fullPath === 'Parent.Child');
			expect(child).to.exist;
			expect(child?.name).to.equal('Child');
			expect(child?.properties.get('age')?.type).to.equal('number');
			const definition = analyzer.getDefinitions().get('Parent.Child');
			expect(definition?.strictChain).to.equal(false);
			expect(definition?.blockErrors).to.equal(true);
		});

		it('should not generate types for removed source-argument define() or lazy()', () => {
			const source = `
				const Parent = define('Parent', function () {});
				const DefinedChild = define(Parent, 'DefinedChild', function () {});
				const LazyChild = lazy(Parent, 'LazyChild', () => class LazyChild {});
			`;

			const result = analyzer.analyzeSource(source);

			expect(result.types.map(t => t.fullPath)).to.deep.equal([ 'Parent' ]);
			expect(result.errors).to.have.length(2);
		});

		it('should reject define.call() and lazy.call() with a computed this', () => {
			const source = `
				import { define, lazy, mnemonica } from 'mnemonica';
				const App = mnemonica.define('Widget', function () {});
				const Part = define.call(App.lookup('Widget'), 'Part', function () {});
				const LazyPart = lazy.call(App.lookup('Widget'), 'LazyPart', () => class LazyPart {});
			`;

			const result = analyzer.analyzeSource(source);

			expect(result.types.map(t => t.fullPath)).to.deep.equal([ 'Widget' ]);
			expect(result.errors.map(error => error.message)).to.deep.equal([
				'Skipping type \'Part\': parent type is unknown',
				'Skipping type \'LazyPart\': parent type is unknown',
			]);
		});

		it('should handle define().lazy() chain', () => {
			const source = `
				const A = define('A', function () {});
				const B = A.lazy('B', () => class B {
					value: string = '';
				});
			`;

			const result = analyzer.analyzeSource(source);

			expect(result.errors).to.have.length(0);
			expect(result.types).to.have.length(2);
			const b = result.types.find(t => t.fullPath === 'A.B');
			expect(b).to.exist;
			expect(b?.name).to.equal('B');
		});

		it('should handle lazy().define() chain', () => {
			const source = `
				const A = lazy('A', () => class A {});
				const B = A.define('B', function () {});
			`;

			const result = analyzer.analyzeSource(source);

			expect(result.errors).to.have.length(0);
			expect(result.types).to.have.length(2);
			const b = result.types.find(t => t.fullPath === 'A.B');
			expect(b).to.exist;
			expect(b?.name).to.equal('B');
		});

		it('should extract constructor params from lazy class getter', () => {
			const source = `
				const UserType = lazy('UserType', () => class UserType {
					constructor(data: { id: string }) {}
					id: string = '';
				});
			`;

			const result = analyzer.analyzeSource(source);

			expect(result.errors).to.have.length(0);
			expect(result.types).to.have.length(1);
			const [ type ] = result.types;
			const params = type.constructorParams || [];
			expect(params).to.have.length(1);
			expect(params[ 0 ].name).to.equal('data');
			expect(params[ 0 ].type).to.equal('{ id: string }');
		});
	});

	describe('decorate() decorator', () => {
		it('should detect @decorate() on class', () => {
			const source = `
				@decorate()
				class MyClass {
					value: number = 123;
				}
			`;

			const result = analyzer.analyzeSource(source);

			expect(result.errors).to.have.length(0);
			expect(result.types).to.have.length(1);
			expect(result.types[ 0 ].name).to.equal('MyClass');
		});

		it('should extract class properties', () => {
			const source = `
				@decorate()
				class User {
					name: string = '';
					email: string = '';
				}
			`;

			const result = analyzer.analyzeSource(source);

			expect(result.types).to.have.length(1);
			const [ user ] = result.types;
			expect(user.properties.has('name')).to.be.true;
			expect(user.properties.has('email')).to.be.true;
		});
	});

	describe('computed define names over const object keys', () => {
		it('should expand a keyof helper parameter without binding or emitting the phases', () => {
			const source = `
				import { mnemonica } from 'mnemonica';
				const Data = {
					Prepare: { step: 1 },
					Produce: { step: 2 },
				};
				type PhaseName = keyof typeof Data;
				const holder = <D extends object>() => function (this: D, data: D) {
					Object.assign(this, data);
				};
				const Run = mnemonica.define('Run', holder<{ id: string }>());
				const definePhase = (name: PhaseName) => {
					const result = Run.define(name, holder<typeof Data[typeof name]>());
					const After = result.define('After', function () {});
					return result;
				};
				for (const key of Object.keys(Data)) {
					definePhase(key);
				}
			`;

			const result = analyzer.analyzeSource(source);
			expect(result.errors).to.have.length(1);
			expect(result.errors[ 0 ].message).to.equal('Skipping type \'After\': parent type is unknown');
			const graph = analyzer.getGraph();
			const run = graph.findType('Run');
			expect(run).to.exist;
			expect(Array.from(run!.children.keys())).to.deep.equal([ 'Prepare', 'Produce' ]);
			expect(graph.findType('Run.Prepare')?.parent).to.equal(run);
			expect(graph.findType('Run.Produce')?.parent).to.equal(run);
			expect(analyzer.getDefinitions().get('Run.Prepare')?.parent).to.equal('Run');
			expect(analyzer.getDefinitions().get('Run.Produce')?.parent).to.equal('Run');

			// The local result is not the last expanded key.
			expect(graph.findType('After')?.parent).to.equal(undefined);
			expect(graph.findType('Run.Produce.After')).to.equal(undefined);

			// Looped names are metadata-only in every collection.
			const generator = new TypesGenerator(graph);
			const registry = generator.generateTypeRegistry().content;
			const types = generator.generateTypesFile().content;
			expect(registry).to.not.include('Run.Prepare');
			expect(registry).to.not.include('Run.Produce');
			expect(types).to.not.include('Run_Prepare');
			expect(types).to.not.include('Run_Produce');
			expect(types).to.not.include('Prepare:');
			expect(types).to.not.include('Produce:');
		});

		it('should expand a direct guarded Object.keys loop in declaration order', () => {
			const source = `
				import { mnemonica } from 'mnemonica';
				const Data = {
					Prepare: { step: 1 },
					Produce: { step: 2 },
				};
				type PhaseName = keyof typeof Data;
				const Run = mnemonica.define('Run', function () {});
				const isPhaseName = (key: string): key is PhaseName => {
					return Object.prototype.hasOwnProperty.call(Data, key);
				};
				for (const key of Object.keys(Data)) {
					if (isPhaseName(key)) {
						Run.define(key, function () {});
					}
				}
			`;

			const result = analyzer.analyzeSource(source);
			expect(result.errors).to.have.length(0);
			const run = analyzer.getGraph().findType('Run');
			expect(run).to.exist;
			expect(Array.from(run!.children.keys())).to.deep.equal([ 'Prepare', 'Produce' ]);
		});

		it('should keep loop keys at root when a type variable has the same name', () => {
			const source = `
				const key = define('Key', function () {});
				const Data = { Alpha: 1, Beta: 2 };
				for (const key of Object.keys(Data)) {
					define(key, function () {});
				}
			`;

			const result = analyzer.analyzeSource(source);

			expect(result.errors).to.have.length(0);
			expect(result.types.map(t => t.fullPath)).to.deep.equal([ 'Key', 'Alpha', 'Beta' ]);
			expect(analyzer.getGraph().findType('Key.Alpha')).to.equal(undefined);
		});

		it('should accept inline keyof and keep the per-key duplicate law', () => {
			const source = `
				import { mnemonica } from 'mnemonica';
				const Data = {
					Prepare: { step: 1 },
					Produce: { step: 2 },
				};
				const Run = mnemonica.define('Run', function () {});
				Run.define('Prepare', function () {});
				const definePhase = (name: keyof typeof Data) => {
					Run.define(name, function () {});
				};
				for (const key of Object.keys(Data)) {
					definePhase(key);
				}
			`;

			analyzer.analyzeSource(source);
			const errors = analyzer.getResolutionErrors();
			expect(errors).to.have.length(1);
			expect(errors[ 0 ].message).to.include('Duplicate definition of \'Run.Prepare\'');
		});

		it('should keep warning and skipping a broad computed name', () => {
			const source = `
				import { mnemonica } from 'mnemonica';
				const Run = mnemonica.define('Run', function () {});
				const name: string = 'Prepare';
				Run.define(name, function () {});
			`;

			const result = analyzer.analyzeSource(source);
			expect(result.errors).to.have.length(1);
			expect(result.errors[ 0 ].message).to.include('Could not extract type name');
			expect(analyzer.getGraph().findType('Run.Prepare')).to.equal(undefined);
		});
	});

	describe('graph structure', () => {
		it('should build correct type hierarchy', () => {
			const source = `
				const A = define('A', function () {});
				const B = A.define('B', function () {});
				const C = B.define('C', function () {});
			`;

			analyzer.analyzeSource(source);
			const graph = analyzer.getGraph();

			// Note: In single-pass analysis without TS program binding,
			// nested types are registered as roots. The parent-child
			// relationship requires multi-pass analysis with type checker.
			const allTypes = graph.getAllTypes();
			expect(allTypes.length).to.be.at.least(3);
			expect(allTypes.some(t => t.name === 'A')).to.be.true;
			expect(allTypes.some(t => t.name === 'B')).to.be.true;
			expect(allTypes.some(t => t.name === 'C')).to.be.true;
		});
	});
	
	describe('type inference from initializers', () => {
		describe('BinaryExpression arithmetic operations', () => {
			it('should infer number type from addition', () => {
				const source = `
						const CalcType = define('CalcType', function (data: { a: number; b: number }) {
							this.sum = data.a + data.b;
						});
					`;
	
				const result = analyzer.analyzeSource(source);
	
				expect(result.types).to.have.length(1);
				const [ type ] = result.types;
				expect(type.properties.get('sum')?.type).to.equal('number');
			});
	
			it('should infer number type from subtraction', () => {
				const source = `
						const CalcType = define('CalcType', function (data: { a: number; b: number }) {
							this.diff = data.a - data.b;
						});
					`;
	
				const result = analyzer.analyzeSource(source);
	
				expect(result.types).to.have.length(1);
				const [ type ] = result.types;
				expect(type.properties.get('diff')?.type).to.equal('number');
			});
	
			it('should infer number type from multiplication', () => {
				const source = `
						const CalcType = define('CalcType', function (data: { a: number; b: number }) {
							this.product = data.a * data.b;
						});
					`;
	
				const result = analyzer.analyzeSource(source);
	
				expect(result.types).to.have.length(1);
				const [ type ] = result.types;
				expect(type.properties.get('product')?.type).to.equal('number');
			});
	
			it('should infer number type from division', () => {
				const source = `
						const CalcType = define('CalcType', function (data: { a: number; b: number }) {
							this.quotient = data.a / data.b;
						});
					`;
	
				const result = analyzer.analyzeSource(source);
	
				expect(result.types).to.have.length(1);
				const [ type ] = result.types;
				expect(type.properties.get('quotient')?.type).to.equal('number');
			});
	
			it('should infer number type from mixed arithmetic', () => {
				const source = `
						const CalcType = define('CalcType', function (data: { x: number; y: number; z: number }) {
							this.result = (data.x + data.y) * data.z;
						});
					`;
	
				const result = analyzer.analyzeSource(source);
	
				expect(result.types).to.have.length(1);
				const [ type ] = result.types;
				expect(type.properties.get('result')?.type).to.equal('number');
			});
		});
	
		describe('PropertyAccessExpression from typed parameters', () => {
			it('should infer type from data parameter property access', () => {
				const source = `
						const UserType = define('UserType', function (data: { id: string; count: number; active: boolean }) {
							this.userId = data.id;
							this.counter = data.count;
							this.isActive = data.active;
						});
					`;
	
				const result = analyzer.analyzeSource(source);
	
				expect(result.types).to.have.length(1);
				const [ type ] = result.types;
				expect(type.properties.get('userId')?.type).to.equal('string');
				expect(type.properties.get('counter')?.type).to.equal('number');
				expect(type.properties.get('isActive')?.type).to.equal('boolean');
			});
	
			it('should infer array type from data parameter property access', () => {
				const source = `
						const UserType = define('UserType', function (data: { tags: string[] }) {
							this.tags = data.tags;
						});
					`;
	
				const result = analyzer.analyzeSource(source);
	
				expect(result.types).to.have.length(1);
				const [ type ] = result.types;
				expect(type.properties.get('tags')?.type).to.equal('Array<string>');
			});
	
			it('should infer nested property access types', () => {
				const source = `
						const UserType = define('UserType', function (userData: { profile: { name: string } }) {
							this.name = userData.profile.name;
						});
					`;
	
				const result = analyzer.analyzeSource(source);
	
				expect(result.types).to.have.length(1);
				const [ type ] = result.types;
				// Note: Deep nested property access returns 'unknown' - not yet implemented
				expect(type.properties.get('name')?.type).to.equal('unknown');
			});
		});
	
		describe('Identifier direct parameter lookup', () => {
			it('should infer type from direct parameter assignment', () => {
				const source = `
						const UserType = define('UserType', function (name: string) {
							this.name = name;
						});
					`;
	
				const result = analyzer.analyzeSource(source);
	
				expect(result.types).to.have.length(1);
				const [ type ] = result.types;
				expect(type.properties.get('name')?.type).to.equal('string');
			});
	
			it('should infer number type from direct parameter assignment', () => {
				const source = `
						const UserType = define('UserType', function (age: number) {
							this.age = age;
						});
					`;
	
				const result = analyzer.analyzeSource(source);
	
				expect(result.types).to.have.length(1);
				const [ type ] = result.types;
				expect(type.properties.get('age')?.type).to.equal('number');
			});
	
			it('should infer boolean type from direct parameter assignment', () => {
				const source = `
						const UserType = define('UserType', function (active: boolean) {
							this.active = active;
						});
					`;
	
				const result = analyzer.analyzeSource(source);
	
				expect(result.types).to.have.length(1);
				const [ type ] = result.types;
				expect(type.properties.get('active')?.type).to.equal('boolean');
			});
		});
	
		describe('CallExpression return type inference', () => {
			it('should infer number type from Date.now()', () => {
				const source = `
						const TimestampType = define('TimestampType', function () {
							this.createdAt = Date.now();
						});
					`;
	
				const result = analyzer.analyzeSource(source);
	
				expect(result.types).to.have.length(1);
				const [ type ] = result.types;
				expect(type.properties.get('createdAt')?.type).to.equal('number');
			});
	
			it('should infer number type from parseInt()', () => {
				const source = `
						const UserType = define('UserType', function (data: { id: string }) {
							this.id = parseInt(data.id);
						});
					`;
	
				const result = analyzer.analyzeSource(source);
	
				expect(result.types).to.have.length(1);
				const [ type ] = result.types;
				expect(type.properties.get('id')?.type).to.equal('number');
			});
	
			it('should infer number type from parseFloat()', () => {
				const source = `
						const UserType = define('UserType', function (data: { value: string }) {
							this.value = parseFloat(data.value);
						});
					`;
	
				const result = analyzer.analyzeSource(source);
	
				expect(result.types).to.have.length(1);
				const [ type ] = result.types;
				expect(type.properties.get('value')?.type).to.equal('number');
			});
	
			it('should infer string type from String()', () => {
				const source = `
						const UserType = define('UserType', function (data: { id: number }) {
							this.id = String(data.id);
						});
					`;
	
				const result = analyzer.analyzeSource(source);
	
				expect(result.types).to.have.length(1);
				const [ type ] = result.types;
				expect(type.properties.get('id')?.type).to.equal('string');
			});
	
			it('should infer number type from Number()', () => {
				const source = `
						const UserType = define('UserType', function (data: { value: string }) {
							this.value = Number(data.value);
						});
					`;
	
				const result = analyzer.analyzeSource(source);
	
				expect(result.types).to.have.length(1);
				const [ type ] = result.types;
				expect(type.properties.get('value')?.type).to.equal('number');
			});
	
			it('should infer boolean type from Boolean()', () => {
				const source = `
						const UserType = define('UserType', function (data: { value: string }) {
							this.value = Boolean(data.value);
						});
					`;
	
				const result = analyzer.analyzeSource(source);
	
				expect(result.types).to.have.length(1);
				const [ type ] = result.types;
				expect(type.properties.get('value')?.type).to.equal('boolean');
			});
	
			it('should infer string type from toString() call', () => {
				const source = `
						const UserType = define('UserType', function (data: { id: number }) {
							this.idStr = data.id.toString();
						});
					`;
	
				const result = analyzer.analyzeSource(source);
	
				expect(result.types).to.have.length(1);
				const [ type ] = result.types;
				expect(type.properties.get('idStr')?.type).to.equal('string');
			});
	
			it('should handle unknown functions gracefully', () => {
				const source = `
						const UserType = define('UserType', function (data: { value: string }) {
							this.result = someUnknownFunction(data.value);
						});
					`;
	
				const result = analyzer.analyzeSource(source);
	
				expect(result.types).to.have.length(1);
				const [ type ] = result.types;
				expect(type.properties.get('result')?.type).to.equal('unknown');
			});
		});
	
		describe('TemplateLiteral type inference', () => {
			it('should infer string type from template literal', () => {
				const source = `
						const UserType = define('UserType', function (data: { first: string; last: string }) {
							this.fullName = \`\${data.first} \${data.last}\`;
						});
					`;
	
				const result = analyzer.analyzeSource(source);
	
				expect(result.types).to.have.length(1);
				const [ type ] = result.types;
				expect(type.properties.get('fullName')?.type).to.equal('string');
			});
	
			it('should infer string type from simple template literal', () => {
				const source = `
						const UserType = define('UserType', function (data: { id: number }) {
							this.idStr = \`ID: \${data.id}\`;
						});
					`;
	
				const result = analyzer.analyzeSource(source);
	
				expect(result.types).to.have.length(1);
				const [ type ] = result.types;
				expect(type.properties.get('idStr')?.type).to.equal('string');
			});
		});
	
		describe('LiteralType inference', () => {
			it('should infer string type from string literal initializer', () => {
				const source = `
						const UserType = define('UserType', function () {
							this.role = 'user';
						});
					`;
	
				const result = analyzer.analyzeSource(source);
	
				expect(result.types).to.have.length(1);
				const [ type ] = result.types;
				// Note: Currently returns 'string' instead of "'user'" - baseline type
				expect(type.properties.get('role')?.type).to.equal('string');
			});
	
			it('should infer number type from numeric literal initializer', () => {
				const source = `
						const UserType = define('UserType', function () {
							this.status = 200;
						});
					`;
	
				const result = analyzer.analyzeSource(source);
	
				expect(result.types).to.have.length(1);
				const [ type ] = result.types;
				// Note: Currently returns 'number' instead of '200' - baseline type
				expect(type.properties.get('status')?.type).to.equal('number');
			});
	
			it('should infer boolean type from boolean literal initializer', () => {
				const source = `
						const UserType = define('UserType', function () {
							this.active = true;
						});
					`;
	
				const result = analyzer.analyzeSource(source);
	
				expect(result.types).to.have.length(1);
				const [ type ] = result.types;
				// Note: Currently returns 'boolean' instead of 'true' - baseline type
				expect(type.properties.get('active')?.type).to.equal('boolean');
			});
	
			it('should infer union literal type from data parameter', () => {
				const source = `
						const UserType = define('UserType', function (data: { role: 'admin' | 'user' | 'guest' }) {
							this.role = data.role;
						});
					`;
	
				const result = analyzer.analyzeSource(source);
	
				expect(result.types).to.have.length(1);
				const [ type ] = result.types;
				// Fixed: Union types are now properly parsed
				expect(type.properties.get('role')?.type).to.equal('\'admin\' | \'user\' | \'guest\'');
			});
		});
	
		describe('NewExpression type inference', () => {
			it('should infer Date type from new Date()', () => {
				const source = `
						const UserType = define('UserType', function () {
							this.createdAt = new Date();
						});
					`;
	
				const result = analyzer.analyzeSource(source);
	
				expect(result.types).to.have.length(1);
				const [ type ] = result.types;
				expect(type.properties.get('createdAt')?.type).to.equal('Date');
			});
	
			it('should infer Array type from new Array()', () => {
				const source = `
						const UserType = define('UserType', function () {
							this.items = new Array<string>();
						});
					`;
	
				const result = analyzer.analyzeSource(source);
	
				expect(result.types).to.have.length(1);
				const [ type ] = result.types;
				// Explicit type arguments survive the emission
				expect(type.properties.get('items')?.type).to.equal('Array<string>');
			});
	
			it('should infer Map type from new Map()', () => {
				const source = `
						const UserType = define('UserType', function () {
							this.cache = new Map<string, number>();
						});
					`;
	
				const result = analyzer.analyzeSource(source);
	
				expect(result.types).to.have.length(1);
				const [ type ] = result.types;
				// Explicit type arguments survive the emission
				expect(type.properties.get('cache')?.type).to.equal('Map<string, number>');
			});

			it('should default new Map() without type arguments to Map<unknown, unknown>', () => {
				const source = `
						const UserType = define('UserType', function () {
							this.cache = new Map();
						});
					`;

				const result = analyzer.analyzeSource(source);

				expect(result.types).to.have.length(1);
				const [ type ] = result.types;
				// A bare Map would be invalid TS (TS2314) in the generated file
				expect(type.properties.get('cache')?.type).to.equal('Map<unknown, unknown>');
			});

			it('should default new Set() without type arguments to Set<unknown>', () => {
				const source = `
						const UserType = define('UserType', function () {
							this.seen = new Set();
						});
					`;

				const result = analyzer.analyzeSource(source);

				expect(result.types).to.have.length(1);
				const [ type ] = result.types;
				expect(type.properties.get('seen')?.type).to.equal('Set<unknown>');
			});
		});
	});
	
	describe('async constructor patterns', () => {
		it('should detect async define() call', () => {
			const source = `
					const AsyncType = define('AsyncType', async function (data: { value: number }) {
						this.value = data.value;
						this.computed = data.value * 2;
					});
				`;
	
			const result = analyzer.analyzeSource(source);
	
			expect(result.errors).to.have.length(0);
			expect(result.types).to.have.length(1);
			const [ type ] = result.types;
			expect(type.name).to.equal('AsyncType');
			expect(type.properties.get('value')?.type).to.equal('number');
			expect(type.properties.get('computed')?.type).to.equal('number');
		});
	
		it('should detect nested async types', () => {
			const source = `
					const RootAsync = define('RootAsync', async function (data: { id: string }) {
						this.id = data.id;
					});
					const SubAsync = RootAsync.define('SubAsync', async function (data: { name: string }) {
						this.name = data.name;
					});
				`;
	
			const result = analyzer.analyzeSource(source);
	
			expect(result.errors).to.have.length(0);
			expect(result.types).to.have.length(2);
			expect(result.types[ 0 ].name).to.equal('RootAsync');
			expect(result.types[ 1 ].name).to.equal('SubAsync');
		});
	
		it('should handle async with Date.now()', () => {
			const source = `
					const AsyncType = define('AsyncType', async function () {
						this.timestamp = Date.now();
					});
				`;
	
			const result = analyzer.analyzeSource(source);
	
			expect(result.types).to.have.length(1);
			const [ type ] = result.types;
			expect(type.properties.get('timestamp')?.type).to.equal('number');
		});
	
		it('should handle async with template literals', () => {
			const source = `
					const AsyncType = define('AsyncType', async function (data: { prefix: string; id: string }) {
						this.key = \`\${data.prefix}:\${data.id}\`;
					});
				`;
	
			const result = analyzer.analyzeSource(source);
	
			expect(result.types).to.have.length(1);
			const [ type ] = result.types;
			expect(type.properties.get('key')?.type).to.equal('string');
		});

		it('should record `await new` as an instantiation usage (await is transparent)', () => {
			const source = `
					const AsyncType = define('AsyncType', async function (data: { value: number }) {
						this.value = data.value;
					});

					async function main () {
						const instance = await new AsyncType({ value: 1 });
						return instance;
					}
				`;

			analyzer.analyzeSource(source);
			const usages = analyzer.getUsages().get('AsyncType');
			expect(usages).to.exist;
			const instantiation = usages!.find(u => u.kind === 'instantiation');
			expect(instantiation).to.exist;
			expect(instantiation!.code).to.include('new AsyncType({ value: 1 })');
			expect(instantiation!.constructorText).to.equal('AsyncType');
		});

		it('should emit a Promise constructor signature for async types', () => {
			const source = `
					const AsyncType = define('AsyncType', async function (data: { value: number }) {
						this.value = data.value;
					});
				`;

			analyzer.analyzeSource(source);
			const generator = new TypesGenerator(analyzer.getGraph());
			const registry = generator.generateTypeRegistry().content;

			// async handler => `new` resolves to a Promise at runtime, so the
			// registry entry constructs Promise<AsyncType> while its instance and
			// hooks keep using AsyncType itself
			expect(registry).to.include('\'AsyncType\': AsyncRegistryEntry<AsyncType, \'AsyncType\', object, [data: { value: number }]>;');
			expect(registry).to.include('import type { AsyncRegistryEntry, TypeRegistry } from \'mnemonica\';');
			expect(registry).to.not.include('import type { RegistryEntry,');
		});

		it('should wrap both subtype-property twins in Promise for an async child', () => {
			const source = `
					const RootAsync = define('RootAsync', function (data: { id: string }) {
						this.id = data.id;
					});
					const SubAsync = RootAsync.define('SubAsync', async function (data: { name: string }) {
						this.name = data.name;
					});
				`;

			analyzer.analyzeSource(source);
			const generator = new TypesGenerator(analyzer.getGraph());
			const types = generator.generateTypesFile().content;
			const registry = generator.generateTypeRegistry().content;

			expect(types).to.include('SubAsync: LookedUpConstructor<TypeRegistry, \'RootAsync.SubAsync\', true>;');
			expect(registry).to.include('AsyncRegistryEntry<RootAsync_SubAsync, \'RootAsync.SubAsync\', RootAsync, [data: { name: string }]>');
		});

		it('should keep the sync subtype of an async parent Promise-free (isAsync is per-node)', () => {
			const source = `
					const RootAsync = define('RootAsync', async function (data: { id: string }) {
						this.id = data.id;
					});
					const SubSync = RootAsync.define('SubSync', function (data: { name: string }) {
						this.name = data.name;
					});
				`;

			analyzer.analyzeSource(source);
			const generator = new TypesGenerator(analyzer.getGraph());
			const types = generator.generateTypesFile().content;

			expect(types).to.include('SubSync: LookedUpConstructor<TypeRegistry, \'RootAsync.SubSync\', true>;');
			expect(types).to.not.include('Promise<RootAsync_SubSync>');
		});

		it('should emit Promise for a lazy getter returning an async function', () => {
			const source = `
					const LazyAsync = lazy('LazyAsync', () => async function (data: { value: number }) {
						this.value = data.value;
					});
				`;

			analyzer.analyzeSource(source);
			const generator = new TypesGenerator(analyzer.getGraph());
			const registry = generator.generateTypeRegistry().content;

			expect(registry).to.include('\'LazyAsync\': AsyncRegistryEntry<LazyAsync, \'LazyAsync\', object, [data: { value: number }]>;');
		});

		it('should NOT emit Promise for a class whose constructor returns new Promise (user-typed)', () => {
			const source = `
					const AsyncClass = define('AsyncClass', class {
						value: number;
						constructor () {
							this.value = 1;
							return new Promise((resolve) => {
								setTimeout(() => resolve(this), 10);
							});
						}
					});
				`;

			analyzer.analyzeSource(source);
			const generator = new TypesGenerator(analyzer.getGraph());
			const registry = generator.generateTypeRegistry().content;

			// async CLASSES are typed by the user in userland — the syntactic
			// shape gives no reliable signal without a type checker, so the
			// emitted constructor stays the plain instance type
			expect(registry).to.include('\'AsyncClass\': RegistryEntry<AsyncClass, \'AsyncClass\', object, []>;');
			expect(registry).to.not.include('Promise<AsyncClass>');
		});
	});
	
	describe('complex real-world patterns', () => {
		it('should handle user entity pattern', () => {
			const source = `
					const UserEntity = define('UserEntity', function (data: { id: string; email: string; name: string }) {
						this.id = data.id;
						this.email = data.email;
						this.name = data.name;
						this.createdAt = Date.now();
						this.role = 'user';
					});
				`;
	
			const result = analyzer.analyzeSource(source);
	
			expect(result.errors).to.have.length(0);
			expect(result.types).to.have.length(1);
			const [ type ] = result.types;
			expect(type.name).to.equal('UserEntity');
			expect(type.properties.get('id')?.type).to.equal('string');
			expect(type.properties.get('email')?.type).to.equal('string');
			expect(type.properties.get('name')?.type).to.equal('string');
			expect(type.properties.get('createdAt')?.type).to.equal('number');
			// Note: Returns 'string' instead of "'user'" - baseline type for literals
			expect(type.properties.get('role')?.type).to.equal('string');
		});
	
		it('should handle mixed parameter patterns', () => {
			const source = `
					const ComplexType = define('ComplexType', function (data: { id: string }, meta: { count: number }, status: boolean) {
						this.id = data.id;
						this.count = meta.count;
						this.active = status;
						this.timestamp = Date.now();
					});
				`;
	
			const result = analyzer.analyzeSource(source);
	
			expect(result.types).to.have.length(1);
			const [ type ] = result.types;
			expect(type.properties.get('id')?.type).to.equal('string');
			expect(type.properties.get('count')?.type).to.equal('number');
			expect(type.properties.get('active')?.type).to.equal('boolean');
			expect(type.properties.get('timestamp')?.type).to.equal('number');
		});
	
		it('should handle all arithmetic in one type', () => {
			const source = `
					const Calculator = define('Calculator', function (data: { x: number; y: number }) {
						this.sum = data.x + data.y;
						this.diff = data.x - data.y;
						this.product = data.x * data.y;
						this.quotient = data.x / data.y;
						this.modulo = data.x % data.y;
					});
				`;
	
			const result = analyzer.analyzeSource(source);
	
			expect(result.types).to.have.length(1);
			const [ type ] = result.types;
			expect(type.properties.get('sum')?.type).to.equal('number');
			expect(type.properties.get('diff')?.type).to.equal('number');
			expect(type.properties.get('product')?.type).to.equal('number');
			expect(type.properties.get('quotient')?.type).to.equal('number');
			expect(type.properties.get('modulo')?.type).to.equal('number');
		});
	});
	
	describe('lookup() usage detection', () => {
		it('should detect lookup() calls with string literal', () => {
			const defineSource = `
					import { define } from 'mnemonica';
					const UserType = define('UserType', function () {
						this.name = '';
					});
				`;
	
			const source = `
					import { lookup } from 'mnemonica';
					const User = lookup('UserType');
				`;
	
			analyzer.analyzeSource(defineSource);
			analyzer.analyzeSource(source);
	
			const usages = analyzer.getUsages();
			expect(usages.has('UserType')).to.be.true;
			const userTypeUsages = usages.get('UserType');
			expect(userTypeUsages).to.have.length(1);
			expect(userTypeUsages![ 0 ].kind).to.equal('lookup');
			expect(userTypeUsages![ 0 ].code).to.include('lookup(\'UserType\')');
		});
	
		it('should detect lookup() for nested types', () => {
			const defineSource = `
					import { define } from 'mnemonica';
					const Parent = define('Parent', function () {});
					const Child = Parent.define('Child', function () {});
				`;
	
			const source = `
					import { lookup } from 'mnemonica';
					const ChildType = lookup('Parent.Child');
				`;
	
			analyzer.analyzeSource(defineSource);
			analyzer.analyzeSource(source);
	
			const usages = analyzer.getUsages();
			expect(usages.has('Parent.Child')).to.be.true;
			const childUsages = usages.get('Parent.Child');
			expect(childUsages).to.have.length(1);
			expect(childUsages![ 0 ].kind).to.equal('lookup');
		});
	
		it('should track instantiation via lookup result', () => {
			const defineSource = `
					import { define } from 'mnemonica';
					const UserType = define('UserType', function () {
						this.name = '';
					});
				`;
	
			const source = `
					import { lookup } from 'mnemonica';
					const UserType2 = lookup('UserType');
					const user = new UserType2();
				`;
	
			analyzer.analyzeSource(defineSource);
			analyzer.analyzeSource(source);
	
			const usages = analyzer.getUsages();
			const userTypeUsages = usages.get('UserType');
			// Both lookup('UserType') and new UserType2() are now tracked
			// via variable flow analysis
			expect(userTypeUsages).to.have.length(2);
			expect(userTypeUsages![ 0 ].kind).to.equal('lookup');
			expect(userTypeUsages![ 1 ].kind).to.equal('instantiation');
		});
	
		it('should track nested constructor access via instance', () => {
			const defineSource = `
					import { define } from 'mnemonica';
					const Parent = define('Parent', function () {});
					const Child = Parent.define('Child', function () {});
				`;
	
			const source = `
					import { lookup } from 'mnemonica';
					const ParentType = lookup('Parent');
					const parent = new ParentType();
					const child = new parent.Child();
				`;
	
			analyzer.analyzeSource(defineSource);
			analyzer.analyzeSource(source);
	
			const usages = analyzer.getUsages();
			expect(usages.has('Parent')).to.be.true;
			expect(usages.has('Parent.Child')).to.be.true;
		});
	});

	describe('new x.Sub() usage dedup', () => {
		const defineSource = `
				import { define } from 'mnemonica';
				const Parent = define('Parent', function () {});
				const Child = Parent.define('Child', function () {});
			`;

		it('records the new-callee exactly once (instantiation only)', () => {
			const source = `
					const parent = new Parent();
					const child = new parent.Child();
				`;

			analyzer.analyzeSource(defineSource);
			analyzer.analyzeSource(source);

			const childUsages = analyzer.getUsages().get('Parent.Child');
			expect(childUsages).to.have.length(1);
			expect(childUsages![ 0 ].kind).to.equal('instantiation');
		});

		it('keeps the propertyAccess record for a bare access', () => {
			const source = `
					const parent = new Parent();
					const ChildCtor = parent.Child;
				`;

			analyzer.analyzeSource(defineSource);
			analyzer.analyzeSource(source);

			const childUsages = analyzer.getUsages().get('Parent.Child');
			expect(childUsages).to.have.length(1);
			expect(childUsages![ 0 ].kind).to.equal('propertyAccess');
		});

		it('records the parenthesized/as-receiver callee once (instantiation only)', () => {
			// new (parent as object).Child() — the property access IS the
			// NewExpression's callee through the wrapped receiver
			const source = `
					const parent = new Parent();
					const child = new (parent as object).Child();
				`;

			analyzer.analyzeSource(defineSource);
			analyzer.analyzeSource(source);

			const childUsages = analyzer.getUsages().get('Parent.Child');
			expect(childUsages).to.have.length(1);
			expect(childUsages![ 0 ].kind).to.equal('instantiation');
		});

		it('keeps the propertyAccess record for a whole-callee-parenthesized new', () => {
			// new (parent.Child)() — the NewExpression branch cannot resolve
			// a ParenthesizedExpression callee, so the property access is the
			// site's only record and must survive the dedup
			const source = `
					const parent = new Parent();
					const child = new (parent.Child)();
				`;

			analyzer.analyzeSource(defineSource);
			analyzer.analyzeSource(source);

			const childUsages = analyzer.getUsages().get('Parent.Child');
			expect(childUsages).to.have.length(1);
			expect(childUsages![ 0 ].kind).to.equal('propertyAccess');
		});
	});

	describe('extractConstructorParams', () => {
		it('should extract constructor params with generic type args (Array<string>, Map<K,V>)', () => {
			const source = `
					import { define } from 'mnemonica';

					const UserType = define('UserType', function (
						items: Array<string>,
						mapping: Map<string, number>
					) {
						this.items = items;
						this.mapping = mapping;
					});
				`;

			analyzer.analyzeSource(source);
			const graph = analyzer.getGraph();
			const userType = graph.findType('UserType');
			expect(userType).to.exist;
			const params = userType!.constructorParams;
			expect(params).to.be.an('array');
			const itemsParam = params!.find(p => p.name === 'items');
			expect(itemsParam?.type).to.equal('Array<string>');
		});

		it('should preserve rest parameters in constructor signatures and Args tuples', () => {
			const source = `
					import { define } from 'mnemonica';

					const WithRest = define('WithRest', function (
						this: { name: string; values: number[] },
						data: { name: string },
						...values: number[]
					) {
						this.name = data.name;
						this.values = values;
					});
				`;

			analyzer.analyzeSource(source);
			const graph = analyzer.getGraph();
			const withRest = graph.findType('WithRest');
			expect(withRest).to.exist;
			const restParam = withRest!.constructorParams!.find(p => p.name === 'values');
			expect(restParam?.kind).to.equal('rest');
			expect(restParam?.optional).to.be.false;

			const generator = new TypesGenerator(graph);
			const registry = generator.generateTypeRegistry().content;
			expect(registry).to.include('[data: { name: string }, ...values: number[]]');
		});

		it('should respect this: any as the instance type without extracting assignments', () => {
			const source = `
					import { define } from 'mnemonica';

					const AnyHandler = define('AnyHandler', function (this: any, data: { value: string }) {
						this.value = data.value;
					});
				`;

			analyzer.analyzeSource(source);
			const graph = analyzer.getGraph();
			const anyHandler = graph.findType('AnyHandler');
			expect(anyHandler).to.exist;
			expect(anyHandler!.properties.size).to.equal(0);

			const generator = new TypesGenerator(graph);
			const types = generator.generateTypesFile().content;
			const registry = generator.generateTypeRegistry().content;
			expect(types).to.include('export type AnyHandler = any;');
			expect(registry).to.include('RegistryEntry<AnyHandler, \'AnyHandler\', object, [data: { value: string }]>');

			const outputDir = fs.mkdtempSync(path.join(os.tmpdir(), 'tactica-any-this-'));
			try {
				const typesPath = path.join(outputDir, 'types.ts');
				const assertionsPath = path.join(outputDir, 'assertions.ts');
				fs.writeFileSync(typesPath, types);
				fs.writeFileSync(assertionsPath, [
					'import type { AnyHandler } from \'./types\';',
					'type IsAny<T> = T extends 0 ? (1 extends T ? true : false) : false;',
					'const isAny: IsAny<AnyHandler> = true;',
					'void isAny;',
				].join('\n'));
				const program = ts.createProgram([ typesPath, assertionsPath ], {
					strict             : true,
					noEmit             : true,
					target             : ts.ScriptTarget.ES2020,
					module             : ts.ModuleKind.ES2020,
					moduleResolution   : ts.ModuleResolutionKind.Bundler,
					baseUrl            : outputDir,
					ignoreDeprecations : '6.0',
				});
				const diagnostics = ts.getPreEmitDiagnostics(program);
				const errors = diagnostics
					.filter(d => d.category === ts.DiagnosticCategory.Error)
					.map(d => `TS${d.code}: ${ts.flattenDiagnosticMessageText(d.messageText, ' ')}`);
				expect(errors).to.deep.equal([]);
			} finally {
				fs.rmSync(outputDir, { recursive : true, force : true });
			}
		});
	});

	describe('held constructor handlers', () => {
		const analyzeHeld = (source: string) => {
			analyzer.analyzeSource(source);
			const result = analyzer.getGraph().findType('Held');
			return result;
		};

		const analyzeImportedHeld = (declaration: string, importedName = 'handler') => {
			const fixtureDir = fs.mkdtempSync(path.join(os.tmpdir(), 'tactica-held-handler-'));
			try {
				const handlersPath = path.join(fixtureDir, 'handlers.ts');
				const consumerPath = path.join(fixtureDir, 'consumer.ts');
				fs.writeFileSync(handlersPath, declaration);
				fs.writeFileSync(consumerPath, [
					`import { ${importedName} } from './handlers';`,
					'import { define } from \'mnemonica\';',
					`define('Held', ${importedName});`,
				].join('\n'));
				analyzer.analyzeSource(fs.readFileSync(handlersPath, 'utf8'), handlersPath);
				analyzer.analyzeSource(fs.readFileSync(consumerPath, 'utf8'), consumerPath);
				const result = analyzer.getGraph().findType('Held');
				return result;
			} finally {
				fs.rmSync(fixtureDir, { recursive : true, force : true });
			}
		};

		it('follows a const function expression and preserves its annotated this', () => {
			const held = analyzeHeld(`
				const handler = function (this: { field: number }, data: { extra: string }) {
					this.field = 1;
					this.extra = data.extra;
				};
				define('Held', handler);
			`);

			expect(held).to.exist;
			expect(held!.properties.get('field')?.type).to.equal('number');
			expect(held!.properties.has('extra')).to.be.false;
			expect(held!.constructorParams?.[ 0 ]).to.deep.include({
				name : 'data',
				type : '{ extra: string }',
			});
		});

		it('follows a function declaration', () => {
			const held = analyzeHeld(`
				function handler (data: { id: string }) {
					this.id = data.id;
				}
				define('Held', handler);
			`);

			expect(held).to.exist;
			expect(held!.properties.get('id')?.type).to.equal('string');
			expect(held!.constructorParams?.[ 0 ]?.type).to.equal('{ id: string }');
		});

		it('follows a const class expression', () => {
			const held = analyzeHeld(`
				const handler = class {
					value: number = 1;
					constructor(data: { name: string }) {}
				};
				define('Held', handler);
			`);

			expect(held).to.exist;
			expect(held!.properties.get('value')?.type).to.equal('number');
			expect(held!.constructorParams?.[ 0 ]?.type).to.equal('{ name: string }');
		});

		it('follows a class declaration', () => {
			const held = analyzeHeld(`
				class Handler {
					label: string = '';
					constructor(count: number) {}
				}
				define('Held', Handler);
			`);

			expect(held).to.exist;
			expect(held!.properties.get('label')?.type).to.equal('string');
			expect(held!.constructorParams?.[ 0 ]?.type).to.equal('number');
		});

		it('follows held handlers through lazy, Type.define, and chained define', () => {
			analyzer.analyzeSource(`
				const handler = function (this: { value: number }) {};
				const Parent = define('Parent', function () {});
				Parent.define('Child', handler);
				define('Root', handler).define('Chained', handler);
				lazy('Lazy', () => handler);
			`);

			for (const typePath of [ 'Parent.Child', 'Root', 'Root.Chained', 'Lazy' ]) {
				const type = analyzer.getGraph().findType(typePath);
				expect(type, typePath).to.exist;
				expect(type!.properties.get('value')?.type, typePath).to.equal('number');
			}
		});

		it('follows the function inside a TypeConstructor cast, not the cast type', () => {
			const held = analyzeHeld(`
				import type { TypeConstructor } from 'mnemonica';
				const handler = function () {
					this.field = 123;
				} as TypeConstructor<{ wrong: string }>;
				define('Held', handler);
			`);

			expect(held).to.exist;
			expect(held!.properties.get('field')?.type).to.equal('number');
			expect(held!.properties.has('wrong')).to.be.false;
		});

		it('keeps the existing empty extraction for an unresolvable identifier', () => {
			const held = analyzeHeld(`
				import type { TypeConstructor } from 'mnemonica';
				declare const handler: TypeConstructor<{ field: number }>;
				define('Held', handler);
			`);

			expect(held).to.exist;
			expect(held!.properties.size).to.equal(0);
			expect(held!.constructorParams).to.deep.equal([]);
		});

		it('follows an imported const function expression', () => {
			const held = analyzeImportedHeld(`
				export const handler = function (data: { id: string }) {
					this.id = data.id;
				};
			`);

			expect(held).to.exist;
			expect(held!.properties.get('id')?.type).to.equal('string');
			expect(held!.constructorParams?.[ 0 ]?.type).to.equal('{ id: string }');
		});

		it('follows an imported function declaration', () => {
			const held = analyzeImportedHeld(`
				export function handler (data: { id: string }) {
					this.id = data.id;
				}
			`);

			expect(held).to.exist;
			expect(held!.properties.get('id')?.type).to.equal('string');
			expect(held!.constructorParams?.[ 0 ]?.type).to.equal('{ id: string }');
		});

		it('follows an imported const class expression', () => {
			const held = analyzeImportedHeld(`
				export const handler = class {
					value: number = 1;
					constructor(data: { name: string }) {}
				};
			`);

			expect(held).to.exist;
			expect(held!.properties.get('value')?.type).to.equal('number');
			expect(held!.constructorParams?.[ 0 ]?.type).to.equal('{ name: string }');
		});

		it('follows an imported class declaration', () => {
			const held = analyzeImportedHeld(`
				export class Handler {
					label: string = '';
					constructor(count: number) {}
				}
			`, 'Handler');

			expect(held).to.exist;
			expect(held!.properties.get('label')?.type).to.equal('string');
			expect(held!.constructorParams?.[ 0 ]?.type).to.equal('number');
		});
	});

	describe('addTopologicaType()', () => {
		it('should inject an external type node into the graph', () => {
			const { TypeGraphImpl } = require('../src/graph');
			const node = TypeGraphImpl.createNode('External', undefined, 'external.ts', 1, 1);
			node.properties.set('x', { name : 'x', type : 'number', optional : false });
			analyzer.addTopologicaType('External', node);
			const graph = analyzer.getGraph();
			expect(graph.findType('External')).to.exist;
		});

		// Two sibling types each own a subtype of the same simple name; each
		// constructor builds ITS OWN via `new this.StatUpdate()`. The bare
		// name is ambiguous — the owner is the type defined in the file the
		// usage sits in (topologica: one file per type).
		it('resolves this.X to the subtype of the type defined in the same file', () => {
			const { TypeGraphImpl } = require('../src/graph');
			const add = (path: string, parent: unknown, file: string) => {
				const name = path.split('.').pop();
				const node = TypeGraphImpl.createNode(name, parent, file, 1, 1);
				analyzer.addTopologicaType(path, node);
				return node;
			};
			const stroke = add('KeyStroke', undefined, 'models/KeyStroke/index.ts');
			const correct = add('KeyStroke.Correct', stroke, 'models/KeyStroke/Correct/index.ts');
			const mistake = add('KeyStroke.Mistake', stroke, 'models/KeyStroke/Mistake/index.ts');
			add('KeyStroke.Correct.StatUpdate', correct, 'models/KeyStroke/Correct/StatUpdate/index.ts');
			add('KeyStroke.Mistake.StatUpdate', mistake, 'models/KeyStroke/Mistake/StatUpdate/index.ts');
			const ctor = 'module.exports = function () { this.statUpdate = new this.StatUpdate(); };';
			analyzer.analyzeSource(ctor, 'models/KeyStroke/Correct/index.ts');
			analyzer.analyzeSource(ctor, 'models/KeyStroke/Mistake/index.ts');

			const filesOf = (path: string) => {
				const files = (analyzer.getUsages().get(path) || [])
					.filter((usage) => usage.kind === 'instantiation')
					.map((usage) => usage.location.replace(/:\d+:\d+$/, ''));
				return files;
			};
			expect(filesOf('KeyStroke.Correct.StatUpdate')).to.deep.equal([ 'models/KeyStroke/Correct/index.ts' ]);
			expect(filesOf('KeyStroke.Mistake.StatUpdate')).to.deep.equal([ 'models/KeyStroke/Mistake/index.ts' ]);
		});

		// Same shared name, reached through instance variables:
		// `new lesson.Native()` is Lesson's Native because `lesson` holds a
		// Run.Lesson instance — not the first `*.Native` defined.
		it('resolves instance.X through the variable holding the parent instance', () => {
			const source = [
				'import { define } from \'mnemonica\';',
				'const Run = define(\'Run\', function () {});',
				'const Book = Run.define(\'Book\', function () {});',
				'Book.define(\'Native\', function () {});',
				'const Lesson = Run.define(\'Lesson\', function () {});',
				'Lesson.define(\'Native\', function () {});',
				'const run = new Run();',
				'const book = new run.Book();',
				'new book.Native();',
				'const lesson = new run.Lesson();',
				'new lesson.Native();',
			].join('\n');
			analyzer.analyzeSource(source, 'engine.ts');
			const linesOf = (path: string) => {
				const lines = (analyzer.getUsages().get(path) || [])
					.filter((usage) => usage.kind === 'instantiation')
					.map((usage) => usage.location.split(':')[ 1 ]);
				return lines;
			};
			expect(linesOf('Run.Book.Native')).to.deep.equal([ '9' ]);
			expect(linesOf('Run.Lesson.Native')).to.deep.equal([ '11' ]);
		});
	});

	describe('this annotated with an intersection alias', () => {
		it('carries the fields of every member: literal, named, parenthesized; unresolved adds nothing', () => {
			const source = `
				import { define } from 'mnemonica';
				type Named = { label: string };
				type Nested = { depth: number };
				type Whole = Named & { size: number } & (Nested) & NotWrittenYet;
				define('Crate', function (this: Whole, data: Whole) {
					Object.assign(this, data);
				});
			`;
			analyzer.analyzeSource(source);
			const generator = new TypesGenerator(analyzer.getGraph());
			const { content } = generator.generateTypesFile();
			expect(content).to.include('label: string;');
			expect(content).to.include('size: number;');
			expect(content).to.include('depth: number;');
		});
	});
});
