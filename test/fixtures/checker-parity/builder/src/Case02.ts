/* eslint-disable */
import { createTypesCollection } from 'mnemonica';
import type { Shape, PromiseCtorInterface, PromiseCtorAlias } from './shared';
import { ImportedPromiseCtor, ImportedCtor, importedAsync, importedPromise, ImportedClass } from './shared';
type IsPromise<T> = 0 extends (1 & T) ? 'any' : [T] extends [PromiseLike<unknown>] ? true : false;

const C = createTypesCollection();
const T = C.define('Case02', class { size: number; constructor (size: number) { this.size = size; } });
const instance = new T(1);
export const size: number = instance.size;
export const pending: IsPromise<typeof instance> = false;
// @ts-expect-error — the declared argument
new T('1');
const K = T.define('Kid', function (this: { leaf: string }, leaf: string) { this.leaf = leaf; });
const Root = K.lookup('Case02');
export async function kid () {
	const parent = await new Root(1);
	const k = new parent.Kid('x');
	const result: [ string, number ] = [ k.leaf, k.size ];
	return result;
}

const __fixtureUnused = 1;
