/* eslint-disable */
import { createTypesCollection } from 'mnemonica';
import type { Shape, PromiseCtorInterface, PromiseCtorAlias } from './shared';
import { ImportedPromiseCtor, ImportedCtor, importedAsync, importedPromise, ImportedClass } from './shared';
type IsPromise<T> = 0 extends (1 & T) ? 'any' : [T] extends [PromiseLike<unknown>] ? true : false;

const C = createTypesCollection();
const T = C.define(async function Case09 (this: Shape, size: number) { this.size = size; return this; });
const instance = new T(1);
export const size: Promise<number> = instance.then((i) => i.size);
export const pending: IsPromise<typeof instance> = true;
// @ts-expect-error — the declared argument
new T('1');
const K = T.define('Kid', function (this: { leaf: string }, leaf: string) { this.leaf = leaf; });
void K;
const __fixtureUnused = 1;
