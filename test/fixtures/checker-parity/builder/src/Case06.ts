/* eslint-disable */
import { createTypesCollection } from 'mnemonica';
import type { Shape, PromiseCtorInterface, PromiseCtorAlias } from './shared';
import { ImportedPromiseCtor, ImportedCtor, importedAsync, importedPromise, ImportedClass } from './shared';
type IsPromise<T> = 0 extends (1 & T) ? 'any' : [T] extends [PromiseLike<unknown>] ? true : false;
class Case06 { size: number; constructor (size: number) { this.size = size; } }
const C = createTypesCollection();
const T = C.define(Case06);
const instance = new T(1);
export const size: number = instance.size;
export const pending: IsPromise<typeof instance> = false;
// @ts-expect-error — the declared argument
new T('1');
const K = T.define('Kid', function (this: { leaf: string }, leaf: string) { this.leaf = leaf; });
void K;
const __fixtureUnused = 1;
