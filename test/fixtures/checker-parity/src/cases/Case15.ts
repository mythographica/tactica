/* eslint-disable */
import { define, lazy } from 'mnemonica';
import type { Shape, PromiseCtorInterface, PromiseCtorAlias } from '../shared';
import { ImportedPromiseCtor, ImportedCtor, importedAsync, importedPromise, ImportedClass } from '../shared';
declare const typedPromiseFn: (this: Shape, size: number) => Promise<Shape>;
const T = define('Case15', typedPromiseFn);
T.define('Kid', function (this: { leaf: string }, leaf: string) { this.leaf = leaf; });
void lazy; void define;

const __fixtureUnused = 1;
