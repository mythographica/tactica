/* eslint-disable */
import { define, lazy } from 'mnemonica';
import type { Shape, PromiseCtorInterface, PromiseCtorAlias } from '../shared';
import { ImportedPromiseCtor, ImportedCtor, importedAsync, importedPromise, ImportedClass } from '../shared';

const T = lazy('Case25', () => function (this: Shape, size: number) { this.size = size; }, false);
T.define('Kid', function (this: { leaf: string }, leaf: string) { this.leaf = leaf; });
void lazy; void define;

const __fixtureUnused = 1;
