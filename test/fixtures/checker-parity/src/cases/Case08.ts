/* eslint-disable */
import { define, lazy } from 'mnemonica';
import type { Shape, PromiseCtorInterface, PromiseCtorAlias } from '../shared';
import { ImportedPromiseCtor, ImportedCtor, importedAsync, importedPromise, ImportedClass } from '../shared';

const T = define(function Case08 (this: Shape, size: number) { this.size = size; }, { strictChain : false });
T.define('Kid', function (this: { leaf: string }, leaf: string) { this.leaf = leaf; });
void lazy; void define;

const __fixtureUnused = 1;
