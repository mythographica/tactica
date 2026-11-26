/* eslint-disable */
import { define, lazy } from 'mnemonica';
import type { Shape, PromiseCtorInterface, PromiseCtorAlias } from '../shared';
import { ImportedPromiseCtor, ImportedCtor, importedAsync, importedPromise, ImportedClass } from '../shared';
class Case06 { size: number; constructor (size: number) { this.size = size; } }
const T = define(Case06);
T.define('Kid', function (this: { leaf: string }, leaf: string) { this.leaf = leaf; });
void lazy; void define;

const __fixtureUnused = 1;
