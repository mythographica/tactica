/* eslint-disable */
import { define } from 'mnemonica';
interface Tree { kids: Tree[] }
define('Repro02', function (this: { tree: Tree }, tree: Tree) { this.tree = tree; });
export const keep = 1;

const __fixtureUnused = 1;
