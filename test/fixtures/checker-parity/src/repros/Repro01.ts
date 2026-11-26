/* eslint-disable */
import { define } from 'mnemonica';
interface Item { next: Item | null; value: number }
define('Repro01', function (this: { item: Item }, item: Item) { this.item = item; });
export const keep = 1;

const __fixtureUnused = 1;
