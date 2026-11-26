/* eslint-disable */
import { define } from 'mnemonica';
define('Repro05', function (this: { f: number }, ...rest: [(number | null)?]) { this.f = rest[ 0 ] ?? 0; });
export const keep = 1;

const __fixtureUnused = 1;
