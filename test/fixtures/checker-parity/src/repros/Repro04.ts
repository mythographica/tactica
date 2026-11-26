/* eslint-disable */
import { define } from 'mnemonica';
const build = () => ({ a : 1 });
define('Repro04', function (this: { made: ReturnType<typeof build> }) { this.made = build(); });
export const keep = 1;

const __fixtureUnused = 1;
