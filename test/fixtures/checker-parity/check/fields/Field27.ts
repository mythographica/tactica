/* eslint-disable */
import type { Field27 } from '../../.tactica/types';
import type { Own } from '../../src/fields/Field27';
import { lookup } from 'mnemonica';
const T = lookup('Field27');
type IsAny<X> = 0 extends (1 & X) ? true : false;
type Args = ConstructorParameters<typeof T>;
export const notAny: IsAny<Field27['f']> = false;
export const there: [Field27['f']] extends [Own] ? true : false = true;
export const back: [Own] extends [Field27['f']] ? true : false = true;
export const argThere: [Args[0]] extends [Own] ? true : false = true;
export const argBack: [Own] extends [Args[0]] ? true : false = true;

const __fixtureUnused = 1;
