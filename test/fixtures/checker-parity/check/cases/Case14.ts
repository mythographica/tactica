/* eslint-disable */
import { lookup } from 'mnemonica';
type IsPromise<T> = 0 extends (1 & T) ? 'any' : [T] extends [PromiseLike<unknown>] ? true : false;

const T = lookup('Case14');
const instance = new T(1);
export const size: Promise<number> = instance.then((i) => i.size);
export const pending: IsPromise<typeof instance> = true;
// @ts-expect-error — the declared argument
new T('1');
const Root = T;
export async function kid () {
	const parent = await new Root(1);
	const k = new parent.Kid('x');
	const result: [ string, number ] = [ k.leaf, k.size ];
	return result;
}

const __fixtureUnused = 1;
