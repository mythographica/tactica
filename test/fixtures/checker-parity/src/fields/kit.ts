/* eslint-disable */
export interface Public { id: string; nested: { flag: boolean } }
export type Generic<T> = { value: T; list: T[] };
export class PublicClass { label = 'x'; private secret = 1; read () { return this.secret; } }
export enum PublicEnum { A = 'a', B = 'b' }
export interface PublicNode { next: PublicNode | null; value: number }
interface Local { id: string; optional?: number; readonly fixed: boolean }
interface LocalNode { next: LocalNode | null; value: number }
class LocalClass { label = 'x'; private secret = 1; read () { return this.secret; } }
enum LocalEnum { A = 'a', B = 'b' }
type LocalUnion = 'on' | 'off' | { code: number };
type LocalGeneric<T> = { value: T; more: Map<string, T> };
export interface UsesLocal { local: Local; tree: LocalNode }
export const make = {
	local        : (): Local => ({ id : '1', fixed : true }),
	localNode    : (): LocalNode => ({ next : null, value : 1 }),
	localClass   : () => new LocalClass(),
	localEnum    : (): LocalEnum => LocalEnum.A,
	localUnion   : (): LocalUnion => 'on',
	localGeneric : (): LocalGeneric<number> => ({ value : 1, more : new Map() }),
};
export default class DefaultThing { mark = 1; }

const __fixtureUnused = 1;
