/* eslint-disable */
import { define, decorate, createTypesCollection } from 'mnemonica';
import type { StatePlain, StatePlain_Child } from '../.tactica/types';
type Shape = { size: number };
export const PlainT = define('StatePlain', function (this: Shape, size: number) { this.size = size; });
PlainT.define('Child', function (this: { leaf: string }, leaf: string) { this.leaf = leaf; });
export const SelfT = define('StateSelf', function (this: StateSelf, data: { title: string }) {
	this.title = data.title;
	this.count = 1;
});
export const BodyT = define('StateBody', function (data: { title: string }) {
	// @ts-expect-error — this has no declared fields
	this.title = data.title;
});
export const OwnerT = define('StateOwner', function (this: { plain: StatePlain; child: StatePlain_Child }, plain: StatePlain, child: StatePlain_Child) {
	this.plain = plain;
	this.child = child;
});
const load = async (plain: StatePlain) => plain;
export const LaterT = define('StateLater', function (this: Shape, plain: StatePlain) { this.size = plain.size; return load(plain).then(() => this); });
@decorate()
export class StateDecorated {
	label: string;
	constructor (label: string) { this.label = label; }
}
const own = createTypesCollection();
export const InOwnT = define.call(own, 'StateInOwn', function (this: Shape, size: number) { this.size = size; });
export const BareT = define('StateBare');
const NAME = 'StateComputed';
export const ComputedT = define(NAME, function (this: Shape, size: number) { this.size = size; });
declare const anyHandler: any;
export const AnyT = define('StateAny', anyHandler);

const __fixtureUnused = 1;
