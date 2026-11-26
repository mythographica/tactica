/* eslint-disable */
import { define } from 'mnemonica';
import type { EventEmitter } from 'events';
import type { TypesCollection } from 'mnemonica';
import type { Public, Generic, PublicClass, PublicEnum, PublicNode, UsesLocal } from './kit';
import type DefaultThing from './kit';
import { make } from './kit';
interface Here { deep: { far: Here2 } }
interface Here2 { v: 1 }
type Json = string | Json[] | { [k: string]: Json };
export type Keep = [ EventEmitter, TypesCollection, Public, Generic<1>, PublicClass, PublicEnum, PublicNode, UsesLocal, DefaultThing, typeof make, Here, Json ];

export type Own = Promise<{ a: number }>;
define('Field14', function (this: { f: Promise<{ a: number }>; opt?: Promise<{ a: number }> }, f: Promise<{ a: number }>, ...rest: [(Promise<{ a: number }>)?]) { this.f = f; this.opt = rest[ 0 ]; });

const __fixtureUnused = 1;
