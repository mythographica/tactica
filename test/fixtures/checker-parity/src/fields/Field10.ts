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

export type Own = new (a: string) => Date;
define('Field10', function (this: { f: new (a: string) => Date; opt?: new (a: string) => Date }, f: new (a: string) => Date, ...rest: [(new (a: string) => Date)?]) { this.f = f; this.opt = rest[ 0 ]; });

const __fixtureUnused = 1;
