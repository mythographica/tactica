/* eslint-disable */
export type Shape = { size: number };
export interface PromiseCtorInterface { new (size: number): Promise<{ size: number }> }
export type PromiseCtorAlias = new (size: number) => Promise<{ size: number }>;
export declare const ImportedPromiseCtor: new (size: number) => Promise<{ size: number }>;
export declare const ImportedCtor: new (size: number) => { size: number };
export async function importedAsync (this: Shape, size: number) { this.size = size; return this; }
export function importedPromise (this: Shape, size: number): Promise<Shape> { this.size = size; return Promise.resolve(this); }
export class ImportedClass { size: number; constructor (size: number) { this.size = size; } }

const __fixtureUnused = 1;
