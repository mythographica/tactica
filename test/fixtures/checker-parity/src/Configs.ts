/* eslint-disable */
import { define, lazy } from 'mnemonica';
define('CfgObject', function () {}, { strictChain : false });
define('CfgFalse', function () {}, false);
define(function CfgFirstObject () {}, { strictChain : false });
define(function CfgFirstFalse () {}, false);
define('CfgNoHandlerObject', { strictChain : false });
define('CfgNoHandlerFalse', false);
lazy('CfgLazyObject', () => function () {}, { strictChain : false });
lazy('CfgLazyFalse', () => function () {}, false);
export const keep = 1;

const __fixtureUnused = 1;
