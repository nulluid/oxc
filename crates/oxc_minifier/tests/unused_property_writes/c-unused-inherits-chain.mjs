export function f(x) {
  var lib = { global: self };
  lib.inherits = function (c, p) { c.prototype = Object.create(p.prototype); c.prototype.constructor = c; };
  var goog = {};
  goog.inherits = lib.inherits;
  return x + 1;
}
