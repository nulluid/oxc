export function f(x) {
  function Point(a, b) { this.a = a; this.b = b; }
  Point.prototype.len = function () { return Math.hypot(this.a, this.b); };
  Point.ZERO = 0;
  return x + 1;
}
