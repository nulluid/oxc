export function f(x) {
  var ns = {};
  ns.add = function (a, b) { return a + b; };
  ns.twice = function (a) { return ns.add(a, a); };
  return x + 1;
}
