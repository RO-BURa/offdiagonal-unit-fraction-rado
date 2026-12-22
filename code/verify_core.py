#!/usr/bin/env python3
"""Check a per-k upper-bound certificate (core.py output): each clause is a red L_k or a
blue U_l solution inside [1,N] (exact arithmetic), and the clauses are UNSAT (two solvers).
Also checks the matching lower bound N-1 by the interval colouring red = [m, mk-1],
m = N/(k l), with an exact search independent of the C++ checker.
usage: verify_core.py core.json"""
import sys, json
from fractions import Fraction as F
from itertools import combinations_with_replacement as cwr
from pysat.solvers import Glucose4, Minisat22
d = json.load(open(sys.argv[1])); k, l, N = d['k'], d['l'], d['N']
cls = []
for kind, y, xs in d['core']:
    assert all(1 <= v <= N for v in xs + [y])
    if kind == 'R':
        assert len(xs) == k and sum(xs) == y; cls.append([-v for v in set(xs) | {y}])
    else:
        assert len(xs) == l and sum(F(1, x) for x in xs) == F(1, y); cls.append(sorted(set(xs) | {y}))
for S in (Glucose4, Minisat22):
    assert not S(bootstrap_with=cls).solve()
# lower bound
assert N % (k * l) == 0; m = N // (k * l); lo, hi = m * k, N - 1
def rep(D, t, minx):
    # D as t unit fractions with denominators in [max(minx,lo), hi]
    if t == 0: return D == 0
    if D <= 0: return False
    a = max(minx, lo, -(-D.denominator // D.numerator)); b = min(hi, int(t / D))
    return any(rep(D - F(1, x), t - 1, x) for x in range(a, b + 1))
for v in range(1, m):
    for s in range(0, l):
        for A in cwr(range(v + 1, m), s):
            D = F(1, v) - sum((F(1, a) for a in A), F(0))
            if D > 0 and D <= F(l - s, lo):
                assert not rep(D, l - s, lo), (v, A)
print(f"OK: f(L_{k},U_{l}) = {N} = {m}*k*l  ({len(cls)} clauses UNSAT at N; interval colouring avoids at N-1)")
