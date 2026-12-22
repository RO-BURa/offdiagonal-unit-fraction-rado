#!/usr/bin/env python3
"""Independent check of a symbolic certificate: every clause is a valid identity for
every k >= K1 (exact arithmetic), and the clause set is unsatisfiable (two solvers).
usage: verify_sym.py cert.json"""
import sys, json
from fractions import Fraction as F
from pysat.solvers import Glucose4, Minisat22
d = json.load(open(sys.argv[1])); l, K1, C = d['l'], d['K1'], d['C']; A = l * l
assert C <= K1 * l * l, "constants must lie in [1, k l^2]"
cls = []
for c in d['certs']:
    if c[0] in ('Bc', 'Bm'):
        top = C if c[0] == 'Bc' else A
        y, xs = c[1], c[2]
        assert len(xs) == l and all(1 <= v <= top for v in xs + [y])
        assert sum(F(1, x) for x in xs) == F(1, y)
        off = 0 if c[0] == 'Bc' else C
        cls.append(sorted(off + v for v in set(xs) | {y}))
    else:
        r = c[1]; a, b, m, mu, z = r['a'], r['b'], r['m'], r['mu'], r['z']
        assert 1 <= a <= A and mu == a - m * b and mu >= 1 and z >= 1 and 0 <= m <= K1
        if m: assert 1 <= b < a
        zero = r['zero']; assert len(zero) == z and sum(zero) == mu * z
        nlo = K1 - m
        bases = {int(n): v for n, v in r['bases'].items()}
        assert set(bases) == set(range(nlo, nlo + z))
        for n, v in bases.items():
            assert len(v) == n and sum(v) == mu * n + mu * m
        used = set(zero).union(*[set(v) for v in bases.values()])
        assert all(1 <= x <= C for x in used)
        cls.append([-(C + a)] + ([-(C + b)] if m else []) + [-x for x in used])
for S in (Glucose4, Minisat22):
    s = S(bootstrap_with=cls); assert not s.solve(), S.__name__
print(f"OK: l={l}, K1={K1}, C={C}, {len(cls)} clauses valid for all k>={K1}, UNSAT (Glucose4, Minisat22)")
