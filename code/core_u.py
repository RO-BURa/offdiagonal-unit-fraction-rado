#!/usr/bin/env python3
"""UNSAT core at N for f(L_k,U_l): run CEGAR at fixed N, then shrink the clause set
(selector core + deletion minimisation).  Clauses are kept with their solutions.
usage: core.py k l N [out.json]"""
import sys, json, subprocess, os
from pysat.solvers import Cadical153
CHECK = os.environ.get('GZCHECK', '/tmp/gz/bin/check')

def cegar(k, l, N, maxsol=30, U=None):
    """U: optional restricted universe (set of numbers); others are excluded."""
    if U is None: U = set(range(1, N + 1))
    cls = {}  # key -> (kind, y, xs)
    sol = Cadical153()
    def add(kind, y, xs):
        vs = sorted(set(xs) | {y})
        key = (kind, tuple(vs))
        if key in cls: return False
        cls[key] = (kind, y, list(xs))
        sol.add_clause([-v for v in vs] if kind == 'R' else vs)
        return True
    for x in sorted(U):
        if k * x in U: add('R', k * x, [x] * k)
        if l * x in U: add('B', x, [l * x] * l)
    import time as _t; _it = 0; _t0 = _t.time(); _tc = 0.0
    while sol.solve():
        _it += 1
        if os.environ.get('GZVERBOSE') and _it % 20 == 0: print(f'iter {_it} clauses {len(cls)} t {_t.time()-_t0:.0f}s check {_tc:.0f}s', file=sys.stderr, flush=True)
        pos = set(v for v in sol.get_model() if v > 0)
        s = "".join(("1" if i in pos else "0") if i in U else "2" for i in range(1, N + 1))
        _c0 = _t.time()
        for budget in (20_000_000, 4_000_000_000_000):
            out = subprocess.run([CHECK, str(budget)], input=f"{k} {l} {N} {maxsol}\n{s}\n", capture_output=True, text=True).stdout.split("\n")
            if any(o and o[0] in 'RB' for o in out) or not any(o.startswith('X') for o in out): break
        _tc += _t.time() - _c0
        new = 0
        for line in out:
            if not line: continue
            if line[0] == 'X': continue
            a = line.split(); y = int(a[1]); xs = list(map(int, a[2:]))
            new += add(a[0], y, xs)
        if new == 0:
            return None, pos
    return list(cls.values()), None

def clause(c):
    kind, y, xs = c; vs = sorted(set(xs) | {y})
    return [-v for v in vs] if kind == 'R' else vs

def minimize(cs):
    s = Cadical153(); sel = []
    base = 10 ** 7
    for i, c in enumerate(cs):
        s.add_clause(clause(c) + [-(base + i)]); sel.append(base + i)
    assert not s.solve(assumptions=sel)
    core = sorted(-0 + a - base for a in s.get_core())
    cs = [cs[i] for i in core]
    # deletion minimisation
    i = 0
    while i < len(cs):
        trial = cs[:i] + cs[i + 1:]
        s2 = Cadical153(bootstrap_with=[clause(c) for c in trial])
        if s2.solve(): i += 1
        else: cs = trial
    return cs

if __name__ == '__main__':
    k, l, N = map(int, sys.argv[1:4])
    U = None
    if len(sys.argv) > 5:   # restricted universe: constants up to C and multiples a*k <= N
        C = int(sys.argv[5])
        U = set(range(1, min(C, N) + 1)) | {a * k for a in range(1, N // k + 1)}
    cs, model = cegar(k, l, N, U=U)
    if cs is None:
        print('SAT (avoiding colouring exists)'); sys.exit(1)
    cs = minimize(cs)
    print(k, l, N, 'core size', len(cs))
    if len(sys.argv) > 4:
        json.dump({'k': k, 'l': l, 'N': N, 'core': cs}, open(sys.argv[4], 'w'))
    for kind, y, xs in cs:
        from collections import Counter
        c = Counter(xs)
        print(kind, y, dict(sorted(c.items())))
