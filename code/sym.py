#!/usr/bin/env python3
"""Symbolic (all k >= K1 at once) refutation search for f(L_k,U_l) <= k l^2.

Variables: constants c in [1,C] and multiples a*k for a in [1,l^2].
Valid clauses for every k >= K1 (with N = k l^2, C <= K1 l^2):
  * blue U_l solutions among constants (k-free);
  * blue U_l solutions among multiples a*k (scale invariant: 1/a0 = sum 1/a_i);
  * red L_k identities  m copies of b*k  +  (k-m) constants  =  a*k,
    where the constants form a multiset of size k-m and sum (a-m b) k for EVERY k >= K1.
    This is certified by base multisets for every count in [K1-m, K1-m+z-1] and a
    zero-sum multiset (relative to mu = a - m b) of size z.
Lazy clause generation with CaDiCaL.  UNSAT => every colouring of [1, k l^2] has a
red L_k or a blue U_l solution, for every k >= K1.

usage: sym.py l K1 C [Mmax] [out.json]
"""
import sys, json, subprocess, os
from pysat.solvers import Cadical153
CHECK = os.environ.get('GZCHECK', '/tmp/gz/bin/check')


def blue_sols(S, l, top, maxsol=40):
    """blue U_l solutions inside the set S (subset of [1,top]); quick budgeted search first."""
    s = "".join("0" if i in S else "1" for i in range(1, top + 1))
    res = []
    for budget in (20_000_000, 4_000_000_000_000):
        out = subprocess.run([CHECK, str(budget)], input=f"{top + 1} {l} {top} {maxsol}\n{s}\n",
                             capture_output=True, text=True).stdout.split("\n")
        res = _parse(out)
        if res or not any(o.startswith('X') for o in out):
            return res
    raise RuntimeError('budget')

def _parse(out):
    res = []
    for line in out:
        if not line or line[0] == 'X': continue
        if line[0] == 'B':
            a = list(map(int, line.split()[1:])); res.append((a[0], a[1:]))
    return res


class Semi:
    """count/diffsum reachability for multisets of red constants around centre mu."""
    def __init__(self, Rc, mu, D, nmax):
        self.Rc = Rc; self.mu = mu; self.D = D; self.nmax = nmax
        C = max(Rc)
        self.lo = -(mu + C) - 1
        self.hi = max(D, 0) + C + mu + 1
        W = self.hi - self.lo + 1
        mask = (1 << W) - 1
        self.layers = [1 << (0 - self.lo)]
        es = [c - mu for c in Rc]
        for n in range(1, nmax + 1):
            prev = self.layers[-1]; cur = 0
            for e in es:
                cur |= (prev << e) if e >= 0 else (prev >> (-e))
            self.layers.append(cur & mask)

    def has(self, n, d):
        if n > self.nmax or d < self.lo or d > self.hi: return False
        return (self.layers[n] >> (d - self.lo)) & 1

    def build(self, n, d):
        out = []
        for j in range(n, 0, -1):
            for c in self.Rc:
                e = c - self.mu
                if self.has(j - 1, d - e):
                    out.append(c); d -= e; break
            else:
                raise AssertionError
        assert d == 0
        return out


_cache = {}
def red_identity(Rc, a, b, m, K1, nmax, Dmax=None):
    """certificate that (k-m) red constants + m copies of b*k sum to a*k for all k>=K1."""
    mu = a - m * b; D = mu * m
    if mu <= 0 or not Rc: return None
    key = (tuple(Rc), mu)
    if key not in _cache:
        _cache.clear() if len(_cache) > 400 else None
        _cache[key] = Semi(Rc, mu, max(D, Dmax or 0), nmax)
    S = _cache[key]
    if D > S.hi - max(Rc) - mu - 1: return None
    z = next((n for n in range(1, nmax + 1) if S.has(n, 0)), None)
    if z is None: return None
    nlo = max(K1 - m, 0)
    if nlo + z - 1 > nmax: return None
    bases = {}
    for n in range(nlo, nlo + z):
        if not S.has(n, D): return None
        bases[n] = S.build(n, D)
    zero = S.build(z, 0)
    return {'a': a, 'b': b, 'm': m, 'mu': mu, 'z': z, 'zero': zero, 'bases': bases}


def run(l, K1, C, Mmax, verbose=True):
    A = l * l
    def vc(c): return c
    def vm(a): return C + a
    sol = Cadical153(); seen = set(); certs = []
    def add(cl, cert):
        key = tuple(sorted(set(cl)))
        if key in seen: return False
        seen.add(key); sol.add_clause(list(key)); certs.append(cert); return True
    it = 0
    while True:
        it += 1
        if not sol.solve():
            if verbose: print(f"UNSAT after {it} iterations, {len(certs)} clauses", flush=True)
            return certs
        pos = set(v for v in sol.get_model() if v > 0)
        red_c = [c for c in range(1, C + 1) if vc(c) in pos]
        blue_c = set(c for c in range(1, C + 1) if vc(c) not in pos)
        red_m = [a for a in range(1, A + 1) if vm(a) in pos]
        blue_m = set(a for a in range(1, A + 1) if vm(a) not in pos)
        new = 0
        for y, xs in blue_sols(blue_c, l, C):
            new += add([vc(v) for v in set(xs) | {y}], ('Bc', y, xs))
        for y, xs in blue_sols(blue_m, l, A):
            new += add([vm(v) for v in set(xs) | {y}], ('Bm', y, xs))
        nmax = K1 + 4 * l
        for a in red_m:
            opts = [(0, 0)] + [(b, m) for b in red_m if b < a for m in range(1, min(Mmax, K1) + 1) if m * b < a]
            for b, m in opts:
                cert = red_identity(red_c, a, b, m, K1, nmax, A * Mmax)
                if cert:
                    used = set(cert['zero']).union(*[set(v) for v in cert['bases'].values()])
                    cl = [-vm(a)] + ([-vm(b)] if m else []) + [-vc(c) for c in used]
                    if add(cl, ('R', cert)):
                        new += 1; break
        if verbose and it % 20 == 0:
            print(f" iter {it}: clauses {len(certs)}", flush=True)
        if new == 0:
            if verbose:
                print("SAT: symbolic colouring survives", flush=True)
                print(" red constants:", red_c)
                print(" red multiples:", red_m)
            return None


if __name__ == '__main__':
    l, K1, C = map(int, sys.argv[1:4])
    Mmax = int(sys.argv[4]) if len(sys.argv) > 4 else l * l
    res = run(l, K1, C, Mmax)
    if res and len(sys.argv) > 5:
        res = [list(c) if c[0] != 'R' else ['R', c[1]] for c in res]
        json.dump({'l': l, 'K1': K1, 'C': C, 'certs': res}, open(sys.argv[5], 'w'))
