#!/usr/bin/env python3
"""Exact m*(k,l) without the C++ checker: red [m, mk-1] avoids iff no (v, small inputs A, t)
with 1/v - sum(A) = sum of t unit fractions with denominators in [mk, mkl-1].
usage: mstar.py l k1 k2"""
import sys
from fractions import Fraction as F
from itertools import combinations_with_replacement as cwr
def rep(D, t, lo, hi):
    if t == 0: return D == 0
    if D <= 0: return False
    a = max(lo, -(-D.denominator // D.numerator)); b = min(hi, int(t / D))
    return any(rep(D - F(1, x), t - 1, x, hi) for x in range(a, b + 1))
def avoids(k, l, m):
    lo, hi = m * k, m * k * l - 1
    for v in range(1, m):
        for s in range(0, l + 1):
            t = l - s
            for A in cwr(range(v + 1, m), s):
                D = F(1, v) - sum((F(1, a) for a in A), F(0))
                if t == 0:
                    if D == 0: return False
                elif D > 0 and D <= F(t, lo) and rep(D, t, lo, hi): return False
    return True
def mstar(k, l):
    return next(m for m in range(l, 1, -1) if avoids(k, l, m))
if __name__ == "__main__":
    l, k1, k2 = map(int, sys.argv[1:4])
    print(" ".join(f"{k}:{mstar(k, l)}" for k in range(k1, k2 + 1)))
