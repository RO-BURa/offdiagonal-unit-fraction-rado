#!/usr/bin/env python3
"""Lower bound f(L_k,U_l) >= m k l from the colouring red = [m, mk-1], blue = rest of [1, mkl-1].
Red side: k reds sum to >= mk > mk-1.  Blue side: the output v must be < m (a blue v >= mk
gives sum >= l/(mkl-1) > 1/(mk) >= 1/v), not every input is small (sum >= l/(m-1) > 1 >= 1/v
since m <= l), so 1/v - sum(small inputs) = D must equal the sum T of t >= 1 large reciprocals,
0 < T <= t/(mk).  Mode 'all': exact finite check that no D > 0 has D <= t/(mK), which proves
avoidance for every k >= K.  usage: lower.py l m K"""
import sys
from fractions import Fraction as F
from itertools import combinations_with_replacement as cwr
l, m, K = map(int, sys.argv[1:4])
assert 2 <= m <= l
worst = None
for v in range(1, m):
    for s in range(0, l):          # number of small inputs; t = l - s >= 1 large inputs
        t = l - s
        for A in cwr(range(v + 1, m), s):
            D = F(1, v) - sum((F(1, a) for a in A), F(0))
            if D <= 0: continue
            if D <= F(t, m * K):
                print("FAIL", v, A, t, D); sys.exit(1)
            r = D * m / t   # need r > 1/k
            if worst is None or r < worst[0]: worst = (r, v, A, t)
print(f"OK: red [{m}, {m}k-1] avoids on [1, {m}k*{l}-1] for every k >= {K}; tightest (D, v, small, t):", worst[1:], "needs k >", 1 / worst[0])
