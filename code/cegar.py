#!/usr/bin/env python3
"""Off-diagonal Rado number f(L_k, U_l) by lazy clause generation (CEGAR).

L_k: x_1+...+x_k = y (red), U_l: 1/x_1+...+1/x_l = 1/y (blue), repeats allowed.
Variable i (1..N) true = red.  A red solution gives clause (some member blue),
a blue solution gives clause (some member red).

usage: cegar.py k l N0 [Nmax]
  Finds the least N in [N0, Nmax] for which no avoiding colouring exists,
  and prints an avoiding colouring for N-1.
"""
import sys, time, bisect, subprocess, os
CHECK = os.environ.get('GZCHECK', '/tmp/gz/bin/check')
MAXSOL = 30
from pysat.solvers import Cadical153


def red_solutions(R, k, N, maxsol=20):
    """multisets of k elements of R whose sum is in R."""
    reach = [1]  # bitset of sums with exactly j elements
    for j in range(1, k + 1):
        prev = reach[-1]; cur = 0
        for r in R:
            cur |= prev << r
        cur &= (1 << (N + 1)) - 1
        reach.append(cur)
    out = []
    Rset = set(R)
    for y in sorted(R, reverse=True):
        if not (reach[k] >> y) & 1:
            continue
        # reconstruct, preferring large parts
        xs = []; s = y
        for j in range(k, 0, -1):
            for r in reversed(R):
                if r <= s and (reach[j - 1] >> (s - r)) & 1:
                    xs.append(r); s -= r; break
        assert s == 0 and len(xs) == k
        out.append((y, tuple(sorted(xs))))
        if len(out) >= maxsol:
            break
    return out


def blue_solutions(B, l, N, maxsol=20, budget=2_000_000):
    """(y, xs) with xs l elements of B, sum 1/x = 1/y, y in B."""
    Bs = sorted(B); Bset = set(B)
    out = []
    steps = [0]

    def rec(p, q, t, lo, acc, y):
        # need t terms >= lo from B summing to p/q
        steps[0] += 1
        if steps[0] > budget:
            raise TimeoutError
        if t == 1:
            if q % p == 0:
                x = q // p
                if x >= lo and x in Bset:
                    out.append((y, tuple(acc + [x])))
                    return True
            return False
        a = max(lo, -(-q // p))
        b = min(N, (t * q) // p)
        i = bisect.bisect_left(Bs, a)
        while i < len(Bs) and Bs[i] <= b:
            x = Bs[i]
            np_ = p * x - q; nq = q * x
            if np_ > 0:
                from math import gcd
                g = gcd(np_, nq)
                if rec(np_ // g, nq // g, t - 1, x, acc + [x], y):
                    return True
            i += 1
        return False

    for y in Bs:
        if rec(1, y, l, y + 1, [], y):
            if len(out) >= maxsol:
                break
    return out


def solve(k, l, N0, Nmax, verbose=True):
    sol = Cadical153()
    nclauses = 0
    seen = set()

    def add(cl):
        nonlocal nclauses
        key = tuple(sorted(set(cl)))
        if key not in seen:
            seen.add(key); sol.add_clause(list(key)); nclauses += 1

    def basic(Nlo, Nhi):
        # x red & kx red is a red solution; x blue & lx blue is a blue solution
        for x in range(1, Nhi + 1):
            if Nlo < k * x <= Nhi:
                add([-x, -k * x])
            if Nlo < l * x <= Nhi:
                add([x, l * x])

    last_model = None
    N = N0
    basic(0, N)
    while N <= Nmax:
        t0 = time.time(); it = 0
        while True:
            it += 1
            ok = sol.solve()
            if not ok:
                if verbose:
                    print(f"N={N}: UNSAT after {it} iters, clauses {nclauses}, {time.time()-t0:.1f}s", flush=True)
                return N, last_model, nclauses
            m = sol.get_model()
            pos = set(v for v in m if v > 0)
            col = {i: (i in pos) for i in range(1, N + 1)}
            R = [i for i in range(1, N + 1) if col[i]]
            inp = f"{k} {l} {N} {MAXSOL}\n" + "".join("1" if col[i] else "0" for i in range(1, N + 1)) + "\n"
            res = subprocess.run([CHECK], input=inp, capture_output=True, text=True).stdout.split("\n")
            new = 0
            for line in res:
                if not line:
                    continue
                if line[0] == "X":
                    raise RuntimeError("checker budget exceeded")
                a = line.split(); vs = set(map(int, a[1:]))
                if a[0] == "R":
                    add([-v for v in vs])
                else:
                    add([v for v in vs])
                new += 1
            if new == 0:
                last_model = (N, R)
                if verbose:
                    print(f"N={N}: avoiding colouring found after {it} iters; red={compress(R)}", flush=True)
                break
        N += 1
        basic(N - 1, N)
    return None, last_model, nclauses


def compress(R):
    if not R:
        return "[]"
    out = []; s = R[0]; p = R[0]
    for x in R[1:]:
        if x == p + 1:
            p = x; continue
        out.append(f"{s}" if s == p else f"{s}-{p}"); s = p = x
    out.append(f"{s}" if s == p else f"{s}-{p}")
    return ",".join(out)


if __name__ == "__main__":
    k, l, N0 = map(int, sys.argv[1:4])
    Nmax = int(sys.argv[4]) if len(sys.argv) > 4 else k * l * l
    res, last, nc = solve(k, l, N0, Nmax)
    print("RESULT", k, l, res, "kl=", k * l, "ratio", (res / (k * l)) if res else None)
