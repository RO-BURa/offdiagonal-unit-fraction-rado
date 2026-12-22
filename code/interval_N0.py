#!/usr/bin/env python3
"""For red = [m, mk-1] (blue = rest), N0(m) = least N such that the colouring of [1,N]
has a blue U_l solution (always <= mkl).  LB(k,l) = max_m N0(m) is a lower bound for f.
Flags (k,l) where LB is not a multiple of k*l.  usage: interval_N0.py l k1 k2"""
import sys, subprocess, os
CHECK = os.environ.get('GZCHECK', '/tmp/gz/bin/check')
def has_sol(k, l, m, N):
    s = "".join("1" if m <= i <= m * k - 1 else "0" for i in range(1, N + 1))
    out = [o for o in subprocess.run([CHECK], input=f"{k} {l} {N} 1\n{s}\n", capture_output=True, text=True).stdout.split("\n") if o]
    assert not any(o[0] == "X" for o in out)
    return len(out) > 0, out
def N0(k, l, m):
    lo, hi = m * k - 1, m * k * l   # no solution at lo (blue = [1,m-1] only), solution at hi
    assert has_sol(k, l, m, hi)[0]
    if has_sol(k, l, m, lo)[0]:
        return None  # pure small solution
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if has_sol(k, l, m, mid)[0]: hi = mid
        else: lo = mid
    return hi, has_sol(k, l, m, hi)[1][0]
if __name__ == "__main__":
    l, k1, k2 = map(int, sys.argv[1:4])
    for k in range(k1, k2 + 1):
        best = 0; info = []
        for m in range(2, l + 1):
            r = N0(k, l, m)
            if r is None: continue
            info.append((m, r[0]))
            if r[0] > best: best, wit, bm = r[0], r[1], m
        flag = "" if best % (k * l) == 0 else "  <<< NOT MULTIPLE"
        print(k, l, "LB", best, "=kl*", best / (k * l), "m", bm, info, flag, wit if flag else "", flush=True)
