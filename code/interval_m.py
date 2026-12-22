#!/usr/bin/env python3
"""m*(k,l): largest m <= l such that red = [m, mk-1], blue = rest avoids both
equations on [1, mkl-1].  Prediction: f(L_k,U_l) = k*l*m*.  usage: interval_m.py l k1 k2"""
import sys, subprocess, os
CHECK = os.environ.get('GZCHECK', '/tmp/gz/bin/check')
def avoids(k, l, m):
    N = m * k * l - 1
    s = "".join("1" if m <= i <= m * k - 1 else "0" for i in range(1, N + 1))
    out = subprocess.run([CHECK], input=f"{k} {l} {N} 1\n{s}\n", capture_output=True, text=True).stdout.split("\n")
    out = [o for o in out if o]
    assert not any(o[0] == "X" for o in out)
    return (len(out) == 0), out
def mstar(k, l):
    for m in range(l, 1, -1):
        ok, w = avoids(k, l, m)
        if ok:
            return m
    return None
if __name__ == "__main__":
    l, k1, k2 = map(int, sys.argv[1:4])
    for k in range(k1, k2 + 1):
        m = mstar(k, l)
        print(k, l, "m*", m, "pred", k * l * m if m else None, flush=True)
