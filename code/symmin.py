#!/usr/bin/env python3
"""Shrink a symbolic certificate (sym.py output) to a small unsatisfiable subset.
usage: symmin.py in.json out.json"""
import sys, json
from pysat.solvers import Cadical153
d = json.load(open(sys.argv[1])); l, K1, C = d['l'], d['K1'], d['C']
def clause(c):
    if c[0] == 'Bc': return sorted(set(c[2]) | {c[1]})
    if c[0] == 'Bm': return sorted(C + v for v in set(c[2]) | {c[1]})
    r = c[1]; used = set(r['zero']).union(*[set(v) for v in r['bases'].values()])
    return [-(C + r['a'])] + ([-(C + r['b'])] if r['m'] else []) + [-v for v in used]
cs = [c for c in d['certs'] if c[0] != 'R' or c[1]['m'] <= K1]
for rnd in range(6):
    s = Cadical153(); base = 10**7
    for i, c in enumerate(cs): s.add_clause(clause(c) + [-(base + i)])
    assert not s.solve(assumptions=[base + i for i in range(len(cs))])
    core = sorted(a - base for a in s.get_core())
    if len(core) == len(cs): break
    cs = [cs[i] for i in core]; print('round', rnd, len(cs), flush=True)
i = 0
while i < len(cs):
    s = Cadical153(bootstrap_with=[clause(c) for j, c in enumerate(cs) if j != i])
    if s.solve(): i += 1
    else: cs = cs[:i] + cs[i+1:]
print('minimal', len(cs))
d['certs'] = cs; json.dump(d, open(sys.argv[2], 'w'))
