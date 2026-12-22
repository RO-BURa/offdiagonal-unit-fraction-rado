#!/usr/bin/env python3
"""Write GZRado/MainL{l}.lean from per-k certificates and the all-k certificate.
usage: gen_main.py l K mspec out.lean
  mspec: comma list "k1-k2:m" giving m* on ranges below K, e.g. "9-10:3,11-16:4"."""
import sys
l, K = int(sys.argv[1]), int(sys.argv[2])
m = {}
for part in sys.argv[3].split(','):
    r, v = part.split(':'); a, b = map(int, r.split('-'))
    for k in range(a, b + 1): m[k] = int(v)
ks = sorted(m)
assert ks == list(range(l + 1, K)), "ranges must cover l+1 .. K-1"
# m function as nested ifs over ranges
ranges = []
for k in ks:
    if ranges and ranges[-1][2] == m[k] and ranges[-1][1] == k - 1: ranges[-1][1] = k
    else: ranges.append([k, k, m[k]])
mdef = " else ".join(f"if k ≤ {b} then {v}" for a, b, v in ranges) + f" else {l}"
imports = "\n".join(f"import GZRado.L{l}K{k}" for k in ks)
cases = "\n".join(f"""  · rw [show m{l} {k} = {m[k]} from rfl]
    exact isLeast_of (by norm_num) L{l}K{k}.forces
      (not_forces_interval {l} {m[k]} {k} {k} (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))""" for k in ks)
pat = " ∨ ".join(f"k = {k}" for k in ks)
rf = " | ".join("rfl" for _ in ks)
desc = ", ".join(f"{l * v}k for {a} ≤ k ≤ {b}" if a < b else f"{l * v}k for k = {a}" for a, b, v in ranges)
s = f"""import GZRado.Lower
import GZRado.L{l}Sym
{imports}

/-!
# `f(L_k, U_{l})` for every `k ≥ {l + 1}`

{desc}, {l * l}k for k ≥ {K}.  Author: AI Assistant
-/

namespace GZRado

/-- `f(L_k, U_{l}) = {l} k · m{l} k`. -/
def m{l} (k : ℕ) : ℕ := {mdef}

set_option maxHeartbeats 0 in
theorem f_L_U{l}_small (k : ℕ) (hk : {l + 1} ≤ k) (hk' : k ≤ {K - 1}) :
    IsLeast {{n : ℕ | 1 ≤ n ∧ Forces k {l} n}} ({l} * k * m{l} k) := by
  obtain {rf} : {pat} := by omega
{cases}

theorem f_L_U{l} (k : ℕ) (hk : {l + 1} ≤ k) : IsLeast {{n : ℕ | 1 ≤ n ∧ Forces k {l} n}} ({l} * k * m{l} k) := by
  by_cases hs : k ≤ {K - 1}
  · exact f_L_U{l}_small k hk hs
  · have hkK : {K} ≤ k := by omega
    have hm : m{l} k = {l} := by unfold m{l}; split_ifs <;> omega
    rw [hm]
    have hup : Forces k {l} ({l} * k * {l}) := by
      have := L{l}Sym.forces k hkK
      rwa [show k * {l} * {l} = {l} * k * {l} by ring] at this
    have hlow : ¬ Forces k {l} ({l} * k * {l} - 1) :=
      not_forces_interval {l} {l} k {K} (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hkK (by decide +kernel)
    exact isLeast_of (by nlinarith) hup hlow

/-- Open Problem 5.2 of Gaiser–Zavhorodko holds for `l = {l}`. -/
theorem op52_l{l} (k : ℕ) (hk : {l} < k) :
    ∃ h, 1 ≤ h ∧ h ≤ {l} ∧ IsLeast {{n : ℕ | 1 ≤ n ∧ Forces k {l} n}} (k * {l} * ({l} - h + 1)) := by
  have H := f_L_U{l} k hk
  refine ⟨{l + 1} - m{l} k, ?_, ?_, ?_⟩
  · unfold m{l}; split_ifs <;> omega
  · unfold m{l}; split_ifs <;> omega
  · have : {l} - ({l + 1} - m{l} k) + 1 = m{l} k := by unfold m{l}; split_ifs <;> omega
    rw [this, show k * {l} * m{l} k = {l} * k * m{l} k by ring]; exact H

end GZRado
"""
open(sys.argv[4], 'w').write(s)
print("wrote", sys.argv[4])
