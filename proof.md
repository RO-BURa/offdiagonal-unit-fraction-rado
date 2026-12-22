# Exact off-diagonal Rado numbers f(L_k, U_ℓ) for ℓ = 5, 6, 7, 8

Made with AI assistance (AI Assistant). Draft, 2026-12-22.

## 1. Statement

For k, ℓ ≥ 2 let f(L_k, U_ℓ) be the least n such that every red/blue colouring of [1, n] contains
a red solution of x₁+⋯+x_k = y or a blue solution of 1/x₁+⋯+1/x_ℓ = 1/y (repetitions allowed).
Gaiser and Zavhorodko (arXiv:2612.02949, Open Problem 5.2) ask whether f(L_k,U_ℓ) = kℓ(ℓ−h+1)
for some h ∈ [1, ℓ] whenever k > ℓ ≥ 3.

For m ≤ ℓ let Γ_m be the colouring of [1, mkℓ−1] with red = [m, mk−1] and blue = the rest, and let
m*(k,ℓ) be the largest m ≤ ℓ for which Γ_m has no blue U_ℓ solution (Γ_m never has a red L_k solution).

**Theorem.** For ℓ ∈ {5, 6, 7, 8} and every k > ℓ, f(L_k, U_ℓ) = kℓ·m*(k,ℓ). Explicitly

| ℓ | m* = 3 | m* = 4 | m* = 5 | m* = 6 | m* = 7 | m* = ℓ |
|---|---|---|---|---|---|---|
| 5 | k = 6 | 7–9 | — | | | k ≥ 10 |
| 6 | 7 | 8–12 | 13–20 | | | k ≥ 21 |
| 7 | 8–9 | 10–14 | 15–25 | never | | k ≥ 26 |
| 8 | 9–10 | 11–16 | 17–34 | never | 35–52 | k ≥ 53 |

In particular Open Problem 5.2 has a positive answer for ℓ = 5, 6, 7, 8. For ℓ = 7 and 8 the value h = ℓ − 5 (that is m* = 6) is skipped.

## 2. Lower bound

Γ_m has no red solution: k reds sum to at least mk. A blue solution has output v < m (if v ≥ mk then
Σ1/xᵢ ≥ ℓ/(mkℓ−1) > 1/(mk) ≥ 1/v). Let A be its small inputs (< m) and t the number of large inputs
(≥ mk). If t = 0 then Σ_A 1/a = 1/v must fail; otherwise D = 1/v − Σ_A 1/a equals a sum of t unit
fractions in [1/(mkℓ−1), 1/(mk)], so 0 < D ≤ t/(mk). The finite check "every positive D exceeds
t/(mK)" proves avoidance for all k ≥ K. Lean: `not_forces_interval` + `crit` (decided by the kernel).
The thresholds K(ℓ) = 10, 21, 26, 53 for ℓ = 5..8 are sharp: below them Γ_ℓ fails, e.g. for ℓ = 8,
1 = 1/4 + 3/5 + 1/7 + 3/420 kills Γ_8 for k ≤ 52 (420 ≥ 8k).

## 3. Upper bound for single k

For each k below K(ℓ) a SAT search (lazy clause generation, `core_u.py`) finds a set of red L_k and
blue U_ℓ solutions inside [1, kℓm*] that no colouring can avoid; the set is minimised and turned into a
refutation tree. It uses only the constants up to C (200 or 600) and the multiples of k.

## 4. Upper bound kℓ² for all k ≥ K(ℓ)

Variables: the colours of the constants 1..C and of the numbers a·k, 1 ≤ a ≤ ℓ². Every clause used is
a solution for every k ≥ K:

* blue U_ℓ solutions among constants;
* blue U_ℓ solutions among multiples: 1/a₀ = Σ1/aᵢ gives 1/(a₀k) = Σ1/(aᵢk);
* red solutions "m copies of b·k plus k − m constants = a·k". Put μ = a − mb. The certificate lists a
  multiset of z constants with sum μz and, for each n ∈ [K−m, K−m+z−1], a multiset of n constants with
  sum μn + μm. For k ≥ K write k − m = n + tz; the base multiset plus t zero-sum blocks plus m copies of
  b·k has k terms and sum μ(k−m) + μm + mbk = ak.

The clause sets (431, 409, 412, 302 clauses for ℓ = 5, 6, 7, 8 with K = 10, 40, 26, 53) are
unsatisfiable. For ℓ = 6 the all-k certificate starts at 40 and k = 21..39 use single-k certificates.

## 5. Verification

* Python: `verify_core.py`, `verify_sym.py`, `lower.py` (exact rational arithmetic, two SAT solvers).
* Lean 4 + Mathlib: `lean/` (`f_L_U5` … `f_L_U8`, `op52_l5` … `op52_l8`), standard axioms only,
  certificates checked with `decide +kernel`.

## 6. Beyond ℓ = 8

K(ℓ) = 94, 757, 917 for ℓ = 9, 10, 11, so the number of single-k cases grows quickly. The data support
the conjecture f(L_k,U_ℓ) = kℓ·m*(k,ℓ) for all k > ℓ ≥ 3, which would answer Open Problem 5.2 positively.
