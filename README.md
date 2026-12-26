> **선행 연구 안내 (2026-12-26 추가).** k = ℓ+1 인 경우(90, 126, 168, 216)와 ℓ = 3, 4 의 값은
> lean4human 저장소 L4H-20261210-031914-19D6 (2026-12-10) 에 먼저 있습니다. 확인한 범위에서
> ℓ ≥ 5, k ≥ ℓ+2 의 값은 이 저장소에만 있습니다.
>
> *Prior work.* The cases k = l+1 (values 90, 126, 168, 216) and l = 3, 4 appeared earlier in the
> lean4human repository L4H-20261210-031914-19D6 (2026-12-10). As far as we found, the values for
> l >= 5 with k >= l+2 are new here.

# Gaiser–Zavhorodko Open Problem 5.2: exact values of f(L_k, U_ℓ) for ℓ = 5, 6, 7, 8

Made with AI assistance (AI Assistant). Status 2026-12-22: ℓ = 5, 6, 7, 8 are proved in Lean 4 + Mathlib
(`lean/`, see `lean/CHECK.txt`; only the standard axioms, no `sorry`, no `native_decide`).
Not yet reviewed by a person.

## Problem

L_k: x₁+⋯+x_k = y, U_ℓ: 1/x₁+⋯+1/x_ℓ = 1/y (values may repeat).
f(L_k, U_ℓ) = least n such that every red/blue colouring of [1, n] has a red L_k solution or a blue U_ℓ solution.
Open Problem 5.2 (Gaiser–Zavhorodko, arXiv:2612.02949): for k > ℓ ≥ 3, is f(L_k, U_ℓ) = kℓ(ℓ−h+1) for some h ∈ [1, ℓ]?

Already known (other people): ℓ = 3 (9k), ℓ = 4 (16k), k = ℓ+1 (3ℓ(ℓ+1)) in the trureturing library;
kℓ² for k large in the paper (Thm 3.3); f ≥ 3kℓ for k > ℓ ≥ 3 (shubhamphal/arxiv-2612-02949).

## Results (all in Lean)

| ℓ | f(L_k, U_ℓ) |
|---|---|
| 5 | 90 (k=6), 20k (7 ≤ k ≤ 9), 25k (k ≥ 10) |
| 6 | 126 (k=7), 24k (8–12), 30k (13–20), 36k (k ≥ 21) |
| 7 | 21k (8, 9), 28k (10–14), 35k (15–25), 49k (k ≥ 26) |
| 8 | 24k (9, 10), 32k (11–16), 40k (17–34), 56k (35–52), 64k (k ≥ 53) |

So Open Problem 5.2 holds for ℓ = 5, 6, 7, 8 (Lean: `op52_l5` … `op52_l8`).
For ℓ = 7 and ℓ = 8 the value m* = 6 never occurs: m* jumps from 5 to 7.

**Conjecture (refined form of 5.2).** For k > ℓ ≥ 3, f(L_k,U_ℓ) = kℓ·m*(k,ℓ), where m* is the largest m ≤ ℓ
such that the colouring red = [m, mk−1], blue = [1, m−1] ∪ [mk, mkℓ−1] has no blue U_ℓ solution
(`code/interval_m.py`). True for ℓ ≤ 8.
The threshold K(ℓ) from which m* = ℓ is 10, 21, 26, 53, 94, 757, 917 for ℓ = 5..11 (`lower.py`), and it is sharp.

## Proof structure

1. **Lower bounds** f ≥ m kℓ: the interval colouring. Lean `not_forces_interval` reduces it to a finite check
   `crit ℓ m K` over nondecreasing lists of small inputs (every positive D = 1/v − Σ small exceeds t/(mK)),
   valid for every k ≥ K. Used both for single k and for all k ≥ K(ℓ).
2. **Upper bounds, finitely many k:** an unsatisfiable set of red L_k / blue U_ℓ solutions inside [1, N]
   (`core.py`, or `core_u.py` restricted to constants ≤ C and multiples of k), minimised, with a refutation
   tree (`export_lean.py`). Files `data/core_l{ℓ}_k{k}.json`, Lean `GZRado/L{ℓ}K{k}.lean`.
3. **Upper bound kℓ² for all k ≥ K at once** (`sym.py`, `data/sym_l{ℓ}_K{K}_min.json`, Lean `Sym.lean`, `L{ℓ}Sym.lean`).
   Variables: colours of the constants 1..C and of the multiples a·k (1 ≤ a ≤ ℓ²). Clauses valid for every k ≥ K:
   blue U_ℓ solutions among constants; blue U_ℓ solutions among the multiples (1/a₀ = Σ1/aᵢ, scale invariant);
   red identities "m copies of b·k plus k−m constants = a·k", certified by base multisets for every count in
   [K−m, K−m+z−1] (sum μn + μm, μ = a − mb) and a zero-sum block of z constants (sum μz).
   Used: ℓ=5 K=10 (431 clauses), ℓ=6 K=40 (409 clauses; k = 21..39 by single-k certificates), ℓ=7 K=26, C=200 (412 clauses),
   ℓ=8 K=53, C=200 (302 clauses). Single-k certificates for ℓ = 8 use constants up to 600 (420 is needed near k = 52).

## Reproduce

```
g++ -O2 -o /tmp/gz/check code/check.cpp
GZCHECK=/tmp/gz/check python3 code/core_u.py 25 7 875 out.json 200   # single k, restricted universe
python3 code/verify_core.py data/core_l7_k25.json                      # independent check
python3 code/verify_sym.py data/sym_l7_K26_min.json                    # all k >= 26, upper bound 49k
python3 code/lower.py 7 7 26                                           # all k >= 26, lower bound 49k
cd lean && lake exe cache get && lake build GZRado && lake env lean Ax.lean
```
Python dependencies: python-sat.

## Files

- `code/cegar.py`, `code/check.cpp`: lazy clause generation for f(L_k,U_ℓ) (colour code 2 = excluded number).
- `code/core.py`, `code/core_u.py`: minimal unsatisfiable solution sets. `code/verify_core.py`: independent checker.
- `code/sym.py`, `code/symmin.py`, `code/verify_sym.py`: the all-k argument.
- `code/lower.py`, `code/interval_m.py`, `code/interval_N0.py`: interval colourings, m*.
- `code/export_lean.py`: certificates to Lean.
- `data/`: certificates. `lean/`: Lean project (`GZRado/Basic, Sol, Sym, Lower, MainL5, MainL6, MainL7`).

## Sources

- C. Gaiser, M. Zavhorodko, Off-diagonal Rado numbers for equations with unit fractions, arXiv:2612.02949.
- the-omega-institute/trureturing, D5/S3/Combinatorics/ArithmeticRamsey (ℓ = 3, 4, consecutive), read 2026-12-22.
- shubhamphal/arxiv-2612-02949 (Open Problem 5.1, f ≥ 3kℓ), read 2026-12-22.
No code from these repositories is copied here. Some small list lemmas in `lean/GZRado/Lower.lean` are adapted
from this project's own reciprocal-rado Lean files.
