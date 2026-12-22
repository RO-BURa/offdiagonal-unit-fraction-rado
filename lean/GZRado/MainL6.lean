import GZRado.Lower
import GZRado.L6Sym
import GZRado.L6K7
import GZRado.L6K8
import GZRado.L6K9
import GZRado.L6K10
import GZRado.L6K11
import GZRado.L6K12
import GZRado.L6K13
import GZRado.L6K14
import GZRado.L6K15
import GZRado.L6K16
import GZRado.L6K17
import GZRado.L6K18
import GZRado.L6K19
import GZRado.L6K20
import GZRado.L6K21
import GZRado.L6K22
import GZRado.L6K23
import GZRado.L6K24
import GZRado.L6K25
import GZRado.L6K26
import GZRado.L6K27
import GZRado.L6K28
import GZRado.L6K29
import GZRado.L6K30
import GZRado.L6K31
import GZRado.L6K32
import GZRado.L6K33
import GZRado.L6K34
import GZRado.L6K35
import GZRado.L6K36
import GZRado.L6K37
import GZRado.L6K38
import GZRado.L6K39

/-!
# `f(L_k, U_6)` for every `k ≥ 7`

`f(L_7,U_6) = 126`, `24k` for `8 ≤ k ≤ 12`, `30k` for `13 ≤ k ≤ 20`, `36k` for `k ≥ 21`.
Author: AI Assistant
-/

namespace GZRado

/-- The value of `f(L_k, U_6)`. -/
def val6 (k : ℕ) : ℕ :=
  if k = 7 then 126 else if k ≤ 12 then 24 * k else if k ≤ 20 then 30 * k else 36 * k

/-- `f(L_k, U_6) = 6 k · m*` with `m* = 3, 4, 5, 6`. -/
def m6 (k : ℕ) : ℕ := if k = 7 then 3 else if k ≤ 12 then 4 else if k ≤ 20 then 5 else 6

lemma val6_eq (k : ℕ) (hk : 7 ≤ k) : val6 k = 6 * k * m6 k := by
  unfold val6 m6
  split_ifs with h1 h2 h3 <;> (try subst h1) <;> ring

theorem f_L_U6_small (k : ℕ) (hk : 7 ≤ k) (hk' : k ≤ 39) :
    IsLeast {n : ℕ | 1 ≤ n ∧ Forces k 6 n} (6 * k * m6 k) := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 ∨ k = 32 ∨ k = 33 ∨ k = 34 ∨ k = 35 ∨ k = 36 ∨ k = 37 ∨ k = 38 ∨ k = 39 := by omega
  · rw [show m6 7 = 3 from rfl]
    exact isLeast_of (by norm_num) L6K7.forces
      (not_forces_interval 6 3 7 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m6 8 = 4 from rfl]
    exact isLeast_of (by norm_num) L6K8.forces
      (not_forces_interval 6 4 8 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m6 9 = 4 from rfl]
    exact isLeast_of (by norm_num) L6K9.forces
      (not_forces_interval 6 4 9 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m6 10 = 4 from rfl]
    exact isLeast_of (by norm_num) L6K10.forces
      (not_forces_interval 6 4 10 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m6 11 = 4 from rfl]
    exact isLeast_of (by norm_num) L6K11.forces
      (not_forces_interval 6 4 11 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m6 12 = 4 from rfl]
    exact isLeast_of (by norm_num) L6K12.forces
      (not_forces_interval 6 4 12 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m6 13 = 5 from rfl]
    exact isLeast_of (by norm_num) L6K13.forces
      (not_forces_interval 6 5 13 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m6 14 = 5 from rfl]
    exact isLeast_of (by norm_num) L6K14.forces
      (not_forces_interval 6 5 14 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m6 15 = 5 from rfl]
    exact isLeast_of (by norm_num) L6K15.forces
      (not_forces_interval 6 5 15 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m6 16 = 5 from rfl]
    exact isLeast_of (by norm_num) L6K16.forces
      (not_forces_interval 6 5 16 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m6 17 = 5 from rfl]
    exact isLeast_of (by norm_num) L6K17.forces
      (not_forces_interval 6 5 17 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m6 18 = 5 from rfl]
    exact isLeast_of (by norm_num) L6K18.forces
      (not_forces_interval 6 5 18 18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m6 19 = 5 from rfl]
    exact isLeast_of (by norm_num) L6K19.forces
      (not_forces_interval 6 5 19 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m6 20 = 5 from rfl]
    exact isLeast_of (by norm_num) L6K20.forces
      (not_forces_interval 6 5 20 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m6 21 = 6 from rfl]
    exact isLeast_of (by norm_num) L6K21.forces
      (not_forces_interval 6 6 21 21 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m6 22 = 6 from rfl]
    exact isLeast_of (by norm_num) L6K22.forces
      (not_forces_interval 6 6 22 22 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m6 23 = 6 from rfl]
    exact isLeast_of (by norm_num) L6K23.forces
      (not_forces_interval 6 6 23 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m6 24 = 6 from rfl]
    exact isLeast_of (by norm_num) L6K24.forces
      (not_forces_interval 6 6 24 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m6 25 = 6 from rfl]
    exact isLeast_of (by norm_num) L6K25.forces
      (not_forces_interval 6 6 25 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m6 26 = 6 from rfl]
    exact isLeast_of (by norm_num) L6K26.forces
      (not_forces_interval 6 6 26 26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m6 27 = 6 from rfl]
    exact isLeast_of (by norm_num) L6K27.forces
      (not_forces_interval 6 6 27 27 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m6 28 = 6 from rfl]
    exact isLeast_of (by norm_num) L6K28.forces
      (not_forces_interval 6 6 28 28 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m6 29 = 6 from rfl]
    exact isLeast_of (by norm_num) L6K29.forces
      (not_forces_interval 6 6 29 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m6 30 = 6 from rfl]
    exact isLeast_of (by norm_num) L6K30.forces
      (not_forces_interval 6 6 30 30 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m6 31 = 6 from rfl]
    exact isLeast_of (by norm_num) L6K31.forces
      (not_forces_interval 6 6 31 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m6 32 = 6 from rfl]
    exact isLeast_of (by norm_num) L6K32.forces
      (not_forces_interval 6 6 32 32 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m6 33 = 6 from rfl]
    exact isLeast_of (by norm_num) L6K33.forces
      (not_forces_interval 6 6 33 33 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m6 34 = 6 from rfl]
    exact isLeast_of (by norm_num) L6K34.forces
      (not_forces_interval 6 6 34 34 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m6 35 = 6 from rfl]
    exact isLeast_of (by norm_num) L6K35.forces
      (not_forces_interval 6 6 35 35 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m6 36 = 6 from rfl]
    exact isLeast_of (by norm_num) L6K36.forces
      (not_forces_interval 6 6 36 36 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m6 37 = 6 from rfl]
    exact isLeast_of (by norm_num) L6K37.forces
      (not_forces_interval 6 6 37 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m6 38 = 6 from rfl]
    exact isLeast_of (by norm_num) L6K38.forces
      (not_forces_interval 6 6 38 38 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m6 39 = 6 from rfl]
    exact isLeast_of (by norm_num) L6K39.forces
      (not_forces_interval 6 6 39 39 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))

theorem f_L_U6 (k : ℕ) (hk : 7 ≤ k) : IsLeast {n : ℕ | 1 ≤ n ∧ Forces k 6 n} (val6 k) := by
  rw [val6_eq k hk]
  by_cases h39 : k ≤ 39
  · exact f_L_U6_small k hk h39
  · have hk40 : 40 ≤ k := by omega
    have hm : m6 k = 6 := by unfold m6; split_ifs <;> omega
    rw [hm]
    have hup : Forces k 6 (6 * k * 6) := by
      have := L6Sym.forces k hk40
      rwa [show k * 6 * 6 = 6 * k * 6 by ring] at this
    have hlow : ¬ Forces k 6 (6 * k * 6 - 1) :=
      not_forces_interval 6 6 k 21 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by omega) (by decide +kernel)
    exact isLeast_of (by nlinarith) hup hlow

/-- Open Problem 5.2 of Gaiser–Zavhorodko holds for `l = 6`. -/
theorem op52_l6 (k : ℕ) (hk : 6 < k) :
    ∃ h, 1 ≤ h ∧ h ≤ 6 ∧ IsLeast {n : ℕ | 1 ≤ n ∧ Forces k 6 n} (k * 6 * (6 - h + 1)) := by
  have H := f_L_U6 k hk
  rw [val6_eq k hk] at H
  refine ⟨7 - m6 k, ?_, ?_, ?_⟩
  · unfold m6; split_ifs <;> omega
  · unfold m6; split_ifs <;> omega
  · have : 6 - (7 - m6 k) + 1 = m6 k := by unfold m6; split_ifs <;> omega
    rw [this, show k * 6 * m6 k = 6 * k * m6 k by ring]; exact H

end GZRado
