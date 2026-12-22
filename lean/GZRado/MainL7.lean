import GZRado.Lower
import GZRado.L7Sym
import GZRado.L7K8
import GZRado.L7K9
import GZRado.L7K10
import GZRado.L7K11
import GZRado.L7K12
import GZRado.L7K13
import GZRado.L7K14
import GZRado.L7K15
import GZRado.L7K16
import GZRado.L7K17
import GZRado.L7K18
import GZRado.L7K19
import GZRado.L7K20
import GZRado.L7K21
import GZRado.L7K22
import GZRado.L7K23
import GZRado.L7K24
import GZRado.L7K25

/-!
# `f(L_k, U_7)` for every `k ≥ 8`

`f = 21k` for `k = 8, 9`, `28k` for `10 ≤ k ≤ 14`, `35k` for `15 ≤ k ≤ 25`, `49k` for `k ≥ 26`.
The value `42k` (h = 2) never occurs.  Author: AI Assistant
-/

namespace GZRado

/-- `f(L_k, U_7) = 7 k · m7 k`. -/
def m7 (k : ℕ) : ℕ := if k ≤ 9 then 3 else if k ≤ 14 then 4 else if k ≤ 25 then 5 else 7

theorem f_L_U7_small (k : ℕ) (hk : 8 ≤ k) (hk' : k ≤ 25) :
    IsLeast {n : ℕ | 1 ≤ n ∧ Forces k 7 n} (7 * k * m7 k) := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 := by omega
  · rw [show m7 8 = 3 from rfl]
    exact isLeast_of (by norm_num) L7K8.forces
      (not_forces_interval 7 3 8 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m7 9 = 3 from rfl]
    exact isLeast_of (by norm_num) L7K9.forces
      (not_forces_interval 7 3 9 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m7 10 = 4 from rfl]
    exact isLeast_of (by norm_num) L7K10.forces
      (not_forces_interval 7 4 10 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m7 11 = 4 from rfl]
    exact isLeast_of (by norm_num) L7K11.forces
      (not_forces_interval 7 4 11 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m7 12 = 4 from rfl]
    exact isLeast_of (by norm_num) L7K12.forces
      (not_forces_interval 7 4 12 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m7 13 = 4 from rfl]
    exact isLeast_of (by norm_num) L7K13.forces
      (not_forces_interval 7 4 13 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m7 14 = 4 from rfl]
    exact isLeast_of (by norm_num) L7K14.forces
      (not_forces_interval 7 4 14 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m7 15 = 5 from rfl]
    exact isLeast_of (by norm_num) L7K15.forces
      (not_forces_interval 7 5 15 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m7 16 = 5 from rfl]
    exact isLeast_of (by norm_num) L7K16.forces
      (not_forces_interval 7 5 16 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m7 17 = 5 from rfl]
    exact isLeast_of (by norm_num) L7K17.forces
      (not_forces_interval 7 5 17 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m7 18 = 5 from rfl]
    exact isLeast_of (by norm_num) L7K18.forces
      (not_forces_interval 7 5 18 18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m7 19 = 5 from rfl]
    exact isLeast_of (by norm_num) L7K19.forces
      (not_forces_interval 7 5 19 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m7 20 = 5 from rfl]
    exact isLeast_of (by norm_num) L7K20.forces
      (not_forces_interval 7 5 20 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m7 21 = 5 from rfl]
    exact isLeast_of (by norm_num) L7K21.forces
      (not_forces_interval 7 5 21 21 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m7 22 = 5 from rfl]
    exact isLeast_of (by norm_num) L7K22.forces
      (not_forces_interval 7 5 22 22 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m7 23 = 5 from rfl]
    exact isLeast_of (by norm_num) L7K23.forces
      (not_forces_interval 7 5 23 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m7 24 = 5 from rfl]
    exact isLeast_of (by norm_num) L7K24.forces
      (not_forces_interval 7 5 24 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m7 25 = 5 from rfl]
    exact isLeast_of (by norm_num) L7K25.forces
      (not_forces_interval 7 5 25 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))

theorem f_L_U7 (k : ℕ) (hk : 8 ≤ k) : IsLeast {n : ℕ | 1 ≤ n ∧ Forces k 7 n} (7 * k * m7 k) := by
  by_cases h25 : k ≤ 25
  · exact f_L_U7_small k hk h25
  · have hk26 : 26 ≤ k := by omega
    have hm : m7 k = 7 := by unfold m7; split_ifs <;> omega
    rw [hm]
    have hup : Forces k 7 (7 * k * 7) := by
      have := L7Sym.forces k hk26
      rwa [show k * 7 * 7 = 7 * k * 7 by ring] at this
    have hlow : ¬ Forces k 7 (7 * k * 7 - 1) :=
      not_forces_interval 7 7 k 26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hk26 (by decide +kernel)
    exact isLeast_of (by nlinarith) hup hlow

/-- Open Problem 5.2 of Gaiser–Zavhorodko holds for `l = 7`. -/
theorem op52_l7 (k : ℕ) (hk : 7 < k) :
    ∃ h, 1 ≤ h ∧ h ≤ 7 ∧ IsLeast {n : ℕ | 1 ≤ n ∧ Forces k 7 n} (k * 7 * (7 - h + 1)) := by
  have H := f_L_U7 k hk
  refine ⟨8 - m7 k, ?_, ?_, ?_⟩
  · unfold m7; split_ifs <;> omega
  · unfold m7; split_ifs <;> omega
  · have : 7 - (8 - m7 k) + 1 = m7 k := by unfold m7; split_ifs <;> omega
    rw [this, show k * 7 * m7 k = 7 * k * m7 k by ring]; exact H

end GZRado
