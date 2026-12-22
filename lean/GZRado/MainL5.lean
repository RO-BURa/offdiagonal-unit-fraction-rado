import GZRado.Lower
import GZRado.L5Sym
import GZRado.L5K6
import GZRado.L5K7
import GZRado.L5K8
import GZRado.L5K9

/-!
# `f(L_k, U_5)` for every `k ≥ 6`

`f(L_6,U_5) = 90`, `f(L_k,U_5) = 20k` for `7 ≤ k ≤ 9`, `f(L_k,U_5) = 25k` for `k ≥ 10`.
Author: AI Assistant
-/

namespace GZRado

/-- The value of `f(L_k, U_5)`. -/
def val5 (k : ℕ) : ℕ := if k = 6 then 90 else if k ≤ 9 then 20 * k else 25 * k

theorem f_L_U5 (k : ℕ) (hk : 6 ≤ k) : IsLeast {n : ℕ | 1 ≤ n ∧ Forces k 5 n} (val5 k) := by
  unfold val5
  by_cases h6 : k = 6
  · subst h6
    exact isLeast_of (by norm_num) L5K6.forces
      (not_forces_interval 5 3 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  by_cases h9 : k ≤ 9
  · simp only [h6, h9, ite_false, ite_true]
    obtain rfl | rfl | rfl : k = 7 ∨ k = 8 ∨ k = 9 := by omega
    · exact isLeast_of (by norm_num) L5K7.forces
        (not_forces_interval 5 4 7 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          le_rfl (by decide +kernel))
    · exact isLeast_of (by norm_num) L5K8.forces
        (not_forces_interval 5 4 8 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          le_rfl (by decide +kernel))
    · exact isLeast_of (by norm_num) L5K9.forces
        (not_forces_interval 5 4 9 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          le_rfl (by decide +kernel))
  · simp only [h6, h9, ite_false]
    have hk10 : 10 ≤ k := by omega
    have hup : Forces k 5 (25 * k) := by
      have := L5Sym.forces k hk10
      rwa [show k * 5 * 5 = 25 * k by ring] at this
    have hlow : ¬ Forces k 5 (25 * k - 1) := by
      have := not_forces_interval 5 5 k 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hk10 (by decide +kernel)
      rwa [show 5 * k * 5 = 25 * k by ring] at this
    exact isLeast_of (by omega) hup hlow

/-- Open Problem 5.2 of Gaiser–Zavhorodko holds for `l = 5`. -/
theorem op52_l5 (k : ℕ) (hk : 5 < k) :
    ∃ h, 1 ≤ h ∧ h ≤ 5 ∧ IsLeast {n : ℕ | 1 ≤ n ∧ Forces k 5 n} (k * 5 * (5 - h + 1)) := by
  have H := f_L_U5 k hk
  unfold val5 at H
  by_cases h6 : k = 6
  · subst h6; exact ⟨3, by norm_num, by norm_num, by simpa using H⟩
  by_cases h9 : k ≤ 9
  · simp only [h6, h9, ite_false, ite_true] at H
    exact ⟨2, by norm_num, by norm_num, by rwa [show k * 5 * (5 - 2 + 1) = 20 * k by ring]⟩
  · simp only [h6, h9, ite_false] at H
    exact ⟨1, by norm_num, by norm_num, by rwa [show k * 5 * (5 - 1 + 1) = 25 * k by ring]⟩

end GZRado
