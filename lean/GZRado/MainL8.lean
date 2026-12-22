import GZRado.Lower
import GZRado.L8Sym
import GZRado.L8K9
import GZRado.L8K10
import GZRado.L8K11
import GZRado.L8K12
import GZRado.L8K13
import GZRado.L8K14
import GZRado.L8K15
import GZRado.L8K16
import GZRado.L8K17
import GZRado.L8K18
import GZRado.L8K19
import GZRado.L8K20
import GZRado.L8K21
import GZRado.L8K22
import GZRado.L8K23
import GZRado.L8K24
import GZRado.L8K25
import GZRado.L8K26
import GZRado.L8K27
import GZRado.L8K28
import GZRado.L8K29
import GZRado.L8K30
import GZRado.L8K31
import GZRado.L8K32
import GZRado.L8K33
import GZRado.L8K34
import GZRado.L8K35
import GZRado.L8K36
import GZRado.L8K37
import GZRado.L8K38
import GZRado.L8K39
import GZRado.L8K40
import GZRado.L8K41
import GZRado.L8K42
import GZRado.L8K43
import GZRado.L8K44
import GZRado.L8K45
import GZRado.L8K46
import GZRado.L8K47
import GZRado.L8K48
import GZRado.L8K49
import GZRado.L8K50
import GZRado.L8K51
import GZRado.L8K52

/-!
# `f(L_k, U_8)` for every `k ≥ 9`

24k for 9 ≤ k ≤ 10, 32k for 11 ≤ k ≤ 16, 40k for 17 ≤ k ≤ 34, 56k for 35 ≤ k ≤ 52, 64k for k ≥ 53.  Author: AI Assistant
-/

namespace GZRado

/-- `f(L_k, U_8) = 8 k · m8 k`. -/
def m8 (k : ℕ) : ℕ := if k ≤ 10 then 3 else if k ≤ 16 then 4 else if k ≤ 34 then 5 else if k ≤ 52 then 7 else 8

set_option maxHeartbeats 0 in
theorem f_L_U8_small (k : ℕ) (hk : 9 ≤ k) (hk' : k ≤ 52) :
    IsLeast {n : ℕ | 1 ≤ n ∧ Forces k 8 n} (8 * k * m8 k) := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 ∨ k = 32 ∨ k = 33 ∨ k = 34 ∨ k = 35 ∨ k = 36 ∨ k = 37 ∨ k = 38 ∨ k = 39 ∨ k = 40 ∨ k = 41 ∨ k = 42 ∨ k = 43 ∨ k = 44 ∨ k = 45 ∨ k = 46 ∨ k = 47 ∨ k = 48 ∨ k = 49 ∨ k = 50 ∨ k = 51 ∨ k = 52 := by omega
  · rw [show m8 9 = 3 from rfl]
    exact isLeast_of (by norm_num) L8K9.forces
      (not_forces_interval 8 3 9 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m8 10 = 3 from rfl]
    exact isLeast_of (by norm_num) L8K10.forces
      (not_forces_interval 8 3 10 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m8 11 = 4 from rfl]
    exact isLeast_of (by norm_num) L8K11.forces
      (not_forces_interval 8 4 11 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m8 12 = 4 from rfl]
    exact isLeast_of (by norm_num) L8K12.forces
      (not_forces_interval 8 4 12 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m8 13 = 4 from rfl]
    exact isLeast_of (by norm_num) L8K13.forces
      (not_forces_interval 8 4 13 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m8 14 = 4 from rfl]
    exact isLeast_of (by norm_num) L8K14.forces
      (not_forces_interval 8 4 14 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m8 15 = 4 from rfl]
    exact isLeast_of (by norm_num) L8K15.forces
      (not_forces_interval 8 4 15 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m8 16 = 4 from rfl]
    exact isLeast_of (by norm_num) L8K16.forces
      (not_forces_interval 8 4 16 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m8 17 = 5 from rfl]
    exact isLeast_of (by norm_num) L8K17.forces
      (not_forces_interval 8 5 17 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m8 18 = 5 from rfl]
    exact isLeast_of (by norm_num) L8K18.forces
      (not_forces_interval 8 5 18 18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m8 19 = 5 from rfl]
    exact isLeast_of (by norm_num) L8K19.forces
      (not_forces_interval 8 5 19 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m8 20 = 5 from rfl]
    exact isLeast_of (by norm_num) L8K20.forces
      (not_forces_interval 8 5 20 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m8 21 = 5 from rfl]
    exact isLeast_of (by norm_num) L8K21.forces
      (not_forces_interval 8 5 21 21 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m8 22 = 5 from rfl]
    exact isLeast_of (by norm_num) L8K22.forces
      (not_forces_interval 8 5 22 22 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m8 23 = 5 from rfl]
    exact isLeast_of (by norm_num) L8K23.forces
      (not_forces_interval 8 5 23 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m8 24 = 5 from rfl]
    exact isLeast_of (by norm_num) L8K24.forces
      (not_forces_interval 8 5 24 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m8 25 = 5 from rfl]
    exact isLeast_of (by norm_num) L8K25.forces
      (not_forces_interval 8 5 25 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m8 26 = 5 from rfl]
    exact isLeast_of (by norm_num) L8K26.forces
      (not_forces_interval 8 5 26 26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m8 27 = 5 from rfl]
    exact isLeast_of (by norm_num) L8K27.forces
      (not_forces_interval 8 5 27 27 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m8 28 = 5 from rfl]
    exact isLeast_of (by norm_num) L8K28.forces
      (not_forces_interval 8 5 28 28 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m8 29 = 5 from rfl]
    exact isLeast_of (by norm_num) L8K29.forces
      (not_forces_interval 8 5 29 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m8 30 = 5 from rfl]
    exact isLeast_of (by norm_num) L8K30.forces
      (not_forces_interval 8 5 30 30 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m8 31 = 5 from rfl]
    exact isLeast_of (by norm_num) L8K31.forces
      (not_forces_interval 8 5 31 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m8 32 = 5 from rfl]
    exact isLeast_of (by norm_num) L8K32.forces
      (not_forces_interval 8 5 32 32 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m8 33 = 5 from rfl]
    exact isLeast_of (by norm_num) L8K33.forces
      (not_forces_interval 8 5 33 33 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m8 34 = 5 from rfl]
    exact isLeast_of (by norm_num) L8K34.forces
      (not_forces_interval 8 5 34 34 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m8 35 = 7 from rfl]
    exact isLeast_of (by norm_num) L8K35.forces
      (not_forces_interval 8 7 35 35 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m8 36 = 7 from rfl]
    exact isLeast_of (by norm_num) L8K36.forces
      (not_forces_interval 8 7 36 36 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m8 37 = 7 from rfl]
    exact isLeast_of (by norm_num) L8K37.forces
      (not_forces_interval 8 7 37 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m8 38 = 7 from rfl]
    exact isLeast_of (by norm_num) L8K38.forces
      (not_forces_interval 8 7 38 38 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m8 39 = 7 from rfl]
    exact isLeast_of (by norm_num) L8K39.forces
      (not_forces_interval 8 7 39 39 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m8 40 = 7 from rfl]
    exact isLeast_of (by norm_num) L8K40.forces
      (not_forces_interval 8 7 40 40 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m8 41 = 7 from rfl]
    exact isLeast_of (by norm_num) L8K41.forces
      (not_forces_interval 8 7 41 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m8 42 = 7 from rfl]
    exact isLeast_of (by norm_num) L8K42.forces
      (not_forces_interval 8 7 42 42 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m8 43 = 7 from rfl]
    exact isLeast_of (by norm_num) L8K43.forces
      (not_forces_interval 8 7 43 43 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m8 44 = 7 from rfl]
    exact isLeast_of (by norm_num) L8K44.forces
      (not_forces_interval 8 7 44 44 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m8 45 = 7 from rfl]
    exact isLeast_of (by norm_num) L8K45.forces
      (not_forces_interval 8 7 45 45 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m8 46 = 7 from rfl]
    exact isLeast_of (by norm_num) L8K46.forces
      (not_forces_interval 8 7 46 46 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m8 47 = 7 from rfl]
    exact isLeast_of (by norm_num) L8K47.forces
      (not_forces_interval 8 7 47 47 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m8 48 = 7 from rfl]
    exact isLeast_of (by norm_num) L8K48.forces
      (not_forces_interval 8 7 48 48 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m8 49 = 7 from rfl]
    exact isLeast_of (by norm_num) L8K49.forces
      (not_forces_interval 8 7 49 49 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m8 50 = 7 from rfl]
    exact isLeast_of (by norm_num) L8K50.forces
      (not_forces_interval 8 7 50 50 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m8 51 = 7 from rfl]
    exact isLeast_of (by norm_num) L8K51.forces
      (not_forces_interval 8 7 51 51 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))
  · rw [show m8 52 = 7 from rfl]
    exact isLeast_of (by norm_num) L8K52.forces
      (not_forces_interval 8 7 52 52 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl (by decide +kernel))

theorem f_L_U8 (k : ℕ) (hk : 9 ≤ k) : IsLeast {n : ℕ | 1 ≤ n ∧ Forces k 8 n} (8 * k * m8 k) := by
  by_cases hs : k ≤ 52
  · exact f_L_U8_small k hk hs
  · have hkK : 53 ≤ k := by omega
    have hm : m8 k = 8 := by unfold m8; split_ifs <;> omega
    rw [hm]
    have hup : Forces k 8 (8 * k * 8) := by
      have := L8Sym.forces k hkK
      rwa [show k * 8 * 8 = 8 * k * 8 by ring] at this
    have hlow : ¬ Forces k 8 (8 * k * 8 - 1) :=
      not_forces_interval 8 8 k 53 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hkK (by decide +kernel)
    exact isLeast_of (by nlinarith) hup hlow

/-- Open Problem 5.2 of Gaiser–Zavhorodko holds for `l = 8`. -/
theorem op52_l8 (k : ℕ) (hk : 8 < k) :
    ∃ h, 1 ≤ h ∧ h ≤ 8 ∧ IsLeast {n : ℕ | 1 ≤ n ∧ Forces k 8 n} (k * 8 * (8 - h + 1)) := by
  have H := f_L_U8 k hk
  refine ⟨9 - m8 k, ?_, ?_, ?_⟩
  · unfold m8; split_ifs <;> omega
  · unfold m8; split_ifs <;> omega
  · have : 8 - (9 - m8 k) + 1 = m8 k := by unfold m8; split_ifs <;> omega
    rw [this, show k * 8 * m8 k = 8 * k * m8 k by ring]; exact H

end GZRado
