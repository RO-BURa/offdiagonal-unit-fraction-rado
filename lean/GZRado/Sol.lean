import GZRado.Basic

/-!
# Concrete solutions and the per-`N` certificate theorem
Author: AI Assistant
-/

namespace GZRado

/-- A red `L_k` solution (`red = true`): `Σ count·value = y`;
or a blue `U_l` solution (`red = false`): `1/y = Σ count/value`, checked with a common multiple `M`. -/
structure Sol where
  red : Bool
  y : ℕ
  M : ℕ
  parts : List (ℕ × ℕ)
deriving Repr

def Sol.xs (s : Sol) : List ℕ := s.parts.flatMap (fun p => List.replicate p.1 p.2)

def Sol.vars (s : Sol) : List ℕ := s.y :: s.parts.map Prod.snd

def Sol.cl (s : Sol) : Cl := ⟨s.red, s.vars⟩

/-- Exact check; `lo`, `hi` bound every value. -/
def Sol.valid (k l lo hi : ℕ) (s : Sol) : Bool :=
  decide (lo ≤ s.y) && decide (s.y ≤ hi) && decide (1 ≤ lo) &&
  s.parts.all (fun p => decide (lo ≤ p.2) && decide (p.2 ≤ hi)) &&
  (if s.red then
    ((s.parts.map Prod.fst).sum == k) && ((s.parts.map (fun p => p.1 * p.2)).sum == s.y)
  else
    ((s.parts.map Prod.fst).sum == l) && decide (0 < s.M) &&
    s.parts.all (fun p => s.M % p.2 == 0) &&
    ((s.parts.map (fun p => p.1 * (s.M / p.2))).sum * s.y == s.M))

lemma length_xs (s : Sol) : s.xs.length = (s.parts.map Prod.fst).sum := by
  unfold Sol.xs
  induction s.parts with
  | nil => simp
  | cons p ps ih => simp [List.flatMap_cons, ih]

lemma sum_xs_nat (s : Sol) : s.xs.sum = (s.parts.map (fun p => p.1 * p.2)).sum := by
  unfold Sol.xs
  induction s.parts with
  | nil => simp
  | cons p ps ih => simp [List.flatMap_cons, ih]

lemma sum_xs (s : Sol) :
    (s.xs.map (fun x : ℕ => (1 : ℚ) / x)).sum =
      (s.parts.map (fun p => (p.1 : ℚ) * (1 / p.2))).sum := by
  unfold Sol.xs
  induction s.parts with
  | nil => simp
  | cons p ps ih =>
    simp only [one_div] at ih ⊢
    simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

lemma mem_xs {s : Sol} {x : ℕ} (hx : x ∈ s.xs) : x ∈ s.parts.map Prod.snd := by
  unfold Sol.xs at hx
  rw [List.mem_flatMap] at hx
  obtain ⟨p, hp, hx⟩ := hx
  rw [List.mem_replicate] at hx
  rw [hx.2]
  exact List.mem_map_of_mem hp

lemma sum_map_cast_div (L : List (ℕ × ℕ)) (f : ℕ × ℕ → ℕ) (M : ℚ) :
    (L.map (fun p => ((f p : ℕ) : ℚ) / M)).sum = ((L.map f).sum : ℚ) / M := by
  induction L with
  | nil => simp
  | cons p ps ih => simp [ih, add_div]

/-- What a valid solution gives. -/
lemma valid_spec {k l lo hi : ℕ} {s : Sol} (h : s.valid k l lo hi = true) :
    lo ≤ s.y ∧ s.y ≤ hi ∧ 1 ≤ lo ∧ (∀ x ∈ s.xs, lo ≤ x ∧ x ≤ hi) ∧
    (s.red = true → s.xs.length = k ∧ s.xs.sum = s.y) ∧
    (s.red = false → s.xs.length = l ∧
      (s.xs.map (fun x : ℕ => (1 : ℚ) / x)).sum = 1 / s.y) := by
  simp only [Sol.valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hy1, hy2⟩, hlo⟩, hp⟩, hrest⟩ := h
  refine ⟨hy1, hy2, hlo, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨p, hp', rfl⟩ := List.mem_map.mp (mem_xs hx)
    exact hp p hp'
  · intro hr
    simp only [hr, ite_true, Bool.and_eq_true, beq_iff_eq] at hrest
    exact ⟨by rw [length_xs, hrest.1], by rw [sum_xs_nat, hrest.2]⟩
  · intro hr
    simp only [hr, Bool.false_eq_true, ite_false, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq, List.all_eq_true] at hrest
    obtain ⟨⟨⟨hk, hM⟩, hdiv⟩, hsum⟩ := hrest
    refine ⟨by rw [length_xs, hk], ?_⟩
    rw [sum_xs]
    have hMq : (s.M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
    have key : ∀ p ∈ s.parts, (p.1 : ℚ) * (1 / p.2) = ((p.1 * (s.M / p.2) : ℕ) : ℚ) / s.M := by
      intro p hp'
      have hd : p.2 ∣ s.M := Nat.dvd_of_mod_eq_zero (hdiv p hp')
      have hp2 : (p.2 : ℚ) ≠ 0 := by
        have := (hp p hp').1; exact_mod_cast (by omega : p.2 ≠ 0)
      rw [Nat.cast_mul, Nat.cast_div hd hp2]
      field_simp
    rw [List.map_congr_left key, sum_map_cast_div]
    have hyq : (s.y : ℚ) ≠ 0 := by exact_mod_cast (by omega : s.y ≠ 0)
    have hs : ((s.parts.map (fun p => p.1 * (s.M / p.2))).sum : ℚ) * s.y = s.M := by
      exact_mod_cast hsum
    field_simp
    linarith [hs]

/-- A valid solution whose variables all have the clause colour is a red or blue solution. -/
lemma sol_mono {k l N : ℕ} {s : Sol} (h : s.valid k l 1 N = true) (c : ℕ → Bool)
    (hc : ∀ u ∈ s.vars, c u = s.red) : RedL k N c ∨ BlueU l N c := by
  obtain ⟨hy1, hyN, -, hb, hr, hbl⟩ := valid_spec h
  have hy : c s.y = s.red := hc s.y (by simp [Sol.vars])
  have hx : ∀ x ∈ s.xs, c x = s.red := fun x hx => hc x (List.mem_cons_of_mem _ (mem_xs hx))
  cases hred : s.red
  · obtain ⟨hl, hs⟩ := hbl hred
    exact Or.inr ⟨s.y, s.xs, hl, hy1, hyN, hred ▸ hy,
      fun x hx' => ⟨(hb x hx').1, (hb x hx').2, hred ▸ hx x hx'⟩, hs⟩
  · obtain ⟨hl, hs⟩ := hr hred
    exact Or.inl ⟨s.y, s.xs, hl, hy1, hyN, hred ▸ hy,
      fun x hx' => ⟨(hb x hx').1, (hb x hx').2, hred ▸ hx x hx'⟩, hs⟩

/-- Certificate theorem for one `(k, l, N)`. -/
theorem forces_of_cert {k l N : ℕ} (sols : List Sol) (T : Tree)
    (hv : sols.all (Sol.valid k l 1 N) = true) (hc : check (sols.map Sol.cl) T [] = true) :
    Forces k l N := by
  intro c
  obtain ⟨C, hC, hmono⟩ := check_sound0 hc c
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hC
  exact sol_mono (List.all_eq_true.mp hv s hs) c hmono

end GZRado
