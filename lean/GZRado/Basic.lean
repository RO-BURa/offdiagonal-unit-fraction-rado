import Mathlib

/-!
# Off-diagonal Rado numbers `f(L_k, U_l)`: definitions and a refutation-tree checker

`L_k : x₁ + ⋯ + x_k = y` (red, `true`) and `U_l : 1/x₁ + ⋯ + 1/x_l = 1/y` (blue, `false`),
values may repeat.  Author: AI Assistant
-/

namespace GZRado

/-- A red solution of `x₁ + ⋯ + x_k = y` inside `[1, N]`. -/
def RedL (k N : ℕ) (c : ℕ → Bool) : Prop :=
  ∃ (y : ℕ) (xs : List ℕ), xs.length = k ∧ 1 ≤ y ∧ y ≤ N ∧ c y = true ∧
    (∀ x ∈ xs, 1 ≤ x ∧ x ≤ N ∧ c x = true) ∧ xs.sum = y

/-- A blue solution of `1/x₁ + ⋯ + 1/x_l = 1/y` inside `[1, N]`. -/
def BlueU (l N : ℕ) (c : ℕ → Bool) : Prop :=
  ∃ (y : ℕ) (xs : List ℕ), xs.length = l ∧ 1 ≤ y ∧ y ≤ N ∧ c y = false ∧
    (∀ x ∈ xs, 1 ≤ x ∧ x ≤ N ∧ c x = false) ∧
    (xs.map (fun x : ℕ => (1 : ℚ) / x)).sum = 1 / y

/-- Every red/blue colouring of `[1, N]` has a red `L_k` or a blue `U_l` solution. -/
def Forces (k l N : ℕ) : Prop := ∀ c : ℕ → Bool, RedL k N c ∨ BlueU l N c

lemma forces_mono {k l N N' : ℕ} (h : Forces k l N) (hN : N ≤ N') : Forces k l N' := by
  intro c
  rcases h c with ⟨y, xs, h1, h2, h3, h4, h5, h6⟩ | ⟨y, xs, h1, h2, h3, h4, h5, h6⟩
  · exact Or.inl ⟨y, xs, h1, h2, by omega, h4,
      fun x hx => ⟨(h5 x hx).1, by have := (h5 x hx).2.1; omega, (h5 x hx).2.2⟩, h6⟩
  · exact Or.inr ⟨y, xs, h1, h2, by omega, h4,
      fun x hx => ⟨(h5 x hx).1, by have := (h5 x hx).2.1; omega, (h5 x hx).2.2⟩, h6⟩

/-- The off-diagonal Rado number is `v`: `v` forces and `v - 1` does not. -/
theorem isLeast_of {k l v : ℕ} (hv : 2 ≤ v) (h1 : Forces k l v) (h2 : ¬ Forces k l (v - 1)) :
    IsLeast {n : ℕ | 1 ≤ n ∧ Forces k l n} v := by
  refine ⟨⟨by omega, h1⟩, ?_⟩
  intro n ⟨_, hn⟩
  by_contra hlt
  exact h2 (forces_mono hn (by omega))

/-! ## Clauses and refutation trees over abstract variables -/

/-- A clause: the variables `vars` must not all have colour `col`. -/
structure Cl where
  col : Bool
  vars : List ℕ
deriving Repr

inductive Tree
  | leaf (i : ℕ)
  | node (v : ℕ) (t f : Tree)
deriving Repr

def allCol (a : List (ℕ × Bool)) (b : Bool) (vs : List ℕ) : Bool :=
  vs.all (fun u => a.lookup u == some b)

def check (cls : List Cl) : Tree → List (ℕ × Bool) → Bool
  | .leaf i, a => match cls[i]? with
    | some C => allCol a C.col C.vars
    | none => false
  | .node v t f, a => check cls t ((v, true) :: a) && check cls f ((v, false) :: a)

def Consistent (σ : ℕ → Bool) (a : List (ℕ × Bool)) : Prop :=
  ∀ v b, a.lookup v = some b → σ v = b

lemma consistent_cons {σ : ℕ → Bool} {a : List (ℕ × Bool)} {v : ℕ} {b : Bool}
    (h : Consistent σ a) (hv : σ v = b) : Consistent σ ((v, b) :: a) := by
  intro u e hu
  by_cases huv : u = v
  · subst huv
    simp [List.lookup] at hu
    rw [hv, hu]
  · have : (u == v) = false := by simpa using huv
    simp [List.lookup, this] at hu
    exact h u e hu

theorem check_sound (cls : List Cl) (σ : ℕ → Bool) :
    ∀ (T : Tree) (a : List (ℕ × Bool)), check cls T a = true → Consistent σ a →
      ∃ C ∈ cls, ∀ u ∈ C.vars, σ u = C.col := by
  intro T
  induction T with
  | leaf i =>
    intro a hc ha
    simp only [check] at hc
    cases hI : cls[i]? with
    | none => simp [hI] at hc
    | some C =>
      simp only [hI, allCol, List.all_eq_true, beq_iff_eq] at hc
      exact ⟨C, List.mem_of_getElem? hI, fun u hu => ha u C.col (hc u hu)⟩
  | node v t f iht ihf =>
    intro a hc ha
    simp only [check, Bool.and_eq_true] at hc
    cases hcv : σ v
    · exact ihf _ hc.2 (consistent_cons ha hcv)
    · exact iht _ hc.1 (consistent_cons ha hcv)

theorem check_sound0 {cls : List Cl} {T : Tree} (h : check cls T [] = true) (σ : ℕ → Bool) :
    ∃ C ∈ cls, ∀ u ∈ C.vars, σ u = C.col :=
  check_sound cls σ T [] h (by intro v b hb; simp at hb)

/-! ## Unit-fraction sums -/

lemma sum_inv_scale (xs : List ℕ) (k : ℕ) (hk : 0 < k) :
    ((xs.map (fun x => x * k)).map (fun x : ℕ => (1 : ℚ) / x)).sum =
      (xs.map (fun x : ℕ => (1 : ℚ) / x)).sum / k := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.cast_mul]
    have : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
    by_cases ha : (a : ℚ) = 0
    · simp [ha]
    · field_simp

end GZRado
