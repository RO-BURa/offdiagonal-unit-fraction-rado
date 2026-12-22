import GZRado.Basic

/-!
# Lower bounds from interval colourings

Red `[m, mk-1]`, blue `[1, m-1] ∪ [mk, mkl-1]`.  A finite check `crit l m K` (all nondecreasing
lists of small inputs) shows that this colouring has no blue `U_l` solution for every `k ≥ K`.
Author: AI Assistant
-/

namespace GZRado

/-- Nondecreasing lists with entries in `[lo, hi)` and length `≤ n`. -/
def gen (hi : ℕ) : ℕ → ℕ → List (List ℕ)
  | _, 0 => [[]]
  | lo, n + 1 => [] :: (List.range' lo (hi - lo)).flatMap (fun x => (gen hi x n).map (x :: ·))

lemma mem_gen (hi : ℕ) : ∀ (n lo : ℕ) (S : List ℕ), S.Pairwise (· ≤ ·) →
    (∀ x ∈ S, lo ≤ x ∧ x < hi) → S.length ≤ n → S ∈ gen hi lo n := by
  intro n
  induction n with
  | zero =>
    intro lo S _ _ hlen
    have : S = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [gen, this]
  | succ n ih =>
    intro lo S hs hb hlen
    cases S with
    | nil => simp [gen]
    | cons x S =>
      simp only [gen, List.mem_cons, List.mem_flatMap, List.mem_range'_1, List.mem_map]
      right
      have hx := hb x (by simp)
      refine ⟨x, ⟨hx.1, by omega⟩, S, ?_, rfl⟩
      rw [List.pairwise_cons] at hs
      apply ih x S hs.2
      · intro z hz
        exact ⟨hs.1 z hz, (hb z (by simp [hz])).2⟩
      · simp at hlen; omega

/-- integer form of `1/y - Σ 1/x`, scaled by `Lc = (m-1)!` -/
def E (m y : ℕ) (S : List ℕ) : ℤ :=
  ((m - 1).factorial / y : ℕ) - ((S.map (fun x => (m - 1).factorial / x)).sum : ℕ)

def goodB (l m K y : ℕ) (S : List ℕ) : Bool :=
  if l - S.length = 0 then decide (E m y S ≠ 0)
  else decide (E m y S ≤ 0) || decide (((l - S.length : ℕ) : ℤ) * (m - 1).factorial < E m y S * m * K)

def crit (l m K : ℕ) : Bool :=
  (List.range' 1 (m - 1)).all (fun y => (gen m 1 l).all (goodB l m K y))

lemma cast_div_fact {m x : ℕ} (h1 : 1 ≤ x) (h2 : x < m) :
    (((m - 1).factorial / x : ℕ) : ℚ) = ((m - 1).factorial : ℚ) / x := by
  have hd : x ∣ (m - 1).factorial := Nat.dvd_factorial (by omega) (by omega)
  rw [Nat.cast_div hd (by exact_mod_cast (by omega : x ≠ 0))]

lemma sum_scaled {m : ℕ} (S : List ℕ) (h : ∀ x ∈ S, 1 ≤ x ∧ x < m) :
    (((S.map (fun x => (m - 1).factorial / x)).sum : ℕ) : ℚ) =
      ((m - 1).factorial : ℚ) * (S.map (fun x : ℕ => (1 : ℚ) / x)).sum := by
  induction S with
  | nil => simp
  | cons a S ih =>
    have ha := h a (by simp)
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    rw [ih (fun x hx => h x (by simp [hx])), cast_div_fact ha.1 ha.2]
    ring

lemma E_eq {m y : ℕ} (S : List ℕ) (hy : 1 ≤ y) (hym : y < m) (h : ∀ x ∈ S, 1 ≤ x ∧ x < m) :
    (E m y S : ℚ) = ((m - 1).factorial : ℚ) * (1 / y - (S.map (fun x : ℕ => (1 : ℚ) / x)).sum) := by
  unfold E
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sum_scaled S h, cast_div_fact hy hym]
  ring

lemma sum_ge_len_mul (xs : List ℕ) (m : ℕ) (h : ∀ x ∈ xs, m ≤ x) : m * xs.length ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have := h a (by simp)
    have := ih (fun x hx => h x (by simp [hx]))
    simp only [List.length_cons, List.sum_cons]
    nlinarith

lemma sum_lb (L : List ℕ) (B : ℕ) (_hB : 0 < B) (h : ∀ x ∈ L, 0 < x ∧ x ≤ B) :
    (L.length : ℚ) / B ≤ (L.map (fun x : ℕ => (1 : ℚ) / x)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha := h a (by simp)
    have ih' := ih (fun x hx => h x (by simp [hx]))
    have : (1 : ℚ) / B ≤ 1 / a := by
      apply one_div_le_one_div_of_le
      · exact_mod_cast ha.1
      · exact_mod_cast ha.2
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
    rw [add_div]
    linarith

lemma sum_ub (L : List ℕ) (A : ℕ) (hA : 0 < A) (h : ∀ x ∈ L, A ≤ x) :
    (L.map (fun x : ℕ => (1 : ℚ) / x)).sum ≤ (L.length : ℚ) / A := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha := h a (by simp)
    have ih' := ih (fun x hx => h x (by simp [hx]))
    have : (1 : ℚ) / a ≤ 1 / A := by
      apply one_div_le_one_div_of_le
      · exact_mod_cast hA
      · exact_mod_cast ha
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
    rw [add_div]
    linarith

lemma sum_pos (L : List ℕ) (hne : L ≠ []) (h : ∀ x ∈ L, 0 < x) :
    0 < (L.map (fun x : ℕ => (1 : ℚ) / x)).sum := by
  induction L with
  | nil => exact absurd rfl hne
  | cons a L ih =>
    have ha : (0 : ℚ) < 1 / a := by
      have : (0 : ℚ) < a := by exact_mod_cast h a (by simp)
      positivity
    have hnn : 0 ≤ (L.map (fun x : ℕ => (1 : ℚ) / x)).sum := by
      apply List.sum_nonneg
      intro z hz
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hz
      positivity
    simp only [List.map_cons, List.sum_cons]
    linarith

lemma sum_split (L : List ℕ) (p : ℕ → Bool) :
    (L.map (fun x : ℕ => (1 : ℚ) / x)).sum =
      ((L.filter p).map (fun x : ℕ => (1 : ℚ) / x)).sum +
      ((L.filter (fun x => !p x)).map (fun x : ℕ => (1 : ℚ) / x)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [one_div] at ih ⊢
    cases hp : p a <;> simp [hp, ih] <;> ring

lemma length_split (L : List ℕ) (p : ℕ → Bool) :
    L.length = (L.filter p).length + (L.filter (fun x => !p x)).length := by
  induction L with
  | nil => simp
  | cons a L ih => cases hp : p a <;> simp [hp, ih] <;> omega

/-- The interval colouring avoids both equations on `[1, mkl - 1]`. -/
theorem not_forces_interval (l m k K : ℕ) (hl : 2 ≤ l) (hm : 2 ≤ m) (_hml : m ≤ l)
    (hK : 1 ≤ K) (hKk : K ≤ k) (hcrit : crit l m K = true) : ¬ Forces k l (m * k * l - 1) := by
  intro hF
  have hk : 1 ≤ k := le_trans hK hKk
  have hmk : m ≤ m * k := Nat.le_mul_of_pos_right m hk
  have hNpos : 1 ≤ m * k * l := by nlinarith
  rcases hF (fun x => decide (m ≤ x ∧ x < m * k)) with
    ⟨y, xs, hlen, hy1, hyN, hyc, hxs, hsum⟩ | ⟨y, xs, hlen, hy1, hyN, hyc, hxs, hsum⟩
  · -- red: k terms ≥ m sum to y < mk
    simp only [decide_eq_true_eq] at hyc
    have hge := sum_ge_len_mul xs m (fun x hx => by
      have := (hxs x hx).2.2; simp only [decide_eq_true_eq] at this; exact this.1)
    rw [hlen, hsum] at hge
    omega
  · simp only [decide_eq_false_iff_not, not_and, not_lt] at hyc
    have hxb : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ m * k * l - 1 ∧ (m ≤ x → m * k ≤ x) := by
      intro x hx
      obtain ⟨h1, h2, h3⟩ := hxs x hx
      simp only [decide_eq_false_iff_not, not_and, not_lt] at h3
      exact ⟨h1, h2, h3⟩
    have hNq : (0 : ℚ) < (m * k * l - 1 : ℕ) := by
      have : 1 ≤ m * k * l - 1 := by nlinarith
      exact_mod_cast this
    have hNcast : ((m * k * l - 1 : ℕ) : ℚ) = (m : ℚ) * k * l - 1 := by
      rw [Nat.cast_sub hNpos]; push_cast; ring
    have hmkq : (0 : ℚ) < m * k := by
      have : 0 < m * k := by nlinarith
      exact_mod_cast this
    by_cases hyb : m ≤ y
    · -- large output
      have hy' : m * k ≤ y := hyc hyb
      have hlb := sum_lb xs (m * k * l - 1) (by nlinarith) (fun x hx => ⟨(hxb x hx).1, (hxb x hx).2.1⟩)
      rw [hlen, hsum] at hlb
      have h1 : (1 : ℚ) / y ≤ 1 / (m * k) := by
        apply one_div_le_one_div_of_le hmkq; exact_mod_cast hy'
      rw [hNcast] at hlb
      have hlq : (2 : ℚ) ≤ l := by exact_mod_cast hl
      have hden : (0 : ℚ) < (m : ℚ) * k * l - 1 := by rw [← hNcast]; exact hNq
      have : (l : ℚ) / ((m : ℚ) * k * l - 1) > 1 / (m * k) := by
        rw [gt_iff_lt, div_lt_div_iff₀ hmkq hden]
        nlinarith
      linarith
    · -- small output
      have hyb : y < m := by omega
      set p : ℕ → Bool := fun x => decide (x < m)
      set S := xs.filter p
      set L := xs.filter (fun x => !p x)
      have hS : ∀ x ∈ S, 1 ≤ x ∧ x < m := by
        intro x hx
        obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
        simp [p] at hx2
        exact ⟨(hxb x hx1).1, hx2⟩
      have hL : ∀ x ∈ L, m * k ≤ x ∧ x ≤ m * k * l - 1 := by
        intro x hx
        obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
        simp [p] at hx2
        exact ⟨(hxb x hx1).2.2 hx2, (hxb x hx1).2.1⟩
      have hsplit : (xs.map (fun x : ℕ => (1 : ℚ) / x)).sum =
          (S.map (fun x : ℕ => (1 : ℚ) / x)).sum + (L.map (fun x : ℕ => (1 : ℚ) / x)).sum :=
        sum_split xs p
      have hlsplit : xs.length = S.length + L.length := length_split xs p
      set S' := S.insertionSort (· ≤ ·)
      have hperm : S'.Perm S := List.perm_insertionSort _ _
      have hS' : ∀ x ∈ S', 1 ≤ x ∧ x < m := fun x hx => hS x (hperm.mem_iff.mp hx)
      have hmem : S' ∈ gen m 1 l := by
        apply mem_gen m l 1 S' (List.pairwise_insertionSort _ _)
        · intro x hx; exact ⟨(hS' x hx).1, (hS' x hx).2⟩
        · rw [hperm.length_eq]; omega
      have hyr : y ∈ List.range' 1 (m - 1) := by
        simp [List.mem_range'_1]; omega
      have hg := List.all_eq_true.mp (List.all_eq_true.mp hcrit y hyr) S' hmem
      have hsumS' : (S'.map (fun x : ℕ => (1 : ℚ) / x)).sum = (S.map (fun x : ℕ => (1 : ℚ) / x)).sum :=
        (hperm.map _).sum_eq
      have hE := E_eq S' hy1 hyb hS'
      rw [hsumS'] at hE
      have hD : 1 / (y : ℚ) - (S.map (fun x : ℕ => (1 : ℚ) / x)).sum =
          (L.map (fun x : ℕ => (1 : ℚ) / x)).sum := by
        rw [← hsum, hsplit]; ring
      rw [hD] at hE
      have hfpos : (0 : ℚ) < (m - 1).factorial := by exact_mod_cast Nat.factorial_pos _
      have hlenS' : S'.length = S.length := hperm.length_eq
      unfold goodB at hg
      rw [hlenS'] at hg
      by_cases ht : l - S.length = 0
      · simp only [ht, ite_true, decide_eq_true_eq] at hg
        have hL0 : L = [] := by
          apply List.eq_nil_of_length_eq_zero; omega
        rw [hL0] at hE
        simp at hE
        exact hg (by exact_mod_cast hE)
      · simp only [ht, ite_false, Bool.or_eq_true, decide_eq_true_eq] at hg
        have hLne : L ≠ [] := by
          intro h0; have : L.length = 0 := by rw [h0]; rfl
          omega
        have hLpos := sum_pos L hLne (fun x hx => by have := (hL x hx).1; nlinarith)
        have hLub := sum_ub L (m * k) (by nlinarith) (fun x hx => (hL x hx).1)
        have htl : (L.length : ℚ) = ((l - S.length : ℕ) : ℚ) := by
          congr 1; omega
        rcases hg with hg | hg
        · have : (E m y S' : ℚ) ≤ 0 := by exact_mod_cast hg
          rw [hE] at this
          nlinarith
        · have hgq : (((l - S.length : ℕ) : ℤ) : ℚ) * ((m - 1).factorial : ℚ) <
              (E m y S' : ℚ) * m * K := by exact_mod_cast hg
          rw [hE] at hgq
          push_cast at hgq
          -- E/Lc = ΣL ≤ t/(mk) ≤ t/(mK)
          have hKq : (K : ℚ) ≤ k := by exact_mod_cast hKk
          have hKpos : (0 : ℚ) < K := by exact_mod_cast hK
          have hmq : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
          rw [htl] at hLub
          set T := (L.map (fun x : ℕ => (1 : ℚ) / x)).sum
          set t := ((l - S.length : ℕ) : ℚ)
          have h1 : T * (m * k) ≤ t := by
            rw [le_div_iff₀ (by push_cast at hmkq ⊢; exact hmkq)] at hLub; push_cast at hLub; linarith
          have h2 : T * m * K ≤ T * m * k := by
            have : 0 ≤ T * m := by positivity
            nlinarith
          nlinarith
end GZRado
