import GZRado.Sol

/-!
# Certificates valid for every `k ≥ K` at once (upper bound `k l²`)

Variables: a constant `c ≤ C` is variable `c`; the multiple `a·k` (`1 ≤ a ≤ l²`) is variable `C + a`.
Author: AI Assistant
-/

namespace GZRado

inductive SymSol
  /-- blue `U_l` identity among constants -/
  | bc (s : Sol)
  /-- blue `U_l` identity among the multiples: values `a` stand for `a·k` -/
  | bm (s : Sol)
  /-- red identity: `(k-m)` constants and `m` copies of `b·k` sum to `a·k`, for every `k ≥ K`.
  `bases[i]` has `K - m + i` constants, `zero` is a block of constants with average `a - m b`. -/
  | red (a b m : ℕ) (zero : List ℕ) (bases : List (List ℕ))
deriving Repr

def SymSol.cl (C : ℕ) : SymSol → Cl
  | .bc s => ⟨false, s.vars⟩
  | .bm s => ⟨false, s.vars.map (C + ·)⟩
  | .red a b _ zero bases => ⟨true, (C + a) :: (C + b) :: (zero ++ bases.flatten)⟩

def inRange (C : ℕ) (L : List ℕ) : Bool := L.all (fun x => decide (1 ≤ x) && decide (x ≤ C))

def SymSol.valid (l C K : ℕ) : SymSol → Bool
  | .bc s => !s.red && s.valid 0 l 1 C
  | .bm s => !s.red && s.valid 0 l 1 (l * l)
  | .red a b m zero bases =>
    decide (1 ≤ b) && decide (b ≤ l * l) && decide (a ≤ l * l) && decide (m ≤ K) &&
    decide (m * b < a) && decide (zero ≠ []) && inRange C zero &&
    (zero.sum == (a - m * b) * zero.length) && (bases.length == zero.length) &&
    (List.range bases.length).all (fun i => match bases[i]? with
      | some B => (B.length == K - m + i) &&
          (B.sum == (a - m * b) * (K - m + i) + (a - m * b) * m) && inRange C B
      | none => false)

/-- variable ↦ number -/
def num (C k v : ℕ) : ℕ := if v ≤ C then v else (v - C) * k

lemma inRange_spec {C : ℕ} {L : List ℕ} (h : inRange C L = true) : ∀ x ∈ L, 1 ≤ x ∧ x ≤ C := by
  intro x hx
  have := List.all_eq_true.mp h x hx
  simpa using this

lemma sum_flatten_replicate (t : ℕ) (L : List ℕ) :
    (List.replicate t L).flatten.sum = t * L.sum := by
  induction t with
  | zero => simp
  | succ t ih => simp [List.replicate_succ, ih]; ring

lemma length_flatten_replicate (t : ℕ) (L : List ℕ) :
    (List.replicate t L).flatten.length = t * L.length := by
  induction t with
  | zero => simp
  | succ t ih => simp [List.replicate_succ, ih]; ring

theorem symsol_sound {l C K k : ℕ} (hk : K ≤ k) (hk1 : 1 ≤ k) (hC : C ≤ k * l * l)
    (s : SymSol) (hv : s.valid l C K = true) (c : ℕ → Bool)
    (hc : ∀ u ∈ (s.cl C).vars, c (num C k u) = (s.cl C).col) :
    RedL k (k * l * l) c ∨ BlueU l (k * l * l) c := by
  cases s with
  | bc s =>
    simp only [SymSol.valid, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hv
    obtain ⟨hr, hv⟩ := hv
    obtain ⟨hy1, hyC, -, hb, -, hbl⟩ := valid_spec hv
    obtain ⟨hl, hs⟩ := hbl hr
    have hvarC : ∀ u ∈ s.vars, u ≤ C := by
      intro u hu
      simp only [Sol.vars, List.mem_cons] at hu
      rcases hu with rfl | hu
      · exact hyC
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
        simp only [Sol.valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
        exact (hv.1.2 p hp).2
    have hcol : ∀ u ∈ s.vars, c u = false := by
      intro u hu
      have := hc u (by simpa [SymSol.cl] using hu)
      simpa [SymSol.cl, num, hvarC u hu] using this
    refine Or.inr ⟨s.y, s.xs, hl, hy1, le_trans hyC hC, hcol _ (by simp [Sol.vars]), ?_, hs⟩
    intro x hx
    exact ⟨(hb x hx).1, le_trans (hb x hx).2 hC, hcol x (List.mem_cons_of_mem _ (mem_xs hx))⟩
  | bm s =>
    simp only [SymSol.valid, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hv
    obtain ⟨hr, hv⟩ := hv
    obtain ⟨hy1, hyA, -, hb, -, hbl⟩ := valid_spec hv
    obtain ⟨hl, hs⟩ := hbl hr
    have hcol : ∀ u ∈ s.vars, c (u * k) = false := by
      intro u hu
      have := hc (C + u) (by simp only [SymSol.cl]; exact List.mem_map_of_mem hu)
      have hu1 : 1 ≤ u := by
        simp only [Sol.vars, List.mem_cons] at hu
        rcases hu with rfl | hu
        · exact hy1
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
          simp only [Sol.valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
          exact (hv.1.2 p hp).1
      have hnot : ¬ (C + u ≤ C) := by omega
      simpa [SymSol.cl, num, hnot] using this
    refine Or.inr ⟨s.y * k, s.xs.map (· * k), by simp [hl], by nlinarith, ?_,
      hcol _ (by simp [Sol.vars]), ?_, ?_⟩
    · calc s.y * k ≤ (l * l) * k := Nat.mul_le_mul_right _ hyA
        _ = k * l * l := by ring
    · intro x hx
      obtain ⟨x0, hx0, rfl⟩ := List.mem_map.mp hx
      refine ⟨by nlinarith [(hb x0 hx0).1], ?_, hcol x0 (List.mem_cons_of_mem _ (mem_xs hx0))⟩
      calc x0 * k ≤ (l * l) * k := Nat.mul_le_mul_right _ (hb x0 hx0).2
        _ = k * l * l := by ring
    · rw [sum_inv_scale _ _ (by omega), hs]
      have : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      have : (s.y : ℚ) ≠ 0 := by exact_mod_cast (by omega : s.y ≠ 0)
      push_cast; field_simp
  | red a b m zero bases =>
    simp only [SymSol.valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      List.all_eq_true, List.mem_range] at hv
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb1, hbA⟩, haA⟩, hmK⟩, hmb⟩, hz⟩, hzr⟩, hzs⟩, hbl⟩, hbs⟩ := hv
    set mu := a - m * b with hmu
    set z := zero.length with hzdef
    have hz0 : 0 < z := List.length_pos_of_ne_nil hz
    set j := (k - K) % z
    set t := (k - K) / z
    have hj : j < z := Nat.mod_lt _ hz0
    have hjt : k - K = j + z * t := (Nat.mod_add_div _ _).symm
    have hjb : j < bases.length := by omega
    have hB := hbs j hjb
    obtain ⟨B, hBget⟩ : ∃ B, bases[j]? = some B := ⟨bases[j], List.getElem?_eq_getElem hjb⟩
    rw [hBget] at hB
    simp only [Bool.and_eq_true, beq_iff_eq] at hB
    obtain ⟨⟨hBl, hBs⟩, hBr⟩ := hB
    have hBmem : B ∈ bases := List.mem_of_getElem? hBget
    -- colours
    have hcl : ∀ u ∈ (SymSol.red a b m zero bases).cl C |>.vars, c (num C k u) = true := by
      intro u hu; simpa [SymSol.cl] using hc u hu
    have hconst : ∀ x, x ∈ zero ++ bases.flatten → 1 ≤ x ∧ x ≤ C ∧ c x = true := by
      intro x hx
      have hr : 1 ≤ x ∧ x ≤ C := by
        rcases List.mem_append.mp hx with hx | hx
        · exact inRange_spec hzr x hx
        · obtain ⟨L, hL, hxL⟩ := List.mem_flatten.mp hx
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hL
          have := hbs i hi
          rw [List.getElem?_eq_getElem hi] at this
          simp only [Bool.and_eq_true] at this
          exact inRange_spec this.2 x hxL
      have := hcl x (by simp [SymSol.cl, hx])
      exact ⟨hr.1, hr.2, by simpa [num, hr.2] using this⟩
    have hA : ∀ e, 1 ≤ e → ¬ (C + e ≤ C) := fun e he => by omega
    have hca : c (a * k) = true := by
      have := hcl (C + a) (by simp [SymSol.cl])
      have ha1 : 1 ≤ a := by
        have : 0 < a := lt_of_le_of_lt (Nat.zero_le _) hmb
        omega
      simpa [num, hA a ha1] using this
    have hcb : c (b * k) = true := by
      have := hcl (C + b) (by simp [SymSol.cl])
      simpa [num, hA b hb1] using this
    left
    refine ⟨a * k, B ++ (List.replicate t zero).flatten ++ List.replicate m (b * k), ?_,
      by nlinarith [show 1 ≤ a by omega], ?_, hca, ?_, ?_⟩
    · simp only [List.length_append, List.length_replicate, length_flatten_replicate, hBl]
      rw [show t * zero.length = z * t from by rw [← hzdef, Nat.mul_comm]]
      omega
    · calc a * k ≤ (l * l) * k := Nat.mul_le_mul_right _ haA
        _ = k * l * l := by ring
    · intro x hx
      simp only [List.mem_append, List.mem_replicate] at hx
      rcases hx with (hx | hx) | ⟨-, rfl⟩
      · have := hconst x (by simp [List.mem_flatten]; exact Or.inr ⟨B, hBmem, hx⟩)
        exact ⟨this.1, le_trans this.2.1 hC, this.2.2⟩
      · obtain ⟨L, hL, hxL⟩ := List.mem_flatten.mp hx
        rw [(List.mem_replicate.mp hL).2] at hxL
        have := hconst x (by simp [hxL])
        exact ⟨this.1, le_trans this.2.1 hC, this.2.2⟩
      · refine ⟨by nlinarith, ?_, hcb⟩
        calc b * k ≤ (l * l) * k := Nat.mul_le_mul_right _ hbA
          _ = k * l * l := by ring
    · simp only [List.sum_append, List.sum_replicate, sum_flatten_replicate, hBs, hzs, smul_eq_mul]
      have hkm : m ≤ k := le_trans hmK hk
      have hab : mu + m * b = a := by omega
      -- (mu*(K-m+j) + mu*m) + t*(mu*z) + m*(b*k) = a*k
      have hk' : k = (K - m + j) + z * t + m := by omega
      rw [← hab]
      conv_rhs => rw [hk']
      ring_nf
      nlinarith [hk', hab]

theorem forces_sym {l C K : ℕ} (sols : List SymSol) (T : Tree)
    (hv : sols.all (SymSol.valid l C K) = true)
    (hc : check (sols.map (SymSol.cl C)) T [] = true) :
    ∀ k, K ≤ k → 1 ≤ k → C ≤ k * l * l → Forces k l (k * l * l) := by
  intro k hk hk1 hC c
  obtain ⟨Cl0, hC0, hmono⟩ := check_sound0 hc (fun v => c (num C k v))
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hC0
  exact symsol_sound hk hk1 hC s (List.all_eq_true.mp hv s hs) c hmono

end GZRado
