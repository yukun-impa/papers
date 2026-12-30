import AutoMath.TriangularWidthTenStrip

/-!
# Width-10 free strips: packing into the triangular lattice

Lattice `ℤ²` with edge differences `±(1,0), ±(0,1), ±(1,1)` (PROBLEM.md).  A tuple of
accepted strips is placed at `x ∈ [11 s, 11 s + 9]`, `y ∈ [0, h)`; the column
`x ≡ 10 (mod 11)` between strips stays free of strip sites.  The union is completed
to a maximal independent set of the whole lattice by three greedy rounds along the
proper 3-colouring `(x + y) mod 3`; no strip site changes.  Init only.
-/

namespace AutoMath.TriangularWidthTen

def Adj (x y x' y' : Int) : Prop :=
  (x' = x + 1 ∧ y' = y) ∨ (x' = x - 1 ∧ y' = y) ∨ (x' = x ∧ y' = y + 1) ∨
    (x' = x ∧ y' = y - 1) ∨ (x' = x + 1 ∧ y' = y + 1) ∨ (x' = x - 1 ∧ y' = y - 1)

/-- An independent dominating (maximal independent) set of the triangular lattice. -/
def IsMIS (f : Int → Int → Prop) : Prop :=
  (∀ x y x' y', Adj x y x' y' → f x y → ¬ f x' y') ∧
    (∀ x y, ¬ f x y → ∃ x' y', Adj x y x' y' ∧ f x' y')

theorem adj_symm {x y x' y' : Int} (h : Adj x y x' y') : Adj x' y' x y := by
  unfold Adj at *; omega

def col (x y : Int) : Int := (x + y) % 3

theorem adj_col {x y x' y' : Int} (h : Adj x y x' y') : col x y ≠ col x' y' := by
  unfold Adj col at *; omega

section Greedy
variable (B Blk : Int → Int → Prop)

def O0 (x y : Int) : Prop := B x y ∨ (col x y = 0 ∧ ¬ Blk x y ∧ ∀ x' y', Adj x y x' y' → ¬ B x' y')
def O1 (x y : Int) : Prop :=
  O0 B Blk x y ∨ (col x y = 1 ∧ ¬ Blk x y ∧ ∀ x' y', Adj x y x' y' → ¬ O0 B Blk x' y')
def O2 (x y : Int) : Prop :=
  O1 B Blk x y ∨ (col x y = 2 ∧ ¬ Blk x y ∧ ∀ x' y', Adj x y x' y' → ¬ O1 B Blk x' y')

variable {B Blk}

theorem greedy_mis (hind : ∀ x y x' y', Adj x y x' y' → B x y → ¬ B x' y')
    (hdom : ∀ x y, Blk x y → ¬ B x y → ∃ x' y', Adj x y x' y' ∧ B x' y') : IsMIS (O2 B Blk) := by
  refine ⟨?_, ?_⟩
  · intro x y x' y' hadj h h'
    have hadj' := adj_symm hadj
    have hc := adj_col hadj
    rcases h' with h' | ⟨c2', _, all2'⟩
    · rcases h with h | ⟨_, _, all2⟩
      · rcases h' with h' | ⟨c1', _, all1'⟩
        · rcases h with h | ⟨_, _, all1⟩
          · rcases h' with h' | ⟨c0', _, all0'⟩
            · rcases h with h | ⟨_, _, all0⟩
              · exact hind _ _ _ _ hadj h h'
              · exact all0 _ _ hadj h'
            · rcases h with h | ⟨c0, _, _⟩
              · exact all0' _ _ hadj' h
              · exact hc (c0.trans c0'.symm)
          · exact all1 _ _ hadj h'
        · rcases h with h | ⟨c1, _, _⟩
          · exact all1' _ _ hadj' h
          · exact hc (c1.trans c1'.symm)
      · exact all2 _ _ hadj h'
    · rcases h with h | ⟨c2, _, _⟩
      · exact all2' _ _ hadj' h
      · exact hc (c2.trans c2'.symm)
  · intro x y h
    have hB : ¬ B x y := fun hb => h (Or.inl (Or.inl (Or.inl hb)))
    by_cases hk : Blk x y
    · obtain ⟨x', y', ha, hb⟩ := hdom x y hk hB
      exact ⟨x', y', ha, Or.inl (Or.inl (Or.inl hb))⟩
    · have hcol : col x y = 0 ∨ col x y = 1 ∨ col x y = 2 := by unfold col; omega
      rcases hcol with hc | hc | hc
      · apply Classical.byContradiction; intro hn
        apply h; refine Or.inl (Or.inl (Or.inr ⟨hc, hk, ?_⟩))
        intro x' y' ha hb; exact hn ⟨x', y', ha, Or.inl (Or.inl (Or.inl hb))⟩
      · apply Classical.byContradiction; intro hn
        apply h; refine Or.inl (Or.inr ⟨hc, hk, ?_⟩)
        intro x' y' ha hb; exact hn ⟨x', y', ha, Or.inl (Or.inl hb)⟩
      · apply Classical.byContradiction; intro hn
        apply h; refine Or.inr ⟨hc, hk, ?_⟩
        intro x' y' ha hb; exact hn ⟨x', y', ha, Or.inl hb⟩

theorem greedy_eq {x y : Int} (h : Blk x y) :
    O2 B Blk x y ↔ B x y := by
  constructor
  · intro h2
    rcases h2 with h2 | ⟨_, hk, _⟩
    · rcases h2 with h2 | ⟨_, hk, _⟩
      · rcases h2 with h2 | ⟨_, hk, _⟩
        · exact h2
        · exact absurd h hk
      · exact absurd h hk
    · exact absurd h hk
  · intro hb; exact Or.inl (Or.inl (Or.inl hb))

end Greedy

/-! ## Strips placed side by side -/

section Strips
variable (T : List (List Nat)) (m h : Nat)

def BN (a b : Nat) : Prop := a % 11 < 10 ∧ g (T.getD (a / 11) []) (a % 11) b = true

def Bt (x y : Int) : Prop := 0 ≤ x ∧ 0 ≤ y ∧ BN T x.toNat y.toNat

def Blk (x y : Int) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ x.toNat % 11 < 10 ∧ x.toNat / 11 < m ∧ y.toNat < h

variable {T m h}
variable (hT : ∀ s, Run 0 0 (T.getD s []))
include hT

theorem BN_right {a b : Nat} (h1 : BN T a b) (h2 : BN T (a + 1) b) : False := by
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h2a, h2b⟩ := h2
  have e1 : (a + 1) / 11 = a / 11 := by omega
  have e2 : (a + 1) % 11 = a % 11 + 1 := by omega
  rw [e1, e2] at h2b
  rw [strip_indep_right (hT _) h1b] at h2b; cases h2b

theorem BN_up {a b : Nat} (h1 : BN T a b) (h2 : BN T a (b + 1)) : False := by
  obtain ⟨_, h1b⟩ := h1
  obtain ⟨_, h2b⟩ := h2
  rw [(strip_indep_up (hT _) h1b).1] at h2b; cases h2b

theorem BN_diag {a b : Nat} (h1 : BN T a b) (h2 : BN T (a + 1) (b + 1)) : False := by
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h2a, h2b⟩ := h2
  have e1 : (a + 1) / 11 = a / 11 := by omega
  have e2 : (a + 1) % 11 = a % 11 + 1 := by omega
  rw [e1, e2] at h2b
  rw [(strip_indep_up (hT _) h1b).2] at h2b; cases h2b

theorem Bt_indep : ∀ x y x' y', Adj x y x' y' → Bt T x y → ¬ Bt T x' y' := by
  intro x y x' y' hadj ⟨hx, hy, hb⟩ ⟨hx', hy', hb'⟩
  rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [show (x + 1).toNat = x.toNat + 1 by omega] at hb'; exact BN_right hT hb hb'
  · rw [show x.toNat = (x - 1).toNat + 1 by omega] at hb; exact BN_right hT hb' hb
  · rw [show (y + 1).toNat = y.toNat + 1 by omega] at hb'; exact BN_up hT hb hb'
  · rw [show y.toNat = (y - 1).toNat + 1 by omega] at hb; exact BN_up hT hb' hb
  · rw [show (x + 1).toNat = x.toNat + 1 by omega, show (y + 1).toNat = y.toNat + 1 by omega] at hb'
    exact BN_diag hT hb hb'
  · rw [show x.toNat = (x - 1).toNat + 1 by omega, show y.toNat = (y - 1).toNat + 1 by omega] at hb
    exact BN_diag hT hb' hb

omit hT in
theorem Bt_at {x y : Int} {s i b : Nat} (hx : x = ((11 * s + i : Nat) : Int)) (hy : y = (b : Int))
    (hi : i < 10) (hg : g (T.getD s []) i b = true) : Bt T x y := by
  subst hx hy
  refine ⟨by omega, by omega, ?_⟩
  simp only [Int.toNat_natCast]
  have e1 : (11 * s + i) / 11 = s := by omega
  have e2 : (11 * s + i) % 11 = i := by omega
  exact ⟨by omega, by rw [e1, e2]; exact hg⟩

variable (hTl : T.length = m) (hlen : ∀ L ∈ T, L.length = h)
include hTl hlen

omit hT in
theorem getD_len (s : Nat) : (T.getD s []).length = if s < m then h else 0 := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hs : s < m
  · rw [List.getElem?_eq_getElem (by omega)]
    simp only [Option.getD_some, hs, ite_true]
    exact hlen _ (List.getElem_mem _)
  · rw [List.getElem?_eq_none (by omega)]
    simp [hs]

theorem Bt_sub : ∀ x y, Bt T x y → Blk m h x y := by
  intro x y ⟨hx, hy, ha, hb⟩
  have hbd := strip_bound (hT _) hb
  rw [getD_len hTl hlen] at hbd
  refine ⟨hx, hy, ha, ?_, ?_⟩
  · apply Classical.byContradiction; intro hs
    rw [if_neg hs] at hbd; omega
  · by_cases hs : x.toNat / 11 < m
    · rw [if_pos hs] at hbd; exact hbd.2
    · rw [if_neg hs] at hbd; omega

theorem Bt_dom : ∀ x y, Blk m h x y → ¬ Bt T x y → ∃ x' y', Adj x y x' y' ∧ Bt T x' y' := by
  intro x y ⟨hx, hy, hi, hs, hb⟩ hn
  have hlenL := getD_len hTl hlen (x.toNat / 11)
  rw [if_pos hs] at hlenL
  have hxa : x = ((11 * (x.toNat / 11) + x.toNat % 11 : Nat) : Int) := by omega
  have hyb : y = ((y.toNat : Nat) : Int) := by omega
  have hg : g (T.getD (x.toNat / 11) []) (x.toNat % 11) y.toNat = false := by
    cases e : g (T.getD (x.toNat / 11) []) (x.toNat % 11) y.toNat with
    | false => rfl
    | true => exact absurd (Bt_at hxa hyb hi e) hn
  rcases strip_dom (hT _) hi (by omega) hg with H | ⟨h1, H⟩ | H | H | ⟨h1, H⟩ | ⟨h1, h2, H⟩
  · have hb10 := (strip_bound (hT _) H).1
    exact ⟨x + 1, y, Or.inl ⟨rfl, rfl⟩, Bt_at (by omega) hyb hb10 H⟩
  · exact ⟨x - 1, y, Or.inr (Or.inl ⟨rfl, rfl⟩), Bt_at (by omega) hyb (by omega) H⟩
  · exact ⟨x, y + 1, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), Bt_at hxa (by omega) hi H⟩
  · have hb10 := (strip_bound (hT _) H).1
    exact ⟨x + 1, y + 1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
      Bt_at (by omega) (by omega) hb10 H⟩
  · exact ⟨x, y - 1, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), Bt_at hxa (by omega) hi H⟩
  · exact ⟨x - 1, y - 1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))),
      Bt_at (by omega) (by omega) (by omega) H⟩

theorem strips_mis : IsMIS (O2 (Bt T) (Blk m h)) :=
  greedy_mis (Bt_indep hT) (Bt_dom hT hTl hlen)

end Strips

end AutoMath.TriangularWidthTen
