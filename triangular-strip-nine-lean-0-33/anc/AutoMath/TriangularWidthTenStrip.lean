import AutoMath.TriangularWidthTenCount

/-!
# Width-10 free strips: accepted row lists are maximal independent sets

An accepted row list `L` (`Run 0 0 L`) describes the set of sites `(i, j)` with
`(L.getD j 0).testBit i`, where `i < 10` is the position in the row and `j` the row
index.  It is independent for the edge differences `(1,0), (0,1), (1,1)` and every
other site of the `10 × L.length` strip has a neighbour in it.  Init only.
-/

namespace AutoMath.TriangularWidthTen

def Dom (p r d : Nat) : Prop :=
  ∀ i, i < 10 → r.testBit i = true ∨ r.testBit (i + 1) = true ∨ (1 ≤ i ∧ r.testBit (i - 1) = true) ∨
    p.testBit i = true ∨ (1 ≤ i ∧ p.testBit (i - 1) = true) ∨ d.testBit i = true ∨
    d.testBit (i + 1) = true

theorem testBit_full (i : Nat) : full.testBit i = decide (i < 10) := by
  rw [show full = 2 ^ 10 - 1 from rfl, Nat.testBit_two_pow_sub_one]

theorem dom_of_cover {p r d : Nat} (h : nextS p r &&& (d ||| d >>> 1) = nextS p r) : Dom p r d := by
  intro i hi
  have e := congrArg (fun x => x.testBit i) h
  simp only [nextS, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, testBit_full, hi, decide_true] at e
  rw [Nat.add_comm 1 i] at e
  by_cases h1 : 1 ≤ i
  · have hd : decide (i ≥ 1) = true := decide_eq_true h1
    rw [hd] at e
    revert e
    cases r.testBit i <;> cases r.testBit (i - 1) <;> cases r.testBit (i + 1) <;>
      cases p.testBit i <;> cases p.testBit (i - 1) <;> cases d.testBit i <;>
      cases d.testBit (i + 1) <;> simp [h1]
  · have hd : decide (i ≥ 1) = false := decide_eq_false h1
    rw [hd] at e
    revert e
    cases r.testBit i <;> cases r.testBit (i + 1) <;>
      cases p.testBit i <;> cases d.testBit i <;>
      cases d.testBit (i + 1) <;> simp [h1]

theorem dom_zero_of_end {p r : Nat} (h : nextS p r = 0) : Dom p r 0 := by
  apply dom_of_cover
  rw [h]; rfl

theorem bit_hi {c : Nat} (hc : c < 1024) {i : Nat} (hi : 10 ≤ i) : c.testBit i = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide : 2 > 0) hi)

theorem bit_indep {c : Nat} (h : c &&& (c <<< 1) = 0) (i : Nat) (hb : c.testBit i = true) :
    c.testBit (i + 1) = false := by
  have e := congrArg (fun x => x.testBit (i + 1)) h
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit, Nat.add_sub_cancel] at e
  simp [hb] at e
  exact e

theorem bit_above {c r : Nat} (h : c &&& (r ||| r <<< 1) = 0) (i : Nat) (hb : r.testBit i = true) :
    c.testBit i = false ∧ c.testBit (i + 1) = false := by
  have e0 := congrArg (fun x => x.testBit i) h
  have e1 := congrArg (fun x => x.testBit (i + 1)) h
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.zero_testBit,
    Nat.add_sub_cancel] at e0 e1
  simp [hb] at e0 e1
  exact ⟨e0, e1⟩

theorem okRow_iff {r S c : Nat} : okRow r S c = true ↔
    c < 1024 ∧ c &&& (c <<< 1) = 0 ∧ c &&& (r ||| r <<< 1) = 0 ∧ S &&& (c ||| c >>> 1) = S := by
  simp only [okRow, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc]

def GoodFrom : Nat → Nat → List Nat → Prop
  | p, r, [] => r < 1024 ∧ r &&& (r <<< 1) = 0 ∧ Dom p r 0
  | p, r, d :: rest => r < 1024 ∧ r &&& (r <<< 1) = 0 ∧ d &&& (r ||| r <<< 1) = 0 ∧ Dom p r d ∧
      GoodFrom r d rest

theorem good_of_run : ∀ (w : List Nat) (p r : Nat), r < 1024 → r &&& (r <<< 1) = 0 →
    Run r (nextS p r) w → GoodFrom p r w
  | [], p, r, h1, h2, h => ⟨h1, h2, dom_zero_of_end h⟩
  | d :: rest, p, r, h1, h2, h => by
    obtain ⟨hd, hrest⟩ := h
    obtain ⟨d1, d2, d3, d4⟩ := okRow_iff.mp hd
    exact ⟨h1, h2, d3, dom_of_cover d4, good_of_run rest r d d1 d2 hrest⟩

theorem good_start {c : Nat} {cs : List Nat} (h : Run 0 0 (c :: cs)) : GoodFrom 0 c cs := by
  obtain ⟨hc, hrest⟩ := h
  obtain ⟨c1, c2, _, _⟩ := okRow_iff.mp hc
  exact good_of_run cs 0 c c1 c2 hrest

structure RowFacts (p r d : Nat) : Prop where
  lt : r < 1024
  indep : r &&& (r <<< 1) = 0
  above : d &&& (r ||| r <<< 1) = 0
  dom : Dom p r d

theorem good_index : ∀ (rest : List Nat) (p r j : Nat), GoodFrom p r rest → j < rest.length + 1 →
    RowFacts (if j = 0 then p else (r :: rest).getD (j - 1) 0) ((r :: rest).getD j 0)
      ((r :: rest).getD (j + 1) 0)
  | [], p, r, j, h, hj => by
    have : j = 0 := by simp at hj; omega
    subst this
    exact ⟨h.1, h.2.1, by simp, h.2.2⟩
  | d :: rest, p, r, j, h, hj => by
    cases j with
    | zero => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    | succ j =>
      have ih := good_index rest r d j h.2.2.2.2 (by simp at hj; omega)
      cases j with
      | zero => simpa using ih
      | succ j => simpa using ih

/-- The strip set of a row list. -/
def g (L : List Nat) (i j : Nat) : Bool := (L.getD j 0).testBit i

section
variable {L : List Nat} (hL : Run 0 0 L)
include hL

theorem strip_row_lt (j : Nat) : L.getD j 0 < 1024 := by
  cases L with
  | nil => simp
  | cons c cs =>
  by_cases hj : j < cs.length + 1
  · exact (good_index cs 0 c j (good_start hL) hj).lt
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; decide

theorem strip_bound {i j : Nat} (h : g L i j = true) : i < 10 ∧ j < L.length := by
  unfold g at h
  refine ⟨?_, ?_⟩
  · apply Classical.byContradiction; intro hi
    rw [bit_hi (strip_row_lt hL j) (by omega)] at h; cases h
  · apply Classical.byContradiction; intro hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at h; simp at h

theorem strip_facts {j : Nat} (hj : j < L.length) :
    RowFacts (if j = 0 then 0 else L.getD (j - 1) 0) (L.getD j 0) (L.getD (j + 1) 0) := by
  cases L with
  | nil => simp at hj
  | cons c cs =>
  exact good_index cs 0 c j (good_start hL) (by simpa using hj)

theorem strip_indep_right {i j : Nat} (h : g L i j = true) : g L (i + 1) j = false :=
  bit_indep (strip_facts hL (strip_bound hL h).2).indep i h

theorem strip_indep_up {i j : Nat} (h : g L i j = true) :
    g L i (j + 1) = false ∧ g L (i + 1) (j + 1) = false :=
  bit_above (strip_facts hL (strip_bound hL h).2).above i h

theorem strip_dom {i j : Nat} (hi : i < 10) (hj : j < L.length) (h : g L i j = false) :
    g L (i + 1) j = true ∨ (1 ≤ i ∧ g L (i - 1) j = true) ∨ g L i (j + 1) = true ∨
      g L (i + 1) (j + 1) = true ∨ (1 ≤ j ∧ g L i (j - 1) = true) ∨
      (1 ≤ i ∧ 1 ≤ j ∧ g L (i - 1) (j - 1) = true) := by
  have F := (strip_facts hL hj).dom i hi
  unfold g
  unfold g at h
  by_cases hj0 : j = 0
  · subst hj0
    simp only [ite_true, Nat.zero_testBit] at F
    simp only [h] at F
    rcases F with F | F | F | F | F | F | F <;> simp_all
  · simp only [hj0, ite_false] at F
    have hj1 : 1 ≤ j := by omega
    rcases F with F | F | F | F | F | F | F <;> simp_all
end

end AutoMath.TriangularWidthTen
