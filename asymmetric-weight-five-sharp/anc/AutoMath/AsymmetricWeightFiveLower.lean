import AutoMath.Statements.AsymmetricWeightFive

/-!
# Necessity of the redundancy threshold for five asymmetric errors

For the nested message prefixes, keep just the parity weights. At capacity
11, pair unions give an upper bound on the smaller *total* weight (prefix
length plus parity weight). For any three rows their total weights must
have spread at least seven minus the index span. Together these constraints
force the first parity weight in every five-row window to equal six.
-/

namespace AutoMath.AsymmetricWeightFive

open Finset

variable {k r R : ℕ}

/-- The message whose first `i` coordinates are ones. -/
def initial (k i : ℕ) : Finset (Fin k) := univ.filter fun b => b.val < i

theorem initial_card {i : ℕ} (hi : i ≤ k) : (initial k i).card = i := by
  rw [initial, Fin.card_filter_val_lt, min_eq_right hi]

/-- Larger directed count before subtracting the common parity coordinates. -/
def m (w : ℕ → ℕ) (i j : ℕ) : ℕ := max (w i) (w j + (j - i))

/-- Numerical consequences of fitting the parity unions in `R` coordinates. -/
structure Tests (R k : ℕ) (w : ℕ → ℕ) : Prop where
  pair : ∀ i j, i < j → j ≤ k →
    6 ≤ m w i j ∧ 6 + w i + w j ≤ R + m w i j
  triple : ∀ i j l, i < j → j < l → l ≤ k →
    18 + w i + w j + w l ≤ R + m w i j + m w i l + m w j l

section Prefixes

variable (p : Finset (Fin k) → Finset (Fin r))

/-- No invariance under permutations of message coordinates is required. -/
def row (i : ℕ) := p (initial k i)

def weight (i : ℕ) := (row p i).card

variable (hp : ∀ x y : Finset (Fin k), x.card ≠ y.card →
    6 ≤ max ((x \ y).card + (p x \ p y).card)
            ((y \ x).card + (p y \ p x).card))

include hp in
/-- On nested messages only the growing direction gains `j - i` systematic
ones. Removing the common parity intersection costs the same in both directions. -/
theorem overlap {i j : ℕ} (hij : i < j) (hj : j ≤ k) :
    6 + (row p i ∩ row p j).card ≤ m (weight p) i j := by
  have hi := initial_card (hij.le.trans hj)
  have hj' := initial_card hj
  have hsub : initial k i ⊆ initial k j := by
    intro b hb
    exact mem_filter.mpr ⟨mem_univ _, lt_trans (mem_filter.mp hb).2 hij⟩
  have h := hp (initial k i) (initial k j) (by omega)
  rw [sdiff_eq_empty_iff_subset.mpr hsub, card_empty, card_sdiff_of_subset hsub, hi, hj'] at h
  change 6 ≤ max (0 + (row p i \ row p j).card) (j - i + (row p j \ row p i).card) at h
  have h₁ := card_sdiff_add_card_inter (row p i) (row p j)
  have h₂ := card_sdiff_add_card_inter (row p j) (row p i)
  rw [inter_comm] at h₂
  unfold m weight
  omega

include hp in
/-- Apply inclusion-exclusion, dropping the nonnegative triple intersection. -/
theorem prefix_tests (hr : r ≤ R) : Tests R k (weight p) := by
  constructor
  · intro i j hij hj
    have h := overlap p hp hij hj
    have hu := card_union_add_card_inter (row p i) (row p j)
    have hr' := card_finset_fin_le (row p i ∪ row p j)
    unfold weight at *
    omega
  · intro i j l hij hjl hl
    have h₁ := overlap p hp hij (hjl.le.trans hl)
    have h₂ := overlap p hp (hij.trans hjl) hl
    have h₃ := overlap p hp hjl hl
    have hu := card_union_add_card_inter (row p i) (row p j)
    have hv := card_union_add_card_inter (row p i ∪ row p j) (row p l)
    rw [union_inter_distrib_right] at hv
    have hw := card_union_le (row p i ∩ row p l) (row p j ∩ row p l)
    have hr' := card_finset_fin_le (row p i ∪ row p j ∪ row p l)
    unfold weight at *
    omega

end Prefixes

namespace Tests

variable {w : ℕ → ℕ}

/-- One shared extra coordinate increases all weights and all maxima by one. -/
theorem add_one (h : Tests R k w) : Tests (R + 1) k (fun i => w i + 1) := by
  have shift (i j : ℕ) : m (fun i => w i + 1) i j = m w i j + 1 := by
    simp only [m]
    omega
  constructor
  · intro i j hij hj
    rw [shift]
    have := h.pair i j hij hj
    omega
  · intro i j l hij hjl hl
    rw [shift, shift, shift]
    have := h.triple i j l hij hjl hl
    omega

/-- Re-express each maximum in terms of total codeword weights. -/
private theorem total_max {i j : ℕ} (hij : i < j) :
    m w i j + i = max (w i + i) (w j + j) := by
  unfold m
  omega

theorem pair_totals (h : Tests 11 k w) {i j : ℕ} (hij : i < j) (hj : j ≤ k) :
    i + 6 ≤ max (w i + i) (w j + j) ∧ min (w i + i) (w j + j) ≤ j + 5 := by
  have hp := h.pair i j hij hj
  have hm := total_max (w := w) hij
  omega

/-- For three numbers, the sum of their pairwise maxima exceeds their sum
by exactly the spread. Here only the upper bound on the spread is needed. -/
private theorem maxima_bound {x y z L U : ℕ}
    (hx : L ≤ x) (hy : L ≤ y) (hz : L ≤ z)
    (hx' : x ≤ U) (hy' : y ≤ U) (hz' : z ≤ U) :
    max x y + max x z + max y z + L ≤ x + y + z + U := by
  omega

/-- The total-weight spread plus the index span of any triple is at least seven. -/
theorem spread (h : Tests 11 k w) {i j l L U : ℕ}
    (hij : i < j) (hjl : j < l) (hl : l ≤ k)
    (hi₁ : L ≤ w i + i) (hj₁ : L ≤ w j + j) (hl₁ : L ≤ w l + l)
    (hi₂ : w i + i ≤ U) (hj₂ : w j + j ≤ U) (hl₂ : w l + l ≤ U) :
    L + 7 + i ≤ U + l := by
  have ht := h.triple i j l hij hjl hl
  have hb := maxima_bound hi₁ hj₁ hl₁ hi₂ hj₂ hl₂
  rw [← total_max hij, ← total_max (hij.trans hjl), ← total_max hjl] at hb
  omega

/-- At most one of four totals can exceed `d + 5`. Apply the spread bound
to three of the others, whose index span is at most `d - a`. -/
private theorem four (h : Tests 11 k w) {a b c d L : ℕ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d ≤ k)
    (ha₁ : L ≤ w a + a) (hb₁ : L ≤ w b + b)
    (hc₁ : L ≤ w c + c) (hd₁ : L ≤ w d + d) :
    L + a + 2 ≤ d + d := by
  have small {i j : ℕ} (hij : i < j) (hj : j ≤ d) :
      w i + i ≤ d + 5 ∨ w j + j ≤ d + 5 := by
    have := (h.pair_totals hij (hj.trans hd)).2
    omega
  have hac := hab.trans hbc
  have hbd := hbc.trans hcd
  have had := hac.trans hcd
  by_cases ha : w a + a ≤ d + 5
  · by_cases hb : w b + b ≤ d + 5
    · rcases small hcd le_rfl with hc | hd'
      · have := h.spread hab hbc (hcd.le.trans hd) ha₁ hb₁ hc₁ ha hb hc
        omega
      · have := h.spread hab hbd hd ha₁ hb₁ hd₁ ha hb hd'
        omega
    · have hc := (small hbc hcd.le).resolve_left hb
      have hd' := (small hbd le_rfl).resolve_left hb
      have := h.spread hac hcd hd ha₁ hc₁ hd₁ ha hc hd'
      omega
  · have hb := (small hab hbd.le).resolve_left ha
    have hc := (small hac hcd.le).resolve_left ha
    have hd' := (small had le_rfl).resolve_left ha
    have := h.spread hbc hcd hd hb₁ hc₁ hd₁ hb hc hd'
    omega

/-- Only indices `s` through `s + 4` are used. Even the individual upper
bounds on the five weights are unnecessary. -/
theorem five (h : Tests 11 k w) (s : ℕ) (hs : s + 4 ≤ k) : w s = 6 := by
  have later {i j : ℕ} (hi : w i < 6) (hij : i < j) (hj : j ≤ k) :
      i + 6 ≤ w j + j := by
    have := (h.pair_totals hij hj).1
    omega
  rcases lt_trichotomy (w s) 6 with low | eq | high
  · -- The last four totals are at least s + 6.
    have := h.four (a := s + 1) (b := s + 2) (c := s + 3) (by omega) (by omega) (by omega) hs
      (later low (by omega) (by omega)) (later low (by omega) (by omega))
      (later low (by omega) (by omega)) (later low (by omega) hs)
    omega
  · exact eq
  · -- The second parity has weight at most five. All four other totals
    -- are at least s + 7.
    have low : w (s + 1) < 6 := by
      have := (h.pair_totals (i := s) (j := s + 1) (by omega) (by omega)).2
      omega
    have := h.four (a := s) (b := s + 2) (c := s + 3) (by omega) (by omega) (by omega) hs
      (L := s + 1 + 6) (by omega) (later low (by omega) (by omega))
      (later low (by omega) (by omega)) (later low (by omega) hs)
    omega

end Tests

/-- Necessity direction of `AutoMath.Statements.AsymmetricWeightFive`. -/
theorem lower_bound (k r : ℕ) (hk : 4 ≤ k)
    (h : ∃ p : Finset (Fin k) → Finset (Fin r),
       ∀ x y : Finset (Fin k), x.card ≠ y.card →
         6 ≤ max ((x \ y).card + (p x \ p y).card)
                 ((y \ x).card + (p y \ p x).card)) :
    (if k ≤ 5 then 11 else 12) ≤ r := by
  obtain ⟨p, hp⟩ := h
  by_cases hr : 12 ≤ r
  · split <;> omega
  have t := prefix_tests p hp (R := 11) (by omega)
  have h₀ := t.five 0 hk
  split
  · by_contra! hlt
    have t' := (prefix_tests p hp (R := 10) (by omega)).add_one
    have h₀' : weight p 0 + 1 = 6 := t'.five 0 hk
    omega
  · have h₁ := t.five 1 (by omega)
    have h₂ := t.five 2 (by omega)
    have ht := t.triple 0 1 2 (by decide) (by decide) (by omega)
    simp [m, h₀, h₁, h₂] at ht

/-! ## Positive control at the end of the short range -/

/-- The scout's six 11-bit masks, indexed by message weight. -/
def scoutMask : Fin 6 → ℕ := ![63, 1985, 0, 2047, 206, 1840]

def scoutRow (i : Fin 6) : Finset (Fin 11) :=
  univ.filter fun b => (scoutMask i).testBit b.val

private theorem scout_pairs : ∀ i j : Fin 6, i < j →
    6 ≤ max (scoutRow i \ scoutRow j).card
            (j.val - i.val + (scoutRow j \ scoutRow i).card) := by
  decide +kernel

def scoutParity (x : Finset (Fin 5)) : Finset (Fin 11) :=
  scoutRow ⟨x.card, Nat.lt_succ_of_le (card_finset_fin_le x)⟩

/-- The control meets the actual distance condition on all messages at k = 5. -/
theorem scout_control (x y : Finset (Fin 5)) (h : x.card ≠ y.card) :
    6 ≤ max ((x \ y).card + (scoutParity x \ scoutParity y).card)
            ((y \ x).card + (scoutParity y \ scoutParity x).card) := by
  have ordered (u v : Finset (Fin 5)) (huv : u.card < v.card) :
      6 ≤ max ((u \ v).card + (scoutParity u \ scoutParity v).card)
              ((v \ u).card + (scoutParity v \ scoutParity u).card) := by
    have hp : 6 ≤ max (scoutParity u \ scoutParity v).card
        (v.card - u.card + (scoutParity v \ scoutParity u).card) :=
      scout_pairs ⟨u.card, Nat.lt_succ_of_le (card_finset_fin_le u)⟩
        ⟨v.card, Nat.lt_succ_of_le (card_finset_fin_le v)⟩ huv
    have := le_card_sdiff u v
    omega
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact ordered x y hlt
  · rw [max_comm]
    exact ordered y x hgt

end AutoMath.AsymmetricWeightFive
