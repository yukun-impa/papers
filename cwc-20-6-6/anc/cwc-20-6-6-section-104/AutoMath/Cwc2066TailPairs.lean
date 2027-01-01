import AutoMath.Cwc2066SixLines
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Sum

/-!
# Tail pairs in a packing of six-sets on twenty points

Separate four tail points from sixteen head points. Counting triples with
one head point and two tail points bounds the total contribution of blocks
with at least two tail points. At 119 such blocks, all tails among them
are pairs and at least five pairs have full classes of twenty blocks.
-/

namespace AutoMath.Cwc2066TailPairs

open Finset AutoMath.Cwc2066SixLines

abbrev Block := Finset (Point ⊕ Fin 4)

structure Packing (C : Finset Block) : Prop where
  size : ∀ B ∈ C, B.card = 6
  meet : ∀ B ∈ C, ∀ D ∈ C, B ≠ D → (B ∩ D).card ≤ 3

def n (C : Finset Block) (i : ℕ) := (C.filter fun B => B.toRight.card = i).card

def tailPairs := (univ : Finset (Fin 4)).powersetCard 2

/-- Includes larger tails containing e. -/
def containing (C : Finset Block) (e : Finset (Fin 4)) :=
  C.filter fun B => e ⊆ B.toRight

/-- The entire tail must equal e. -/
def exactClass (C : Finset Block) (e : Finset (Fin 4)) :=
  C.filter fun B => B.toRight = e

def fullPairs (C : Finset Block) := tailPairs.filter fun e => (exactClass C e).card = 20

lemma card_pairs : tailPairs.card = 6 := by
  rw [tailPairs, card_powersetCard, card_univ, Fintype.card_fin]
  decide

lemma card_heads : (univ : Finset Point).card = 16 := by
  rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  decide

lemma tail_le_four (B : Block) : B.toRight.card ≤ 4 := by
  simpa using card_le_univ B.toRight

variable {C : Finset Block} {e : Finset (Fin 4)}

/-- Distinct blocks through T have disjoint three-point remainders in
the seventeen points outside T. -/
theorem triple_bound (h : Packing C) {T : Block} (ht : T.card = 3) :
    (C.filter fun B => T ⊆ B).card ≤ 5 := by
  let S := C.filter fun B => T ⊆ B
  have disj : (S : Set Block).PairwiseDisjoint (fun B => B \ T) := by
    intro B hb D hd hne
    obtain ⟨hbC, htb⟩ := mem_filter.mp (show B ∈ S from hb)
    obtain ⟨hdC, htd⟩ := mem_filter.mp (show D ∈ S from hd)
    have eq : T = B ∩ D := eq_of_subset_of_card_le (subset_inter htb htd)
      ((h.meet B hbC D hdC hne).trans_eq ht.symm)
    apply disjoint_left.mpr
    intro x hx hy
    exact (mem_sdiff.mp hx).2 (eq.symm ▸ mem_inter.mpr
      ⟨(mem_sdiff.mp hx).1, (mem_sdiff.mp hy).1⟩)
  have size (B : Block) (hb : B ∈ S) : (B \ T).card = 3 := by
    obtain ⟨hbC, hs⟩ := mem_filter.mp hb
    rw [card_sdiff_of_subset hs, h.size B hbC, ht]
  have sub : S.biUnion (fun B => B \ T) ⊆ univ \ T := by
    intro x hx
    obtain ⟨B, _, hxB⟩ := mem_biUnion.mp hx
    exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hxB).2⟩
  have count := card_le_card sub
  rw [card_biUnion disj, sum_const_nat size, card_sdiff_of_subset (subset_univ T),
    ht, card_univ, Fintype.card_sum, ← card_univ (α := Point), card_heads,
    Fintype.card_fin] at count
  change S.card ≤ 5
  omega

/-- Fix e and count triples by their head point. -/
theorem pair_incidence_bound (h : Packing C) (he : e ∈ tailPairs) :
    (∑ B ∈ containing C e, B.toLeft.card) ≤ 80 := by
  calc
    _ = ∑ x : Point, (C.filter fun B => ({x} : Finset Point).disjSum e ⊆ B).card := by
      simp only [card_eq_sum_ones]
      apply sum_comm' (f := fun _ _ => (1 : ℕ))
      intro B x
      simp [containing, disjSum_subset, and_assoc, and_left_comm, and_comm]
    _ ≤ ∑ _x : Point, 5 := by
      refine sum_le_sum fun x _ => triple_bound h ?_
      rw [card_disjSum, card_singleton, (mem_powersetCard.mp he).2]
    _ = 80 := by rw [sum_const, card_heads, Nat.nsmul_eq_mul]

/-- An exact pair class uses four incidences per block. -/
theorem class_bound (h : Packing C) (he : e ∈ tailPairs) :
    (exactClass C e).card ≤ 20 := by
  have sub : exactClass C e ⊆ containing C e := by
    intro B hb
    obtain ⟨hbC, hbe⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hbC, hbe.symm.subset⟩
  have count : (∑ B ∈ exactClass C e, B.toLeft.card) ≤ 80 :=
    (sum_le_sum_of_subset sub).trans (pair_incidence_bound h he)
  have size (B : Block) (hb : B ∈ exactClass C e) : B.toLeft.card = 4 := by
    obtain ⟨hbC, hbe⟩ := mem_filter.mp hb
    have six : B.toLeft.card + B.toRight.card = 6 :=
      card_toLeft_add_card_toRight.trans (h.size B hbC)
    rw [hbe, (mem_powersetCard.mp he).2] at six
    omega
  rw [sum_const_nat size] at count
  omega

/-- Count the same incidences by block, then sum the six local bounds. -/
theorem incidence_bound (h : Packing C) :
    (∑ B ∈ C, B.toRight.card.choose 2 * (6 - B.toRight.card)) ≤ 480 := by
  calc
    _ = ∑ B ∈ C, ∑ _e ∈ B.toRight.powersetCard 2, B.toLeft.card := by
      refine sum_congr rfl fun B hb => ?_
      have six : B.toLeft.card + B.toRight.card = 6 :=
        card_toLeft_add_card_toRight.trans (h.size B hb)
      rw [sum_const, Nat.nsmul_eq_mul, card_powersetCard,
        show 6 - B.toRight.card = B.toLeft.card by omega]
    _ = ∑ e ∈ tailPairs, ∑ B ∈ containing C e, B.toLeft.card := by
      apply sum_comm' (f := fun (B : Block) (_ : Finset (Fin 4)) => B.toLeft.card)
      intro B e
      simp [tailPairs, containing, and_assoc]
    _ ≤ ∑ _e ∈ tailPairs, 80 := sum_le_sum fun _ he => pair_incidence_bound h he
    _ = 480 := by rw [sum_const, card_pairs, Nat.nsmul_eq_mul]

theorem weighted_bound (h : Packing C) :
    4 * n C 2 + 9 * n C 3 + 12 * n C 4 ≤ 480 := by
  refine le_trans (le_of_eq ?_) (incidence_bound h)
  simp only [n, card_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun B _ => ?_
  have ht := tail_le_four B
  generalize B.toRight.card = i at ht ⊢
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> decide

lemma sum_classes (C : Finset Block) :
    (∑ e ∈ tailPairs, (exactClass C e).card) = n C 2 := by
  unfold exactClass
  rw [sum_card_fiberwise_eq_card_filter]
  simp [tailPairs, n]

/-- Sum the six deficits. The class bound ensures no subtraction truncates. -/
theorem deficit_sum (h : Packing C) :
    n C 2 + ∑ e ∈ tailPairs, (20 - (exactClass C e).card) = 120 := by
  rw [← sum_classes, ← sum_add_distrib,
    sum_const_nat (m := 20) (fun _ he => Nat.add_sub_of_le (class_bound h he)), card_pairs]

/-- Each non-full class accounts for at least one unit of deficit. -/
theorem full_pairs_bound (h : Packing C) :
    6 ≤ (fullPairs C).card + (120 - n C 2) := by
  have total := deficit_sum h
  have deficit : 120 - n C 2 = ∑ e ∈ tailPairs, (20 - (exactClass C e).card) := by omega
  rw [fullPairs, card_filter, deficit, ← sum_add_distrib]
  calc
    6 = ∑ _e ∈ tailPairs, 1 := by simp [card_pairs]
    _ ≤ _ := by
      refine sum_le_sum fun e he => ?_
      have := class_bound h he
      split <;> omega

theorem near_counts (h : Packing C) (many : 119 ≤ n C 2 + n C 3 + n C 4) :
    n C 3 = 0 ∧ n C 4 = 0 ∧ 119 ≤ n C 2 := by
  have := weighted_bound h
  omega

/-- At most four incidences remain above four per block. A three-tail
block would require five extra incidences and a four-tail block eight. -/
theorem near_equality (h : Packing C) (many : 119 ≤ n C 2 + n C 3 + n C 4) :
    (∀ B ∈ C, 2 ≤ B.toRight.card → B.toRight.card = 2) ∧
    5 ≤ (fullPairs C).card := by
  obtain ⟨h3, h4, h2⟩ := near_counts h many
  constructor
  · intro B hb hge
    have := tail_le_four B
    have ne3 := card_filter_eq_zero_iff.mp h3 B hb
    have ne4 := card_filter_eq_zero_iff.mp h4 B hb
    omega
  · have := full_pairs_bound h
    omega

/-- Only three pairs can avoid t, so the two full classes needed at t
can be chosen for every tail point. -/
theorem two_full_through (h : Packing C) (many : 119 ≤ n C 2 + n C 3 + n C 4)
    (t : Fin 4) :
    ∃ e ∈ fullPairs C, ∃ f ∈ fullPairs C, e ≠ f ∧ t ∈ e ∧ t ∈ f := by
  have sub : ((fullPairs C).filter fun e => t ∉ e) ⊆ (univ.erase t).powersetCard 2 := by
    intro e he
    obtain ⟨hfull, ht⟩ := mem_filter.mp he
    obtain ⟨hs, hsize⟩ := mem_powersetCard.mp (mem_filter.mp hfull).1
    exact mem_powersetCard.mpr ⟨subset_erase.mpr ⟨hs, ht⟩, hsize⟩
  have avoid := card_le_card sub
  rw [card_powersetCard, card_erase_of_mem (mem_univ t), card_univ, Fintype.card_fin,
    show Nat.choose (4 - 1) 2 = 3 by decide] at avoid
  have two : 1 < ((fullPairs C).filter fun e => t ∈ e).card := by
    have split := card_filter_add_card_filter_not (s := fullPairs C) (fun e => t ∈ e)
    have five := (near_equality h many).2
    omega
  obtain ⟨e, he, f, hf, hne⟩ := one_lt_card.mp two
  obtain ⟨he, hte⟩ := mem_filter.mp he
  obtain ⟨hf, htf⟩ := mem_filter.mp hf
  exact ⟨e, he, f, hf, hne, hte, htf⟩

end AutoMath.Cwc2066TailPairs
