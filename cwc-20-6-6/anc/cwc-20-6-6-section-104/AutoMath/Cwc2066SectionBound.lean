import AutoMath.Cwc2066Projection
import AutoMath.Cwc2066EightBlockers

/-!
# Retaining at least 105 blocks of a 112-block section

Only words with empty tail are compared with the section. Count words
with one tail point in two parts according to whether some section block
contains the head. Both deletion budgets apply across all four tails.
-/

namespace AutoMath.Cwc2066SectionBound

open Finset AutoMath.Cwc2066SixLines AutoMath.Cwc2066TailPairs AutoMath.Cwc2066Projection
open AutoMath.Cwc2066HeadBlockers (Section no_new_mapped_head)
open AutoMath.Cwc2066EightBlockers (exceptional_budget)

def singles (C : Finset Block) := C.filter fun U => U.toRight.card = 1

def covered (C : Finset Block) (H : Finset Line) :=
  (singles C).filter fun U => ∃ B ∈ H, U.toLeft ⊆ B

def exceptional (C : Finset Block) (H : Finset Line) :=
  (singles C).filter fun U => ¬ ∃ B ∈ H, U.toLeft ⊆ B

variable {C : Finset Block} {H : Finset Line} {U V : Block}

lemma count_tails (C : Finset Block) :
    C.card = n C 0 + n C 1 + (n C 2 + n C 3 + n C 4) := by
  rw [card_eq_sum_ones C]
  simp only [n, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun U _ => ?_
  have ht := tail_le_four U
  generalize U.toRight.card = i at ht ⊢
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> decide

lemma mapped_missing (C : Finset Block) (H : Finset Line) :
    (missing C H).image (Finset.map .inl) = H.image (Finset.map .inl) \ C := by
  ext U
  simp only [mem_image, mem_missing, mem_sdiff]
  constructor
  · rintro ⟨B, ⟨hb, hn⟩, rfl⟩
    exact ⟨⟨B, hb, rfl⟩, hn⟩
  · rintro ⟨⟨B, hb, rfl⟩, hn⟩
    exact ⟨B, ⟨hb, hn⟩, rfl⟩

/-- There is no compensating new word with empty tail. -/
theorem count_empty (hc : Packing C) (hh : Section H) (hd : (missing C H).card ≤ 9) :
    n C 0 + (missing C H).card = H.card := by
  have sub : projected C ∅ ⊆ H := by
    intro B hb
    rw [mem_projected, disjSum_empty] at hb
    apply no_new_mapped_head .inl hh ⟨hc.size, hc.meet⟩ _ hb
    rw [← mapped_missing, card_image_of_injective _ (map_injective _)]
    exact hd
  have eq : n C 0 = (projected C ∅).card := by simp [card_projected, n, exactClass]
  rw [eq, add_comm]
  exact card_sdiff_add_card_eq_card sub

lemma count_singletons (C : Finset Block) (H : Finset Line) :
    (covered C H).card + (exceptional C H).card = n C 1 :=
  card_filter_add_card_filter_not (s := singles C) (fun U => ∃ B ∈ H, U.toLeft ⊆ B)

/-- Project only after fixing the singleton tail, so each projection
counts exactly the words in its own class. -/
theorem count_covered (C : Finset Block) (H : Finset Line) :
    (covered C H).card = ∑ t, (coveredHeads C H t).card := by
  have proj (t : Fin 4) : projected (covered C H) {t} = coveredHeads C H t := by
    ext A
    rw [mem_projected, mem_coveredHeads]
    simp [covered, singles]
  calc
    _ = ∑ e ∈ (univ : Finset (Fin 4)).powersetCard 1, (exactClass (covered C H) e).card := by
      unfold exactClass
      rw [sum_card_fiberwise_eq_card_filter]
      symm
      exact card_filter_eq_iff.mpr fun U hu =>
        mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp (mem_filter.mp hu).1).2⟩
    _ = ∑ t : Fin 4, (exactClass (covered C H) {t}).card := by
      rw [powersetCard_one, sum_map]
      rfl
    _ = _ := by simp only [← card_projected, proj]

private lemma single_head (hc : Packing C) (hu : U ∈ singles C) :
    U.toLeft ∈ projected C U.toRight ∧ U.toRight.Nonempty ∧ U.toLeft.card = 5 := by
  obtain ⟨huC, one⟩ := mem_filter.mp hu
  have six : U.toLeft.card + U.toRight.card = 6 :=
    card_toLeft_add_card_toRight.trans (hc.size U huC)
  exact ⟨mem_projected.mpr (by rwa [toLeft_disjSum_toRight]), card_pos.mp (by omega), by omega⟩

private lemma single_meet (hc : Packing C) (hu : U ∈ singles C) (hv : V ∈ singles C)
    (hne : U ≠ V) : (U.toLeft ∩ V.toLeft).card ≤ 3 :=
  (Nat.le_add_right _ _).trans (split_meet hc (mem_filter.mp hu).1 (mem_filter.mp hv).1 hne)

/-- Even at different tail points two five-sets in one six-set would
share at least four head points. Thus the choice of a missing parent
is injective on all covered words together. -/
theorem covered_le_missing (hc : Packing C) (hh : Section H) :
    (covered C H).card ≤ (missing C H).card := by
  have parent (U : ↥(covered C H)) : ∃ B : ↥(missing C H), U.val.toLeft ⊆ B.val := by
    obtain ⟨hu, B, hb, hs⟩ := mem_filter.mp U.property
    obtain ⟨hp, he, size⟩ := single_head hc hu
    exact ⟨⟨B, missing_of_subset hc hp he (by omega) hb hs⟩, hs⟩
  choose f hf using parent
  apply card_le_card_of_injective (f := f)
  intro U V eq
  apply Subtype.ext
  by_contra ne
  have hu := (mem_filter.mp U.property).1
  have hv := (mem_filter.mp V.property).1
  have sub : U.val.toLeft ⊆ (f V).val := eq ▸ hf U
  have cap := card_le_card (union_subset sub (hf V))
  rw [hh.size _ (mem_missing.mp (f V).property).1] at cap
  have total := card_union_add_card_inter U.val.toLeft V.val.toLeft
  rw [(single_head hc hu).2.2, (single_head hc hv).2.2] at total
  have hit := single_meet hc hu hv ne
  omega

/-- Use the words themselves as indices. Every retained block is an
actual empty-tail word, so the packing supplies compatibility. -/
theorem exceptional_bound (hc : Packing C) (hh : Section H) (hd : (missing C H).card ≤ 7) :
    (exceptional C H).card ≤ 2 ∧ ((exceptional C H).Nonempty → 4 ≤ (missing C H).card) := by
  apply exceptional_budget hh hd (exceptional C H) Finset.toLeft
  · exact fun _ hu => (single_head hc (mem_filter.mp hu).1).2.2
  · exact fun _ hu B hb hs => (mem_filter.mp hu).2 ⟨B, hb, hs⟩
  · exact fun _ hu _ hv => single_meet hc (mem_filter.mp hu).1 (mem_filter.mp hv).1
  · intro U hu B hb
    obtain ⟨hp, he, _⟩ := single_head hc (mem_filter.mp hu).1
    obtain ⟨hbH, keep⟩ := mem_sdiff.mp hb
    have ret : B ∈ projected C ∅ := by
      by_contra hn
      exact keep (mem_sdiff.mpr ⟨hbH, hn⟩)
    have hit := projected_meet hc hp ret (Or.inr he.ne_empty)
    omega

/-- Add the missing section blocks to both sides to avoid truncated subtraction. -/
theorem count_words (hc : Packing C) (hh : Section H) (hd : (missing C H).card ≤ 9) :
    C.card + (missing C H).card =
      H.card + (covered C H).card + (exceptional C H).card + (n C 2 + n C 3 + n C 4) := by
  rw [count_tails, ← count_singletons C H, ← count_empty hc hh hd]
  omega

/-- Count retained copies directly in C, without any packing assumption. -/
lemma retained_iff (C : Finset Block) (size : H.card = 112) :
    105 ≤ (H.filter fun B => B.map .inl ∈ C).card ↔ (missing C H).card ≤ 7 := by
  have lost : missing C H = H.filter fun B => B.map .inl ∉ C := by
    ext B
    rw [mem_missing, mem_filter]
  rw [lost]
  have := card_filter_add_card_filter_not (s := H) (fun B => B.map .inl ∈ C)
  omega

/-- Any packing retaining at least 105 of the 112 empty-tail section
blocks has at most 232 words, with no restriction on the other words. -/
theorem section_bound (hc : Packing C) (hh : Section H) (size : H.card = 112)
    (hd : (missing C H).card ≤ 7) : C.card ≤ 232 := by
  by_contra! gain
  have total := count_words hc hh (by omega)
  have covered_cap := covered_le_missing hc hh
  obtain ⟨exc_cap, cost⟩ := exceptional_bound hc hh hd
  have multi_cap : n C 2 + n C 3 + n C 4 ≤ 120 := by
    have := weighted_bound hc
    omega
  have four := cost (card_pos.mp (by omega))
  have many : 119 ≤ n C 2 + n C 3 + n C 4 := by omega
  have needed : (missing C H).card - 1 ≤ (covered C H).card := by omega
  rw [count_covered] at needed
  exact (not_lt_of_ge needed) (covered_heads_lt hc hh many (by omega) hd)

end AutoMath.Cwc2066SectionBound
