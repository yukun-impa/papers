import AutoMath.Cwc2066Nineteen

/-!
# Covered heads on the completing line

A full class and a completed class of nineteen through the same tail
point remain disjoint when both designs have zero line sums. Each
covered singleton head must therefore have a triple on the new line.
The section block containing the head rules out a fourth point.
-/

namespace AutoMath.Cwc2066CoveredCompletion

open Finset AutoMath.Cwc2066SixLines AutoMath.Cwc2066Translations
  AutoMath.Cwc2066TailPairs AutoMath.Cwc2066Projection
  AutoMath.Cwc2066Nineteen
open AutoMath.Cwc2066HeadBlockers (Section)
open AutoMath.Cwc2066DeletionBound (changed)
open AutoMath.Cwc2066DeletedBlock (all_zero no_disjoint_classes pair_sum_injective)

variable {D E H : Finset Line} {B L : Line}

/-- Any shared line would give four shared translates, but only L is new. -/
lemma disjoint_completion (hd : IsDesign D) (hz : ∀ M ∈ D, (∑ x ∈ M, x) = 0)
    (he : IsDesign (insert L E)) (hw : ∀ M ∈ insert L E, (∑ x ∈ M, x) = 0)
    (old : Disjoint D E) : Disjoint D (insert L E) := by
  refine disjoint_left.mpr fun M hm hn => ?_
  have sub : univ.image (fun t : Point => translate t M) ⊆ ({L} : Finset Line) := by
    intro N hN
    have left : N ∈ parallelClass D M := by rwa [parallelClass_eq_translates hd hz hm]
    have right : N ∈ parallelClass (insert L E) M := by rwa [parallelClass_eq_translates he hw hn]
    exact mem_singleton.mpr ((mem_insert.mp (mem_filter.mp right).1).resolve_right
      (disjoint_left.mp old (mem_filter.mp left).1))
  have bound := card_le_card sub
  rw [four_translates hd hz hm, card_singleton] at bound
  exact (by decide : ¬ 4 ≤ 1) bound

-- A pair and its complement in a zero-sum line have the same sum.
private lemma line_not_subset (hb : B.card = 6) (hz : (∑ x ∈ B, x) = 0)
    (hl : L.card = 4) (zero : (∑ x ∈ L, x) = 0) : ¬ L ⊆ B := by
  intro sub
  obtain ⟨P, hp, two⟩ := exists_subset_card_eq (show 2 ≤ L.card by omega)
  have other : (L \ P).card = 2 := by rw [card_sdiff_of_subset hp, hl, two]
  rw [← sum_sdiff hp, CharTwo.add_eq_zero] at zero
  have eq : L \ P = P := pair_sum_injective hb hz
    (mem_powersetCard.mpr ⟨sdiff_subset.trans sub, other⟩)
    (mem_powersetCard.mpr ⟨hp.trans sub, two⟩) zero
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < P.card by omega)
  exact (mem_sdiff.mp (show x ∈ L \ P by rwa [eq])).2 hx

variable {C : Finset Block} {e f : Finset (Fin 4)} {i : Fin 4}

/-- The unique completion of the f projection works simultaneously for
all covered heads at i. No word with the new line is added to C. -/
theorem covered_completion (hc : Packing C) (hh : Section H)
    (he : e ∈ fullPairs C) (hf : f ∈ tailPairs) (ne : e ≠ f) (hie : i ∈ e) (hif : i ∈ f)
    (hn : (projected C f).card = 19)
    (fewE : (changed (projected C e)).card ≤ 5) (fewF : (changed (projected C f)).card ≤ 4) :
    ∃! L, L ∉ projected C f ∧ IsDesign (insert L (projected C f)) ∧
      (∀ M ∈ insert L (projected C f), (∑ x ∈ M, x) = 0) ∧
      ∀ X ∈ coveredHeads C H i, (L ∩ X).card = 3 := by
  obtain ⟨L, ⟨fresh, designF⟩, unique⟩ := complete_nineteen hc hf hn
  have zeroF := completion_zero designF fewF
  have designE := projected_design hc he
  have pairE := (mem_filter.mp he).1
  have disj := disjoint_completion designE (all_zero designE fewE) designF zeroF
    (projected_disjoint hc pairE ne)
  have none : changed (insert L (projected C f)) = ∅ :=
    filter_eq_empty_iff.mpr fun M hm nz => nz (zeroF M hm)
  refine ⟨L, ⟨fresh, designF, zeroF, ?_⟩, fun M h => unique M ⟨h.1, h.2.1⟩⟩
  intro X hx
  obtain ⟨old, B, hb, sub⟩ := mem_filter.mp hx
  have lo : 3 ≤ (L ∩ X).card := by
    by_contra small
    refine no_disjoint_classes (hh.size B hb) (hh.zero B hb) (singleton_size hc old) sub
      designE fewE (fun _ hm => avoids_triples hc pairE hie hm old)
      designF (show (changed (insert L (projected C f))).card ≤ 5 by rw [none]; decide) ?_ disj
    intro M hm
    rcases mem_insert.mp hm with rfl | hm
    · omega
    · exact avoids_triples hc hf hif hm old
  have size := designF.size L (mem_insert_self ..)
  have out := line_not_subset (hh.size B hb) (hh.zero B hb) size (zeroF L (mem_insert_self ..))
  have hi : (L ∩ X).card < L.card := card_lt_card
    ⟨inter_subset_left, fun h => out ((h.trans inter_subset_right).trans sub)⟩
  omega

/-- The heads already share i, so their triples on L must be distinct. -/
theorem covered_le_four (hc : Packing C) (size : L.card = 4)
    (hit : ∀ X ∈ coveredHeads C H i, (L ∩ X).card = 3) :
    (coveredHeads C H i).card ≤ 4 := by
  suffices (coveredHeads C H i).card ≤ (L.powersetCard 3).card by
    rwa [card_powersetCard, size, show Nat.choose 4 3 = 4 by decide] at this
  refine card_le_card_of_injOn (fun X => L ∩ X)
    (fun X hx => mem_powersetCard.mpr ⟨inter_subset_left, hit X hx⟩) ?_
  intro X hx Y hy same
  by_contra ne
  have sub : L ∩ X ⊆ X ∩ Y := subset_inter inter_subset_right
    (by rw [show L ∩ X = L ∩ Y from same]; exact inter_subset_right)
  have lo := card_le_card sub
  rw [hit X hx] at lo
  have hi := projected_meet hc (mem_filter.mp hx).1 (mem_filter.mp hy).1 (Or.inl ne)
  rw [inter_self, card_singleton] at hi
  omega

end AutoMath.Cwc2066CoveredCompletion
