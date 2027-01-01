import AutoMath.Cwc2066CoveredCompletion
import AutoMath.Cwc2066ThreeTailBound

/-!
# Two short projections through one tail point

Three covered heads at the same tail point determine any four-set
meeting each in a triple. If two short projections are completed using
the same full projection, equality of their new lines forces a collision
among their old lines. Only the projected designs are completed.
-/

namespace AutoMath.Cwc2066TwoShort

open Finset AutoMath.Cwc2066SixLines AutoMath.Cwc2066TailPairs
  AutoMath.Cwc2066Projection
open AutoMath.Cwc2066HeadBlockers (Section)
open AutoMath.Cwc2066DeletionBound (changed)
open AutoMath.Cwc2066CoveredCompletion (covered_completion)
open AutoMath.Cwc2066ThreeTail (three_old_lines)
open AutoMath.Cwc2066ThreeTailBound (projected_pair_budget)

section Recovery

variable {α : Type*} [DecidableEq α] {L M X Y Z : Finset α}

-- The two triples cover L and already account for all of X ∩ Y.
private lemma two_triples (four : L.card = 4) (xy : (X ∩ Y).card ≤ 2)
    (hx : (L ∩ X).card = 3) (hy : (L ∩ Y).card = 3) :
    L ⊆ X ∪ Y ∧ X ∩ Y ⊆ L := by
  have count := card_union_add_card_inter (L ∩ X) (L ∩ Y)
  rw [← inter_union_distrib_left, ← inter_inter_distrib_left, hx, hy] at count
  have hu : L ∩ (X ∪ Y) ⊆ L := inter_subset_left
  have hi : L ∩ (X ∩ Y) ⊆ X ∩ Y := inter_subset_right
  have u := card_le_card hu
  have i := card_le_card hi
  exact ⟨inter_eq_left.mp (eq_of_subset_of_card_le hu (by omega)),
    inter_eq_right.mp (eq_of_subset_of_card_le hi (by omega))⟩

/-- Each point of L lies in at least two heads, since any two cover L.
Conversely no two heads share a point outside L. -/
theorem recover_four (xy : (X ∩ Y).card ≤ 2) (xz : (X ∩ Z).card ≤ 2)
    (yz : (Y ∩ Z).card ≤ 2) (four : L.card = 4)
    (hx : (L ∩ X).card = 3) (hy : (L ∩ Y).card = 3) (hz : (L ∩ Z).card = 3) :
    L = (X ∩ Y) ∪ (X ∩ Z) ∪ (Y ∩ Z) := by
  obtain ⟨cxy, sxy⟩ := two_triples four xy hx hy
  obtain ⟨cxz, sxz⟩ := two_triples four xz hx hz
  obtain ⟨cyz, syz⟩ := two_triples four yz hy hz
  refine Subset.antisymm ?_ (union_subset (union_subset sxy sxz) syz)
  intro p hp
  simp only [mem_union, mem_inter]
  by_cases px : p ∈ X
  · rcases mem_union.mp (cyz hp) with py | pz
    · exact Or.inl (Or.inl ⟨px, py⟩)
    · exact Or.inl (Or.inr ⟨px, pz⟩)
  · exact Or.inr ⟨(mem_union.mp (cxy hp)).resolve_left px,
      (mem_union.mp (cxz hp)).resolve_left px⟩

/-- The three hits determine the four-set without any sum condition. -/
theorem unique_four (xy : (X ∩ Y).card ≤ 2) (xz : (X ∩ Z).card ≤ 2)
    (yz : (Y ∩ Z).card ≤ 2) (hl : L.card = 4) (hm : M.card = 4)
    (lx : (L ∩ X).card = 3) (ly : (L ∩ Y).card = 3) (lz : (L ∩ Z).card = 3)
    (mx : (M ∩ X).card = 3) (my : (M ∩ Y).card = 3) (mz : (M ∩ Z).card = 3) :
    L = M :=
  (recover_four xy xz yz hl lx ly lz).trans (recover_four xy xz yz hm mx my mz).symm

end Recovery

variable {C : Finset Block} {H : Finset Line} {i : Fin 4}
  {e f g : Finset (Fin 4)}

/-- Under the completion hypotheses, even three covered heads would
force at least three common old lines in the two short projections. -/
theorem covered_le_two_of_caps (hc : Packing C) (hh : Section H)
    (he : e ∈ fullPairs C) (hf : f ∈ tailPairs) (hg : g ∈ tailPairs) (fg : f ≠ g)
    (hie : i ∈ e) (hif : i ∈ f) (hig : i ∈ g)
    (sizeF : (projected C f).card = 19) (sizeG : (projected C g).card = 19)
    (fewE : (changed (projected C e)).card ≤ 5)
    (fewF : (changed (projected C f)).card ≤ 4)
    (fewG : (changed (projected C g)).card ≤ 4) :
    (coveredHeads C H i).card ≤ 2 := by
  by_contra! many
  obtain ⟨X, Y, Z, hx, hy, hz, xy, xz, yz⟩ := two_lt_card_iff.mp many
  have meet {A B : Line} (ha : A ∈ coveredHeads C H i) (hb : B ∈ coveredHeads C H i)
      (ne : A ≠ B) : (A ∩ B).card ≤ 2 := by
    have hit := projected_meet hc (mem_filter.mp ha).1 (mem_filter.mp hb).1 (Or.inl ne)
    rw [inter_self, card_singleton] at hit
    omega
  have ne {s : Finset (Fin 4)} (hs : (projected C s).card = 19) : e ≠ s := by
    have full := (card_projected C e).trans (mem_filter.mp he).2
    rintro rfl
    omega
  obtain ⟨L, ⟨_, dl, zl, hitL⟩, _⟩ :=
    covered_completion hc hh he hf (ne sizeF) hie hif sizeF fewE fewF
  obtain ⟨M, ⟨_, dm, zm, hitM⟩, _⟩ :=
    covered_completion hc hh he hg (ne sizeG) hie hig sizeG fewE fewG
  have eq := unique_four (meet hx hy xy) (meet hx hz xz) (meet hy hz yz)
    (dl.size L (mem_insert_self ..)) (dm.size M (mem_insert_self ..))
    (hitL X hx) (hitL Y hy) (hitL Z hz) (hitM X hx) (hitM Y hy) (hitM Z hz)
  subst M
  have three := three_old_lines dl zl dm zm
  rw [disjoint_iff_inter_eq_empty.mp (projected_disjoint hc hf fg), card_empty] at three
  omega

/-- With eight missing section blocks and exact projection sizes
20, 19, 19 through i, there are at most three covered heads at i. -/
theorem covered_le_three (hc : Packing C) (hh : Section H) (eight : (missing C H).card = 8)
    (he : e ∈ tailPairs) (hf : f ∈ tailPairs) (hg : g ∈ tailPairs) (fg : f ≠ g)
    (hie : i ∈ e) (hif : i ∈ f) (hig : i ∈ g)
    (sizeE : (projected C e).card = 20) (sizeF : (projected C f).card = 19)
    (sizeG : (projected C g).card = 19) : (coveredHeads C H i).card ≤ 3 := by
  by_contra! many
  have cap {s : Finset (Fin 4)} (hs : s ∈ tailPairs) (hi : i ∈ s) :
      (changed (projected C s)).card ≤ 4 := by
    have lo : (coveredHeads C H i).card ≤ ∑ j ∈ s, (coveredHeads C H j).card :=
      single_le_sum (f := fun j => (coveredHeads C H j).card) (fun _ _ => Nat.zero_le _) hi
    have budget := projected_pair_budget hc hh hs
    omega
  have full : e ∈ fullPairs C := mem_filter.mpr ⟨he, (card_projected C e).symm.trans sizeE⟩
  have two := covered_le_two_of_caps hc hh full hf hg fg hie hif hig sizeF sizeG
    ((cap he hie).trans (by decide)) (cap hf hif) (cap hg hig)
  omega

end AutoMath.Cwc2066TwoShort
