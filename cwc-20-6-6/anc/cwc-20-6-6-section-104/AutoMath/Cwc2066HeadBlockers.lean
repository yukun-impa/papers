import AutoMath.Cwc2066DeletedBlock

/-!
# Blockers of a new six-set on the sixteen head points

Index the four-subsets of S by the pairs left out. A pair is lost to
the covering argument exactly when its sum is the sum of S. If a block
meets S in five points, omit pairs only from that intersection. This
forces every remaining four-set to use the point outside the block.
-/

namespace AutoMath.Cwc2066HeadBlockers

open Finset AutoMath.Cwc2066SixLines AutoMath.Cwc2066DeletedBlock

structure Packing {α : Type*} [DecidableEq α] (C : Finset (Finset α)) : Prop where
  size : ∀ B ∈ C, B.card = 6
  meet : ∀ B ∈ C, ∀ D ∈ C, B ≠ D → (B ∩ D).card ≤ 3

structure Section (H : Finset Line) : Prop extends Packing H where
  zero : ∀ B ∈ H, (∑ x ∈ B, x) = 0
  cover : ∀ T : Line, T.card = 4 → (∑ x ∈ T, x) ≠ 0 → ∃ B ∈ H, T ⊆ B

def blockers (H : Finset Line) (S : Line) := H.filter fun B => 4 ≤ (B ∩ S).card

private def fours (H : Finset Line) (S : Line) := H.filter fun B => (B ∩ S).card = 4

private def pairsOfSum (Y : Line) (t : Point) :=
  (Y.powersetCard 2).filter fun U => (∑ x ∈ U, x) = t

variable {H : Finset Line} {B S U Y : Line}

lemma complement_zero_iff (hu : U ⊆ S) :
    (∑ x ∈ S \ U, x) = 0 ↔ (∑ x ∈ U, x) = ∑ x ∈ S, x := by
  rw [← sum_sdiff hu, right_eq_add]

/-- A shared point and the prescribed sum determine the other endpoint. -/
private lemma pairs_bound (Y : Line) (t : Point) : (pairsOfSum Y t).card * 2 ≤ Y.card := by
  have size (U : Line) (hu : U ∈ pairsOfSum Y t) : U.card = 2 :=
    (mem_powersetCard.mp (mem_filter.mp hu).1).2
  have recover (U : Line) (hu : U ∈ pairsOfSum Y t) (a : Point) (ha : a ∈ U) :
      U = {a, a + t} := by
    obtain ⟨b, hb⟩ := card_eq_one.mp (show (U.erase a).card = 1 by
      rw [card_erase_of_mem ha, size U hu])
    rw [← (mem_filter.mp hu).2, ← add_sum_erase U (fun x => x) ha, hb, sum_singleton,
      CharTwo.add_cancel_left, ← hb, insert_erase ha]
  have hd : (pairsOfSum Y t : Set Line).PairwiseDisjoint id := by
    intro P hp Q hq hne
    exact disjoint_left.mpr fun a ha ha' => hne ((recover P hp a ha).trans (recover Q hq a ha').symm)
  have sub : (pairsOfSum Y t).biUnion id ⊆ Y := by
    intro x hx
    obtain ⟨P, hp, hxP⟩ := mem_biUnion.mp hx
    exact (mem_powersetCard.mp (mem_filter.mp hp).1).1 hxP
  have count := card_le_card sub
  rw [card_biUnion hd] at count
  simpa only [id_eq, sum_const_nat size] using count

private lemma pairs_bound_in_block (h : Section H) (hb : B ∈ H) (hy : Y ⊆ B) (t : Point) :
    (pairsOfSum Y t).card ≤ 1 := by
  have inj := pair_sum_injective (h.size B hb) (h.zero B hb)
  apply card_le_one.mpr
  intro P hp Q hq
  obtain ⟨hp', ep⟩ := mem_filter.mp hp
  obtain ⟨hq', eq⟩ := mem_filter.mp hq
  exact inj (powersetCard_mono hy hp') (powersetCard_mono hy hq') (ep.trans eq.symm)

private lemma not_subset (h : Section H) (hs : S.card = 6) (hout : S ∉ H) (hb : B ∈ H) :
    ¬ S ⊆ B := by
  intro sub
  have he := eq_of_subset_of_card_le sub (by rw [h.size B hb, hs])
  exact hout (he.symm ▸ hb)

private lemma fours_subset : fours H S ⊆ blockers H S := by
  intro B hb
  obtain ⟨hm, he⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨hm, he.ge⟩

/-- Choose Y inside S and inside every block meeting S in at least five.
For each pair in Y with the wrong sum, its complement in S must be the
entire intersection of some block with S. This recovers the omitted pair. -/
private lemma count_pairs (h : Section H) (hs : S.card = 6) (hout : S ∉ H)
    (hy : Y ⊆ S) (big : ∀ B ∈ H, 5 ≤ (B ∩ S).card → Y ⊆ B) :
    Y.card.choose 2 ≤ (pairsOfSum Y (∑ x ∈ S, x)).card + (fours H S).card := by
  rw [← card_powersetCard, ← card_filter_add_card_filter_not (s := Y.powersetCard 2)
    (fun U => (∑ x ∈ U, x) = ∑ x ∈ S, x)]
  apply Nat.add_le_add_left
  apply card_le_card_of_forall_subsingleton (fun U B => S \ U = B ∩ S)
  · intro U hu
    obtain ⟨hpair, hne⟩ := mem_filter.mp hu
    obtain ⟨huy, h2⟩ := mem_powersetCard.mp hpair
    have hus := huy.trans hy
    have h4 : (S \ U).card = 4 := by rw [card_sdiff_of_subset hus, hs, h2]
    obtain ⟨B, hb, hsub⟩ := h.cover _ h4 (mt (complement_zero_iff hus).mp hne)
    have sub : S \ U ⊆ B ∩ S := subset_inter hsub sdiff_subset
    have size : (B ∩ S).card = 4 := by
      have lo := card_le_card sub
      by_contra hn
      have all := union_subset hsub (huy.trans (big B hb (by omega)))
      rw [sdiff_union_of_subset hus] at all
      exact not_subset h hs hout hb all
    exact ⟨B, mem_filter.mpr ⟨hb, size⟩, eq_of_subset_of_card_le sub (by rw [size, h4])⟩
  · intro B _ U hu V hv
    have hu' := (mem_powersetCard.mp (mem_filter.mp hu.1).1).1.trans hy
    have hv' := (mem_powersetCard.mp (mem_filter.mp hv.1).1).1.trans hy
    rw [← Finset.sdiff_sdiff_eq_self hu', ← Finset.sdiff_sdiff_eq_self hv', hu.2, hv.2]

/-- Two five-point intersections inside S would share at least four points. -/
lemma five_unique (h : Section H) (hs : S.card = 6) (hb : B ∈ H) (hb5 : 5 ≤ (B ∩ S).card)
    {D : Line} (hd : D ∈ H) (hd5 : 5 ≤ (D ∩ S).card) : B = D := by
  by_contra hne
  have hu : ((B ∩ S) ∪ (D ∩ S)).card ≤ S.card :=
    card_le_card (union_subset inter_subset_right inter_subset_right)
  have hi : ((B ∩ S) ∩ (D ∩ S)).card ≤ 3 :=
    (card_le_card (inter_subset_inter inter_subset_left inter_subset_left)).trans
      (h.meet B hb D hd hne)
  have := card_union_add_card_inter (B ∩ S) (D ∩ S)
  omega

/-- With no five-point intersection, at most three of fifteen pairs are lost. -/
theorem twelve_blockers (h : Section H) (hs : S.card = 6) (hout : S ∉ H)
    (small : ∀ B ∈ H, (B ∩ S).card ≤ 4) : 12 ≤ (blockers H S).card := by
  have count := count_pairs h hs hout (Y := S) (Subset.refl _) (by
    intro B hb h5
    have := small B hb
    omega)
  have lost := pairs_bound S (∑ x ∈ S, x)
  have sub := card_le_card (fours_subset (H := H) (S := S))
  rw [hs, show Nat.choose 6 2 = 15 by decide] at count
  omega

/-- Every new head six-set conflicts with at least ten distinct original blocks. -/
theorem ten_blockers (h : Section H) (hs : S.card = 6) (hout : S ∉ H) :
    10 ≤ (blockers H S).card := by
  by_cases large : ∃ B ∈ H, 5 ≤ (B ∩ S).card
  · obtain ⟨B, hb, h5⟩ := large
    have size : (B ∩ S).card = 5 := by
      have lt : (B ∩ S).card < S.card := card_lt_card
        ⟨inter_subset_right, fun sub => not_subset h hs hout hb (sub.trans inter_subset_left)⟩
      omega
    have count := count_pairs h hs hout (Y := B ∩ S) inter_subset_right (by
      intro D hd hd5
      rw [← five_unique h hs hb h5 hd hd5]
      exact inter_subset_left)
    rw [size, show Nat.choose 5 2 = 10 by decide] at count
    have lost := pairs_bound_in_block h hb (Y := B ∩ S) inter_subset_left (∑ x ∈ S, x)
    -- B itself is one more blocker beyond the four-point intersections.
    have extra : (fours H S).card < (blockers H S).card := by
      apply card_lt_card
      exact (ssubset_iff_of_subset fours_subset).mpr
        ⟨B, mem_filter.mpr ⟨hb, by omega⟩, fun hm => by
          have := (mem_filter.mp hm).2
          omega⟩
    omega
  · have small (B : Line) (hb : B ∈ H) : (B ∩ S).card ≤ 4 :=
      Nat.le_of_not_gt fun h5 => large ⟨B, hb, h5⟩
    exact le_trans (by decide : 10 ≤ 12) (twelve_blockers h hs hout small)

/-- The sixteen points may be embedded in a larger ground set. Only
deletions from the original section count against the budget. -/
theorem no_new_mapped_head {α : Type*} [DecidableEq α] (i : Point ↪ α)
    {C : Finset (Finset α)} (h : Section H) (hc : Packing C)
    (hd : (H.image (Finset.map i) \ C).card ≤ 9) (hm : S.map i ∈ C) : S ∈ H := by
  have hs : S.card = 6 := by simpa using hc.size _ hm
  by_contra hout
  have sub : (blockers H S).image (Finset.map i) ⊆ H.image (Finset.map i) \ C := by
    intro D hd
    obtain ⟨B, hb, rfl⟩ := mem_image.mp hd
    obtain ⟨hbH, hit⟩ := mem_filter.mp hb
    refine mem_sdiff.mpr ⟨mem_image_of_mem _ hbH, fun hbC => ?_⟩
    have ne : B.map i ≠ S.map i := fun he => hout (map_injective i he ▸ hbH)
    have meet := hc.meet _ hbC _ hm ne
    rw [← map_inter, card_map] at meet
    omega
  have cap := (card_le_card sub).trans hd
  rw [card_image_of_injective _ (map_injective i)] at cap
  have := ten_blockers h hs hout
  omega

/-- A packing on the head points retaining all but at most nine members
of H has no new member. -/
theorem no_new_head {C : Finset Line} (h : Section H) (hc : Packing C)
    (hd : (H \ C).card ≤ 9) : C ⊆ H := by
  intro S hs
  apply no_new_mapped_head (Function.Embedding.refl Point) h hc _ (by simpa using hs)
  simpa [show Finset.map (Function.Embedding.refl Point) = id from funext fun _ => map_refl] using hd

end AutoMath.Cwc2066HeadBlockers
