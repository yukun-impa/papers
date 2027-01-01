import AutoMath.Cwc2066FourBlockerLines

/-!
# Completing an exact tail class of nineteen lines

Six head pairs are unused. Their graph has all degrees divisible by three,
so it is a complete graph on four points. Those points form the unique
completing line. This is a completion of a projection only. With few
nonzero sums, the added line must conflict with an incident singleton
head having four blockers.
-/

namespace AutoMath.Cwc2066Nineteen

open Finset AutoMath.Cwc2066SixLines AutoMath.Cwc2066TailPairs
  AutoMath.Cwc2066Projection
open AutoMath.Cwc2066HeadBlockers (Section)
open AutoMath.Cwc2066Exceptional (blockers)
open AutoMath.Cwc2066DeletionBound (changed)
open AutoMath.Cwc2066FourBlockerLines (four_blocker_unique)

variable {C : Finset Block} {e : Finset (Fin 4)} {D H : Finset Line}
  {L X : Line} {i : Fin 4}

private def usedPairs (D : Finset Line) := D.biUnion fun M => M.powersetCard 2

/-- The leave consists of the head pairs on no existing line. -/
def leave (D : Finset Line) := (univ : Line).powersetCard 2 \ usedPairs D

/-- All endpoints of the unused pairs. -/
def endpoints (D : Finset Line) := (leave D).biUnion id

private lemma used_sub (D : Finset Line) : usedPairs D ⊆ (univ : Line).powersetCard 2 := by
  intro P hp
  obtain ⟨M, _, hm⟩ := mem_biUnion.mp hp
  exact powersetCard_mono (subset_univ M) hm

theorem six_unused (hc : Packing C) (he : e ∈ tailPairs) (hn : (projected C e).card = 19) :
    (leave (projected C e)).card = 6 := by
  have six (M : Line) (hm : M ∈ projected C e) : (M.powersetCard 2).card = 6 := by
    rw [card_powersetCard, line_size hc he hm]
    decide
  rw [leave, card_sdiff_of_subset (used_sub _), usedPairs, card_biUnion (disjoint_pairs hc he),
    sum_const_nat six, hn, card_powersetCard, card_heads]
  decide

private lemma pair_degree {x : Point} (hx : x ∈ L) :
    (through (L.powersetCard 2) x).card = L.card - 1 := by
  simpa [through] using card_filter_powersetCard_subset {x} L 2
    (singleton_subset_iff.mpr hx) (by simp)

/-- Each old line through x accounts for three of its fifteen pairs. -/
theorem leave_degree (hc : Packing C) (he : e ∈ tailPairs) (x : Point) :
    (through (leave (projected C e)) x).card + (through (projected C e) x).card * 3 = 15 := by
  let D := projected C e
  have used : through (usedPairs D) x =
      (through D x).biUnion fun M => through (M.powersetCard 2) x := by
    ext P
    constructor
    · intro hp
      obtain ⟨hu, hx⟩ := mem_filter.mp hp
      obtain ⟨M, hm, sub⟩ := mem_biUnion.mp hu
      exact mem_biUnion.mpr ⟨M, mem_filter.mpr ⟨hm, (mem_powersetCard.mp sub).1 hx⟩,
        mem_filter.mpr ⟨sub, hx⟩⟩
    · intro hp
      obtain ⟨M, hm, h⟩ := mem_biUnion.mp hp
      obtain ⟨sub, hx⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨M, (mem_filter.mp hm).1, sub⟩, hx⟩
  have disj : (through D x : Set Line).PairwiseDisjoint
      (fun M => through (M.powersetCard 2) x) := by
    intro M hm N hn ne
    exact (disjoint_pairs hc he (mem_filter.mp hm).1 (mem_filter.mp hn).1 ne).mono
      (filter_subset _ _) (filter_subset _ _)
  have three (M : Line) (hm : M ∈ through D x) : (through (M.powersetCard 2) x).card = 3 := by
    obtain ⟨hm, hx⟩ := mem_filter.mp hm
    rw [pair_degree hx, line_size hc he hm]
  have count : (through (usedPairs D) x).card = (through D x).card * 3 := by
    rw [used, card_biUnion disj, sum_const_nat three]
  have part : Disjoint (through (leave D) x) (through (usedPairs D) x) :=
    disjoint_left.mpr fun _ hp hq => (mem_sdiff.mp (mem_filter.mp hp).1).2 (mem_filter.mp hq).1
  change (through (leave D) x).card + (through D x).card * 3 = 15
  rw [← count, ← card_union_of_disjoint part, through, through, ← filter_union,
    leave, sdiff_union_of_subset (used_sub D)]
  exact (pair_degree (mem_univ x)).trans (by rw [card_heads])

private lemma positive_degree (hc : Packing C) (he : e ∈ tailPairs)
    {x : Point} (hx : x ∈ endpoints (projected C e)) :
    3 ≤ (through (leave (projected C e)) x).card := by
  obtain ⟨P, hp, xp⟩ := mem_biUnion.mp hx
  have pos : 0 < (through (leave (projected C e)) x).card :=
    card_pos.mpr ⟨P, mem_filter.mpr ⟨hp, xp⟩⟩
  have deg := leave_degree hc he x
  omega

/-- Twelve incidences allow at most four endpoints. Six distinct pairs
need all four, and exhaust the pairs on them. -/
theorem leave_k4 (hc : Packing C) (he : e ∈ tailPairs) (hn : (projected C e).card = 19) :
    (endpoints (projected C e)).card = 4 ∧
    leave (projected C e) = (endpoints (projected C e)).powersetCard 2 := by
  let D := projected C e
  have six : (leave D).card = 6 := six_unused hc he hn
  have sub : leave D ⊆ (endpoints D).powersetCard 2 := by
    intro P hp
    exact mem_powersetCard.mpr ⟨fun x hx => mem_biUnion.mpr ⟨P, hp, hx⟩,
      (mem_powersetCard.mp (mem_sdiff.mp hp).1).2⟩
  have count : (endpoints D).card * 3 ≤ (leave D).card * 2 := by
    apply card_mul_le_card_mul (fun x P => x ∈ P)
    · exact fun _ hx => positive_degree hc he hx
    · intro P hp
      have two := (mem_powersetCard.mp (sub hp)).2
      exact (card_le_card (show (endpoints D).bipartiteBelow (fun x P => x ∈ P) P ⊆ P
        from fun _ hx => (mem_filter.mp hx).2)).trans_eq two
  have size : (endpoints D).card = 4 := by
    have lo := card_le_card sub
    rw [card_powersetCard] at lo
    by_contra ne
    have small := Nat.choose_le_choose 2 (show (endpoints D).card ≤ 3 by omega)
    rw [show Nat.choose 3 2 = 3 by decide] at small
    omega
  refine ⟨size, eq_of_subset_of_card_le sub ?_⟩
  rw [card_powersetCard, size, six]
  decide

private lemma design_of_leave (hc : Packing C) (he : e ∈ tailPairs)
    (size : L.card = 4) (pairs : leave (projected C e) = L.powersetCard 2) :
    IsDesign (insert L (projected C e)) := by
  refine ⟨?_, ?_⟩
  · intro M hm
    rcases mem_insert.mp hm with rfl | old
    · exact size
    · exact line_size hc he old
  intro x y ne
  have pair (M : Line) : ({x, y} : Line) ∈ M.powersetCard 2 ↔ x ∈ M ∧ y ∈ M := by
    simp [insert_subset_iff, ne]
  have gap : x ∈ L ∧ y ∈ L ↔ ({x, y} : Line) ∉ usedPairs (projected C e) := by
    rw [← pair, ← pairs, leave, mem_sdiff, pair]
    simp
  by_cases old : ({x, y} : Line) ∈ usedPairs (projected C e)
  · obtain ⟨M, hm, hp⟩ := mem_biUnion.mp old
    refine ⟨M, ⟨mem_insert_of_mem hm, (pair M).mp hp⟩, ?_⟩
    rintro N ⟨hn, both⟩
    rcases mem_insert.mp hn with rfl | hn
    · exact (gap.mp both old).elim
    by_contra diff
    exact disjoint_left.mp (disjoint_pairs hc he hn hm diff) ((pair N).mpr both) hp
  · refine ⟨L, ⟨mem_insert_self .., gap.mpr old⟩, ?_⟩
    rintro M ⟨hm, both⟩
    exact (mem_insert.mp hm).resolve_right fun h =>
      old (mem_biUnion.mpr ⟨M, h, (pair M).mpr both⟩)

/-- The unique new line is determined by the old projection alone.
No compatibility with any other tail class is asserted. -/
theorem complete_nineteen (hc : Packing C) (he : e ∈ tailPairs)
    (hn : (projected C e).card = 19) :
    ∃! L, L ∉ projected C e ∧ IsDesign (insert L (projected C e)) := by
  obtain ⟨size, pairs⟩ := leave_k4 hc he hn
  have hd := design_of_leave hc he size pairs
  have short (x : Point) (hx : x ∈ endpoints (projected C e)) :
      (through (projected C e) x).card < 5 := by
    have deg := leave_degree hc he x
    have pos := positive_degree hc he hx
    omega
  refine ⟨endpoints (projected C e), ⟨?_, hd⟩, ?_⟩
  · intro old
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (endpoints (projected C e)).card by omega)
    rw [insert_eq_of_mem old] at hd
    exact (short x hx).ne (hd.five_through x)
  · rintro M ⟨_, hm⟩
    symm
    apply eq_of_subset_of_card_le
    · intro x hx
      by_contra out
      have five := hm.five_through x
      rw [through, filter_insert, ite_eq_right out] at five
      exact (short x hx).ne five
    · rw [size, hm.size M (mem_insert_self ..)]

/-- Even if the added line had nonzero sum, there would be at most
five such lines in the design. -/
theorem completion_zero (hd : IsDesign (insert L D)) (few : (changed D).card ≤ 4) :
    ∀ M ∈ insert L D, (∑ x ∈ M, x) = 0 := by
  have sub : changed (insert L D) ⊆ insert L (changed D) := by
    intro M hm
    obtain ⟨hm, nz⟩ := mem_filter.mp hm
    exact mem_insert.mpr ((mem_insert.mp hm).imp_right fun h => mem_filter.mpr ⟨h, nz⟩)
  intro M hm
  by_contra nz
  have six : 6 ≤ (changed (insert L D)).card := six_nonzero hd hm nz
  have cap := (card_le_card sub).trans (card_insert_le L (changed D))
  omega

/-- In the low-change case the completion has zero sums and its new
line is the only line meeting the exceptional singleton head in a triple
or more. The packing intersection bound applies only to old lines. -/
theorem incident_nineteen (hc : Packing C) (hh : Section H) (hx : X ∈ projected C {i})
    (out : ∀ B ∈ H, ¬ X ⊆ B) (four : (blockers H X).card = 4)
    (he : e ∈ tailPairs) (hi : i ∈ e) (hn : (projected C e).card = 19)
    (few : (changed (projected C e)).card ≤ 4) :
    ∃! L, L ∉ projected C e ∧ IsDesign (insert L (projected C e)) ∧
      (∀ M ∈ insert L (projected C e), (∑ x ∈ M, x) = 0) ∧
      (∀ M, M ∈ insert L (projected C e) ∧ 3 ≤ (M ∩ X).card ↔ M = L) := by
  obtain ⟨L, ⟨fresh, hd⟩, unique⟩ := complete_nineteen hc he hn
  have zero := completion_zero hd few
  obtain ⟨M, ⟨hm, hit⟩, only⟩ := four_blocker_unique hh (singleton_size hc hx) out four hd zero
  have eq : M = L := (mem_insert.mp hm).resolve_right fun old => by
    have avoid := avoids_triples hc he hi old hx
    omega
  subst M
  refine ⟨L, ⟨fresh, hd, zero, ?_⟩, fun N h => unique N ⟨h.1, h.2.1⟩⟩
  intro N
  exact ⟨only N, fun h => h.symm ▸ And.intro hm hit⟩

end AutoMath.Cwc2066Nineteen
