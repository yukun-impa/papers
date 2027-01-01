import AutoMath.Cwc2066Nineteen

/-!
# Two short pair classes under a three-point tail

The head triple has no pair on any old line of either class. In a
zero-sum completion this determines the missing line, including its
fourth point. Its other three translates would be old in both classes.
All completions take place in the projected designs alone.
-/

namespace AutoMath.Cwc2066ThreeTail

open Finset AutoMath.Cwc2066SixLines AutoMath.Cwc2066Translations
  AutoMath.Cwc2066TailPairs AutoMath.Cwc2066Projection AutoMath.Cwc2066Nineteen
open AutoMath.Cwc2066DeletionBound (changed)

variable {C : Finset Block} {T e f : Finset (Fin 4)} {X L : Line} {D E : Finset Line}

/-- The two shared tail points leave room for at most one head point. -/
lemma avoids_pairs (hc : Packing C) (ht : T.card = 3) (hx : X ∈ projected C T)
    (he : e ∈ T.powersetCard 2) (hl : L ∈ projected C e) : (L ∩ X).card ≤ 1 := by
  obtain ⟨sub, two⟩ := mem_powersetCard.mp he
  have ne : e ≠ T := fun eq => by rw [eq, ht] at two; contradiction
  have hit := projected_meet hc hl hx (Or.inr ne)
  rw [inter_eq_left.mpr sub, two] at hit
  omega

/-- Every point of X belongs to a pair of X, covered only by the new line. -/
theorem triple_subset_completion (hc : Packing C) (ht : T.card = 3) (hx : X ∈ projected C T)
    (he : e ∈ T.powersetCard 2) (hd : IsDesign (insert L (projected C e))) : X ⊆ L := by
  have size := projected_size hc hx
  intro x h
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (X.erase x).card by rw [card_erase_of_mem h]; omega)
  obtain ⟨ne, hy⟩ := mem_erase.mp hy
  obtain ⟨M, ⟨hm, ym, xm⟩, _⟩ := hd.pair y x ne
  rcases mem_insert.mp hm with rfl | old
  · exact xm
  have two : 1 < (M ∩ X).card :=
    one_lt_card.mpr ⟨y, mem_inter.mpr ⟨ym, hy⟩, x, mem_inter.mpr ⟨xm, h⟩, ne⟩
  exact (not_lt_of_ge (avoids_pairs hc ht hx he old) two).elim

/-- With at most four nonzero sums the same triple determines the same
completing line for every short pair contained in T. -/
theorem completion_at_triple (hc : Packing C) (ht : T.card = 3) (hx : X ∈ projected C T)
    (he : e ∈ T.powersetCard 2) (hn : (exactClass C e).card = 19)
    (few : (changed (projected C e)).card ≤ 4) :
    let L := insert (∑ x ∈ X, x) X
    IsDesign (insert L (projected C e)) ∧
      ∀ M ∈ insert L (projected C e), (∑ x ∈ M, x) = 0 := by
  have pair : e ∈ tailPairs := powersetCard_mono (subset_univ T) he
  obtain ⟨L, ⟨_, hd⟩, _⟩ := complete_nineteen hc pair ((card_projected C e).trans hn)
  have sub := triple_subset_completion hc ht hx he hd
  have zero := completion_zero hd few
  have size := projected_size hc hx
  obtain ⟨z, hz⟩ := card_eq_one.mp (show (L \ X).card = 1 by
    rw [card_sdiff_of_subset sub, hd.size L (mem_insert_self ..)]
    omega)
  have sum := zero L (mem_insert_self ..)
  rw [← sum_sdiff sub, hz, sum_singleton, CharTwo.add_eq_zero] at sum
  have eq : L = insert (∑ x ∈ X, x) X := by
    rw [← sdiff_union_of_subset sub, hz, sum, singleton_union]
  rw [eq] at hd zero
  exact ⟨hd, zero⟩

/-- Of the four common translates of L, at most one was added. -/
theorem three_old_lines (hd : IsDesign (insert L D))
    (hz : ∀ M ∈ insert L D, (∑ x ∈ M, x) = 0)
    (he : IsDesign (insert L E)) (hw : ∀ M ∈ insert L E, (∑ x ∈ M, x) = 0) :
    3 ≤ (D ∩ E).card := by
  have dl : L ∈ insert L D := mem_insert_self ..
  have el : L ∈ insert L E := mem_insert_self ..
  have sub : univ.image (fun t : Point => translate t L) ⊆ insert L D ∩ insert L E := by
    apply subset_inter
    · rw [← parallelClass_eq_translates hd hz dl]
      exact filter_subset _ _
    · rw [← parallelClass_eq_translates he hw el]
      exact filter_subset _ _
  have count := card_le_card sub
  rw [four_translates hd hz dl, ← insert_inter_distrib] at count
  have cap := card_insert_le L (D ∩ E)
  omega

/-- For any word with three tail points, two distinct pairs in that tail
with nineteen exact words each cannot both have fewer than five
nonzero sums among their original projected lines. -/
theorem three_tail_five (hc : Packing C) (ht : T.card = 3) (hx : X.disjSum T ∈ C)
    (he : e ∈ T.powersetCard 2) (hf : f ∈ T.powersetCard 2) (ne : e ≠ f)
    (en : (exactClass C e).card = 19) (fn : (exactClass C f).card = 19) :
    5 ≤ (changed (projected C e)).card ∨ 5 ≤ (changed (projected C f)).card := by
  by_contra bad
  obtain ⟨de, ze⟩ := completion_at_triple hc ht (mem_projected.mpr hx) he en (by omega)
  obtain ⟨df, zf⟩ := completion_at_triple hc ht (mem_projected.mpr hx) hf fn (by omega)
  have three := three_old_lines de ze df zf
  have pair : e ∈ tailPairs := powersetCard_mono (subset_univ T) he
  rw [disjoint_iff_inter_eq_empty.mp (projected_disjoint hc pair ne), card_empty] at three
  omega

/-- At m = 118 the three pairs in T already account for all three
units of deficit. None can be full since it misses the pairs in X. -/
theorem nineteen_at_118 (hc : Packing C) (ht : T.card = 3) (hx : X.disjSum T ∈ C)
    (many : 118 ≤ n C 2 + n C 3 + n C 4) (he : e ∈ T.powersetCard 2) :
    (exactClass C e).card = 19 := by
  have sub : T.powersetCard 2 ⊆ tailPairs := powersetCard_mono (subset_univ T)
  have pos : 0 < n C 3 :=
    card_pos.mpr ⟨X.disjSum T, mem_filter.mpr ⟨hx, by rw [toRight_disjSum, ht]⟩⟩
  have budget : (∑ g ∈ T.powersetCard 2, (20 - (exactClass C g).card)) ≤ 3 := by
    apply (sum_le_sum_of_subset sub).trans
    have := weighted_bound hc
    have := deficit_sum hc
    omega
  have head := mem_projected.mpr hx
  have size := projected_size hc head
  obtain ⟨x, hx', y, hy, ne⟩ := one_lt_card.mp (show 1 < X.card by omega)
  have cost (g : Finset (Fin 4)) (hg : g ∈ T.powersetCard 2) :
      1 ≤ 20 - (exactClass C g).card := by
    by_contra bad
    have cap := class_bound hc (sub hg)
    have full : g ∈ fullPairs C := mem_filter.mpr ⟨sub hg, by omega⟩
    obtain ⟨M, ⟨hm, xm, ym⟩, _⟩ := (projected_design hc full).pair x y ne
    exact not_lt_of_ge (avoids_pairs hc ht head hg hm)
      (one_lt_card.mpr ⟨x, mem_inter.mpr ⟨xm, hx'⟩, y, mem_inter.mpr ⟨ym, hy⟩, ne⟩)
  have tight : (∑ _g ∈ T.powersetCard 2, (1 : ℕ)) =
      ∑ g ∈ T.powersetCard 2, (20 - (exactClass C g).card) := by
    refine le_antisymm (sum_le_sum cost) (budget.trans ?_)
    rw [sum_const, Nat.nsmul_eq_mul, card_powersetCard, ht]
    decide
  have := (sum_eq_sum_iff_of_le cost).mp tight e he
  omega

/-- At m = 118 at least two of the three pairs in T have five or more
nonzero sums, without assuming any class sizes. -/
theorem two_pairs_at_118 (hc : Packing C) (ht : T.card = 3) (hx : X.disjSum T ∈ C)
    (many : 118 ≤ n C 2 + n C 3 + n C 4) :
    2 ≤ ((T.powersetCard 2).filter fun g => 5 ≤ (changed (projected C g)).card).card := by
  by_contra bad
  have split := card_filter_add_card_filter_not (s := T.powersetCard 2)
    (fun g => 5 ≤ (changed (projected C g)).card)
  rw [card_powersetCard, ht, show Nat.choose 3 2 = 3 by decide] at split
  obtain ⟨e, he, f, hf, ne⟩ := one_lt_card.mp (show
    1 < ((T.powersetCard 2).filter fun g => ¬ 5 ≤ (changed (projected C g)).card).card by omega)
  obtain ⟨he, smallE⟩ := mem_filter.mp he
  obtain ⟨hf, smallF⟩ := mem_filter.mp hf
  exact (three_tail_five hc ht hx he hf ne (nineteen_at_118 hc ht hx many he)
    (nineteen_at_118 hc ht hx many hf)).elim smallE smallF

end AutoMath.Cwc2066ThreeTail
