import AutoMath.Ramsey310UncappedPairs

/-!
# Stability at eight high pairs without a codegree cap

Mark every high pair serving adjacent roots outside the high endpoints.
Charge all marked endpoints at once. Each has at least three incidences
and at least five units of weight. Twin pairs cannot supply any of that
weight. The remaining pairs serving independent roots save a place in
the covering unless they are twins.
-/

open Finset SimpleGraph
open scoped Classical

namespace AutoMath.Ramsey310EightStability

open Ramsey310RegularExterior Ramsey310HighPairs Ramsey310SixPairs Ramsey310SevenPairs
open Ramsey310FullRoot (V stable mem_links no_tri)
open Ramsey310EightPairs (ends HighMatching endpoint_cover outside_cover cover_count saturation_of_three)
open Ramsey310UncappedPairs

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Sorted high pairs with an edge among their outside roots. -/
noncomputable def marked :=
  (highPairs G).filter fun p => ¬ stable G (served G p.1 p.2 \ high G)

noncomputable def markedEnds := (marked G).biUnion ends

def twins := (highPairs G).filter fun p => (common G p.1 p.2).card = 9

/-- Endpoint incidences in the marked set contributed by unmarked pairs. -/
noncomputable def extra :=
  ∑ p ∈ highPairs G \ marked G, (ends p ∩ markedEnds G).card

private def star (x : V) := (highPairs G).filter fun p => x ∈ ends p

variable {G} {u w s t x y : V} {p : V × V}

private theorem marked_sub : marked G ⊆ highPairs G := filter_subset _ _

private theorem ends_size (hp : p ∈ highPairs G) : (ends p).card = 2 :=
  card_pair_eq_two_iff.mpr (mem_filter.mp hp).2.1.ne

private theorem marked_edge (hp : p ∈ marked G) :
    ∃ s ∈ served G p.1 p.2 \ high G, ∃ t ∈ served G p.1 p.2 \ high G, G.Adj s t := by
  have h := (mem_filter.mp hp).2
  unfold stable at h
  push Not at h
  exact h

/-! ## Local charges and twins -/

/-- Add the serving pair to the two disjoint wing charges at x. -/
private theorem charge (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (hp : p ∈ highPairs G)
    (hx : x ∈ ends p) (hy : y ∈ ends p) (hne : x ≠ y)
    (hs : s ∈ served G x y \ high G) (ht : t ∈ served G x y \ high G) (e : G.Adj s t) :
    3 ≤ (star G x).card ∧ 5 ≤ ∑ q ∈ star G x, weight G q := by
  obtain ⟨hc, hw⟩ := other_charges hG hr hne hs ht (hn s) (hn t) e
  have sub : insert p (otherPairs G x y) ⊆ star G x := by
    refine insert_subset (mem_filter.mpr ⟨hp, hx⟩) fun q h => ?_
    obtain ⟨hq, hqx, _⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hq, hqx⟩
  have hnot : p ∉ otherPairs G x y := fun h => (mem_filter.mp h).2.2 hy
  have h1 : 1 ≤ weight G p := by
    have := (mem_filter.mp hp).2.2
    unfold weight
    omega
  constructor
  · refine le_trans ?_ (card_le_card sub)
    rw [card_insert_of_notMem hnot]
    omega
  · refine le_trans ?_ (sum_le_sum_of_subset (f := weight G) sub)
    rw [sum_insert hnot]
    exact Nat.add_le_add h1 hw

private theorem endpoint_charge (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (hx : x ∈ markedEnds G) :
    3 ≤ (star G x).card ∧ 5 ≤ (∑ q ∈ star G x, weight G q) ∧
      ∃ s, (common G x s).card = 1 := by
  obtain ⟨p, hp, hxp⟩ := mem_biUnion.mp hx
  obtain ⟨s, hs, t, ht, e⟩ := marked_edge hp
  have hh := marked_sub hp
  have hne := (mem_filter.mp hh).2.1.ne
  have hu : p.1 ∈ ends p := mem_insert_self _ _
  have hw : p.2 ∈ ends p := mem_insert_of_mem (mem_singleton_self _)
  rcases mem_insert.mp hxp with rfl | h
  · obtain ⟨hc, hw'⟩ := charge hG hr hn hh hu hw hne hs ht e
    exact ⟨hc, hw', s, (mem_filter.mp (mem_inter.mp (mem_sdiff.mp hs).1).1).2⟩
  rw [mem_singleton.mp h]
  rw [show served G p.1 p.2 = served G p.2 p.1 from inter_comm _ _] at hs ht
  obtain ⟨hc, hw'⟩ := charge hG hr hn hh hw hu hne.symm hs ht e
  exact ⟨hc, hw', s, (mem_filter.mp (mem_inter.mp (mem_sdiff.mp hs).1).1).2⟩

/-- A codegree-one partner of a twin would have two partners through
the very same neighbour. -/
theorem twin_no_partner (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hne : x ≠ y) (he : G.neighborFinset x = G.neighborFinset y)
    (h1 : (common G x s).card = 1) : False := by
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (common G x s).card by omega)
  obtain ⟨hxa, hsa⟩ := mem_common.mp ha
  have hya := (G.mem_neighborFinset y a).mp (he ▸ (G.mem_neighborFinset x a).mpr hxa)
  have hx : x ∈ partners G univ s := mem_filter.mpr ⟨mem_univ _, by
    rw [common, inter_comm]; exact h1⟩
  have hy : y ∈ partners G univ s := mem_filter.mpr ⟨mem_univ _, by
    rw [common, ← he, inter_comm]; exact h1⟩
  exact hne (card_le_one_iff.mp (one_per_neighbor hG hr hsa univ)
    (mem_links.mpr ⟨hxa.symm, hx⟩) (mem_links.mpr ⟨hya.symm, hy⟩))

theorem twin_disjoint (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (hp : p ∈ twins G) : Disjoint (ends p) (markedEnds G) := by
  obtain ⟨hh, h9⟩ := mem_filter.mp hp
  have hne := (mem_filter.mp hh).2.1.ne
  have h₁ : common G p.1 p.2 = G.neighborFinset p.1 :=
    eq_of_subset_of_card_le inter_subset_left (by rw [h9, card_neighborFinset_eq_degree, hr])
  have h₂ : common G p.1 p.2 = G.neighborFinset p.2 :=
    eq_of_subset_of_card_le inter_subset_right (by rw [h9, card_neighborFinset_eq_degree, hr])
  refine Finset.disjoint_left.mpr fun x hx hm => ?_
  obtain ⟨s, hs⟩ := (endpoint_charge hG hr hn hm).2.2
  rcases mem_insert.mp hx with rfl | h
  · exact twin_no_partner hG hr hne (h₁.symm.trans h₂) hs
  rw [mem_singleton.mp h] at hs
  exact twin_no_partner hG hr hne.symm (h₂.symm.trans h₁) hs

/-! ## Sum over all marked endpoints -/

private theorem count_by_pair (G : SimpleGraph V) [DecidableRel G.Adj] (f : V × V → ℕ) :
    (∑ x ∈ markedEnds G, ∑ p ∈ star G x, f p) =
      ∑ p ∈ highPairs G, (ends p ∩ markedEnds G).card * f p := by
  simp only [star, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_filter, sum_const, smul_eq_mul, filter_mem_eq_inter, inter_comm]

/-- Three incidences at each marked endpoint. Each marked pair contributes
twice, and the remaining incidences are exactly the extra ones. -/
theorem incidence_count (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) :
    3 * (markedEnds G).card ≤ 2 * (marked G).card + extra G := by
  have h := sum_le_sum (s := markedEnds G) fun x hx => (endpoint_charge hG hr hn hx).1
  have he := count_by_pair G (fun _ => 1)
  simp only [sum_const, smul_eq_mul, mul_one] at h he
  have hm : (∑ p ∈ marked G, (ends p ∩ markedEnds G).card) = ∑ _p ∈ marked G, 2 := by
    refine sum_congr rfl fun p hp => ?_
    have sub : ends p ⊆ markedEnds G := fun _ hx => mem_biUnion.mpr ⟨p, hp, hx⟩
    rw [inter_eq_left.mpr sub, ends_size (marked_sub hp)]
  rw [he, ← sum_sdiff (marked_sub (G := G)), hm, sum_const, smul_eq_mul] at h
  unfold extra
  omega

/-- Charge at most twice per pair. Both incidences of each twin pair
are outside the marked set, saving twelve units even if twins overlap. -/
theorem weight_count (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) :
    5 * (markedEnds G).card + 12 * (twins G).card ≤ 2 * ∑ p ∈ highPairs G, weight G p := by
  have h := sum_le_sum (s := markedEnds G) fun x hx => (endpoint_charge hG hr hn hx).2.1
  rw [sum_const, smul_eq_mul, count_by_pair] at h
  have step (p : V × V) (hp : p ∈ highPairs G) :
      (ends p ∩ markedEnds G).card * weight G p +
        (if p ∈ twins G then 12 else 0) ≤ 2 * weight G p := by
    split
    next ht =>
      rw [Finset.disjoint_iff_inter_eq_empty.mp (twin_disjoint hG hr hn ht),
        card_empty, weight, (mem_filter.mp ht).2]
    next =>
      rw [add_zero]
      exact Nat.mul_le_mul_right _ ((card_le_card inter_subset_left).trans_eq (ends_size hp))
  have ht : (highPairs G).filter (· ∈ twins G) = twins G :=
    filter_mem_eq_inter.trans (inter_eq_right.mpr (filter_subset _ _))
  have hw := sum_le_sum step
  rw [sum_add_distrib, ← sum_filter, ht, sum_const, smul_eq_mul, ← mul_sum] at hw
  omega

/-- Each endpoint of an unmarked pair that lies in the marked set
reduces the number of possible new endpoints by one. -/
theorem endpoint_count (G : SimpleGraph V) [DecidableRel G.Adj] :
    (high G).card + extra G ≤ (markedEnds G).card + 2 * (highPairs G \ marked G).card := by
  let Q := highPairs G \ marked G
  have sub : high G ⊆ markedEnds G ∪ Q.biUnion (fun p => ends p \ markedEnds G) := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := mem_biUnion.mp (endpoint_cover G hx)
    by_cases hm : x ∈ markedEnds G
    · exact mem_union_left _ hm
    have hn : p ∉ marked G := fun h => hm (mem_biUnion.mpr ⟨p, h, hxp⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨p, mem_sdiff.mpr ⟨hp, hn⟩, mem_sdiff.mpr ⟨hxp, hm⟩⟩)
  have hb : (high G).card ≤ (markedEnds G).card + ∑ p ∈ Q, (ends p \ markedEnds G).card :=
    (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have he : (∑ p ∈ Q, (ends p \ markedEnds G).card) + extra G = ∑ _p ∈ Q, 2 := by
    unfold extra
    rw [← sum_add_distrib]
    exact sum_congr rfl fun p hp =>
      (card_sdiff_add_card_inter _ _).trans (ends_size (mem_sdiff.mp hp).1)
  rw [sum_const, smul_eq_mul] at he
  change _ ≤ _ + 2 * Q.card
  omega

/-! ## Covering all forty vertices -/

/-- For a non-twin pair the opposite wing is nonempty, so independent
served roots leave at least one place unused. This includes the empty set. -/
theorem independent_room (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hne : u ≠ w) (h9 : (common G u w).card ≠ 9)
    {S : Finset V} (hs : S ⊆ served G u w) (hi : stable G S) :
    S.card + (common G u w).card ≤ 8 := by
  obtain ⟨T, ht, hle, see⟩ := independent_wing hG hr hne hs hi
  have hu := wing_size hr u w
  have hw := wing_size hr w u
  rw [common, inter_comm, ← common] at hw
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (wing G w u).card by omega)
  obtain ⟨b, hb, _⟩ := see y hy
  have := card_pos.mpr ⟨b, hb⟩
  have := card_sdiff_add_card_eq_card ht
  omega

/-- A high pair has room for six units split between weight and roots.
Save one unless it is marked or consists of twins. -/
theorem served_count (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9) :
    (∑ p ∈ highPairs G, (served G p.1 p.2 \ high G).card) + (∑ p ∈ highPairs G, weight G p) ≤
      5 * (highPairs G).card + (marked G).card + (twins G).card := by
  have step (p : V × V) (hp : p ∈ highPairs G) :
      (served G p.1 p.2 \ high G).card + weight G p ≤
        5 + (if p ∈ marked G then 1 else 0) + (if p ∈ twins G then 1 else 0) := by
    obtain ⟨hlt, h4⟩ := (mem_filter.mp hp).2
    have sub : served G p.1 p.2 \ high G ⊆ served G p.1 p.2 := sdiff_subset
    have := (card_le_card sub).trans (served_bound hG hr hlt.ne)
    have := wing_size hr p.1 p.2
    unfold weight
    split
    · omega
    next hm =>
      split
      · omega
      next ht =>
        have hi : stable G (served G p.1 p.2 \ high G) :=
          by_contra fun h => hm (mem_filter.mpr ⟨hp, h⟩)
        have h9 : (common G p.1 p.2).card ≠ 9 := fun h => ht (mem_filter.mpr ⟨hp, h⟩)
        have := independent_room hG hr hlt.ne h9 sub hi
        omega
  have hm : (highPairs G).filter (· ∈ marked G) = marked G :=
    filter_mem_eq_inter.trans (inter_eq_right.mpr marked_sub)
  have ht : (highPairs G).filter (· ∈ twins G) = twins G :=
    filter_mem_eq_inter.trans (inter_eq_right.mpr (filter_subset _ _))
  have h := sum_le_sum step
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, hm, ht] at h
  simpa only [sum_const, smul_eq_mul, mul_one, Nat.mul_comm 5] using h

theorem cover_weight (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (h8 : (highPairs G).card = 8) :
    (∑ p ∈ highPairs G, weight G p) + (marked G).card + extra G ≤
      16 + (markedEnds G).card + (twins G).card := by
  have := cover_count hG hr hn
  have := endpoint_count G
  have := served_count hG hr
  have := card_sdiff_add_card_eq_card (marked_sub (G := G))
  omega

/-- Marked pairs are distinct sorted pairs on their own endpoints. -/
private theorem marked_bound (G : SimpleGraph V) [DecidableRel G.Adj] :
    (marked G).card ≤ (markedEnds G).card.choose 2 := by
  have sub : marked G ⊆ pairs (markedEnds G) := by
    intro p hp
    have h : ends p ⊆ markedEnds G := fun _ hx => mem_biUnion.mpr ⟨p, hp, hx⟩
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨h (mem_insert_self _ _), h (mem_insert_of_mem (mem_singleton_self _))⟩,
        (mem_filter.mp (marked_sub hp)).2.1⟩
  exact (card_le_card sub).trans_eq card_product_filter_lt

/-- Only k = 2,3 could survive the linear inequalities. Neither has
enough distinct pairs for the incidence count. -/
theorem impossible_counts {k a j t W : ℕ} (hk : 2 ≤ k) (ha : a ≤ k.choose 2)
    (hw : 15 ≤ W) (hi : 3 * k ≤ 2 * a + j) (ht : 5 * k + 12 * t ≤ 2 * W)
    (hc : W + a + j ≤ 16 + k + t) : False := by
  have h : k = 2 ∨ k = 3 := by omega
  rcases h with rfl | rfl
  · change a ≤ 1 at ha
    omega
  · change a ≤ 3 at ha
    omega

/-- At eight high pairs, the outside roots of every high pair are
independent, without any hypothesis on the maximum codegree. -/
theorem stable_of_eight (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (h8 : (highPairs G).card = 8) (hp : (u, w) ∈ highPairs G) :
    stable G (served G u w \ high G) := by
  by_contra h
  have hm : (u, w) ∈ marked G := mem_filter.mpr ⟨hp, h⟩
  have sub : ends (u, w) ⊆ markedEnds G := fun _ hx => mem_biUnion.mpr ⟨_, hm, hx⟩
  obtain ⟨s, hs, t, ht, e⟩ := marked_edge hm
  exact impossible_counts ((ends_size hp).symm.le.trans (card_le_card sub)) (marked_bound G)
    (adjacent_weight hG hr hp hs ht (hn s) (hn t) e).1 (incidence_count hG hr hn)
    (weight_count hG hr hn) (cover_weight hG hr hn h8)

/-- Both union bounds are tight. The high pairs form a matching and their
independent triples partition precisely the complement of the endpoints. -/
theorem eight_saturation (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (h8 : (highPairs G).card = 8) :
    (high G).card = 16 ∧ HighMatching G ∧
    (∀ p ∈ highPairs G, (served G p.1 p.2 \ high G).card = 3) ∧
    (↑(highPairs G) : Set (V × V)).PairwiseDisjoint (fun p => served G p.1 p.2 \ high G) ∧
    ((highPairs G).biUnion fun p => served G p.1 p.2 \ high G) = univ \ high G := by
  have h := independent_cover hG hr hn (fun _ hp => stable_of_eight hG hr hn h8 hp)
  have h3 (p : V × V) (hp : p ∈ highPairs G) : (served G p.1 p.2 \ high G).card ≤ 3 := by
    by_contra! h4
    have := card_pos.mpr (show ((highPairs G).filter fun q =>
      4 ≤ (served G q.1 q.2 \ high G).card).Nonempty from ⟨p, mem_filter.mpr ⟨hp, h4⟩⟩)
    omega
  obtain ⟨hb, hm, ht, hd⟩ := saturation_of_three hG hr hn h8 h3
  refine ⟨hb, hm, ht, hd, Subset.antisymm ?_ (outside_cover hG hr hn)⟩
  intro x hx
  obtain ⟨p, _, hxp⟩ := mem_biUnion.mp hx
  exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hxp).2⟩

end AutoMath.Ramsey310EightStability
