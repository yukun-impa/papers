import AutoMath.Ramsey310EightPairs

/-!
# Eight high pairs if all regular 53/50 tests fail

Use the positive part of codegree minus three. An adjacent pair of
served roots outside the high endpoints forces weight inside any four
common neighbours and separately through each endpoint. If all served
sets outside the endpoints are independent, pairs serving four such
roots can be dropped from the endpoint cover simultaneously.
-/

open Finset SimpleGraph

namespace AutoMath.Ramsey310UncappedPairs

open Ramsey310SecondRoot Ramsey310RegularExterior Ramsey310HighPairs
open Ramsey310SixPairs Ramsey310SevenPairs Ramsey310HighDiagonals
open Ramsey310FullRoot (V stable links mem_links no_tri)
open Ramsey310PrivateMates (mates_in_wing)
open Ramsey310EightPairs (unused_neighbor mate_count ends cover_count)

variable {G : SimpleGraph V} [DecidableRel G.Adj] {u w s t x y : V}

/-- The positive part of codegree minus three. -/
def weight (G : SimpleGraph V) [DecidableRel G.Adj] (p : V × V) : ℕ :=
  (common G p.1 p.2).card - 3

/-! ## Internal pairs -/

/-- Each pair in C shares u and w outside J, leaving at most one
overlap in D plus the positive part of its codegree minus three. -/
private theorem overlap_budget (hne : u ≠ w) {C D : Finset V}
    (hc : C ⊆ common G u w) (h4 : C.card = 4) (hd : D ⊆ exterior G u ∩ exterior G w) :
    (∑ p ∈ pairs C, (D ∩ common G p.1 p.2).card) ≤
      6 + ∑ p ∈ internal G C, weight G p := by
  have step (p : V × V) (hp : p ∈ pairs C) :
      (D ∩ common G p.1 p.2).card ≤ 1 + if p ∈ highPairs G then weight G p else 0 := by
    obtain ⟨h, hlt⟩ := mem_filter.mp hp
    obtain ⟨ha, hb⟩ := mem_product.mp h
    obtain ⟨hua, hwa⟩ := mem_common.mp (hc ha)
    obtain ⟨hub, hwb⟩ := mem_common.mp (hc hb)
    have hs : {u, w} ⊆ common G p.1 p.2 :=
      insert_subset (mem_common.mpr ⟨hua.symm, hub.symm⟩)
        (singleton_subset_iff.mpr (mem_common.mpr ⟨hwa.symm, hwb.symm⟩))
    have hsub : D ∩ common G p.1 p.2 ⊆ common G p.1 p.2 \ {u, w} := by
      intro z hz
      obtain ⟨hj, hz⟩ := mem_inter.mp hz
      obtain ⟨hu, hw⟩ := mem_inter.mp (hd hj)
      exact mem_sdiff.mpr ⟨hz, by
        simp [((mem_exterior G).mp hu).1, ((mem_exterior G).mp hw).1]⟩
    refine (card_le_card hsub).trans ?_
    rw [card_sdiff_of_subset hs, card_pair_eq_two_iff.mpr hne]
    simp only [highPairs, mem_filter, mem_univ, true_and, hlt, weight]
    split <;> omega
  have hi : (pairs C).filter (· ∈ highPairs G) = internal G C := by
    ext
    simp [internal]
  have h6 : (pairs C).card = 6 := by rw [pairs, card_product_filter_lt, h4]; rfl
  have := sum_le_sum step
  rwa [sum_add_distrib, sum_const, smul_eq_mul, mul_one, h6, ← sum_filter, hi] at this

/-- Use the adjacent-root count on an arbitrary common four-set.
Deleting both roots from J leaves all 24 mixed incidences and at most
twelve edges from the two roots into the remaining exterior. -/
theorem adjacent_internal_weight (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hne : u ≠ w) (hs : s ∈ served G u w \ high G) (ht : t ∈ served G u w \ high G)
    (hns : ¬ GoodRoot G s) (hnt : ¬ GoodRoot G t) (e : G.Adj s t)
    {C : Finset V} (hc : C ⊆ common G u w) (h4 : C.card = 4) :
    6 ≤ ∑ p ∈ internal G C, weight G p := by
  let J := exterior G u ∩ exterior G w
  let S : Finset V := {s, t}
  let D := J \ S
  have roots (z : V) (hz : z ∈ S) : z ∈ served G u w ∧ z ∉ high G ∧ ¬ GoodRoot G z := by
    rcases mem_insert.mp hz with rfl | h
    · exact ⟨(mem_sdiff.mp hs).1, (mem_sdiff.mp hs).2, hns⟩
    rw [mem_singleton.mp h]
    exact ⟨(mem_sdiff.mp ht).1, (mem_sdiff.mp ht).2, hnt⟩
  have h2 : S.card = 2 := card_pair_eq_two_iff.mpr e.ne
  have h24 : (∑ z ∈ S, ∑ c ∈ C, (D ∩ common G z c).card) = 24 := by
    calc
      _ = ∑ _z ∈ S, ∑ _c ∈ C, 3 := by
        refine sum_congr rfl fun z hz => sum_congr rfl fun c h => ?_
        obtain ⟨hsv, hz', hn⟩ := roots z hz
        obtain ⟨h3, hsub⟩ := served_three hG hr hne hsv hz' hn (hc h)
        have hd : common G z c ⊆ D := by
          intro a ha
          refine mem_sdiff.mpr ⟨hsub ha, fun k => ?_⟩
          have hm := (served_location hG hr hne (roots a k).1).2
          exact eq_empty_iff_forall_notMem.mp hm c
            (mem_links.mpr ⟨(mem_common.mp ha).2.symm, hc h⟩)
        rw [inter_eq_right.mpr hd, h3]
      _ = 24 := by rw [sum_const, sum_const, h4, h2]; rfl
  have h12 : (∑ z ∈ S, (links G D z).card) ≤ 12 := by
    have step (z : V) (hz : z ∈ S) : (links G D z).card ≤ 6 := by
      have hex : ∃ a ∈ S, G.Adj z a := by
        rcases mem_insert.mp hz with rfl | h
        · exact ⟨t, mem_insert_of_mem (mem_singleton_self _), e⟩
        rw [mem_singleton.mp h]
        exact ⟨s, mem_insert_self _ _, e.symm⟩
      obtain ⟨a, ha, hza⟩ := hex
      have ha' : a ∈ links G J z :=
        mem_links.mpr ⟨hza, (served_location hG hr hne (roots a ha).1).1⟩
      have hsub : links G D z ⊆ (links G J z).erase a := by
        intro b hb
        obtain ⟨hzb, hb⟩ := mem_links.mp hb
        obtain ⟨hj, hn⟩ := mem_sdiff.mp hb
        exact mem_erase.mpr ⟨fun h => hn (h.symm ▸ ha), mem_links.mpr ⟨hzb, hj⟩⟩
      have h7 : (links G J z).card = 7 := served_seven hG hr hne (roots z hz).1
      exact (card_le_card hsub).trans (by rw [card_erase_of_mem ha', h7])
    exact (sum_le_sum step).trans_eq (by rw [sum_const, h2]; rfl)
  have h0 : (∑ p ∈ pairs S, (D ∩ common G p.1 p.2).card) = 0 := by
    refine sum_eq_zero fun p hp => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
    intro z hz
    obtain ⟨h, hlt⟩ := mem_filter.mp hp
    obtain ⟨ha, hb⟩ := mem_product.mp h
    obtain ⟨haz, hbz⟩ := mem_common.mp (mem_inter.mp hz).2
    have hadj : G.Adj p.1 p.2 := by
      simp only [S, mem_insert, mem_singleton] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at hlt ⊢
      · exact (lt_irrefl _ hlt).elim
      · exact e
      · exact e.symm
      · exact (lt_irrefl _ hlt).elim
    exact no_tri hG hadj haz hbz
  have hi := mixed_incidences G D C S
  rw [h24, h0] at hi
  have := overlap_budget hne hc h4 (show D ⊆ J from sdiff_subset)
  omega

/-! ## Weights through the endpoints -/

/-- Count cross edges from the r-wing, reversing the sum in cross_sum. -/
private theorem reverse_cross (hG : IsRamsey310 G) (r x : V) :
    cross G r x = ∑ b ∈ wing G r x, (common G x b).card := by
  rw [cross, card_filter, sum_product]
  refine sum_congr rfl fun b hb => ?_
  change (∑ a ∈ wing G x r, if G.Adj b a then 1 else 0) = _
  rw [← card_filter]
  apply congrArg Finset.card
  ext a
  rw [mem_filter]
  exact ⟨fun h => mem_common.mpr ⟨(mem_wing.mp h.1).1, h.2⟩,
    fun h => ⟨mates_in_wing hG hb h, (mem_common.mp h).2⟩⟩

/-- At a failed root s outside the high endpoints, the codegrees with
x across the eight places in the s-wing have mean three. -/
theorem wing_sum (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hs : s ∉ high G) (hn : ¬ GoodRoot G s) (he : s ∈ exterior G x)
    (h1 : (common G x s).card = 1) :
    (wing G s x).card = 8 ∧ (∑ b ∈ wing G s x, (common G x b).card) = 24 := by
  obtain ⟨hne, hna⟩ := (mem_exterior G).mp he
  let a : exterior G s := ⟨x, (mem_exterior G).mpr ⟨hne.symm, fun e => hna e.symm⟩⟩
  have hc : (common G s x).card = 1 := by rw [common, inter_comm]; exact h1
  have h8 : (core G s).degree a = 8 := by
    have h := degree_add_codegree hr s a
    change _ + (common G s x).card = 9 at h
    omega
  have h6 (b : exterior G s) : 6 ≤ (core G s).degree b := by
    have := cap hs ((mem_exterior G).mp b.property).1.symm
    have := degree_add_codegree hr s b
    omega
  have h51 := (Ramsey310CappedCover.eight_neighbors (core G s)
    (core_triangleFree G hG.1 s) (first_core_edges hG hr s) h6 (missed_ceilings hG hr hn).2
    a (mem_filter.mpr ⟨mem_univ _, h8⟩)).2
  rw [exterior_edges hG hr] at h51
  change 18 + 9 * (common G s x).card + cross G s x = 51 at h51
  rw [reverse_cross hG] at h51
  have := wing_size hr s x
  omega

private def sortedPair (x y : V) : V × V := if x < y then (x, y) else (y, x)

private theorem sorted_inj (x : V) : Function.Injective (sortedPair x) := by
  intro a b h
  unfold sortedPair at h
  split at h <;> split at h <;> simp only [Prod.mk.injEq] at h <;> grind

private theorem sorted_ends (x y : V) : ends (sortedPair x y) = {x, y} := by
  unfold sortedPair
  split
  · rfl
  · exact Finset.pair_comm y x

private theorem sorted_card (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    (common G (sortedPair x y).1 (sortedPair x y).2).card = (common G x y).card := by
  unfold sortedPair
  split
  · rfl
  · exact congrArg card (inter_comm _ _)

private theorem sorted_high (hne : x ≠ y) (hc : 4 ≤ (common G x y).card) :
    sortedPair x y ∈ highPairs G := by
  refine mem_filter.mpr ⟨mem_univ _, ?_, (sorted_card G x y).symm ▸ hc⟩
  unfold sortedPair
  split
  · assumption
  · exact lt_of_le_of_ne (le_of_not_gt (by assumption)) hne.symm

/-- Only high pairs have positive weight. -/
private def charges (G : SimpleGraph V) [DecidableRel G.Adj] (s x : V) :=
  ((wing G s x).filter fun b => 4 ≤ (common G x b).card).image (sortedPair x)

/-- One of the eight entries is only one, so the entries above three
have total excess at least two. Sorting loses no weight. -/
private theorem wing_charge (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hs : s ∉ high G) (hn : ¬ GoodRoot G s) (he : s ∈ exterior G x)
    (h1 : (common G x s).card = 1) (ht : t ∈ wing G s x)
    (h2 : (common G x t).card = 1) :
    2 ≤ ∑ p ∈ charges G s x, weight G p := by
  obtain ⟨h8, h24⟩ := wing_sum hG hr hs hn he h1
  have step (b : V) (_ : b ∈ wing G s x) :
      (common G x b).card + (if b = t then 2 else 0) ≤
        3 + if 4 ≤ (common G x b).card then weight G (sortedPair x b) else 0 := by
    rw [weight, sorted_card]
    split
    · subst b
      simp [h2]
    · split <;> omega
  have h := sum_le_sum step
  rw [sum_add_distrib, h24, sum_ite_eq', ite_eq_left ht, sum_add_distrib, sum_const, h8,
    smul_eq_mul] at h
  rw [charges, sum_image (sorted_inj x).injOn, sum_filter]
  omega

/-- The star at x omitting all pairs through y. -/
def otherPairs (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :=
  (highPairs G).filter fun p => x ∈ ends p ∧ y ∉ ends p

private theorem charge_sub (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hne : x ≠ y) (hs : s ∈ served G x y) : charges G s x ⊆ otherPairs G x y := by
  obtain ⟨hx, hy⟩ := mem_inter.mp (served_location hG hr hne hs).1
  have hn (b : V) (hb : b ∈ wing G s x) (a : V) (ha : s ∈ exterior G a) : a ≠ b := by
    rintro rfl
    exact ((mem_exterior G).mp ha).2 (mem_wing.mp hb).1.symm
  intro p hp
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hp
  obtain ⟨hb, hc⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨sorted_high (hn b hb x hx) hc, by
    simp [sorted_ends, hne.symm, hn b hb y hy]⟩

/-- For fixed x, triangle freedom separates the two charged sets.
The star omits y by served_location, so the opposite star is disjoint. -/
theorem other_charges (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hne : x ≠ y) (hs : s ∈ served G x y \ high G) (ht : t ∈ served G x y \ high G)
    (hns : ¬ GoodRoot G s) (hnt : ¬ GoodRoot G t) (e : G.Adj s t) :
    2 ≤ (otherPairs G x y).card ∧ 4 ≤ ∑ p ∈ otherPairs G x y, weight G p := by
  obtain ⟨hs, hso⟩ := mem_sdiff.mp hs
  obtain ⟨ht, hto⟩ := mem_sdiff.mp ht
  have hse := (mem_inter.mp (served_location hG hr hne hs).1).1
  have hte := (mem_inter.mp (served_location hG hr hne ht).1).1
  have h1 : (common G x s).card = 1 := (mem_filter.mp (mem_inter.mp hs).1).2
  have h2 : (common G x t).card = 1 := (mem_filter.mp (mem_inter.mp ht).1).2
  have hd : Disjoint (charges G s x) (charges G t x) := by
    refine Finset.disjoint_left.mpr fun p hp hq => ?_
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
    obtain ⟨b, hb, h⟩ := mem_image.mp hq
    have := sorted_inj x h
    subst b
    exact no_tri hG e (mem_wing.mp (mem_filter.mp ha).1).1 (mem_wing.mp (mem_filter.mp hb).1).1
  have hs2 := wing_charge hG hr hso hns hse h1 (mem_wing.mpr ⟨e, ((mem_exterior G).mp hte).2⟩) h2
  have ht2 := wing_charge hG hr hto hnt hte h2 (mem_wing.mpr ⟨e.symm, ((mem_exterior G).mp hse).2⟩) h1
  have sub := union_subset (charge_sub hG hr hne hs) (charge_sub hG hr hne ht)
  constructor
  · have pos (Q : Finset (V × V)) (h : 2 ≤ ∑ p ∈ Q, weight G p) : 0 < Q.card := by
      by_contra! hn
      rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hn), sum_empty] at h
      omega
    refine le_trans ?_ (card_le_card sub)
    rw [card_union_of_disjoint hd]
    exact Nat.add_le_add (pos _ hs2) (pos _ ht2)
  · refine le_trans ?_ (sum_le_sum_of_subset (f := weight G) sub)
    rw [sum_union hd]
    exact Nat.add_le_add hs2 ht2

/-! ## Endpoint cover and the adjacent case -/

/-- Each pair left in Q covers at most two high endpoints. To delete
pairs from the cover, find both of their endpoints again in Q. -/
private theorem subcover_bound {Q : Finset (V × V)} (hq : Q ⊆ highPairs G)
    (h : ∀ p ∈ highPairs G, p ∉ Q → ends p ⊆ Q.biUnion ends) :
    (high G).card ≤ 2 * Q.card := by
  have hsub : high G ⊆ Q.biUnion ends := by
    intro a ha
    obtain ⟨b, hne, hc⟩ := (mem_filter.mp ha).2
    have ham : a ∈ ends (sortedPair a b) := by simp [sorted_ends]
    by_cases hp : sortedPair a b ∈ Q
    · exact mem_biUnion.mpr ⟨_, hp, ham⟩
    exact h _ (sorted_high hne hc) hp ham
  calc
    _ ≤ ∑ p ∈ Q, (ends p).card := (card_le_card hsub).trans card_biUnion_le
    _ = ∑ _p ∈ Q, 2 := sum_congr rfl fun _ hp =>
      card_pair_eq_two_iff.mpr (mem_filter.mp (hq hp)).2.1.ne
    _ = _ := by rw [sum_const, smul_eq_mul, Nat.mul_comm]

private theorem other_covers {Q : Finset (V × V)} (hsub : otherPairs G x y ⊆ Q)
    (h : 4 ≤ ∑ p ∈ otherPairs G x y, weight G p) : x ∈ Q.biUnion ends := by
  obtain ⟨p, hp, _⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ p ∈ otherPairs G x y, weight G p) ≠ 0
    by omega)
  exact mem_biUnion.mpr ⟨p, hsub hp, (mem_filter.mp hp).2.1⟩

/-- The internal pairs avoid both endpoints. Each star excludes the
other endpoint and hence excludes the serving pair. -/
private theorem combine_weights (hp : (u, w) ∈ highPairs G) {C : Finset V}
    (hc : C ⊆ common G u w) (hi : 6 ≤ ∑ p ∈ internal G C, weight G p)
    (hu : 4 ≤ ∑ p ∈ otherPairs G u w, weight G p)
    (hw : 4 ≤ ∑ p ∈ otherPairs G w u, weight G p) :
    15 ≤ (∑ p ∈ highPairs G, weight G p) ∧ (high G).card ≤ 2 * ((highPairs G).card - 1) := by
  let Q := (highPairs G).erase (u, w)
  have hsu : otherPairs G u w ⊆ Q := by
    intro p h
    obtain ⟨hh, _, hn⟩ := mem_filter.mp h
    exact mem_erase.mpr ⟨by rintro rfl; exact hn (mem_insert_of_mem (mem_singleton_self _)), hh⟩
  have hsw : otherPairs G w u ⊆ Q := by
    intro p h
    obtain ⟨hh, _, hn⟩ := mem_filter.mp h
    exact mem_erase.mpr ⟨by rintro rfl; exact hn (mem_insert_self _ _), hh⟩
  have avoids {p : V × V} (h : p ∈ internal G C) : u ∉ ends p ∧ w ∉ ends p := by
    obtain ⟨ha, hb⟩ := mem_product.mp (mem_filter.mp (mem_inter.mp h).1).1
    obtain ⟨hua, hwa⟩ := mem_common.mp (hc ha)
    obtain ⟨hub, hwb⟩ := mem_common.mp (hc hb)
    simp [ends, hua.ne, hub.ne, hwa.ne, hwb.ne]
  have hsi : internal G C ⊆ Q := by
    intro p h
    exact mem_erase.mpr ⟨by rintro rfl; exact (avoids h).1 (mem_insert_self _ _),
      (mem_inter.mp h).2⟩
  have hd : Disjoint (otherPairs G u w) (otherPairs G w u) :=
    Finset.disjoint_left.mpr fun _ h k => (mem_filter.mp h).2.2 (mem_filter.mp k).2.1
  have hd' : Disjoint (internal G C) (otherPairs G u w ∪ otherPairs G w u) := by
    refine Finset.disjoint_left.mpr fun p h k => ?_
    rcases mem_union.mp k with k | k
    · exact (avoids h).1 (mem_filter.mp k).2.1
    · exact (avoids h).2 (mem_filter.mp k).2.1
  constructor
  · have h := sum_le_sum_of_subset (f := weight G) (union_subset hsi (union_subset hsu hsw))
    rw [sum_union hd', sum_union hd] at h
    have h1 : 1 ≤ weight G (u, w) := by
      have := (mem_filter.mp hp).2.2
      unfold weight
      omega
    rw [← add_sum_erase _ (weight G) hp]
    unfold Q at h
    omega
  · rw [← card_erase_of_mem hp]
    apply subcover_bound (show Q ⊆ highPairs G from erase_subset _ _)
    intro p h hn
    have he : p = (u, w) := by_contra fun hne => hn (mem_erase.mpr ⟨hne, h⟩)
    subst p
    exact insert_subset (other_covers hsu hu) (singleton_subset_iff.mpr (other_covers hsw hw))

/-- Any edge among the served outside roots forces fifteen units of
weight, while both endpoints are covered without the serving pair. -/
theorem adjacent_weight (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hp : (u, w) ∈ highPairs G) (hs : s ∈ served G u w \ high G)
    (ht : t ∈ served G u w \ high G) (hns : ¬ GoodRoot G s) (hnt : ¬ GoodRoot G t)
    (e : G.Adj s t) :
    15 ≤ (∑ p ∈ highPairs G, weight G p) ∧ (high G).card ≤ 2 * ((highPairs G).card - 1) := by
  obtain ⟨hlt, h⟩ := (mem_filter.mp hp).2
  obtain ⟨C, hc, h4⟩ := exists_subset_card_eq h
  have swap : served G u w = served G w u := inter_comm _ _
  refine combine_weights hp hc (adjacent_internal_weight hG hr hlt.ne hs ht hns hnt e hc h4)
    (other_charges hG hr hlt.ne hs ht hns hnt e).2 ?_
  rw [swap] at hs ht
  exact (other_charges hG hr hlt.ne.symm hs ht hns hnt e).2

/-- With seven pairs, weight fifteen means eight units above codegree
four. The incidence bound would require at least thirteen endpoints. -/
theorem stable_of_seven (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (h7 : (highPairs G).card = 7) (hp : (u, w) ∈ highPairs G) :
    stable G (served G u w \ high G) := by
  intro s hs t ht e
  obtain ⟨hw, hb⟩ := adjacent_weight hG hr hp hs ht (hn s) (hn t) e
  have he : (∑ p ∈ highPairs G, weight G p) =
      ∑ p ∈ highPairs G, (1 + ((common G p.1 p.2).card - 4)) := by
    refine sum_congr rfl fun p h => ?_
    have := (mem_filter.mp h).2.2
    unfold weight
    omega
  rw [he, sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hw
  have := Ramsey310SixPairs.incidence_bound hG hr hn
  omega

/-! ## Independent outside roots -/

/-- Each common neighbour of a served root with u misses w. -/
theorem served_mates (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hne : u ≠ w) (hx : x ∈ served G u w) : common G u x ⊆ wing G u w := by
  intro a ha
  obtain ⟨hua, hxa⟩ := mem_common.mp ha
  refine mem_wing.mpr ⟨hua, fun hwa => ?_⟩
  exact eq_empty_iff_forall_notMem.mp (served_location hG hr hne hx).2 a
    (mem_links.mpr ⟨hxa, mem_common.mpr ⟨hua, hwa⟩⟩)

/-- Mates of independent served roots occupy at least as many places
in the first wing. Every opposite place sees an unused one. -/
theorem independent_wing (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hne : u ≠ w) {S : Finset V} (hs : S ⊆ served G u w) (hi : stable G S) :
    ∃ T ⊆ wing G u w, S.card ≤ T.card ∧
      ∀ y ∈ wing G w u, ∃ b ∈ wing G u w \ T, G.Adj b y := by
  let T := S.biUnion (common G u)
  have hp : S ⊆ partners G univ u := hs.trans inter_subset_left
  have ht : T ⊆ wing G u w := by
    intro a ha
    obtain ⟨s, h, ha⟩ := mem_biUnion.mp ha
    exact served_mates hG hr hne (hs h) ha
  have hle : S.card ≤ T.card := (mate_count hG hr hp).ge
  have see (y : V) (hy : y ∈ wing G w u) : ∃ b ∈ wing G u w \ T, G.Adj b y := by
    obtain ⟨hwy, huy⟩ := mem_wing.mp hy
    have hyn : y ∉ S := fun h =>
      ((mem_exterior G).mp (mem_inter.mp (served_location hG hr hne (hs h)).1).2).2 hwy
    obtain ⟨b, hb, hbt⟩ := unused_neighbor hG hr hp hi hyn huy
    exact ⟨b, mem_sdiff.mpr ⟨mates_in_wing hG hy hb, hbt⟩, (mem_common.mp hb).2.symm⟩
  exact ⟨T, ht, hle, see⟩

/-- Four independent served roots fill at least four places in the
u-wing. Every point of the opposite wing sees an unused place, forcing
a five-point wing with just one place left. This place gives w another
partner of codegree at least five. Swap the endpoints for u. -/
theorem independent_four (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hne : u ≠ w) (hc : 4 ≤ (common G u w).card)
    {S : Finset V} (hs : S ⊆ served G u w) (hi : stable G S) (hS : 4 ≤ S.card) :
    (common G u w).card = 4 ∧ S.card = 4 ∧ ∃ a, w ≠ a ∧ 5 ≤ (common G w a).card := by
  obtain ⟨T, ht, hle, see⟩ := independent_wing hG hr hne hs hi
  have hu := wing_size hr u w
  have hw := wing_size hr w u
  rw [common, inter_comm, ← common] at hw
  have hsum := card_sdiff_add_card_eq_card ht
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (wing G w u).card by omega)
  obtain ⟨a, ha, _⟩ := see y hy
  have hpos := card_pos.mpr ⟨a, ha⟩
  have hone : (wing G u w \ T).card = 1 := by omega
  have haw : w ≠ a := by
    have hua := (mem_wing.mp (mem_sdiff.mp ha).1).1
    obtain ⟨c, h⟩ := card_pos.mp (show 0 < (common G u w).card by omega)
    exact fun e => no_tri hG (e.symm ▸ hua : G.Adj u w) (mem_common.mp h).1 (mem_common.mp h).2
  have hall : wing G w u ⊆ common G w a := by
    intro z hz
    obtain ⟨b, hb, hbz⟩ := see z hz
    have he := card_le_one_iff.mp hone.le hb ha
    subst b
    exact mem_common.mpr ⟨(mem_wing.mp hz).1, hbz⟩
  exact ⟨by omega, by omega, a, haw, le_trans (by omega) (card_le_card hall)⟩

private def servedOutside (G : SimpleGraph V) [DecidableRel G.Adj] (p : V × V) :=
  served G p.1 p.2 \ high G

/-- A pair serving four independent outside roots has codegree four.
Both endpoints are covered by pairs that cannot themselves have four
independent outside roots. -/
private theorem replace_pair (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    {p : V × V} (hp : p ∈ highPairs G) (hi : stable G (servedOutside G p))
    (h4 : 4 ≤ (servedOutside G p).card) :
    (common G p.1 p.2).card = 4 ∧ (servedOutside G p).card = 4 ∧
      ∀ x ∈ ends p, ∃ a, x ≠ a ∧ 5 ≤ (common G x a).card := by
  obtain ⟨hlt, hc⟩ := (mem_filter.mp hp).2
  have hs : servedOutside G p ⊆ served G p.1 p.2 := sdiff_subset
  obtain ⟨he, hs4, hw⟩ := independent_four hG hr hlt.ne hc hs hi h4
  refine ⟨he, hs4, fun x hx => ?_⟩
  rcases mem_insert.mp hx with rfl | h
  · rw [common, inter_comm, ← common] at hc
    have hswap : served G p.1 p.2 = served G p.2 p.1 := inter_comm _ _
    rw [hswap] at hs
    exact (independent_four hG hr hlt.ne.symm hc hs hi h4).2.2
  rw [mem_singleton.mp h]
  exact hw

/-- Delete all k pairs serving at least four outside roots. They
contribute exactly four each, while the remaining pairs contribute
at most three each and cover all high endpoints. -/
theorem independent_cover (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v)
    (hi : ∀ p ∈ highPairs G, stable G (served G p.1 p.2 \ high G)) :
    40 + ((highPairs G).filter fun p => 4 ≤ (served G p.1 p.2 \ high G).card).card ≤
      5 * (highPairs G).card := by
  let K := (highPairs G).filter fun p => 4 ≤ (servedOutside G p).card
  let Q := highPairs G \ K
  have hk : K ⊆ highPairs G := filter_subset _ _
  have hsplit : Q.card + K.card = (highPairs G).card := card_sdiff_add_card_eq_card hk
  have rep (p : V × V) (hp : p ∈ K) :=
    replace_pair hG hr (hk hp) (hi p (hk hp)) (mem_filter.mp hp).2
  have hb : (high G).card ≤ 2 * Q.card := by
    apply subcover_bound (show Q ⊆ highPairs G from sdiff_subset)
    intro p hp h x hx
    have hpk : p ∈ K := by_contra fun H => h (mem_sdiff.mpr ⟨hp, H⟩)
    obtain ⟨a, hne, h5⟩ := (rep p hpk).2.2 x hx
    refine mem_biUnion.mpr ⟨sortedPair x a, mem_sdiff.mpr
      ⟨sorted_high hne (by omega), ?_⟩, by simp [sorted_ends]⟩
    intro ha
    have he := (rep _ ha).1
    rw [sorted_card] at he
    omega
  let f (p : V × V) := (servedOutside G p).card
  have hlarge : (∑ p ∈ K, f p) = ∑ _p ∈ K, 4 :=
    sum_congr rfl fun p hp => (rep p hp).2.1
  have hsmall : (∑ p ∈ Q, f p) ≤ ∑ _p ∈ Q, 3 := by
    refine sum_le_sum fun p hp => ?_
    obtain ⟨h, hn'⟩ := mem_sdiff.mp hp
    exact Nat.le_of_lt_succ (lt_of_not_ge fun h4 => hn' (mem_filter.mpr ⟨h, h4⟩))
  rw [sum_const, smul_eq_mul] at hlarge hsmall
  have ht : 40 ≤ (high G).card + ∑ p ∈ highPairs G, f p := cover_count hG hr hn
  rw [← sum_sdiff hk] at ht
  change 40 ≤ (high G).card + ((∑ p ∈ Q, f p) + ∑ p ∈ K, f p) at ht
  change 40 + K.card ≤ _
  omega

/-- Without any codegree cap or census hypothesis, failure of every
regular 53/50 test forces at least eight unordered high pairs. -/
theorem eight_pairs (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) : 8 ≤ (highPairs G).card := by
  have h := seven_pairs hG hr hn
  by_contra! hlt
  have h7 : (highPairs G).card = 7 := by omega
  have := independent_cover hG hr hn fun _ hp => stable_of_seven hG hr hn h7 hp
  omega

end AutoMath.Ramsey310UncappedPairs
