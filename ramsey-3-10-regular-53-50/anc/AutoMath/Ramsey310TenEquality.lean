import AutoMath.Ramsey310TenPairs

/-!
# Equality at ten high pairs in the regular 53/50 covering

At equality every high endpoint uses its entire capacity. A degree-two
endpoint would serve two independent triples. The opposite endpoints
would again have degree two, and the two large common neighbourhoods
there force the mates to be nonadjacent. This bounds each unused row
by three, too little to cover the opposite wing. The ten pairs therefore
form a matching and partition the outside roots into pairs.
-/

open Finset SimpleGraph

namespace AutoMath.Ramsey310TenEquality

open Ramsey310SecondRoot Ramsey310RegularExterior Ramsey310HighPairs Ramsey310SixPairs
open Ramsey310TenPairs
open Ramsey310FullRoot (V stable links mem_links no_tri)
open Ramsey310PrivateMates (mates_in_wing)
open Ramsey310SevenPairs (served_location)
open Ramsey310EightPairs (HighMatching ends endpoint_cover outside_cover tight_union)
open Ramsey310UncappedPairs (independent_four served_mates)
open Ramsey310PartnerRows (five_of_stable unused_cover)

variable {G : SimpleGraph V} [DecidableRel G.Adj] {u w : V}

private theorem high_of_mate (hw : w ∈ highMates G u) : u ∈ high G :=
  mem_filter.mpr ⟨mem_univ _, w, mem_highMates.mp hw⟩

private theorem reverse_mate (hw : w ∈ highMates G u) : u ∈ highMates G w := by
  obtain ⟨hne, h4⟩ := mem_highMates.mp hw
  refine mem_highMates.mpr ⟨hne.symm, ?_⟩
  rw [common, inter_comm]
  exact h4

private theorem root_partners (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    outsideRoots G u ⊆ partners G univ u := by
  intro s hs
  obtain ⟨_, _, h⟩ := mem_biUnion.mp hs
  exact (mem_inter.mp (mem_sdiff.mp h).1).1

/-- Both inequalities in the doubled cover are tight at ten. In
particular no individual endpoint can have slack. -/
theorem endpoint_tight (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (h10 : (highPairs G).card = 10) :
    ∀ u ∈ high G, (outsideRoots G u).card + 2 = 4 * (highMates G u).card := by
  apply (sum_eq_sum_iff_of_le (endpoint_capacity hG hr hn)).mp
  refine le_antisymm (sum_le_sum (endpoint_capacity hG hr hn)) ?_
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, sum_degrees]
  have := double_cover hG hr hn
  have part := card_sdiff_add_card_eq_card (subset_univ (high G))
  rw [card_univ, Fintype.card_fin] at part
  omega

private theorem degree_le_two (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (ht : (outsideRoots G u).card + 2 = 4 * (highMates G u).card) :
    (highMates G u).card ≤ 2 := by
  have := (card_le_card (root_partners G u)).trans (partner_bound hG hr univ u)
  omega

/-- A six-root union at degree two forces both incident codegrees
to be at least five and both served sets to be full triples. -/
theorem two_triples (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (hd : (highMates G u).card = 2)
    (h6 : (outsideRoots G u).card = 6) :
    ∀ w ∈ highMates G u, 5 ≤ (common G u w).card ∧ (served G u w \ high G).card = 3 := by
  have hi : ¬ stable G (outsideRoots G u) := by
    intro hi
    have := five_of_stable hG hr (root_partners G u) hi
    omega
  unfold stable at hi
  push Not at hi
  obtain ⟨s, hs, t, ht, e⟩ := hi
  obtain ⟨w, hw, hsw⟩ := mem_biUnion.mp hs
  obtain ⟨z, hz, htz⟩ := mem_biUnion.mp ht
  have hwz : w ≠ z := by
    rintro rfl
    exact served_stable hG hr hn hd.le hw s hsw t htz e
  have he : highMates G u = {w, z} := by
    refine (eq_of_subset_of_card_le (insert_subset hw (singleton_subset_iff.mpr hz)) ?_).symm
    rw [hd, card_pair_eq_two_iff.mpr hwz]
  have five (a : V) (ha : a ∈ highMates G u) : 5 ≤ (common G u a).card := by
    rw [he, mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact (cross_five hG hr (hn t) (he.trans (Finset.pair_comm _ _)) htz
        (root_partners G u hs) e.symm).2
    exact (cross_five hG hr (hn s) he hsw (root_partners G u ht) e).2
  have three (a : V) (ha : a ∈ highMates G u) : (served G u a \ high G).card ≤ 3 := by
    by_contra! h
    obtain ⟨hne, h4⟩ := mem_highMates.mp ha
    have hc := (independent_four hG hr hne h4 sdiff_subset
      (served_stable hG hr hn hd.le ha) h).1
    have := five a ha
    omega
  have lower : (highMates G u).card * 3 ≤ (outsideRoots G u).card := by omega
  have full := tight_union three lower
  exact fun a ha => ⟨five a ha, full.1 a ha⟩

/-- When both common neighbourhoods have size at least five, they
meet inside the nine neighbours of w. The two mates cannot be adjacent. -/
private theorem mates_nonadjacent (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    {a : V} (hu : 5 ≤ (common G w u).card) (ha : 5 ≤ (common G w a).card) :
    ¬ G.Adj u a := by
  have hover : ¬ Disjoint (common G w u) (common G w a) := by
    intro hd
    have sub : common G w u ∪ common G w a ⊆ G.neighborFinset w :=
      union_subset inter_subset_left inter_subset_left
    have := card_le_card sub
    rw [card_union_of_disjoint hd, card_neighborFinset_eq_degree, hr w] at this
    omega
  obtain ⟨b, hub, hab⟩ := not_disjoint_iff.mp hover
  exact fun e => no_tri hG e (mem_common.mp hub).2 (mem_common.mp hab).2

/-- The triple counts also at w, so w has degree two. Apply the
six-root conclusion again there to exclude every high mate from N(u). -/
theorem wing_cap (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (h10 : (highPairs G).card = 10)
    (hw : w ∈ highMates G u) (h3 : (served G u w \ high G).card = 3) :
    ∀ a ∈ wing G u w, (common G w a).card ≤ 3 := by
  have hu := reverse_mate hw
  have sub : served G u w \ high G ⊆ outsideRoots G w := by
    rw [show served G u w = served G w u from inter_comm _ _]
    exact fun _ hs => mem_biUnion.mpr ⟨u, hu, hs⟩
  have ht := endpoint_tight hG hr hn h10 w (high_of_mate hu)
  have hd : (highMates G w).card = 2 := by
    have := degree_le_two hG hr ht
    have := card_le_card sub
    omega
  have hall := two_triples hG hr hn hd (by omega)
  intro a ha
  have hua := (mem_wing.mp ha).1
  have hwa : w ≠ a := by
    obtain ⟨b, hb⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 5) (hall u hu).1)
    rintro rfl
    exact no_tri hG hua (mem_common.mp hb).2 (mem_common.mp hb).1
  by_contra! h4
  have ham := mem_highMates.mpr ⟨hwa, h4⟩
  exact mates_nonadjacent hG hr (hall u hu).1 (hall a ham).1 hua

/-- Three mates occupy three places of a wing of size b. The unused
places, each covering at most three points, must cover all b opposite
points. For 3 ≤ b ≤ 4 the inequality b ≤ 3(b−3) is impossible. -/
private theorem triple_impossible (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hne : u ≠ w) (h5 : 5 ≤ (common G u w).card)
    {S : Finset V} (hs : S ⊆ served G u w) (hi : stable G S) (h3 : S.card = 3)
    (hc : ∀ a ∈ wing G u w, (common G w a).card ≤ 3) : False := by
  have hd : Disjoint (wing G w u) S := Finset.disjoint_left.mpr fun x hx h =>
    ((mem_exterior G).mp (mem_inter.mp (served_location hG hr hne (hs h)).1).2).2
      (mem_wing.mp hx).1
  have rows (a : V) (ha : a ∈ wing G u w) : (links G (wing G w u) a).card ≤ 3 := by
    have sub : links G (wing G w u) a ⊆ common G w a := by
      intro z hz
      obtain ⟨haz, hwz⟩ := mem_links.mp hz
      exact mem_common.mpr ⟨(mem_wing.mp hwz).1, haz⟩
    exact (card_le_card sub).trans (hc a ha)
  have he := unused_cover hG hr (hs.trans inter_subset_left) hi
    (fun _ h => served_mates hG hr hne (hs h))
    (fun _ hy => ⟨(mem_wing.mp hy).2, mates_in_wing hG hy⟩) rows
  rw [sdiff_eq_self_of_disjoint hd, h3] at he
  have hu := wing_size hr u w
  have hw := wing_size hr w u
  rw [common, inter_comm, ← common] at hw
  have := (card_le_card hs).trans (served_bound hG hr hne)
  omega

/-- Every high endpoint has exactly one incident high pair. -/
theorem degree_one (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (h10 : (highPairs G).card = 10) (u : V) (hu : u ∈ high G) :
    (highMates G u).card = 1 := by
  have ht := endpoint_tight hG hr hn h10 u hu
  have := degree_le_two hG hr ht
  by_contra h
  have hd : (highMates G u).card = 2 := by omega
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (highMates G u).card by omega)
  obtain ⟨h5, h3⟩ := two_triples hG hr hn hd (by omega) w hw
  exact triple_impossible hG hr (mem_highMates.mp hw).1 h5 sdiff_subset
    (served_stable hG hr hn hd.le hw) h3 (wing_cap hG hr hn h10 hw h3)

/-- In either order a high pair serves exactly two outside roots,
and they are nonadjacent. -/
theorem served_two (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (h10 : (highPairs G).card = 10)
    (hw : w ∈ highMates G u) :
    (served G u w \ high G).card = 2 ∧ stable G (served G u w \ high G) := by
  have hu := high_of_mate hw
  have hd := degree_one hG hr hn h10 u hu
  have he : highMates G u = {w} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr hw) (by simp [hd])).symm
  have ht := endpoint_tight hG hr hn h10 u hu
  rw [hd, outsideRoots, he, singleton_biUnion] at ht
  exact ⟨by omega, served_stable hG hr hn (by omega) hw⟩

/-- At ten high pairs the twenty endpoints are matched. The remaining
twenty roots are partitioned into two-element sets, one per sorted
high pair. Each outside root has a unique such pair. -/
theorem ten_equality (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (h10 : (highPairs G).card = 10) :
    (high G).card = 20 ∧ HighMatching G ∧
    (∀ p ∈ highPairs G, (served G p.1 p.2 \ high G).card = 2) ∧
    (↑(highPairs G) : Set (V × V)).PairwiseDisjoint (fun p => served G p.1 p.2 \ high G) ∧
    ∀ s ∉ high G, ∃! p : V × V, p ∈ highPairs G ∧ s ∈ served G p.1 p.2 := by
  have hb : (high G).card = 20 := by
    have h := sum_degrees G
    rw [sum_congr rfl (degree_one hG hr hn h10), sum_const, smul_eq_mul, mul_one, h10] at h
    exact h
  have he (p : V × V) (hp : p ∈ highPairs G) : (ends p).card ≤ 2 :=
    (card_pair_eq_two_iff.mpr (mem_filter.mp hp).2.1.ne).le
  have hm : HighMatching G :=
    (tight_union he (le_trans (by omega) (card_le_card (endpoint_cover G)))).2
  have h2 (p : V × V) (hp : p ∈ highPairs G) : (served G p.1 p.2 \ high G).card ≤ 2 :=
    (served_two hG hr hn h10 (pair_mates hp).1).1.le
  have part := card_sdiff_add_card_eq_card (subset_univ (high G))
  rw [card_univ, Fintype.card_fin] at part
  have cover := outside_cover hG hr hn
  obtain ⟨ht, hd⟩ := tight_union h2 (le_trans (by omega) (card_le_card cover))
  refine ⟨hb, hm, ht, hd, ?_⟩
  intro s hs
  obtain ⟨p, hp, hsp⟩ := mem_biUnion.mp (cover (mem_sdiff.mpr ⟨mem_univ s, hs⟩))
  refine ⟨p, ⟨hp, (mem_sdiff.mp hsp).1⟩, ?_⟩
  rintro q ⟨hq, hsq⟩
  by_contra hne
  exact Finset.disjoint_left.mp (hd hq hp hne) (mem_sdiff.mpr ⟨hsq, hs⟩) hsp

/-- Uniqueness with no ordering convention on a proposed serving
pair. Both orientations correspond to the same sorted pair. -/
theorem unique_up_to_swap (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (h10 : (highPairs G).card = 10)
    {s : V} (hs : s ∉ high G) :
    ∃ p ∈ highPairs G, ∀ u w, w ∈ highMates G u →
      (s ∈ served G u w ↔ (u, w) = p ∨ (w, u) = p) := by
  obtain ⟨p, ⟨hp, hsp⟩, uniq⟩ := (ten_equality hG hr hn h10).2.2.2.2 s hs
  refine ⟨p, hp, ?_⟩
  intro u w hw
  have swap : served G u w = served G w u := inter_comm _ _
  constructor
  · intro h
    obtain ⟨hne, h4⟩ := mem_highMates.mp hw
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact Or.inl (uniq (u, w) ⟨mem_filter.mpr ⟨mem_univ _, hlt, h4⟩, h⟩)
    rw [swap] at h
    rw [common, inter_comm] at h4
    exact Or.inr (uniq (w, u) ⟨mem_filter.mpr ⟨mem_univ _, hlt, h4⟩, h⟩)
  rintro (rfl | rfl)
  · exact hsp
  rw [swap]
  exact hsp

end AutoMath.Ramsey310TenEquality
