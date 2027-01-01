import AutoMath.Ramsey310ElevenPairs

/-!
# Double service at a leaf of the high-pair graph

If uw serves two outside roots and u is a leaf, at most three
nonpartners of u lie in the w-wing. A fourth would force three
independent eights in the core into fifteen places. Each served
outside root must therefore see another high mate of w.

When w has just one other high mate z, both roots see z. Even one
full row on the opposite wing then forces incompatible codegrees.
This rules out service at a second leaf z and forces every outside
root served through wz to see y if z has one other high mate y.
-/

open Finset SimpleGraph

namespace AutoMath.Ramsey310TwoLeaves

open Ramsey310SecondRoot Ramsey310RegularExterior Ramsey310HighPairs Ramsey310SixPairs
open Ramsey310FullRoot (V links mem_links no_tri)
open Ramsey310SevenPairs (partner_exterior)
open Ramsey310UncappedPairs (served_mates wing_sum)
open Ramsey310NinePairs (threes full_row eight_hits five_partners
  three_count_of_high served_outside_le_two)
open Ramsey310TenPairs (highMates mem_highMates outsideRoots cross_five)
open Ramsey310ElevenPairs (partner_row)

variable {G : SimpleGraph V} [DecidableRel G.Adj] {u w z s a b : V}

private abbrev F (G : SimpleGraph V) [DecidableRel G.Adj] (u w : V) :=
  served G u w \ high G

/-- Nonpartners of u in the w-wing. -/
private abbrev R (G : SimpleGraph V) [DecidableRel G.Adj] (u w : V) :=
  wing G w u \ partners G univ u

private theorem leaf (hu : highMates G u = {w}) :
    u ≠ w ∧ 4 ≤ (common G u w).card :=
  mem_highMates.mp (by rw [hu]; exact mem_singleton_self _)

private theorem off (hu : highMates G u = {w}) (b : V) (hb : b ≠ u) (hbw : b ≠ w) :
    (common G u b).card ≤ 3 := by
  by_contra! h
  have hm := mem_highMates.mpr ⟨hb.symm, h⟩
  rw [hu] at hm
  exact hbw (mem_singleton.mp hm)

private theorem flip (hs : s ∈ served G u w) : s ∈ served G w u :=
  mem_inter.mpr ⟨(mem_inter.mp hs).2, (mem_inter.mp hs).1⟩

private theorem mate (hs : s ∈ partners G univ u) : (common G u s).Nonempty :=
  card_pos.mp (by rw [show (common G u s).card = 1 from (mem_filter.mp hs).2]; decide)

private theorem misses (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hs : s ∈ partners G univ u) : ¬ G.Adj u s :=
  ((mem_exterior G).mp (partner_exterior hG hr hs)).2

/-! ## Two full rows at a leaf -/

private theorem full_subset (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ¬ GoodRoot G u) (hu : highMates G u = {w})
    {x : V} (hx : x ∈ partners G univ u) (hm : ¬ G.Adj w x) :
    wing G x u ⊆ threes G u := by
  intro y hy
  obtain ⟨hxy, huy⟩ := mem_wing.mp hy
  have hne : y ≠ u := by rintro rfl; exact misses hG hr hx hxy.symm
  exact mem_filter.mpr ⟨(mem_exterior G).mpr ⟨hne, huy⟩, full_row hG hr hn (off hu) hx hm y hy⟩

/-- Two full rows from outside the high endpoints constrain every
third partner, even a high one. Each pair of core neighbourhoods
still has at least one source outside the high endpoints. -/
theorem third_partner (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ¬ GoodRoot G u) {A : Finset V} (h2 : A.card = 2)
    (sub : A ⊆ partners G univ u \ high G)
    (full : ∀ p ∈ A, wing G p u ⊆ threes G u)
    {x : V} (hx : x ∈ partners G univ u) (hx' : x ∉ A) :
    16 ≤ (wing G x u \ threes G u).card + (threes G u).card := by
  obtain ⟨s, t, hst, he⟩ := card_eq_two.mp h2
  have hs := he.symm.subset (mem_insert_self s {t})
  have ht := he.symm.subset (mem_insert_of_mem (mem_singleton_self t))
  let H := core G u
  let E := Function.Embedding.subtype (· ∈ exterior G u)
  have row (p : exterior G u) (hp : p.val ∈ partners G univ u) :
      (H.neighborFinset p).card = 8 := by
    rw [← card_map E, show (H.neighborFinset p).map E = wing G p u from core_neighbors u p]
    exact (partner_row hG hr hn hp).1
  have small (p q : exterior G u) (ho : p.val ∉ high G) (hne : p.val ≠ q.val) :
      (H.neighborFinset p ∩ H.neighborFinset q).card ≤ 3 := by
    rw [← card_map E]
    refine le_trans (card_le_card ?_) (cap ho hne)
    intro y hy
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
    obtain ⟨hp, hq⟩ := mem_inter.mp hv
    exact mem_common.mpr ⟨(H.mem_neighborFinset _ _).mp hp, (H.mem_neighborFinset _ _).mp hq⟩
  have indep (p : exterior G u) : H.IsIndepSet (H.neighborFinset p) := by
    simpa using H.isIndepSet_neighborSet_of_triangleFree (core_triangleFree G hG.1 u) p
  obtain ⟨hsu, hso⟩ := mem_sdiff.mp (sub hs)
  obtain ⟨htu, hto⟩ := mem_sdiff.mp (sub ht)
  let i : exterior G u := ⟨s, partner_exterior hG hr hsu⟩
  let j : exterior G u := ⟨t, partner_exterior hG hr htu⟩
  let k : exterior G u := ⟨x, partner_exterior hG hr hx⟩
  have h := Ramsey310CappedCover.three_sets H (core_indepSetFree G hG.2 u)
    _ _ _ (indep i) (indep j) (indep k) (row i hsu) (row j htu) (row k hx)
    (small i j hso hst)
    (small i k hso (ne_of_mem_of_not_mem hs hx'))
    (small j k hto (ne_of_mem_of_not_mem ht hx'))
  rw [← card_map E, map_union, map_union] at h
  simp only [H, E, core_neighbors] at h
  rw [card_sdiff_add_card, union_comm]
  exact h.trans (card_le_card (union_subset_union (union_subset (full s hs) (full t ht)) Subset.rfl))

private theorem three_rows (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ¬ GoodRoot G u) (hu : highMates G u = {w})
    (h2 : (F G u w).card = 2) {x : V} (hx : x ∈ partners G univ u) (hx' : x ∉ F G u w) :
    16 ≤ (wing G x u \ threes G u).card + (threes G u).card := by
  refine third_partner hG hr hn h2 (sdiff_subset_sdiff inter_subset_left Subset.rfl) ?_ hx hx'
  intro p hp
  obtain ⟨hpu, hpw⟩ := mem_inter.mp (mem_sdiff.mp hp).1
  exact full_subset hG hr hn hu hpu (misses hG hr hpw)

/-- All partners except s,t must be in the w-wing. If four places
there are already unavailable, the two rows fill the thirteen threes. -/
private theorem saturated (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ¬ GoodRoot G u) (hu : highMates G u = {w})
    (h2 : (F G u w).card = 2) (hR : 4 ≤ (R G u w).card) :
    (common G u w).card = 4 ∧ (threes G u).card = 13 ∧ (partners G univ u).card = 3 := by
  obtain ⟨s, t, hst, he⟩ := card_eq_two.mp h2
  have hs := he.symm.subset (mem_insert_self s {t})
  have ht := he.symm.subset (mem_insert_of_mem (mem_singleton_self t))
  let Q := partners G univ u
  let D := threes G u
  let B := wing G w u
  obtain ⟨hne, h4⟩ := leaf hu
  have upper : D.card ≤ Q.card + 10 := three_count_of_high hG hr hne h4
  have five : Q.card ≤ 5 := five_partners hG hr hn (off hu)
  have sub : F G u w ⊆ Q := sdiff_subset.trans inter_subset_left
  have rest : Q \ F G u w ⊆ B ∩ Q := by
    intro x hx
    obtain ⟨hx, hxs⟩ := mem_sdiff.mp hx
    refine mem_inter.mpr ⟨mem_wing.mpr ⟨?_, misses hG hr hx⟩, hx⟩
    by_contra h
    have low := three_rows hG hr hn hu h2 hx hxs
    rw [sdiff_eq_empty_iff_subset.mpr (full_subset hG hr hn hu hx h), card_empty, zero_add] at low
    exact (by omega : D.card < 16).not_ge low
  have n := card_le_card rest
  rw [card_sdiff_of_subset sub, h2] at n
  have part := card_sdiff_add_card_inter B Q
  have size : B.card + (common G w u).card = 9 := wing_size hr w u
  rw [common, inter_comm, ← common] at size
  change 4 ≤ (B \ Q).card at hR
  have full (v : V) (hv : v ∈ F G u w) : (links G D v).card = 8 := by
    obtain ⟨hvu, hvw⟩ := mem_inter.mp (mem_sdiff.mp hv).1
    exact eight_hits hG hr hn (off hu) hvu (misses hG hr hvw)
  have small : (links G D s ∩ links G D t).card ≤ 3 :=
    (card_le_card (inter_subset_inter inter_subset_left inter_subset_left)).trans
      (cap (mem_sdiff.mp hs).2 hst)
  have count := card_union_add_card_inter (links G D s) (links G D t)
  rw [full s hs, full t ht] at count
  have into : links G D s ∪ links G D t ⊆ D := union_subset inter_subset_right inter_subset_right
  have := card_le_card into
  change _ ∧ D.card = 13 ∧ Q.card = 3
  omega

/-- Only w can contribute more than three, and it contributes four.
At least six of the eight entries must therefore lie in D. -/
private theorem third_row (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ¬ GoodRoot G u) (hu : highMates G u = {w}) (h4 : (common G u w).card = 4)
    {x : V} (hx : x ∈ partners G univ u) : (wing G x u \ threes G u).card ≤ 2 := by
  obtain ⟨h8, h24⟩ := partner_row hG hr hn hx
  have step (b : V) (hb : b ∈ wing G x u) :
      (common G u b).card ≤ 2 + (if b ∈ threes G u then 1 else 0) +
        (if b = w then 2 else 0) := by
    by_cases hbw : b = w
    · subst b
      rw [h4, ite_eq_left rfl]
      omega
    obtain ⟨hxb, hub⟩ := mem_wing.mp hb
    have hne : b ≠ u := by rintro rfl; exact misses hG hr hx hxb.symm
    have := off hu b hne hbw
    rw [ite_eq_right hbw]
    split
    · omega
    · rename_i h
      have : (common G u b).card ≠ 3 :=
        fun e => h (mem_filter.mpr ⟨(mem_exterior G).mpr ⟨hne, hub⟩, e⟩)
      omega
  have h := h24.trans (sum_le_sum step)
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, h8, ← card_filter,
    filter_mem_eq_inter, sum_ite_eq'] at h
  have := card_sdiff_add_card_inter (wing G x u) (threes G u)
  split at h <;> omega

/-- At a double-serving leaf, at most three places in the w-wing are
unavailable to partners of u. Only the failure at u is needed here. -/
theorem nonpartners_le_three (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ¬ GoodRoot G u) (hu : highMates G u = {w}) (h2 : (served G u w \ high G).card = 2) :
    (wing G w u \ partners G univ u).card ≤ 3 := by
  by_contra! hR
  obtain ⟨h4, h13, h3⟩ := saturated hG hr hn hu h2 hR
  obtain ⟨x, hx, hx'⟩ := exists_mem_notMem_of_card_lt_card
    (show (served G u w \ high G).card < (partners G univ u).card by omega)
  have low := three_rows hG hr hn hu h2 hx hx'
  have high := third_row hG hr hn hu h4 hx
  rw [h13] at low
  omega

/-! ## Mates on opposite wings -/

/-- The mate a of s at u already sees a partner. None of its neighbours
in N(w) can be a partner of u. This works in either orientation. -/
private theorem nonpartners (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hs : s ∈ served G u w) (ha : a ∈ common G u s) : common G w a ⊆ R G u w := by
  obtain ⟨hsu, hsw⟩ := mem_inter.mp hs
  obtain ⟨hua, hsa⟩ := mem_common.mp ha
  intro y hy
  obtain ⟨hwy, hay⟩ := mem_common.mp hy
  refine mem_sdiff.mpr ⟨mem_wing.mpr ⟨hwy, fun e => no_tri hG hua e hay⟩, fun h => ?_⟩
  have he : y = s := card_le_one_iff.mp (one_per_neighbor hG hr hua univ)
    (mem_links.mpr ⟨hay, h⟩) (mem_links.mpr ⟨hsa.symm, hsu⟩)
  exact misses hG hr hsw (he ▸ hwy)

/-- The mate at w has exactly three neighbours in N(u) by fullness at u. -/
private theorem leaf_row (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ¬ GoodRoot G u) (hu : highMates G u = {w})
    (hs : s ∈ served G u w) (hb : b ∈ common G w s) : (common G u b).card = 3 := by
  obtain ⟨hsu, hsw⟩ := mem_inter.mp hs
  have hw := served_mates hG hr (leaf hu).1.symm (flip hs) hb
  exact full_row hG hr hn (off hu) hsu (misses hG hr hsw) b
    (mem_wing.mpr ⟨(mem_common.mp hb).2, (mem_wing.mp hw).2⟩)

/-- If s misses all other high mates of w, every entry in its row at
w is at most three. The sum forces equality at the mate a at u. -/
private theorem centre_row (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ¬ GoodRoot G s) (hne : u ≠ w) (hs : s ∈ F G u w)
    (hm : ∀ z ∈ highMates G w \ {u}, ¬ G.Adj z s) (ha : a ∈ common G u s) :
    (common G w a).card = 3 := by
  obtain ⟨hs', ho⟩ := mem_sdiff.mp hs
  obtain ⟨hsu, hsw⟩ := mem_inter.mp hs'
  obtain ⟨h8, h24⟩ := wing_sum hG hr ho hn (partner_exterior hG hr hsw) (mem_filter.mp hsw).2
  have cap3 (y : V) (hy : y ∈ wing G s w) : (common G w y).card ≤ 3 := by
    have hsy := (mem_wing.mp hy).1
    have hne : w ≠ y := by rintro rfl; exact misses hG hr hsw hsy.symm
    by_contra! h4
    refine hm y (mem_sdiff.mpr ⟨mem_highMates.mpr ⟨hne, h4⟩, ?_⟩) hsy.symm
    intro hyu
    rw [mem_singleton.mp hyu] at hsy
    exact misses hG hr hsu hsy.symm
  have all3 := (sum_eq_sum_iff_of_le cap3).mp (by rw [h24, sum_const, smul_eq_mul, h8])
  exact all3 a (mem_wing.mpr ⟨(mem_common.mp ha).2,
    (mem_wing.mp (served_mates hG hr hne hs' ha)).2⟩)

/-- The mate b of s at w and all common neighbours of w and the
opposite mate a occupy distinct places among the nonpartners of u.
This count also holds when s is itself a high endpoint. -/
theorem mate_bound (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ¬ GoodRoot G u) (hu : highMates G u = {w})
    (hs : s ∈ served G u w) (ha : a ∈ common G u s) :
    (common G w a).card + 1 ≤ (wing G w u \ partners G univ u).card := by
  obtain ⟨b, hb⟩ := mate (mem_inter.mp hs).2
  have hbR : b ∈ R G u w := by
    refine mem_sdiff.mpr ⟨served_mates hG hr (leaf hu).1.symm (flip hs) hb, fun h => ?_⟩
    have := leaf_row hG hr hn hu hs hb
    have : (common G u b).card = 1 := (mem_filter.mp h).2
    omega
  -- The mate b occupies a place in R that cannot be shared with a.
  have miss : b ∉ common G w a :=
    fun h => no_tri hG (mem_common.mp ha).2 (mem_common.mp hb).2 (mem_common.mp h).2
  rw [← card_insert_of_notMem miss]
  exact card_le_card (insert_subset hbR (nonpartners hG hr hs ha))

/-- Each outside root served by a double-serving leaf uw sees some
other high mate of w, with no restriction on the high degree of w. -/
theorem double_leaf (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (hu : highMates G u = {w})
    (h2 : (served G u w \ high G).card = 2) :
    (wing G w u \ partners G univ u).card ≤ 3 ∧
    ∀ s ∈ served G u w \ high G, ∃ z ∈ highMates G w \ {u}, G.Adj z s := by
  have hR := nonpartners_le_three hG hr (hn u) hu h2
  refine ⟨hR, fun s hs => ?_⟩
  have hs' := (mem_sdiff.mp hs).1
  obtain ⟨a, ha⟩ := mate (mem_inter.mp hs').1
  have bound := (mate_bound hG hr (hn u) hu hs' ha).trans hR
  by_contra! hm
  have := centre_row hG hr (hn s) (leaf hu).1 hs hm ha
  omega

/-- In the exceptional case a itself is a partner of w. It is adjacent
to the outside root s, so the other high mate z must supply the deficit. -/
private theorem mate_one (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ¬ GoodRoot G s) (hw : highMates G w = {u,z}) (hs : s ∈ F G u w)
    (ha : a ∈ common G u s) (h1 : (common G w a).card = 1) :
    G.Adj z s ∧ 5 ≤ (common G w z).card := by
  have rev : s ∈ F G w u := mem_sdiff.mpr ⟨flip (mem_sdiff.mp hs).1, (mem_sdiff.mp hs).2⟩
  obtain ⟨hz, h5⟩ := cross_five hG hr hn hw rev (mem_filter.mpr ⟨mem_univ _, h1⟩)
    (mem_common.mp ha).2
  exact ⟨(mem_wing.mp hz).1.symm, h5⟩

/-! ## Count hits in the reverse direction -/

/-- If the mate b in N(w) sees three vertices of N(u), all three are
nonpartners in the u-wing. At equality the mate in N(u) misses b and
must be a partner of w. The high degree of u is immaterial here. -/
private theorem row_budget (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hne : u ≠ w) (hs : s ∈ served G u w)
    (row : ∀ b ∈ common G w s, (common G u b).card = 3) :
    (common G w u).card + (links G (partners G univ w) u).card ≤ 6 ∧
    (6 ≤ (common G w u).card + (links G (partners G univ w) u).card →
      common G u s ⊆ partners G univ w) := by
  obtain ⟨b, hb⟩ := mate (mem_inter.mp hs).2
  let A := wing G u w
  let P := partners G univ w
  have sub : links G (partners G univ w) u ⊆ A ∩ P := by
    intro x hx
    obtain ⟨hux, hp⟩ := mem_links.mp hx
    exact mem_inter.mpr ⟨mem_wing.mpr ⟨hux, misses hG hr hp⟩, hp⟩
  have low := card_le_card sub
  have h3 := row b hb
  have three : common G u b ⊆ A \ P := nonpartners hG hr (flip hs) hb
  have := card_le_card three
  have size : A.card + (common G u w).card = 9 := wing_size hr u w
  have part := card_sdiff_add_card_inter A P
  rw [common, inter_comm, ← common] at size
  refine ⟨by omega, fun h6 a ha => ?_⟩
  have eq := eq_of_subset_of_card_le three (by omega)
  by_contra h
  have hab := eq.symm.subset (mem_sdiff.mpr ⟨served_mates hG hr hne hs ha, h⟩)
  exact no_tri hG (mem_common.mp hb).2 (mem_common.mp ha).2 (mem_common.mp hab).2

/-- Count all partners of w adjacent to a served leaf u.
Neither the high degree of w nor outside membership of s is needed. -/
theorem leaf_budget (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ¬ GoodRoot G u) (hu : highMates G u = {w}) (hs : s ∈ served G u w) :
    (common G w u).card + (links G (partners G univ w) u).card ≤ 6 ∧
    (6 ≤ (common G w u).card + (links G (partners G univ w) u).card →
      common G u s ⊆ partners G univ w) :=
  row_budget hG hr (leaf hu).1 hs fun _ hb => leaf_row hG hr hn hu hs hb

/-- With two high mates the incoming hits from the other pair are a
subset of the partners counted above. Tightness forces a hit on z. -/
private theorem wing_budget (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (hw : highMates G w = {u,z})
    (hs : s ∈ F G u w) (row : ∀ b ∈ common G w s, (common G u b).card = 3) :
    (common G w u).card + (links G (F G z w) u).card ≤ 6 ∧
    (6 ≤ (common G w u).card + (links G (F G z w) u).card →
      G.Adj z s ∧ 5 ≤ (common G w z).card) := by
  have hs' := (mem_sdiff.mp hs).1
  have hu : u ∈ highMates G w := by rw [hw]; exact mem_insert_self _ _
  obtain ⟨limit, tight⟩ := row_budget hG hr (mem_highMates.mp hu).1.symm hs' row
  have low : (links G (F G z w) u).card ≤ (links G (partners G univ w) u).card :=
    card_le_card (inter_subset_inter_left (sdiff_subset.trans inter_subset_right))
  refine ⟨by omega, fun h6 => ?_⟩
  obtain ⟨a, ha⟩ := mate (mem_inter.mp hs').1
  exact mate_one hG hr (hn s) hw hs ha (mem_filter.mp (tight (by omega) ha)).2

/-- Double service at u precludes even one outside root on zw whose
mate in N(w) sees three vertices of N(z). Tightness at z forces
tightness back at u. Only u needs to be a leaf. -/
private theorem opposite_not_full (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (hu : highMates G u = {w}) (hw : highMates G w = {u,z})
    (h2 : (F G u w).card = 2) {x : V} (hx : x ∈ F G z w)
    (row : ∀ b ∈ common G w x, (common G z b).card = 3) : False := by
  have sub : F G u w ⊆ links G (F G u w) z := by
    intro s hs
    obtain ⟨y, hy, hit⟩ := (double_leaf hG hr hn hu h2).2 s hs
    rw [hw, mem_sdiff, mem_insert, mem_singleton, mem_singleton] at hy
    rw [hy.1.resolve_left hy.2] at hit
    exact mem_links.mpr ⟨hit, hs⟩
  have := card_le_card sub
  have hz : z ∈ highMates G w := by rw [hw]; exact mem_insert_of_mem (mem_singleton_self _)
  have h4 := (mem_highMates.mp hz).2
  have low : 6 ≤ (common G w z).card + (links G (F G u w) z).card := by omega
  obtain ⟨limit, tight⟩ := wing_budget hG hr hn (hw.trans (Finset.pair_comm u z)) hx row
  obtain ⟨hit, h5⟩ := tight low
  have pos : 0 < (links G (F G z w) u).card := card_pos.mpr ⟨x, mem_links.mpr ⟨hit, hx⟩⟩
  obtain ⟨s, hs⟩ := card_pos.mp (show 0 < (F G u w).card by omega)
  have back := wing_budget hG hr hn hw hs fun _ hb =>
    leaf_row hG hr (hn u) hu (mem_sdiff.mp hs).1 hb
  have := (back.2 (by omega)).2
  omega

/-- A second leaf always supplies the forbidden full row. -/
theorem double_excludes (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (hu : highMates G u = {w}) (hw : highMates G w = {u,z})
    (hz : highMates G z = {w}) (h2 : (served G u w \ high G).card = 2) :
    served G z w \ high G = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun x hx => opposite_not_full hG hr hn hu hw h2 hx ?_
  exact fun _ hb => leaf_row hG hr (hn z) hz (mem_sdiff.mp hx).1 hb

/-- Along u–w–z–y, if the leaf edge uw serves two outside roots, every
outside root on zw sees y. A miss would fill the row at z just as if
z were a leaf. No assumption on the high neighbourhood of y is needed. -/
theorem middle_hit (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) {y x : V}
    (hu : highMates G u = {w}) (hw : highMates G w = {u,z}) (hz : highMates G z = {w,y})
    (h2 : (served G u w \ high G).card = 2) (hx : x ∈ served G z w \ high G) :
    G.Adj y x := by
  by_contra hm
  have hwz : w ∈ highMates G z := by rw [hz]; exact mem_insert_self _ _
  have rev : x ∈ F G w z := mem_sdiff.mpr ⟨flip (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
  refine opposite_not_full hG hr hn hu hw h2 hx fun _ hb =>
    centre_row hG hr (hn x) (mem_highMates.mp hwz).1.symm rev ?_ hb
  intro v hv
  rw [hz, mem_sdiff, mem_insert, mem_singleton, mem_singleton] at hv
  rwa [hv.1.resolve_left hv.2]

/-- In fact even counting common outside roots twice gives at most two.
The singleton and pair equalities describe the whole component in the
high-pair graph. The conclusion also holds in the degenerate case u = z. -/
theorem leaf_sum (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (hu : highMates G u = {w}) (hw : highMates G w = {u,z})
    (hz : highMates G z = {w}) :
    (served G u w \ high G).card + (served G z w \ high G).card ≤ 2 := by
  have bound {v : V} (hv : highMates G v = {w}) : (F G v w).card ≤ 2 := by
    apply served_outside_le_two hG hr (hn v) (leaf hv).1 (leaf hv).2
    intro y hy h
    by_contra e
    exact (off hv y hy e).not_gt h
  have left := bound hu
  have right := bound hz
  by_cases h : (F G u w).card = 2
  · rw [double_excludes hG hr hn hu hw hz h, card_empty, add_zero]
    exact left
  by_cases k : (F G z w).card = 2
  · rw [double_excludes hG hr hn hz (hw.trans (Finset.pair_comm u z)) hu k, card_empty, zero_add]
    exact right
  change (F G u w).card + (F G z w).card ≤ 2
  omega

/-- The improved capacity in the centre's counting convention. -/
theorem centre_two (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (hu : highMates G u = {w}) (hw : highMates G w = {u,z})
    (hz : highMates G z = {w}) : (outsideRoots G w).card ≤ 2 := by
  rw [outsideRoots, hw, biUnion_insert, singleton_biUnion,
    show served G w u = served G u w from inter_comm _ _,
    show served G w z = served G z w from inter_comm _ _]
  exact (card_union_le _ _).trans (leaf_sum hG hr hn hu hw hz)

/-- A component u–w–z of the high-pair graph serves at most three
distinct outside roots under simultaneous failure of the regular tests. -/
theorem component_bound (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (hu : highMates G u = {w}) (hw : highMates G w = {u,z})
    (hz : highMates G z = {w}) :
    ((served G u w \ high G) ∪ (served G z w \ high G)).card ≤ 3 :=
  (card_union_le _ _).trans ((leaf_sum hG hr hn hu hw hz).trans (by decide))

end AutoMath.Ramsey310TwoLeaves
