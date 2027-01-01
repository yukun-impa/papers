import AutoMath.Ramsey310PairQuotient

/-!
# Shared endpoints of eleven high pairs in the regular 53/50 covering

At a vertex with two high mates, reverse a serving pair before using
the unused rows. This rules out six outside roots locally. Count the
resulting savings in the doubled cover. For a second count, distribute
each pair's allowance between its endpoints, using the stronger bound
for isolated pairs. The two counts force four to eight shared endpoints
when there are eleven pairs.

For a stronger bound, consider roots whose rows miss every high mate.
There are too few vertices of codegree three to accommodate many such
rows. This lowers the local capacities at degrees two and three to four
and seven respectively, excluding eleven pairs altogether.
-/

open Finset SimpleGraph

namespace AutoMath.Ramsey310ElevenPairs

open Ramsey310SecondRoot Ramsey310RegularExterior Ramsey310HighPairs Ramsey310SixPairs
open Ramsey310TenPairs
open Ramsey310FullRoot (V links mem_links no_tri)
open Ramsey310PrivateMates (mates_in_wing)
open Ramsey310SevenPairs (partner_exterior)
open Ramsey310EightPairs (ends cover_count)
open Ramsey310UncappedPairs (served_mates)
open Ramsey310PartnerRows (unused_cover)
open Ramsey310TenEquality (two_triples)
open Ramsey310PairQuotient (isolated_pair)

variable {G : SimpleGraph V} [DecidableRel G.Adj] {u w : V}

/-! ## Reverse the pair at a degree-two endpoint -/

/-- All high mates of u share at least five neighbours with u.
Then any neighbour a of such a mate w shares at most three with u.
Indeed its common set is disjoint from the five already used by w. -/
theorem local_cap (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hall : ∀ z ∈ highMates G u, 5 ≤ (common G u z).card)
    (hw : w ∈ highMates G u) {a : V} (ha : G.Adj w a) :
    (common G u a).card ≤ 3 := by
  have hd : Disjoint (common G u w) (common G u a) :=
    Finset.disjoint_left.mpr fun _ hx hy =>
      no_tri hG ha (mem_common.mp hx).2 (mem_common.mp hy).2
  have sub : common G u w ∪ common G u a ⊆ G.neighborFinset u :=
    union_subset inter_subset_left inter_subset_left
  have h := card_le_card sub
  rw [card_union_of_disjoint hd, card_neighborFinset_eq_degree, hr u] at h
  have h5 := hall w hw
  have hne : u ≠ a := by
    obtain ⟨b, hb⟩ := card_pos.mp (show 0 < (common G u w).card by omega)
    rintro rfl
    exact no_tri hG ha (mem_common.mp hb).2 (mem_common.mp hb).1
  by_contra! h4
  have := hall a (mem_highMates.mpr ⟨hne, h4⟩)
  omega

/-- The row bound concerns codegrees with u. Use the mates at w
to cover the u-wing so no degree or tightness hypothesis at w is needed. -/
theorem degree_two_five (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (hd : (highMates G u).card = 2) :
    (outsideRoots G u).card ≤ 5 := by
  by_contra! h
  have h6 := degree_two hG hr hn hd
  have hall := two_triples hG hr hn hd (by omega)
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (highMates G u).card by omega)
  have hne := (mem_highMates.mp hw).1
  obtain ⟨h5, h3⟩ := hall w hw
  let S := served G u w \ high G
  have hs : S ⊆ served G w u := by
    rw [show served G w u = served G u w from inter_comm _ _]
    exact sdiff_subset
  have disj : Disjoint (wing G u w) S := Finset.disjoint_left.mpr fun _ hx hy =>
    ((mem_exterior G).mp (partner_exterior hG hr (mem_inter.mp (hs hy)).2)).2 (mem_wing.mp hx).1
  have rows (a : V) (ha : a ∈ wing G w u) : (links G (wing G u w) a).card ≤ 3 := by
    have sub : links G (wing G u w) a ⊆ common G u a := by
      intro b hb
      obtain ⟨hab, hbu⟩ := mem_links.mp hb
      exact mem_common.mpr ⟨(mem_wing.mp hbu).1, hab⟩
    exact (card_le_card sub).trans
      (local_cap hG hr (fun z hz => (hall z hz).1) hw (mem_wing.mp ha).1)
  have cov := unused_cover hG hr (hs.trans inter_subset_left) (served_stable hG hr hn hd.le hw)
    (fun _ hx => served_mates hG hr hne.symm (hs hx))
    (fun _ hy => ⟨(mem_wing.mp hy).2, mates_in_wing hG hy⟩) rows
  rw [sdiff_eq_self_of_disjoint disj, show S.card = 3 from h3] at cov
  have hu := wing_size hr u w
  have hw' := wing_size hr w u
  rw [common, inter_comm, ← common] at hw'
  have := (card_le_card (show S ⊆ served G u w from sdiff_subset)).trans (served_bound hG hr hne)
  change S.card = 3 at h3
  omega

/-! ## Count savings and distribute the pair allowances -/

/-- Vertices incident to at least two distinct high pairs. -/
def shared (G : SimpleGraph V) [DecidableRel G.Adj] :=
  univ.filter fun u => 2 ≤ (highMates G u).card

private theorem high_of_mate (hw : w ∈ highMates G u) : u ∈ high G :=
  mem_filter.mpr ⟨mem_univ _, w, mem_highMates.mp hw⟩

private theorem shared_count (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ u ∈ high G, if 2 ≤ (highMates G u).card then 1 else 0) = (shared G).card := by
  rw [← card_filter]
  apply congrArg Finset.card
  ext u
  rw [mem_filter, shared, mem_filter]
  refine ⟨fun h => ⟨mem_univ _, h.2⟩, fun h => ⟨?_, h.2⟩⟩
  obtain ⟨_, hw⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) h.2)
  exact high_of_mate hw

/-- A leaf serving at most one outside root saves an extra unit.
This includes both endpoints of every isolated pair. -/
def saving (d s : ℕ) : ℕ := (if d = 1 ∧ s ≤ 1 then 1 else 0) + 4 * (d - 3)

/-- Credit per incidence. A shared endpoint pays three, a leaf pays
one if it saves a unit and zero otherwise. -/
private def credit (d s : ℕ) : ℕ := if 2 ≤ d then 3 else if s ≤ 1 then 1 else 0

private theorem local_counts {d s : ℕ} (hpos : 0 < d) (hc : s + 2 ≤ 4 * d)
    (h2 : d = 2 → s ≤ 5) (h9 : s ≤ 9) :
    s + 2 + (if 2 ≤ d then 1 else 0) + saving d s ≤ 4 * d ∧
    s + 3 + d * credit d s ≤ 5 * d + 6 * (if 2 ≤ d then 1 else 0) := by
  unfold saving credit
  by_cases hd : d = 2
  · have := h2 hd
    split_ifs <;> omega
  split_ifs <;> omega

private theorem leaf_cap (hw : w ∈ highMates G u) (hd : (highMates G u).card ≤ 1) :
    ∀ y, y ≠ u → y ≠ w → (common G u y).card ≤ 3 := by
  intro y hy hyw
  by_contra! h4
  exact hyw (card_le_one_iff.mp hd (mem_highMates.mpr ⟨hy.symm, h4⟩) hw)

private def pay (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : ℕ :=
  credit (highMates G u).card (outsideRoots G u).card

private theorem leaf_roots (hw : w ∈ highMates G u) (hd : (highMates G u).card ≤ 1) :
    outsideRoots G u = served G u w \ high G := by
  have he : highMates G u = {w} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr hw) (by simpa using hd)).symm
  rw [outsideRoots, he, singleton_biUnion]

/-- Including one unit per pair, the required credits are at most
two for an isolated pair, three for a leaf edge and six otherwise. -/
private theorem pair_credit (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (p : V × V) (hp : p ∈ highPairs G) :
    (served G p.1 p.2 \ high G).card + 1 ≤ pay G p.1 + pay G p.2 := by
  obtain ⟨hw, hu⟩ := pair_mates hp
  obtain ⟨hne, h4⟩ := mem_highMates.mp hw
  have left : served G p.1 p.2 \ high G ⊆ outsideRoots G p.1 :=
    fun _ hs => mem_biUnion.mpr ⟨p.2, hw, hs⟩
  have right : served G p.1 p.2 \ high G ⊆ outsideRoots G p.2 := by
    rw [show served G p.1 p.2 = served G p.2 p.1 from inter_comm _ _]
    exact fun _ hs => mem_biUnion.mpr ⟨p.1, hu, hs⟩
  have hl := card_le_card left
  have hr' := card_le_card right
  have cl := endpoint_capacity hG hr hn p.1 (high_of_mate hw)
  have cr := endpoint_capacity hG hr hn p.2 (high_of_mate hu)
  have hf := (card_le_card (show served G p.1 p.2 \ high G ⊆ served G p.1 p.2 from
    sdiff_subset)).trans (served_bound hG hr hne)
  unfold pay credit
  by_cases a : 2 ≤ (highMates G p.1).card
  · rw [ite_eq_left a]
    split_ifs <;> omega
  by_cases b : 2 ≤ (highMates G p.2).card
  · rw [ite_eq_left b]
    split_ifs <;> omega
  have da : (highMates G p.1).card ≤ 1 := by omega
  have db : (highMates G p.2).card ≤ 1 := by omega
  have hi := isolated_pair hG hr hn hne h4 (leaf_cap hw da) (leaf_cap hu db)
  rw [ite_eq_right a, ite_eq_right b, leaf_roots hw da, leaf_roots hu db,
    show served G p.2 p.1 = served G p.1 p.2 from inter_comm _ _, ite_eq_left hi]
  omega

/-- Weighted handshake on sorted high pairs. -/
theorem weighted_degrees (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℕ) :
    (∑ p ∈ highPairs G, (f p.1 + f p.2)) = ∑ u ∈ high G, (highMates G u).card * f u := by
  simp_rw [incident_card, card_filter, sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  have sub : ends p ⊆ high G := insert_subset (high_of_mate (pair_mates hp).1)
    (singleton_subset_iff.mpr (high_of_mate (pair_mates hp).2))
  have hne : p.1 ∉ ({p.2} : Finset V) := by
    rw [mem_singleton]
    exact (mem_filter.mp hp).2.1.ne
  simp only [ite_mul, one_mul, zero_mul]
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr sub, ends,
    sum_insert hne, sum_singleton]

/-- The doubled cover bounds shared endpoints from above. Adding the
pair cover and distributing its costs bounds them from below. -/
theorem shared_bounds (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) :
    80 + (shared G).card + (∑ u ∈ high G, saving (highMates G u).card (outsideRoots G u).card)
      ≤ 8 * (highPairs G).card ∧
    120 ≤ 9 * (highPairs G).card + 6 * (shared G).card := by
  have step (u : V) (hu : u ∈ high G) :
      let d := (highMates G u).card
      let s := (outsideRoots G u).card
      s + 2 + (if 2 ≤ d then 1 else 0) + saving d s ≤ 4 * d ∧
      s + 3 + d * pay G u ≤ 5 * d + 6 * (if 2 ≤ d then 1 else 0) := by
    obtain ⟨w, hw⟩ := (mem_filter.mp hu).2
    have hpos := card_pos.mpr ⟨w, mem_highMates.mpr hw⟩
    have sub : outsideRoots G u ⊆ partners G univ u := by
      intro x hx
      obtain ⟨_, _, h⟩ := mem_biUnion.mp hx
      exact (mem_inter.mp (mem_sdiff.mp h).1).1
    exact local_counts hpos (endpoint_capacity hG hr hn u hu) (degree_two_five hG hr hn)
      ((card_le_card sub).trans (partner_bound hG hr univ u))
  have cover := double_cover hG hr hn
  have part := card_sdiff_add_card_eq_card (subset_univ (high G))
  rw [card_univ, Fintype.card_fin] at part
  constructor
  · have h := sum_le_sum (s := high G) fun u hu => (step u hu).1
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul,
      shared_count, ← mul_sum, sum_degrees] at h
    omega
  have h := sum_le_sum (s := high G) fun u hu => (step u hu).2
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, sum_add_distrib,
    ← mul_sum, ← mul_sum, shared_count, sum_degrees] at h
  have hc := sum_le_sum (pair_credit hG hr hn)
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, weighted_degrees] at hc
  have := cover_count hG hr hn
  omega

/-- Under simultaneous failure of the regular 53/50 tests, exactly
eleven high pairs require four to eight vertices with two or more high mates. -/
theorem eleven_interval (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (h11 : (highPairs G).card = 11) :
    4 ≤ (shared G).card ∧ (shared G).card ≤ 8 := by
  obtain ⟨a, b⟩ := shared_bounds hG hr hn
  omega

/-! ## Rows missing every high mate -/

open Ramsey310FullRoot (stable swap_cards core_properties)
open Ramsey310PartnerRows (row_bounds five_of_stable eight_in_core)
open Ramsey310NinePairs (threes)
open Ramsey310EightPairs (mate_count)

def mass (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :=
  ∑ w ∈ highMates G u, ((common G u w).card - 3)

private def hits (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :=
  ∑ w ∈ highMates G u, (links G (outsideRoots G u) w).card

def freeRows (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :=
  (outsideRoots G u).filter fun x => (links G (highMates G u) x).card = 0

theorem sub_partners (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    outsideRoots G u ⊆ partners G univ u := by
  intro x hx
  obtain ⟨_, _, h⟩ := mem_biUnion.mp hx
  exact (mem_inter.mp (mem_sdiff.mp h).1).1

theorem high_exterior (hG : IsRamsey310 G) (hw : w ∈ highMates G u) :
    w ∈ exterior G u := by
  obtain ⟨hne, h4⟩ := mem_highMates.mp hw
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (common G u w).card by omega)
  exact (mem_exterior G).mpr ⟨hne.symm,
    fun e => no_tri hG e (mem_common.mp ha).1 (mem_common.mp ha).2⟩

/-- At a failed root every partner has a row of length eight and sum at least 24. -/
theorem partner_row (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hu : ¬ GoodRoot G u) {x : V} (hx : x ∈ partners G univ u) :
    (wing G x u).card = 8 ∧ 24 ≤ ∑ b ∈ wing G x u, (common G u b).card := by
  have h1 : (common G u x).card = 1 := (mem_filter.mp hx).2
  have hw := wing_size hr x u
  rw [common, inter_comm, ← common] at hw
  refine ⟨by omega, ?_⟩
  let z : exterior G u := ⟨x, partner_exterior hG hr hx⟩
  have h8 : (core G u).degree z = 8 := by
    have h := degree_add_codegree hr u z
    change _ + (common G u x).card = 9 at h
    omega
  have h := (missed_ceilings hG hr hu).2 z h8
  rw [exterior_edges hG hr] at h
  change 50 < 18 + 9 * (common G u x).card + cross G u z at h
  change 24 ≤ ∑ b ∈ wing G z u, (common G u b).card
  rw [← core_neighbors, sum_map]
  exact le_trans (by omega) (cross_sum hG u z).le

private theorem in_mates (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    {x b : V} (hx : x ∈ partners G univ u) (hb : b ∈ wing G x u)
    (h4 : 4 ≤ (common G u b).card) : b ∈ links G (highMates G u) x := by
  have hxb := (mem_wing.mp hb).1
  refine mem_links.mpr ⟨hxb, mem_highMates.mpr ⟨?_, h4⟩⟩
  rintro rfl
  exact ((mem_exterior G).mp (partner_exterior hG hr hx)).2 hxb.symm

/-- A partner adjacent to another partner needs two units above three
from the high mates it sees. -/
private theorem needs_two (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hu : ¬ GoodRoot G u) {x y : V} (hx : x ∈ partners G univ u)
    (hy : y ∈ partners G univ u) (e : G.Adj x y) :
    2 ≤ ∑ b ∈ links G (highMates G u) x, ((common G u b).card - 3) := by
  obtain ⟨h8, h24⟩ := partner_row hG hr hu hx
  let A := links G (highMates G u) x
  have step (b : V) (hb : b ∈ wing G x u) :
      (common G u b).card + (if b = y then 2 else 0) ≤
        3 + if b ∈ A then (common G u b).card - 3 else 0 := by
    by_cases hyb : b = y
    · subst b
      have h1 : (common G u y).card = 1 := (mem_filter.mp hy).2
      simp [h1]
    have h := in_mates hG hr hx hb
    rw [ite_eq_right hyb]
    split
    · omega
    · rename_i hnot
      have hlt : (common G u b).card < 4 := lt_of_not_ge fun hg => hnot (h hg)
      omega
  have hyw : y ∈ wing G x u :=
    mem_wing.mpr ⟨e, ((mem_exterior G).mp (partner_exterior hG hr hy)).2⟩
  have h := sum_le_sum step
  rw [sum_add_distrib, sum_ite_eq', ite_eq_left hyw, sum_add_distrib, sum_const, smul_eq_mul,
    h8, ← sum_filter, filter_mem_eq_inter] at h
  have sub : wing G x u ∩ A ⊆ links G (highMates G u) x := inter_subset_right
  exact le_trans (by omega) (sum_le_sum_of_subset (f := fun b => (common G u b).card - 3) sub)

/-- Adjacent partners see disjoint subsets of the high mates. Each
remaining high mate still contributes at least one unit to the mass. -/
private theorem edge_cost (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hu : ¬ GoodRoot G u) {x y : V} (hx : x ∈ partners G univ u)
    (hy : y ∈ partners G univ u) (e : G.Adj x y) :
    4 ≤ mass G u ∧ 4 + (highMates G u).card ≤ mass G u +
      (links G (highMates G u) x).card + (links G (highMates G u) y).card := by
  let A := links G (highMates G u) x
  let B := links G (highMates G u) y
  have hd : Disjoint A B := Finset.disjoint_left.mpr fun _ ha hb =>
    no_tri hG e (mem_links.mp ha).1 (mem_links.mp hb).1
  have sub : A ∪ B ⊆ highMates G u := union_subset inter_subset_right inter_subset_right
  have rest (b : V) (hb : b ∈ highMates G u \ (A ∪ B)) : 1 ≤ (common G u b).card - 3 := by
    have := (mem_highMates.mp (mem_sdiff.mp hb).1).2
    omega
  have n := sum_le_sum rest
  rw [sum_const, smul_eq_mul, mul_one] at n
  have h := sum_sdiff sub (f := fun b => (common G u b).card - 3)
  have hc := card_sdiff_add_card_eq_card sub
  rw [sum_union hd] at h
  rw [card_union_of_disjoint hd] at hc
  have := needs_two hG hr hu hx hy e
  have := needs_two hG hr hu hy hx e.symm
  unfold mass
  unfold A B at n h hc
  omega

/-- The 72 incidences from the neighbourhood into the exterior
pay for the threes and all high mates, with one refund per partner. -/
theorem column_count (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9) (u : V) :
    (threes G u).card + (highMates G u).card + mass G u ≤ 12 + (partners G univ u).card := by
  have h30 : (exterior G u).card = 30 := (core_properties hG (hr u)).1
  have h72 : (∑ b ∈ exterior G u, (common G u b).card) = 72 := by
    calc
      _ = ∑ b ∈ exterior G u, (links G (G.neighborFinset u) b).card :=
        sum_congr rfl fun _ _ => congrArg card (inter_comm _ _)
      _ = ∑ _a ∈ G.neighborFinset u, 8 :=
        (swap_cards _ _).trans (sum_congr rfl fun _ ha => eight_in_core hG hr ha)
      _ = 72 := by rw [sum_const, smul_eq_mul, card_neighborFinset_eq_degree, hr u]
  have step (b : V) (hb : b ∈ exterior G u) :
      2 + (if (common G u b).card = 3 then 1 else 0) +
      (if b ∈ highMates G u then 1 + ((common G u b).card - 3) else 0) ≤
      (common G u b).card + (if (common G u b).card = 1 then 1 else 0) := by
    have hpos : 0 < (common G u b).card := codegree_pos hG hr u ⟨b, hb⟩
    by_cases h : b ∈ highMates G u
    · have := (mem_highMates.mp h).2
      rw [ite_eq_left h]
      split_ifs <;> omega
    rw [ite_eq_right h]
    split_ifs <;> omega
  have sub : highMates G u ⊆ exterior G u := fun _ hb => high_exterior hG hb
  have h := sum_le_sum step
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, h72, ← card_filter,
    ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr sub, sum_add_distrib,
    sum_const, sum_const, ← card_filter, h30] at h
  simp only [smul_eq_mul, mul_one] at h
  have sub' : partners G (exterior G u) u ⊆ partners G univ u :=
    filter_subset_filter _ (subset_univ _)
  have := card_le_card sub'
  unfold partners at this
  unfold threes mass partners
  omega

/-- Three free rows need at least fifteen threes. Four need sixteen. -/
private theorem free_bound (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hu : ¬ GoodRoot G u) :
    (3 ≤ (freeRows G u).card → 15 ≤ (threes G u).card) ∧
    (4 ≤ (freeRows G u).card → 16 ≤ (threes G u).card) := by
  have row (x : V) (hx : x ∈ freeRows G u) : (links G (threes G u) x).card = 8 := by
    obtain ⟨hs, h0⟩ := mem_filter.mp hx
    have hp := sub_partners G u hs
    obtain ⟨h8, h24⟩ := partner_row hG hr hu hp
    have cap3 (b : V) (hb : b ∈ wing G x u) : (common G u b).card ≤ 3 := by
      by_contra! h4
      have := card_pos.mpr ⟨b, in_mates hG hr hp hb h4⟩
      omega
    have all3 := (sum_eq_sum_iff_of_le cap3).mp (le_antisymm (sum_le_sum cap3)
      (by rw [sum_const, smul_eq_mul, h8]; exact h24))
    have sub : wing G x u ⊆ links G (threes G u) x := by
      intro b hb
      obtain ⟨hxb, hub⟩ := mem_wing.mp hb
      have hne : b ≠ u := by
        rintro rfl
        exact ((mem_exterior G).mp (partner_exterior hG hr hp)).2 hxb.symm
      exact mem_links.mpr ⟨hxb, mem_filter.mpr ⟨(mem_exterior G).mpr ⟨hne, hub⟩, all3 b hb⟩⟩
    have rev : links G (threes G u) x ⊆ wing G x u := fun _ hb =>
      mem_wing.mpr ⟨(mem_links.mp hb).1, ((mem_exterior G).mp
        (mem_filter.mp (mem_links.mp hb).2).1).2⟩
    exact (congrArg card (Subset.antisymm rev sub)).trans h8
  have test (n : ℕ) (hn : n ≤ (freeRows G u).card) :
      8 * n ≤ (threes G u).card + n.choose 2 * 3 ∧
      16 * n ≤ 3 * (threes G u).card + n.choose 2 * 3 := by
    obtain ⟨S, hs, hS⟩ := exists_subset_card_eq hn
    have hd : Disjoint S (high G) := Finset.disjoint_left.mpr fun x hx => by
      obtain ⟨_, _, h⟩ := mem_biUnion.mp (mem_filter.mp (hs hx)).1
      exact (mem_sdiff.mp h).2
    rw [← hS]
    exact row_bounds (fun x hx => row x (hs hx)) (by simp [Finset.disjoint_iff_inter_eq_empty.mp hd])
  constructor
  · intro h
    have a := (test 3 h).1
    change 24 ≤ (threes G u).card + 9 at a
    omega
  intro h
  have a := (test 4 h).2
  change 64 ≤ 3 * (threes G u).card + 18 at a
  omega

/-! ## Count the places used by service and adjacency -/

private def used (G : SimpleGraph V) [DecidableRel G.Adj] (u w : V) :=
  (served G u w \ high G) ∪ links G (outsideRoots G u) w

private theorem used_data (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hw : w ∈ highMates G u) :
    used G u w ⊆ outsideRoots G u ∧
    (used G u w).card = (served G u w \ high G).card + (links G (outsideRoots G u) w).card ∧
    (∀ x ∈ used G u w, common G u x ⊆ wing G u w) ∧
    (used G u w).card ≤ (wing G u w).card := by
  have sub : used G u w ⊆ outsideRoots G u :=
    union_subset (fun _ h => mem_biUnion.mpr ⟨w, hw, h⟩) inter_subset_right
  have mates (x : V) (hx : x ∈ used G u w) : common G u x ⊆ wing G u w := by
    rcases mem_union.mp hx with h | h
    · exact served_mates hG hr (mem_highMates.mp hw).1 (mem_sdiff.mp h).1
    exact mates_in_wing hG (mem_wing.mpr ⟨(mem_links.mp h).1,
      ((mem_exterior G).mp (partner_exterior hG hr (sub_partners G u (sub hx)))).2⟩)
  refine ⟨sub, card_union_of_disjoint ?_, mates, ?_⟩
  · exact Finset.disjoint_left.mpr fun _ h k => ((mem_exterior G).mp
      (partner_exterior hG hr (mem_inter.mp (mem_sdiff.mp h).1).2)).2 (mem_links.mp k).1
  rw [← mate_count hG hr (sub.trans (sub_partners G u))]
  apply card_le_card
  intro a ha
  obtain ⟨x, hx, hxa⟩ := mem_biUnion.mp ha
  exact mates x hx hxa

private theorem total_used (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (outsideRoots G u).card ≤ ∑ w ∈ highMates G u, (served G u w \ high G).card :=
  card_biUnion_le

private theorem places (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9) (u : V) :
    (outsideRoots G u).card + hits G u + mass G u ≤ 6 * (highMates G u).card := by
  have step (w : V) (hw : w ∈ highMates G u) :
      (served G u w \ high G).card + (links G (outsideRoots G u) w).card +
        ((common G u w).card - 3) ≤ 6 := by
    obtain ⟨_, hc, _, hl⟩ := used_data hG hr hw
    have := wing_size hr u w
    have := (mem_highMates.mp hw).2
    omega
  have h := sum_le_sum step
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul] at h
  have := total_used G u
  unfold hits mass
  omega

private theorem count_free (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (outsideRoots G u).card ≤ hits G u + (freeRows G u).card := by
  have step (x : V) (_ : x ∈ outsideRoots G u) :
      1 ≤ (links G (highMates G u) x).card +
        if (links G (highMates G u) x).card = 0 then 1 else 0 := by split <;> omega
  have h := sum_le_sum step
  rw [sum_const, smul_eq_mul, mul_one, sum_add_distrib, swap_cards, ← card_filter] at h
  exact h

/-- With three high mates, eight roots would require an edge. Charge
the two ends of this edge separately from the other nonempty rows. -/
theorem degree_three_seven (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (hd : (highMates G u).card = 3) :
    (outsideRoots G u).card ≤ 7 := by
  by_contra! h8
  have sub := sub_partners G u
  have hi : ¬ stable G (outsideRoots G u) := fun h =>
    (five_of_stable hG hr sub h).not_gt (by omega)
  unfold stable at hi
  push Not at hi
  obtain ⟨x, hx, y, hy, e⟩ := hi
  obtain ⟨hm, he⟩ := edge_cost hG hr (hn u) (sub hx) (sub hy) e
  let f (z : V) := (links G (highMates G u) z).card
  have step (z : V) (_ : z ∈ outsideRoots G u) :
      1 + (if z = x then f z else 0) + (if z = y then f z else 0) ≤
      f z + (if f z = 0 then 1 else 0) + (if z = x then 1 else 0) +
        (if z = y then 1 else 0) := by
    by_cases hzx : z = x
    · have hzy : z ≠ y := fun h => e.ne (hzx.symm.trans h)
      simp only [ite_eq_left hzx, ite_eq_right hzy]
      omega
    simp only [ite_eq_right hzx]
    split_ifs <;> omega
  have h := sum_le_sum step
  simp only [sum_add_distrib, sum_ite_eq', ite_eq_left hx, ite_eq_left hy, sum_const, smul_eq_mul,
    mul_one] at h
  unfold f at h
  rw [swap_cards, ← card_filter] at h
  have hp := places hG hr u
  unfold hits at hp
  have hf : 3 ≤ (freeRows G u).card := by unfold freeRows; omega
  have := (free_bound hG hr (hn u)).1 hf
  have := column_count hG hr u
  have := partner_bound hG hr univ u
  omega

/-! ## Two high mates -/


/-- Reverse the pair again. Of the unused rows on the w side, any
outside roots in R have capacity one instead of three. -/
private theorem service_cost (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (hd : (highMates G u).card = 2)
    (hm : stable G (highMates G u)) (hw : w ∈ highMates G u)
    {R : Finset V} (hs : R ⊆ links G (outsideRoots G u) w)
    (hi : ∀ a ∈ R, ∀ x ∈ served G u w \ high G, ¬ G.Adj a x) :
    3 * (served G u w \ high G).card + 2 * R.card +
      2 * ((common G u w).card - 3) ≤ 12 := by
  let S := served G u w \ high G
  let A := wing G w u
  let B := wing G u w
  let T := S.biUnion (common G w)
  have hne := (mem_highMates.mp hw).1
  have hS : S ⊆ served G w u := by
    rw [show served G w u = served G u w from inter_comm _ _]
    exact sdiff_subset
  have hp : S ⊆ partners G univ w := hS.trans inter_subset_left
  have ht : T ⊆ A := by
    intro a ha
    obtain ⟨x, hx, hxa⟩ := mem_biUnion.mp ha
    exact served_mates hG hr hne.symm (hS hx) hxa
  have cov : B ⊆ (A \ T).biUnion (links G B) := by
    intro y hy
    have hym : y ∉ S := fun h =>
      ((mem_exterior G).mp (partner_exterior hG hr (mem_inter.mp (hS h)).2)).2 (mem_wing.mp hy).1
    obtain ⟨a, ha, hat⟩ := Ramsey310EightPairs.unused_neighbor hG hr hp
      (served_stable hG hr hn hd.le hw) hym (mem_wing.mp hy).2
    exact mem_biUnion.mpr ⟨a, mem_sdiff.mpr ⟨mates_in_wing hG hy ha, hat⟩,
      mem_links.mpr ⟨(mem_common.mp ha).2.symm, hy⟩⟩
  have part (a : V) (ha : a ∈ R) := sub_partners G u (mem_links.mp (hs ha)).2
  have sub : R ⊆ A \ T := by
    intro a ha
    refine mem_sdiff.mpr ⟨mem_wing.mpr ⟨(mem_links.mp (hs ha)).1,
      ((mem_exterior G).mp (partner_exterior hG hr (part a ha))).2⟩, ?_⟩
    intro h
    obtain ⟨x, hx, hxa⟩ := mem_biUnion.mp h
    exact hi a ha x hx (mem_common.mp hxa).2.symm
  have row (a : V) (ha : a ∈ A \ T) :
      (links G B a).card + (if a ∈ R then 2 else 0) ≤ 3 := by
    have le : (links G B a).card ≤ (common G u a).card := by
      apply card_le_card
      intro b hb
      obtain ⟨hab, hbu⟩ := mem_links.mp hb
      exact mem_common.mpr ⟨(mem_wing.mp hbu).1, hab⟩
    split
    · rename_i har
      have h1 : (common G u a).card = 1 := (mem_filter.mp (part a har)).2
      omega
    have hwa := (mem_wing.mp (mem_sdiff.mp ha).1).1
    have hua : u ≠ a := by
      rintro rfl
      exact ((mem_exterior G).mp (high_exterior hG hw)).2 hwa.symm
    by_contra! h4
    exact hm w hw a (mem_highMates.mpr ⟨hua, by omega⟩) hwa
  have h := sum_le_sum row
  rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr sub,
    sum_const, sum_const, smul_eq_mul, smul_eq_mul] at h
  have low := (card_le_card cov).trans card_biUnion_le
  have eq := card_sdiff_add_card_eq_card ht
  have hT : T.card = (served G u w \ high G).card := mate_count hG hr hp
  have hA : A.card + (common G u w).card = 9 := by
    rw [common, inter_comm]
    exact wing_size hr w u
  have hB : B.card + (common G u w).card = 9 := wing_size hr u w
  have := (mem_highMates.mp hw).2
  omega

private theorem two_mates {z : V} (hd : (highMates G u).card = 2)
    (hw : w ∈ highMates G u) (hz : z ∈ highMates G u) (hne : w ≠ z) :
    highMates G u = {w, z} := by
  refine (eq_of_subset_of_card_le (insert_subset hw (singleton_subset_iff.mpr hz)) ?_).symm
  rw [hd, card_pair_eq_two_iff.mpr hne]

/-- If the two high mates are adjacent, a served root seeing one
of them uses a place outside both common neighbourhoods. -/
private theorem adjacent_mates (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    {z : V} (hd : (highMates G u).card = 2)
    (hw : w ∈ highMates G u) (hz : z ∈ highMates G u) (e : G.Adj w z) :
    (links G (outsideRoots G u) w).card + (common G u w).card + (common G u z).card ≤ 9 := by
  let R := links G (outsideRoots G u) w
  have sub : R ⊆ partners G univ u := inter_subset_right.trans (sub_partners G u)
  have he := two_mates hd hw hz e.ne
  have into : R.biUnion (common G u) ⊆
      G.neighborFinset u \ (common G u w ∪ common G u z) := by
    intro a ha
    obtain ⟨x, hx, hxa⟩ := mem_biUnion.mp ha
    have hxu := ((mem_exterior G).mp (partner_exterior hG hr (sub hx))).2
    obtain ⟨hwx, hs⟩ := mem_links.mp hx
    have haw := mates_in_wing hG (mem_wing.mpr ⟨hwx, hxu⟩) hxa
    obtain ⟨b, hb, hxb⟩ := mem_biUnion.mp hs
    rw [he, mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl
    · exact False.elim (((mem_exterior G).mp
        (partner_exterior hG hr (mem_inter.mp (mem_sdiff.mp hxb).1).2)).2 hwx)
    have haz := served_mates hG hr (mem_highMates.mp hz).1 (mem_sdiff.mp hxb).1 hxa
    exact mem_sdiff.mpr ⟨(mem_inter.mp hxa).1, fun h => (mem_union.mp h).elim
      (fun h' => (mem_wing.mp haw).2 (mem_common.mp h').2)
      (fun h' => (mem_wing.mp haz).2 (mem_common.mp h').2)⟩
  have hdj : Disjoint (common G u w) (common G u z) :=
    Finset.disjoint_left.mpr fun _ ha hb => no_tri hG e (mem_common.mp ha).2 (mem_common.mp hb).2
  have allsub : common G u w ∪ common G u z ⊆ G.neighborFinset u :=
    union_subset inter_subset_left inter_subset_left
  have h := card_le_card into
  rw [mate_count hG hr sub] at h
  have hc := card_sdiff_add_card_eq_card allsub
  rw [card_union_of_disjoint hdj, card_neighborFinset_eq_degree, hr u] at hc
  unfold R at h
  omega

/-- At degree two, an edge among served roots forces both codegrees
to be at least five. Reversing the pair then leaves at most two roots
on either side. -/
private theorem stable_five (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (hd : (highMates G u).card = 2)
    (h5 : 5 ≤ (outsideRoots G u).card) : stable G (outsideRoots G u) := by
  intro s hs t ht e
  obtain ⟨w, hw, hsw⟩ := mem_biUnion.mp hs
  obtain ⟨z, hz, htz⟩ := mem_biUnion.mp ht
  have hwz : w ≠ z := by
    rintro rfl
    exact served_stable hG hr hn hd.le hw s hsw t htz e
  have he := two_mates hd hw hz hwz
  have h5z := (cross_five hG hr (hn s) he hsw (sub_partners G u ht) e).2
  have h5w := (cross_five hG hr (hn t) (he.trans (Finset.pair_comm w z)) htz
    (sub_partners G u hs) e.symm).2
  have hall (a : V) (ha : a ∈ highMates G u) : 5 ≤ (common G u a).card := by
    rw [he, mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact h5w
    exact h5z
  have hm : stable G (highMates G u) := by
    intro a ha b hb hab
    have := local_cap hG hr hall ha hab
    have := hall b hb
    omega
  have step (a : V) (ha : a ∈ highMates G u) : (served G u a \ high G).card ≤ 2 := by
    have := service_cost hG hr hn hd hm ha (empty_subset _) (by simp)
    have := hall a ha
    omega
  have h := sum_le_sum step
  rw [sum_const, smul_eq_mul, hd] at h
  have := total_used G u
  omega

private theorem hit_limit (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (hd : (highMates G u).card = 2)
    (h5 : 5 ≤ (outsideRoots G u).card) :
    2 ≤ mass G u ∧ hits G u ≤ 2 ∧ (4 ≤ mass G u → hits G u = 0) := by
  have low (w : V) (hw : w ∈ highMates G u) : 1 ≤ (common G u w).card - 3 := by
    have := (mem_highMates.mp hw).2
    omega
  have hl := sum_le_sum low
  rw [sum_const, smul_eq_mul, hd] at hl
  change 2 ≤ mass G u at hl
  refine ⟨hl, ?_⟩
  by_cases hm : stable G (highMates G u)
  · have hi := stable_five hG hr hn hd h5
    have step (w : V) (hw : w ∈ highMates G u) :=
      service_cost hG hr hn hd hm hw Subset.rfl fun a ha x hx =>
        hi a (mem_links.mp ha).2 x (mem_biUnion.mpr ⟨w, hw, hx⟩)
    have h := sum_le_sum step
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
      sum_const, smul_eq_mul, hd] at h
    have := total_used G u
    unfold hits mass at *
    omega
  unfold stable at hm
  push Not at hm
  obtain ⟨w, hw, z, hz, e⟩ := hm
  have := adjacent_mates hG hr hd hw hz e
  have := adjacent_mates hG hr hd hz hw e.symm
  have := (mem_highMates.mp hw).2
  have := (mem_highMates.mp hz).2
  unfold mass hits
  rw [two_mates hd hw hz e.ne]
  simp only [sum_insert (show w ∉ ({z} : Finset V) by simpa using e.ne), sum_singleton]
  omega

/-- Five outside roots at degree two leave too many rows of eight
for the number of threes. -/
theorem degree_two_four (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (hd : (highMates G u).card = 2) :
    (outsideRoots G u).card ≤ 4 := by
  by_contra! h5
  have heq : (outsideRoots G u).card = 5 := le_antisymm (degree_two_five hG hr hn hd) h5
  obtain ⟨hl, hj, h0⟩ := hit_limit hG hr hn hd heq.ge
  have hf := count_free G u
  obtain ⟨h3, h4⟩ := free_bound hG hr (hn u)
  have hc := column_count hG hr u
  by_cases hm : 4 ≤ mass G u
  · have := h0 hm
    have := h4 (by omega)
    have := partner_bound hG hr univ u
    omega
  have hi : stable G (partners G univ u) := fun x hx y hy e =>
    hm (edge_cost hG hr (hn u) hx hy e).1
  have := five_of_stable hG hr Subset.rfl hi
  have := h3 (by omega)
  omega

/-! ## One unit saved per high pair -/

/-- Each high pair has an endpoint with positive credit. Use only
one unit at that endpoint in the final doubled cover. -/
private theorem marked (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (p : V × V) (hp : p ∈ highPairs G) :
    1 ≤ min 1 (pay G p.1) + min 1 (pay G p.2) := by
  have := pair_credit hG hr hn p hp
  omega

/-- Simultaneous failure of the regular 53/50 tests forces at least
twelve sorted high pairs, without a matching or codegree hypothesis. -/
theorem twelve_pairs (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) : 12 ≤ (highPairs G).card := by
  have step (u : V) (hu : u ∈ high G) :
      (outsideRoots G u).card + 2 + (highMates G u).card * min 1 (pay G u) ≤
        4 * (highMates G u).card := by
    have hc := endpoint_capacity hG hr hn u hu
    have h9 := (card_le_card (sub_partners G u)).trans (partner_bound hG hr univ u)
    have le : (highMates G u).card * min 1 (pay G u) ≤ (highMates G u).card := by
      simpa using Nat.mul_le_mul_left (highMates G u).card (min_le_left 1 (pay G u))
    by_cases h1 : (highMates G u).card = 1
    · unfold pay credit
      rw [h1, one_mul]
      split_ifs <;> omega
    by_cases h2 : (highMates G u).card = 2
    · have := degree_two_four hG hr hn h2
      omega
    by_cases h3 : (highMates G u).card = 3
    · have := degree_three_seven hG hr hn h3
      omega
    omega
  have h := sum_le_sum step
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, sum_degrees] at h
  have hc := sum_le_sum (marked hG hr hn)
  rw [sum_const, smul_eq_mul, mul_one, weighted_degrees G (fun u => min 1 (pay G u))] at hc
  have := double_cover hG hr hn
  have part := card_sdiff_add_card_eq_card (subset_univ (high G))
  rw [card_univ, Fintype.card_fin] at part
  omega

end AutoMath.Ramsey310ElevenPairs
