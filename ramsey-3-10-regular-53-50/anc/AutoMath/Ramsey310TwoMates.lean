import AutoMath.Ramsey310PartnerMatching
import AutoMath.Ramsey310TwoLeaves

/-!
# Two high mates at a failed 53/50 root

Suppose at least three distinct outside roots are served through u.
Two free rows would force every other partner to hit a high mate.
The two surviving numerical profiles both have thirteen threes.
A third served row excludes mass two, and a partner edge excludes
mass four. The nonfree served roots then reserve at least two distinct
neighbours of u missed by both mates, forcing the mates to be nonadjacent.
Only the test at u is assumed to fail.
-/

open Finset SimpleGraph

namespace AutoMath.Ramsey310TwoMates

open Ramsey310SecondRoot Ramsey310RegularExterior Ramsey310HighPairs
open Ramsey310FullRoot (V links mem_links stable no_tri)
open Ramsey310SevenPairs (partner_exterior)
open Ramsey310EightPairs (mate_count)
open Ramsey310UncappedPairs (served_mates)
open Ramsey310PartnerRows (five_of_stable)
open Ramsey310NinePairs (threes)
open Ramsey310TenPairs (highMates mem_highMates outsideRoots)
open Ramsey310ElevenPairs (mass freeRows sub_partners partner_row column_count)
open Ramsey310PartnerMatching (allHits all_places weight row_cost edge_budget edge_row
  two_free third_row)

variable {G : SimpleGraph V} [DecidableRel G.Adj] {u x w z : V}

/-- The high entries pay for all places outside the threes. -/
private theorem outside_cost (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hu : ¬ GoodRoot G u) (hx : x ∈ partners G univ u) :
    (wing G x u \ threes G u).card ≤ (links G (highMates G u) x).card + weight G u x := by
  have sub : links G (threes G u) x ⊆ wing G x u ∩ threes G u := by
    intro b hb
    obtain ⟨e, ht⟩ := mem_links.mp hb
    exact mem_inter.mpr ⟨mem_wing.mpr ⟨e, ((mem_exterior G).mp (mem_filter.mp ht).1).2⟩, ht⟩
  have := card_le_card sub
  have := card_sdiff_add_card_inter (wing G x u) (threes G u)
  have := (partner_row hG hr hu hx).1
  have := (row_cost hG hr hu hx).2
  omega

private theorem full (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hu : ¬ GoodRoot G u) (hx : x ∈ partners G univ u)
    (h0 : (links G (highMates G u) x).card = 0) : wing G x u ⊆ threes G u := by
  have h := outside_cost hG hr hu hx
  rw [h0, weight, card_eq_zero.mp h0, sum_empty] at h
  exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))

/-- Fix any two free rows. The third partner need neither be served
nor lie outside the high endpoints. -/
theorem two_free_third (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hu : ¬ GoodRoot G u) {A : Finset V} (ha : A ⊆ freeRows G u) (h2 : A.card = 2)
    (hx : x ∈ partners G univ u) (hne : x ∉ A) :
    16 ≤ (threes G u).card + (wing G x u \ threes G u).card := by
  rw [add_comm]
  refine Ramsey310TwoLeaves.third_partner hG hr hu h2 ?_ ?_ hx hne
  · intro p hp
    have hs := (mem_filter.mp (ha hp)).1
    obtain ⟨_, _, h⟩ := mem_biUnion.mp hs
    exact mem_sdiff.mpr ⟨sub_partners G u hs, (mem_sdiff.mp h).2⟩
  · intro p hp
    obtain ⟨hs, h0⟩ := mem_filter.mp (ha hp)
    exact full hG hr hu (sub_partners G u hs) h0

private theorem other_hits (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hu : ¬ GoodRoot G u) {A : Finset V} (ha : A ⊆ freeRows G u) (h2 : A.card = 2)
    (ht : (threes G u).card < 16) : (partners G univ u).card ≤ allHits G u + 2 := by
  have sub : A ⊆ partners G univ u := ha.trans ((filter_subset _ _).trans (sub_partners G u))
  have hit (p : V) (hp : p ∈ partners G univ u \ A) :
      1 ≤ (links G (highMates G u) p).card := by
    obtain ⟨hq, hn⟩ := mem_sdiff.mp hp
    have bound := two_free_third hG hr hu ha h2 hq hn
    by_contra! h
    have he := full hG hr hu hq (by omega)
    rw [sdiff_eq_empty_iff_subset.mpr he, card_empty] at bound
    omega
  have count : (∑ _p ∈ partners G univ u \ A, 1) ≤ allHits G u :=
    (sum_le_sum hit).trans (sum_le_sum_of_subset sdiff_subset)
  rw [sum_const, smul_eq_mul, mul_one] at count
  have := card_sdiff_add_card_eq_card sub
  omega

/-- At least six partners force an edge. Its two rows need four units
of mass. Together with a free row they also need 18 − m threes when
there are two high mates. -/
private theorem many_partners (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hu : ¬ GoodRoot G u) (hd : (highMates G u).card = 2) (hf : 2 ≤ (freeRows G u).card)
    (hq : 6 ≤ (partners G univ u).card) :
    4 ≤ mass G u ∧ 18 ≤ (threes G u).card + mass G u := by
  have hi : ¬ stable G (partners G univ u) := fun h =>
    (five_of_stable hG hr Subset.rfl h).not_gt hq
  unfold stable at hi
  push Not at hi
  obtain ⟨a, ha, b, hb, e⟩ := hi
  obtain ⟨p, hp⟩ := card_pos.mp (show 0 < (freeRows G u).card by omega)
  have disj : Disjoint (links G (highMates G u) a) (links G (highMates G u) b) :=
    Finset.disjoint_left.mpr fun _ hx hy => no_tri hG e (mem_links.mp hx).1 (mem_links.mp hy).1
  have sub : links G (highMates G u) a ∪ links G (highMates G u) b ⊆ highMates G u :=
    union_subset inter_subset_right inter_subset_right
  have hits := card_le_card sub
  rw [card_union_of_disjoint disj, hd] at hits
  obtain ⟨wa, ra⟩ := edge_row hG hr hu ha hb e
  obtain ⟨wb, rb⟩ := edge_row hG hr hu hb ha e.symm
  have := (edge_budget hG e u).1
  have := third_row hG hr hu ha hb e hp
  omega

private theorem profiles {m q t j s : ℕ} (hs : 3 ≤ s) (hm : 2 ≤ m) (hq : q ≤ 9)
    (ht : 13 ≤ t) (cols : t + 2 + m ≤ 12 + q) (places : s + j + m ≤ 12)
    (many : 6 ≤ q → 4 ≤ m) (hits : t < 16 → q ≤ j + 2) :
    (m = 2 ∧ q = 5 ∧ t = 13) ∨ (m = 4 ∧ q = 7 ∧ t = 13) := by
  have small : t < 16 := by omega
  have := hits small
  omega

/-- A served root misses at least its serving mate, saving one hit
and at least one unit of weight. -/
private theorem served_cost (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hu : ¬ GoodRoot G u) (hd : (highMates G u).card = 2) (hx : x ∈ outsideRoots G u) :
    (wing G x u \ threes G u).card ≤ mass G u := by
  obtain ⟨b, hb, hxb⟩ := mem_biUnion.mp hx
  have miss := ((mem_exterior G).mp
    (partner_exterior hG hr (mem_inter.mp (mem_sdiff.mp hxb).1).2)).2
  have hn : b ∉ links G (highMates G u) x := fun h => miss (mem_links.mp h).1.symm
  have sub := insert_subset hb (show links G (highMates G u) x ⊆ highMates G u from
    inter_subset_right)
  have hc := card_le_card sub
  rw [card_insert_of_notMem hn, hd] at hc
  have hw := sum_le_sum_of_subset (f := fun a => (common G u a).card - 3) sub
  rw [sum_insert hn] at hw
  change _ + weight G u x ≤ mass G u at hw
  have := (mem_highMates.mp hb).2
  have := outside_cost hG hr hu (sub_partners G u hx)
  omega

/-- At a failed root with two high mates, at least three distinct served
outside roots force all but at most one of them to see a high mate. -/
theorem freeRows_le_one (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hu : ¬ GoodRoot G u) (hd : (highMates G u).card = 2)
    (hs : 3 ≤ (outsideRoots G u).card) : (freeRows G u).card ≤ 1 := by
  by_contra! hf
  obtain ⟨A, ha, h2⟩ := exists_subset_card_eq hf
  have hm : 2 ≤ mass G u := by
    have step (b : V) (hb : b ∈ highMates G u) : 1 ≤ (common G u b).card - 3 := by
      have := (mem_highMates.mp hb).2
      omega
    have h := sum_le_sum step
    rw [sum_const, smul_eq_mul, mul_one, hd] at h
    exact h
  have cols := column_count hG hr u
  have places := all_places hG hr u
  rw [hd] at cols places
  have many := many_partners hG hr hu hd hf
  rcases profiles hs hm (partner_bound hG hr univ u) (two_free hG hr hu hf) cols places
      (fun h => (many h).1) (other_hits hG hr hu ha h2) with ⟨m, _, t⟩ | ⟨m, q, t⟩
  · obtain ⟨x, hx, hne⟩ := exists_mem_notMem_of_card_lt_card
      (show A.card < (outsideRoots G u).card by omega)
    have := two_free_third hG hr hu ha h2 (sub_partners G u hx) hne
    have := served_cost hG hr hu hd hx
    omega
  · have := (many (by omega)).2
    omega

/-! ## Counting all nonfree served roots together -/

private theorem avoids (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hd : (highMates G u).card = 2) (hx : x ∈ outsideRoots G u \ freeRows G u)
    {a : V} (ha : a ∈ common G u x) (hw : w ∈ highMates G u) : ¬ G.Adj w a := by
  obtain ⟨hs, hn⟩ := mem_sdiff.mp hx
  have pos : 0 < (links G (highMates G u) x).card :=
    Nat.pos_of_ne_zero fun h => hn (mem_filter.mpr ⟨hs, h⟩)
  obtain ⟨c, hc⟩ := card_pos.mp pos
  obtain ⟨e, hm⟩ := mem_links.mp hc
  obtain ⟨b, hb, hxb⟩ := mem_biUnion.mp hs
  have serv := (mem_sdiff.mp hxb).1
  have miss := ((mem_exterior G).mp (partner_exterior hG hr (mem_inter.mp serv).2)).2
  have ne : b ≠ c := by rintro rfl; exact miss e.symm
  have pair : highMates G u = {b, c} := by
    refine (eq_of_subset_of_card_le (insert_subset hb (singleton_subset_iff.mpr hm)) ?_).symm
    rw [hd, card_pair_eq_two_iff.mpr ne]
  rw [pair, mem_insert, mem_singleton] at hw
  rcases hw with rfl | rfl
  · exact (mem_wing.mp (served_mates hG hr (mem_highMates.mp hb).1 serv ha)).2
  · exact no_tri hG e (mem_common.mp ha).2

/-- One common neighbour with u per nonfree served root, avoiding
both mates. This count alone does not require failure at u. -/
theorem joint_places (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hd : (highMates G u).card = 2) (hw : w ∈ highMates G u) (hz : z ∈ highMates G u) :
    (outsideRoots G u \ freeRows G u).card + (common G u w ∪ common G u z).card ≤ 9 := by
  let R := outsideRoots G u \ freeRows G u
  have sub : R ⊆ partners G univ u := sdiff_subset.trans (sub_partners G u)
  have into : R.biUnion (common G u) ⊆
      G.neighborFinset u \ (common G u w ∪ common G u z) := by
    intro a ha
    obtain ⟨p, hp, hpa⟩ := mem_biUnion.mp ha
    have miss {b : V} (hb : b ∈ highMates G u) := avoids hG hr hd hp hpa hb
    exact mem_sdiff.mpr ⟨(mem_inter.mp hpa).1, fun h => (mem_union.mp h).elim
      (fun h' => miss hw (mem_common.mp h').2)
      (fun h' => miss hz (mem_common.mp h').2)⟩
  have bound := card_le_card into
  rw [mate_count hG hr sub] at bound
  have allsub : common G u w ∪ common G u z ⊆ G.neighborFinset u :=
    union_subset inter_subset_left inter_subset_left
  have hc := card_sdiff_add_card_eq_card allsub
  rw [card_neighborFinset_eq_degree, hr u] at hc
  exact (Nat.add_le_add_right bound _).trans_eq hc

/-- The two mates cannot be adjacent. Otherwise their disjoint common
neighbourhoods with u would leave at most one place for nonfree roots. -/
theorem mates_nonadjacent (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hu : ¬ GoodRoot G u) (hd : (highMates G u).card = 2)
    (hs : 3 ≤ (outsideRoots G u).card) (hw : w ∈ highMates G u) (hz : z ∈ highMates G u) :
    ¬ G.Adj w z := by
  intro e
  have disj : Disjoint (common G u w) (common G u z) :=
    Finset.disjoint_left.mpr fun _ ha hb => no_tri hG e (mem_common.mp ha).2 (mem_common.mp hb).2
  have bound := joint_places hG hr hd hw hz
  rw [card_union_of_disjoint disj] at bound
  have := card_sdiff_add_card_eq_card (show freeRows G u ⊆ outsideRoots G u from filter_subset _ _)
  have := freeRows_le_one hG hr hu hd hs
  have := (mem_highMates.mp hw).2
  have := (mem_highMates.mp hz).2
  omega

end AutoMath.Ramsey310TwoMates
