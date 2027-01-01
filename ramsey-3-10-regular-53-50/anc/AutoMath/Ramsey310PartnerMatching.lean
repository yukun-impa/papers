import AutoMath.Ramsey310ElevenPairs

/-!
# Six outside roots at an endpoint with three high mates

Count hits on the high mates by *all* codegree-one partners. When the
total excess is small, the partners induce a matching and isolates.
Charge the matching twice, first on all partners and then on the served
roots alone. At the last two profiles the rows of an edge and one free
row need at least fourteen threes, but there are at most twelve.
-/

open Finset SimpleGraph

namespace AutoMath.Ramsey310PartnerMatching

open Ramsey310SecondRoot Ramsey310RegularExterior Ramsey310HighPairs Ramsey310SixPairs
open Ramsey310FullRoot (V links mem_links no_tri stable extend swap_links swap_cards)
open Ramsey310PrivateMates (mates_in_wing)
open Ramsey310SevenPairs (partner_exterior)
open Ramsey310EightPairs (mate_count)
open Ramsey310UncappedPairs (served_mates)
open Ramsey310PartnerRows (row_bounds five_of_stable)
open Ramsey310NinePairs (threes)
open Ramsey310TenPairs (highMates mem_highMates outsideRoots)
open Ramsey310ElevenPairs (mass freeRows sub_partners high_exterior partner_row column_count)

variable {G : SimpleGraph V} [DecidableRel G.Adj] {u x y : V}

/-- Hits on high mates from every partner, including unserved partners. -/
def allHits (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :=
  ∑ x ∈ partners G univ u, (links G (highMates G u) x).card

/-- For a fixed high mate w, the served roots and the partners adjacent
to w form disjoint sets. Their unique common neighbours with u all lie
in the u-wing and are distinct even across the two sets. -/
theorem all_places (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9) (u : V) :
    (outsideRoots G u).card + allHits G u + mass G u ≤ 6 * (highMates G u).card := by
  let Q := partners G univ u
  have step (w : V) (hw : w ∈ highMates G u) :
      (served G u w \ high G).card + (links G Q w).card + ((common G u w).card - 3) ≤ 6 := by
    let F := served G u w \ high G
    let A := F ∪ links G Q w
    have sub : A ⊆ Q := union_subset (sdiff_subset.trans inter_subset_left) inter_subset_right
    have hd : Disjoint F (links G Q w) := Finset.disjoint_left.mpr fun _ hx hy =>
      ((mem_exterior G).mp (partner_exterior hG hr (mem_inter.mp (mem_sdiff.mp hx).1).2)).2
        (mem_links.mp hy).1
    have into : A.biUnion (common G u) ⊆ wing G u w := by
      intro a ha
      obtain ⟨b, hb, hba⟩ := mem_biUnion.mp ha
      rcases mem_union.mp hb with h | h
      · exact served_mates hG hr (mem_highMates.mp hw).1 (mem_sdiff.mp h).1 hba
      obtain ⟨e, hq⟩ := mem_links.mp h
      exact mates_in_wing hG (mem_wing.mpr ⟨e,
        ((mem_exterior G).mp (partner_exterior hG hr hq)).2⟩) hba
    have bound := card_le_card into
    rw [mate_count hG hr sub, show A.card = _ from card_union_of_disjoint hd] at bound
    unfold F at bound
    have := wing_size hr u w
    have := (mem_highMates.mp hw).2
    omega
  have service : (outsideRoots G u).card ≤ ∑ w ∈ highMates G u, (served G u w \ high G).card :=
    card_biUnion_le
  have h := sum_le_sum step
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, swap_cards] at h
  unfold Q at h
  unfold allHits mass
  omega

/-! ## Two row inequalities -/

def weight (G : SimpleGraph V) [DecidableRel G.Adj] (u x : V) :=
  ∑ b ∈ links G (highMates G u) x, ((common G u b).card - 3)

/-- In a partner's row each other partner costs two units of weight.
Charging two per entry instead of three also gives a lower bound on
the number of threes in this row. -/
theorem row_cost (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hu : ¬ GoodRoot G u) (hx : x ∈ partners G univ u) :
    2 * (links G (partners G univ u) x).card ≤ weight G u x ∧
    8 + (links G (partners G univ u) x).card ≤
      (links G (threes G u) x).card + (links G (highMates G u) x).card + weight G u x := by
  let Q := links G (partners G univ u) x
  let T := links G (threes G u) x
  let M := links G (highMates G u) x
  have sq : Q ⊆ wing G x u := fun _ hb => mem_wing.mpr ⟨(mem_links.mp hb).1,
    ((mem_exterior G).mp (partner_exterior hG hr (mem_links.mp hb).2)).2⟩
  have st : T ⊆ wing G x u := fun _ hb => mem_wing.mpr ⟨(mem_links.mp hb).1,
    ((mem_exterior G).mp (mem_filter.mp (mem_links.mp hb).2).1).2⟩
  have sm : M ⊆ wing G x u := fun _ hb => mem_wing.mpr ⟨(mem_links.mp hb).1,
    ((mem_exterior G).mp (high_exterior hG (mem_links.mp hb).2)).2⟩
  have step (b : V) (hb : b ∈ wing G x u) :
      (common G u b).card + (if b ∈ Q then 1 else 0) ≤
        2 + (if b ∈ T then 1 else 0) + (if b ∈ M then 1 else 0) +
          (if b ∈ M then (common G u b).card - 3 else 0) ∧
      (if b ∈ Q then 1 else 0) + (if b ∈ T then 1 else 0) +
        (if b ∈ M then 1 else 0) ≤ 1 := by
    obtain ⟨e, hbu⟩ := mem_wing.mp hb
    have hne : b ≠ u := by
      rintro rfl
      exact ((mem_exterior G).mp (partner_exterior hG hr hx)).2 e.symm
    have he := (mem_exterior G).mpr ⟨hne, hbu⟩
    have hq : b ∈ Q ↔ (common G u b).card = 1 := by
      simp only [Q, mem_links, e, partners, mem_filter, mem_univ, true_and]
    have ht : b ∈ T ↔ (common G u b).card = 3 := by
      simp only [T, mem_links, e, threes, mem_filter, he, true_and]
    have hm : b ∈ M ↔ 4 ≤ (common G u b).card :=
      ⟨fun h => (mem_highMates.mp (mem_links.mp h).2).2,
        fun h => mem_links.mpr ⟨e, mem_highMates.mpr ⟨hne.symm, h⟩⟩⟩
    simp only [hq, ht, hm]
    split_ifs <;> omega
  obtain ⟨h8, h24⟩ := partner_row hG hr hu hx
  have a := sum_le_sum fun b hb => (step b hb).1
  have c := sum_le_sum fun b hb => (step b hb).2
  simp only [sum_add_distrib, ← sum_filter, filter_mem_eq_inter,
    inter_eq_right.mpr sq, inter_eq_right.mpr st, inter_eq_right.mpr sm,
    sum_const, smul_eq_mul, mul_one, h8] at a c
  change 2 * Q.card ≤ weight G u x ∧ 8 + Q.card ≤ T.card + M.card + weight G u x
  change (∑ b ∈ wing G x u, (common G u b).card) + Q.card ≤
    8 * 2 + T.card + M.card + weight G u x at a
  omega

/-- Triangle freedom makes the sets of hit mates disjoint. Each unused
mate contributes at least one more unit to the total excess. -/
theorem edge_budget (hG : IsRamsey310 G) (e : G.Adj x y) (u : V) :
    weight G u x + weight G u y ≤ mass G u ∧
    weight G u x + weight G u y + (highMates G u).card ≤
      mass G u + (links G (highMates G u) x).card + (links G (highMates G u) y).card := by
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
  unfold weight mass
  unfold A B at n h hc
  omega

theorem edge_row (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hu : ¬ GoodRoot G u) (hx : x ∈ partners G univ u) (hy : y ∈ partners G univ u)
    (e : G.Adj x y) :
    2 ≤ weight G u x ∧ 9 ≤ (links G (threes G u) x).card +
      (links G (highMates G u) x).card + weight G u x := by
  have h : 0 < (links G (partners G univ u) x).card := card_pos.mpr ⟨y, mem_links.mpr ⟨e, hy⟩⟩
  obtain ⟨a, b⟩ := row_cost hG hr hu hx
  omega

/-- At either end of a partner edge, a single codegree-four mate
can supply only one of the two required units of weight. -/
theorem edge_other_mate (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hu : ¬ GoodRoot G u) (hx : x ∈ partners G univ u) (hy : y ∈ partners G univ u)
    (e : G.Adj x y) {z : V} (hz : (common G u z).card = 4) :
    ∃ b ∈ highMates G u, b ≠ z ∧ G.Adj x b := by
  by_contra h
  have sub : links G (highMates G u) x ⊆ {z} := by
    intro b hb
    obtain ⟨hxb, hm⟩ := mem_links.mp hb
    apply mem_singleton.mpr
    by_contra ne
    exact h ⟨b, hm, ne, hxb⟩
  have bound := (edge_row hG hr hu hx hy e).1.trans
    (sum_le_sum_of_subset (f := fun b => (common G u b).card - 3) sub)
  rw [sum_singleton, hz] at bound
  omega

/-! ## Charging the matching -/

/-- Two neighbours among the partners would require four units in this
row and another two in a disjoint row. -/
theorem partner_matching (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hu : ¬ GoodRoot G u) (hm : mass G u ≤ 5) (hx : x ∈ partners G univ u) :
    (links G (partners G univ u) x).card ≤ 1 := by
  by_contra! h
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (links G (partners G univ u) x).card by omega)
  obtain ⟨e, hq⟩ := mem_links.mp hy
  have := (row_cost hG hr hu hx).1
  have := (edge_row hG hr hu hq hx e.symm).1
  have := (edge_budget hG e u).1
  omega

/-- Extend to a maximal stable set I in X. Every vertex outside I
charges an edge to I, and no vertex of I pays twice. -/
private theorem matching_charge (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hu : ¬ GoodRoot G u) (hm : mass G u ≤ 5)
    {X : Finset V} (sub : X ⊆ partners G univ u) (f : V → ℕ) (k : ℕ)
    (edge : ∀ x ∈ X, ∀ y ∈ X, G.Adj x y → k ≤ f x + f y) :
    (X.card - 5) * k ≤ ∑ x ∈ X, f x := by
  obtain ⟨I, hi, _, hs, cover⟩ := extend (G := G) (empty_subset X) (by simp [stable])
  have h5 := five_of_stable hG hr (hi.trans sub) hs
  let J := X \ I
  have hj : J.card + I.card = X.card := card_sdiff_add_card_eq_card hi
  have step (x : V) (hx : x ∈ J) : k ≤ f x + ∑ y ∈ links G I x, f y := by
    obtain ⟨y, hy, e⟩ := cover x hx
    have hxy : y ∈ links G I x := mem_links.mpr ⟨e, hy⟩
    exact (edge x (mem_sdiff.mp hx).1 y (hi hy) e).trans
      (Nat.add_le_add_left (single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hxy) _)
  have once (y : V) (hy : y ∈ I) : f y * (links G J y).card ≤ f y := by
    have h1 : (links G J y).card ≤ 1 :=
      (card_le_card (inter_subset_inter_left (sdiff_subset.trans sub))).trans
        (partner_matching hG hr hu hm (sub (hi hy)))
    simpa using Nat.mul_le_mul_left (f y) h1
  have h := sum_le_sum step
  rw [sum_const, smul_eq_mul, sum_add_distrib, swap_links] at h
  refine (Nat.mul_le_mul_right k (show X.card - 5 ≤ J.card by omega)).trans (h.trans ?_)
  rw [← sum_sdiff hi (f := f)]
  exact Nat.add_le_add_left (sum_le_sum once) _

private theorem hit_cost (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hu : ¬ GoodRoot G u) (hd : (highMates G u).card = 3)
    (hx : x ∈ partners G univ u) (hy : y ∈ partners G univ u) (e : G.Adj x y) :
    4 ≤ mass G u ∧ 7 ≤ mass G u + (links G (highMates G u) x).card +
      (links G (highMates G u) y).card := by
  have := (edge_row hG hr hu hx hy e).1
  have := (edge_row hG hr hu hy hx e.symm).1
  obtain ⟨a, b⟩ := edge_budget hG e u
  omega

/-- Pay at least 7 − m hits per edge on all partners. -/
theorem partner_charge (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hu : ¬ GoodRoot G u) (hd : (highMates G u).card = 3) (hm : mass G u ≤ 5) :
    ((partners G univ u).card - 5) * (7 - mass G u) ≤ allHits G u := by
  refine matching_charge hG hr hu hm Subset.rfl (fun x => (links G (highMates G u) x).card)
    _ fun x hx y hy e => ?_
  have := (hit_cost hG hr hu hd hx hy e).2
  omega

/-- Hits beyond the first on each served root. -/
private def extra (G : SimpleGraph V) [DecidableRel G.Adj] (u x : V) :=
  (links G (highMates G u) x).card - 1

private theorem extra_bound (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (outsideRoots G u).card + (∑ x ∈ outsideRoots G u, extra G u x) ≤
      allHits G u + (freeRows G u).card := by
  have step (x : V) (_ : x ∈ outsideRoots G u) :
      1 + extra G u x = (links G (highMates G u) x).card +
        if (links G (highMates G u) x).card = 0 then 1 else 0 := by
    unfold extra
    split <;> omega
  have h := sum_congr rfl step
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, sum_add_distrib, ← card_filter] at h
  rw [h]
  exact Nat.add_le_add_right (sum_le_sum_of_subset (sub_partners G u)) _

/-- On the served set alone, charge only hits beyond the first. -/
private theorem served_charge (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hu : ¬ GoodRoot G u) (hd : (highMates G u).card = 3) (hm : mass G u ≤ 5) :
    ((outsideRoots G u).card - 5) * (5 - mass G u) ≤ ∑ x ∈ outsideRoots G u, extra G u x := by
  have sub := sub_partners G u
  refine matching_charge hG hr hu hm sub (extra G u) _ fun x hx y hy e => ?_
  have := (hit_cost hG hr hu hd (sub hx) (sub hy) e).2
  unfold extra
  omega

/-! ## Free rows and the remaining profiles -/

private theorem outside_low (hx : x ∈ outsideRoots G u) : x ∉ high G := by
  obtain ⟨_, _, h⟩ := mem_biUnion.mp hx
  exact (mem_sdiff.mp h).2

private theorem free_row (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hu : ¬ GoodRoot G u) (hx : x ∈ freeRows G u) :
    weight G u x = 0 ∧ (links G (threes G u) x).card = 8 := by
  obtain ⟨hs, hz⟩ := mem_filter.mp hx
  have h0 : weight G u x = 0 := by rw [weight, card_eq_zero.mp hz, sum_empty]
  have sub : links G (threes G u) x ⊆ wing G x u := fun _ hb =>
    mem_wing.mpr ⟨(mem_links.mp hb).1, ((mem_exterior G).mp (mem_filter.mp (mem_links.mp hb).2).1).2⟩
  have hp := sub_partners G u hs
  have := (card_le_card sub).trans_eq (partner_row hG hr hu hp).1
  have := (row_cost hG hr hu hp).2
  exact ⟨h0, by omega⟩

/-- Two free rows of size eight overlap in at most three columns. -/
theorem two_free (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hu : ¬ GoodRoot G u) (h : 2 ≤ (freeRows G u).card) : 13 ≤ (threes G u).card := by
  obtain ⟨A, sub, ha⟩ := exists_subset_card_eq h
  have hd : Disjoint A (high G) := Finset.disjoint_left.mpr fun _ hx =>
    outside_low (mem_filter.mp (sub hx)).1
  have a := (row_bounds (fun _ hx => (free_row hG hr hu (sub hx)).2)
    (by simp [Finset.disjoint_iff_inter_eq_empty.mp hd])).1
  rw [ha] at a
  change 16 ≤ (threes G u).card + 3 at a
  omega

/-- We need only the upper bound on t. With equality and s ≤ q, the
remaining possibilities are (q,t) = (7,11) and (8,12). Here a counts
extra hits on served roots. -/
private theorem profiles {s q m t j r a : ℕ} (hs : 7 ≤ s) (hq : q ≤ 9)
    (hm : 4 ≤ m) (cols : t + 3 + m ≤ 12 + q) (places : s + j + m ≤ 18)
    (hits : s + a ≤ j + r) (two : 2 ≤ r → 13 ≤ t)
    (all : m ≤ 5 → (q - 5) * (7 - m) ≤ j)
    (served : m ≤ 5 → (s - 5) * (5 - m) ≤ a) :
    m = 5 ∧ r = 1 ∧ a = 0 ∧ t ≤ 12 := by
  have h5 : m ≤ 5 := by
    by_contra! h
    have := two (by omega)
    omega
  have cq := all h5
  have cs := served h5
  have he : m = 5 := by
    by_contra h
    have h4 : m = 4 := by omega
    rw [h4] at cq cs
    have := two (by omega)
    omega
  rw [he] at cq
  have hr1 : r ≤ 1 := by
    by_contra! h
    have := two h
    omega
  omega

/-- A free row meets each half of a disjoint pair of rows in at most
three threes. Thus it needs at least two threes outside their union. -/
theorem third_row (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hu : ¬ GoodRoot G u) (hx : x ∈ partners G univ u) (hy : y ∈ partners G univ u)
    (e : G.Adj x y) {z : V} (hz : z ∈ freeRows G u) :
    (links G (threes G u) x).card + (links G (threes G u) y).card + 2 ≤ (threes G u).card := by
  let R := links G (threes G u)
  obtain ⟨hw, h8⟩ := free_row hG hr hu hz
  have small (b : V) (hb : 2 ≤ weight G u b) : (R z ∩ R b).card ≤ 3 := by
    have hne : z ≠ b := by rintro rfl; omega
    refine le_trans (card_le_card ?_) (cap (outside_low (mem_filter.mp hz).1) hne)
    intro a ha
    exact mem_common.mpr ⟨(mem_links.mp (mem_inter.mp ha).1).1,
      (mem_links.mp (mem_inter.mp ha).2).1⟩
  have hd : Disjoint (R x) (R y) := Finset.disjoint_left.mpr fun _ ha hb =>
    no_tri hG e (mem_links.mp ha).1 (mem_links.mp hb).1
  have h6 : (R z ∩ (R x ∪ R y)).card ≤ 6 := by
    rw [inter_union_distrib_left]
    exact (card_union_le _ _).trans (Nat.add_le_add (small x (edge_row hG hr hu hx hy e).1)
      (small y (edge_row hG hr hu hy hx e.symm).1))
  have h := card_union_add_card_inter (R z) (R x ∪ R y)
  rw [card_union_of_disjoint hd] at h
  have sub : R z ∪ (R x ∪ R y) ⊆ threes G u :=
    union_subset inter_subset_right (union_subset inter_subset_right inter_subset_right)
  have := card_le_card sub
  change (R z).card = 8 at h8
  change (R x).card + (R y).card + 2 ≤ _
  omega

private theorem served_edge (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hs : 6 ≤ (outsideRoots G u).card) :
    ∃ x ∈ outsideRoots G u, ∃ y ∈ outsideRoots G u, G.Adj x y := by
  have hi : ¬ stable G (outsideRoots G u) := fun h =>
    (five_of_stable hG hr (sub_partners G u) h).not_gt hs
  unfold stable at hi
  push Not at hi
  exact hi

/-- Six served roots at high degree three cost at least ten units of
hits plus excess. With two free rows the column count forces enough
partners to pay this. With at most one, use the served charge at m = 4. -/
theorem six_cost (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hu : ¬ GoodRoot G u) (hd : (highMates G u).card = 3)
    (hs : (outsideRoots G u).card = 6) :
    10 ≤ allHits G u + mass G u := by
  have sub := sub_partners G u
  obtain ⟨x, hx, y, hy, e⟩ := served_edge hG hr hs.ge
  have hm := (hit_cost hG hr hu hd (sub hx) (sub hy) e).1
  by_cases hf : 2 ≤ (freeRows G u).card
  · have := two_free hG hr hu hf
    have := partner_bound hG hr univ u
    have cols := column_count hG hr u
    rw [hd] at cols
    have cq := partner_charge hG hr hu hd (by omega)
    have cases : mass G u = 4 ∨ mass G u = 5 := by omega
    rcases cases with h | h <;> rw [h] at cq <;> omega
  have hits := extra_bound G u
  rw [hs] at hits
  by_cases h4 : mass G u = 4
  · have cs := served_charge hG hr hu hd (by omega)
    rw [hs, h4] at cs
    omega
  omega

/-- Only the failure at u is needed to bound service through u. -/
theorem degree_three_six_local (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hu : ¬ GoodRoot G u) (hd : (highMates G u).card = 3) :
    (outsideRoots G u).card ≤ 6 := by
  by_contra! h7
  have sub := sub_partners G u
  obtain ⟨x, hx, y, hy, e⟩ := served_edge hG hr (by omega : 6 ≤ (outsideRoots G u).card)
  have hm := (hit_cost hG hr hu hd (sub hx) (sub hy) e).1
  have cols := column_count hG hr u
  have places := all_places hG hr u
  rw [hd] at cols places
  obtain ⟨h5, h1, h0, ht⟩ := profiles h7 (partner_bound hG hr univ u) hm cols places
    (extra_bound G u) (two_free hG hr hu) (partner_charge hG hr hu hd) (served_charge hG hr hu hd)
  have single (b : V) (hb : b ∈ outsideRoots G u) : (links G (highMates G u) b).card ≤ 1 := by
    have low := single_le_sum (f := extra G u) (fun _ _ => Nat.zero_le _) hb
    rw [h0] at low
    unfold extra at low
    omega
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (freeRows G u).card by omega)
  have := third_row hG hr hu (sub hx) (sub hy) e hz
  have := single x hx
  have := single y hy
  have := (edge_row hG hr hu (sub hx) (sub hy) e).2
  have := (edge_row hG hr hu (sub hy) (sub hx) e.symm).2
  have := (edge_budget hG e u).2
  omega

/-- Under the failure hypotheses of `Ramsey310ElevenPairs.twelve_pairs`,
a vertex with three high mates serves at most six distinct outside roots. -/
theorem degree_three_six (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (hd : (highMates G u).card = 3) :
    (outsideRoots G u).card ≤ 6 :=
  degree_three_six_local hG hr (hn u) hd

end AutoMath.Ramsey310PartnerMatching
