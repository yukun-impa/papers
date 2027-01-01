import AutoMath.Ramsey310FourMisses

/-!
# An isolated high pair serves no vertex in the regular 53/50 case

A served vertex would force the profile of Ramsey310FourMisses. In the
core at u, let Q and Y have codegrees one and two with u, respectively.
With r edges between them, the degree sums require 2e(Y) + 2r = 30.
The five independent partners in Q and the failed second-root tests
give 2e(Y) + r ≤ 27 and r ≤ 1.
-/

open Finset SimpleGraph

namespace AutoMath.Ramsey310EmptyService

open Ramsey310Fifteen (hits hits_comm handshake row_indep)

section Core

variable {X : Type*} [Fintype X] [DecidableEq X] (H : SimpleGraph X) [DecidableRel H.Adj]
  {Q Y D : Finset X} {w : X}

/-- Four neighbours in A together with Q would be an independent nine. -/
private theorem untouched_degree (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (hi : H.IsIndepSet Q) (hq : Q.card = 5) {A : Finset X} (hd : Disjoint Q A)
    (ha : ∀ a ∈ A, hits H Q a = 0) (x : X) : hits H A x ≤ 3 := by
  by_contra! h
  obtain ⟨S, sub, hc⟩ := exists_subset_card_eq (s := H.neighborFinset x ∩ A) (n := 4) h
  have dis : Disjoint Q S := hd.mono_right (sub.trans inter_subset_right)
  have miss {a q : X} (aS : a ∈ S) (qQ : q ∈ Q) : ¬ H.Adj a q := by
    intro e
    have pos : 0 < hits H Q a :=
      card_pos.mpr ⟨q, mem_inter.mpr ⟨(H.mem_neighborFinset _ _).mpr e, qQ⟩⟩
    rw [ha a (mem_inter.mp (sub aS)).2] at pos
    omega
  refine hI (Q ∪ S) ⟨?_, by rw [card_union_of_disjoint dis, hq, hc]⟩
  intro a aU b bU ne
  rcases mem_union.mp aU with aQ | aS <;> rcases mem_union.mp bU with bQ | bS
  · exact hi aQ bQ ne
  · exact fun e => miss bS aQ e.symm
  · exact miss aS bQ
  · exact row_indep H hT x (mem_inter.mp (sub aS)).1 (mem_inter.mp (sub bS)).1 ne

/-- Split Y into untouched A and touched B. Each edge meeting B contributes
at least once to the degree sum on B, and |B| equals the Q–Y edge count. -/
private theorem upper_bound (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (hi : H.IsIndepSet Q) (hq : Q.card = 5) (hy : Y.card = 9) (hd : Disjoint Q Y)
    (touch : ∀ y ∈ Y, 0 < hits H Q y → hits H Q y = 1 ∧ hits H Y y ≤ 1) :
    2 * (H.induce (Y : Set X)).edgeFinset.card + ∑ y ∈ Y, hits H Q y ≤ 27 := by
  let A := Y.filter fun y => hits H Q y = 0
  let B := Y \ A
  have sub : A ⊆ Y := filter_subset _ _
  have ha (a : X) (ha : a ∈ A) : hits H Q a = 0 := (mem_filter.mp ha).2
  have hb (b : X) (hb : b ∈ B) : hits H Q b = 1 ∧ hits H Y b ≤ 1 := by
    obtain ⟨hin, hout⟩ := mem_sdiff.mp hb
    exact touch b hin (Nat.pos_of_ne_zero fun e => hout (mem_filter.mpr ⟨hin, e⟩))
  have r := sum_sdiff sub (f := hits H Q)
  rw [sum_congr (s₁ := B) rfl (fun b h => (hb b h).1), sum_congr rfl ha,
    sum_const, smul_eq_mul, mul_one, sum_const_zero, add_zero] at r
  have size : B.card + A.card = 9 := (card_sdiff_add_card_eq_card sub).trans hy
  have aa := sum_le_sum (s := A) fun a _ =>
    untouched_degree H hT hI hi hq (hd.mono_right sub) ha a
  have bdeg := sum_le_sum fun b h => (hb b h).2
  have ba : ∑ b ∈ B, hits H A b ≤ ∑ b ∈ B, hits H Y b :=
    sum_le_sum fun _ _ => card_le_card (inter_subset_inter (Subset.refl _) sub)
  rw [sum_const, smul_eq_mul] at aa
  rw [sum_const, smul_eq_mul, mul_one] at bdeg
  -- The sum of Y-degrees on A counts the internal A edges twice and B–A once.
  have a := sum_sdiff sub (f := hits H A)
  have y := sum_sdiff sub (f := hits H Y)
  rw [hits_comm H A Y, handshake] at y
  unfold B at *
  omega

/-- Eliminate the Q–D, Y–D and w incidences from the four degree sums.
Both ends of an internal D or Y edge are counted. -/
private theorem edge_count (hi : H.IsIndepSet Q)
    (hq : Q.card = 5) (hy : Y.card = 9) (hd : D.card = 15)
    (he : (H.induce (D : Set X)).edgeFinset.card = 10) (hb : hits H D w = 1)
    (part : ∀ v, hits H Q v + hits H Y v + hits H D v + hits H {w} v = H.degree v)
    (h8 : ∀ v ∈ Q, H.degree v = 8) (h7 : ∀ v ∈ Y, H.degree v = 7)
    (h6 : ∀ v ∈ D, H.degree v = 6) (h5 : H.degree w = 5) :
    2 * (H.induce (Y : Set X)).edgeFinset.card + 2 * (∑ y ∈ Y, hits H Q y) = 30 := by
  have qrow (v : X) (hv : v ∈ Q) : hits H Y v + hits H D v + hits H {w} v = 8 := by
    have hz : hits H Q v = 0 := by
      apply card_eq_zero.mpr
      apply disjoint_iff_inter_eq_empty.mp
      exact Finset.disjoint_left.mpr fun z hz hz' =>
        hi hv hz' ((H.mem_neighborFinset _ _).mp hz).ne ((H.mem_neighborFinset _ _).mp hz)
    simpa only [hz, zero_add, h8 v hv] using part v
  have q := sum_congr rfl qrow
  have y := sum_congr (s₁ := Y) rfl fun v hv => (part v).trans (h7 v hv)
  have d := sum_congr (s₁ := D) rfl fun v hv => (part v).trans (h6 v hv)
  have p := (part w).trans h5
  rw [sum_add_distrib, sum_add_distrib, hits_comm H Q Y, hits_comm H Q {w},
    sum_singleton, sum_const, smul_eq_mul, hq] at q
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, handshake, hits_comm H Y {w},
    sum_singleton, sum_const, smul_eq_mul, hy] at y
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, hits_comm H D Q, hits_comm H D Y,
    handshake, he, hits_comm H D {w}, sum_singleton, sum_const, smul_eq_mul, hd] at d
  have hz : hits H {w} w = 0 := by simp [hits]
  omega

private def level (c : X → ℕ) (k : ℕ) := univ.filter fun x => c x = k

variable {c : X → ℕ}

/-- Apply the codegree partition to the whole core or to a single row,
using constant weights for sizes and identity weights for codegree sums. -/
private theorem level_sum (hw : c w = 4) (hpos : ∀ x, 0 < c x)
    (hcap : ∀ x, x ≠ w → c x ≤ 3) (S : Finset X) (f : ℕ → ℕ) :
    ∑ x ∈ S, f (c x) = f 1 * (S ∩ level c 1).card + f 2 * (S ∩ level c 2).card +
      f 3 * (S ∩ level c 3).card + f 4 * (S ∩ {w}).card := by
  have row (x : X) (_ : x ∈ S) :
      f (c x) = (if x ∈ level c 1 then f 1 else 0) +
        (if x ∈ level c 2 then f 2 else 0) + (if x ∈ level c 3 then f 3 else 0) +
        (if x ∈ ({w} : Finset X) then f 4 else 0) := by
    by_cases h : x = w
    · simp [level, h, hw]
    have := hpos x
    have := hcap x h
    rcases (show c x = 1 ∨ c x = 2 ∨ c x = 3 by omega) with e | e | e <;> simp [level, h, e]
  simpa only [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, sum_const, smul_eq_mul,
    mul_comm] using sum_congr rfl row

/-- A Q–Y edge forces the Q end to see w. The Y end therefore misses w
and has codegree sum at most 21 minus two per Q neighbour and one per
Y neighbour. -/
private theorem row_bounds (hT : H.CliqueFree 3)
    (hq : ∀ q ∈ Q, hits H Y q ≤ hits H {w} q)
    (hy : ∀ y ∈ Y, 2 * hits H Q y + hits H Y y ≤ 3 + hits H {w} y) :
    (∑ y ∈ Y, hits H Q y) ≤ hits H Q w ∧
    ∀ y ∈ Y, 0 < hits H Q y → hits H Q y = 1 ∧ hits H Y y ≤ 1 := by
  have r := sum_le_sum hq
  rw [hits_comm H Q Y, hits_comm H Q {w}, sum_singleton] at r
  refine ⟨r, ?_⟩
  intro y yY pos
  obtain ⟨q, hq'⟩ := card_pos.mp pos
  obtain ⟨yq, qQ⟩ := mem_inter.mp hq'
  have qy := ((H.mem_neighborFinset _ _).mp yq).symm
  have sees : 0 < hits H {w} q :=
    lt_of_lt_of_le (card_pos.mpr ⟨y, mem_inter.mpr ⟨(H.mem_neighborFinset _ _).mpr qy, yY⟩⟩)
      (hq q qQ)
  have zero : hits H {w} y = 0 := by
    obtain ⟨v, hv⟩ := card_pos.mp sees
    obtain ⟨qv, hvw⟩ := mem_inter.mp hv
    have qw : w ∈ H.neighborFinset q := (mem_singleton.mp hvw) ▸ qv
    have miss : ¬ H.Adj y w := fun e =>
      row_indep H hT q ((H.mem_neighborFinset _ _).mpr qy) qw e.ne e
    rw [hits, card_eq_zero, ← disjoint_iff_inter_eq_empty, disjoint_singleton_right,
      mem_neighborFinset]
    exact miss
  have := hy y yY
  omega

/-- The two counts are inconsistent in all three possible (j, r) cases. -/
private theorem exclude_counts {j r e : ℕ} (hj : j ≤ 1) (hr : r ≤ j)
    (count : 2 * e + 2 * r = 30) (upper : 2 * e + r ≤ 27) : False := by
  have cases : (j = 0 ∧ r = 0) ∨ (j = 1 ∧ r = 0) ∨ (j = 1 ∧ r = 1) := by
    clear count upper
    omega
  rcases cases with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega

private theorem no_profile (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (h30 : Fintype.card X = 30) (hdeg : ∀ x, H.degree x + c x = 9)
    (hw : c w = 4) (hpos : ∀ x, 0 < c x) (hcap : ∀ x, x ≠ w → c x ≤ 3)
    (hq : (level c 1).card = 5) (hd : (level c 3).card = 15)
    (hb : hits H (level c 3) w = 1) (hj : hits H (level c 1) w ≤ 1)
    (he : (H.induce (↑(level c 3) : Set X)).edgeFinset.card = 10)
    (hi : H.IsIndepSet (level c 1))
    (h24 : ∀ q ∈ level c 1, 24 ≤ ∑ x ∈ H.neighborFinset q, c x)
    (h18 : ∀ y ∈ level c 2, 18 ≤ ∑ x ∈ H.neighborFinset y, c x) : False := by
  let Q := level c 1
  let Y := level c 2
  let D := level c 3
  have hy : Y.card = 9 := by
    have total := level_sum hw hpos hcap univ (fun _ => 1)
    simp only [univ_inter, card_singleton, sum_const, smul_eq_mul, mul_one, one_mul,
      card_univ, h30, hq, hd] at total
    unfold Y
    omega
  have part (v : X) :
      hits H Q v + hits H Y v + hits H D v + hits H {w} v = H.degree v := by
    have h := level_sum hw hpos hcap (H.neighborFinset v) (fun _ => 1)
    simp only [sum_const, smul_eq_mul, mul_one, one_mul, card_neighborFinset_eq_degree] at h
    exact h.symm
  have weight (v : X) : ∑ x ∈ H.neighborFinset v, c x =
      hits H Q v + 2 * hits H Y v + 3 * hits H D v + 4 * hits H {w} v := by
    simpa only [one_mul, hits, Q, Y, D] using
      level_sum hw hpos hcap (H.neighborFinset v) (fun k => k)
  have deg (k : ℕ) (v : X) (hv : v ∈ level c k) : H.degree v = 9 - k := by
    have : c v = k := (mem_filter.mp hv).2
    have := hdeg v
    omega
  -- Compare both row sums with three units per neighbour.
  have eight (q : X) (h : q ∈ Q) : hits H Y q ≤ hits H {w} q := by
    have := (part q).trans (deg 1 q h)
    have := (h24 q h).trans_eq (weight q)
    omega
  have seven (y : X) (h : y ∈ Y) :
      2 * hits H Q y + hits H Y y ≤ 3 + hits H {w} y := by
    have := (part y).trans (deg 2 y h)
    have := (h18 y h).trans_eq (weight y)
    omega
  obtain ⟨hr, touch⟩ := row_bounds H hT eight seven
  have dis : Disjoint Q Y := by
    refine Finset.disjoint_left.mpr fun x h₁ h₂ => ?_
    have : c x = 1 := (mem_filter.mp h₁).2
    have : c x = 2 := (mem_filter.mp h₂).2
    omega
  have upper := upper_bound H hT hI hi hq hy dis touch
  have exact_count := edge_count H hi hq hy hd he hb part (deg 1) (deg 2) (deg 3)
    (by have := hdeg w; omega)
  exact exclude_counts hj hr exact_count upper

end Core

open Ramsey310SecondRoot Ramsey310RegularExterior Ramsey310HighPairs Ramsey310SixPairs
open Ramsey310FullRoot (V)
open Ramsey310NinePairs (threes partners_stable)
open Ramsey310TenPairs (highMates mem_highMates)
open Ramsey310ElevenPairs (high_exterior partner_row)

variable {G : SimpleGraph V} [DecidableRel G.Adj] {u w : V}

/-- If w sees the third layer, only the nine-edge profile remains. -/
theorem leaf_profile_of_hit (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ¬ GoodRoot G u) (hu : highMates G u = {w})
    (hit : 1 ≤ (wing G w u ∩ threes G u).card) :
    let D := univ.filter fun v : exterior G u => (common G u v).card = 3
    (common G u w).card = 4 ∧ (partners G univ u).card = 5 ∧ (threes G u).card = 15 ∧
    (wing G w u ∩ threes G u).card = 1 ∧ (wing G w u ∩ partners G univ u).card = 3 ∧
    ((core G u).induce (D : Set (exterior G u))).edgeFinset.card = 9 := by
  obtain ⟨h4, hq, hd, hb, cases⟩ := Ramsey310FourMisses.leaf_profiles_of_hit hG hr hn hu hit
  refine ⟨h4, hq, hd, hb, ?_⟩
  rcases cases with ⟨hj, he⟩ | h
  case inr => exact h
  exfalso
  have hm : w ∈ highMates G u := hu.symm ▸ mem_singleton_self w
  let p : exterior G u := ⟨w, high_exterior hG hm⟩
  let c (v : exterior G u) := (common G u v).card
  have cap3 (v : V) (hv : v ≠ u) (hne : v ≠ w) : (common G u v).card ≤ 3 := by
    by_contra! h
    exact hne (mem_singleton.mp (hu.subset (mem_highMates.mpr ⟨hv.symm, h⟩)))
  -- Map Q, D and the core neighbourhood of p back to vertices of G.
  let E := Function.Embedding.subtype (· ∈ exterior G u)
  have partner (v : exterior G u) (hv : v ∈ level c 1) : v.val ∈ partners G univ u :=
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩
  have mapQ : (level c 1).map E = partners G univ u := Ramsey310FourMisses.map_partners hG hr u
  have mapD : (level c 3).map E = threes G u := Ramsey310FourMisses.map_threes G u
  have mapN : ((core G u).neighborFinset p).map E = wing G w u := core_neighbors u p
  refine no_profile (core G u) (c := c) (w := p)
    (core_triangleFree G hG.1 u) (core_indepSetFree G hG.2 u) ?_
    (degree_add_codegree hr u) h4 (codegree_pos hG hr u) ?_ ?_ ?_ ?_ ?_ he ?_ ?_ ?_
  · rw [card_exterior, Fintype.card_fin, hr u]
  · intro v hv
    exact cap3 v ((mem_exterior G).mp v.property).1 (fun e => hv (Subtype.ext e))
  · rw [← card_map E, mapQ, hq]
  · rw [← card_map E, mapD, hd]
  · rw [hits, ← card_map E, map_inter, mapN, mapD, hb]
  · rw [hits, ← card_map E, map_inter, mapN, mapQ]
    exact hj
  · intro v hv z hz _
    exact partners_stable hG hr hn cap3 v (partner v hv) z (partner z hz)
  · intro v hv
    have h := (partner_row hG hr hn (partner v hv)).2
    rw [← core_neighbors u v, sum_map] at h
    exact h
  · intro v hv
    have h2 : (common G u v).card = 2 := (mem_filter.mp hv).2
    have h7 : (core G u).degree v = 7 := by have := degree_add_codegree hr u v; omega
    have h := (missed_ceilings hG hr hn).1 v h7
    rw [exterior_edges hG hr, h2, cross_sum hG] at h
    unfold c
    omega

/-- With failure at the leaf u alone, the ten-edge profile is
impossible. Any served root leaves just two full rows at u. -/
theorem leaf_profile (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ¬ GoodRoot G u) (hu : highMates G u = {w}) {x : V} (hx : x ∈ served G u w) :
    let D := univ.filter fun v : exterior G u => (common G u v).card = 3
    (common G u w).card = 4 ∧ (partners G univ u).card = 5 ∧ (threes G u).card = 15 ∧
    (wing G w u ∩ threes G u).card = 1 ∧ (wing G w u ∩ partners G univ u).card = 3 ∧
    ((core G u).induce (D : Set (exterior G u))).edgeFinset.card = 9 := by
  exact leaf_profile_of_hit hG hr hn hu (Ramsey310FourMisses.one_three hG hr hn hu hx)

/-- If every 53/50 test fails, two vertices which are each other's only
high mates have no simultaneous codegree-one partner, even in high G. -/
theorem served_empty (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (hu : highMates G u = {w}) (hw : highMates G w = {u}) :
    served G u w = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨_, _, _, _, hj, _⟩ := Ramsey310FourMisses.profile hG hr hn hu hw hx
  obtain ⟨_, _, _, _, hj', _⟩ := leaf_profile hG hr (hn u) hu hx
  omega

end AutoMath.Ramsey310EmptyService
