import AutoMath.Ramsey310TwoLeaves
import AutoMath.Ramsey310Fifteen

/-!
# A failed 53/50 root with a unique high mate serves at most one outside root

In the core at u write Q, Y, D for the vertices of codegree 1, 2, 3
with u. The remaining vertex w has codegree a ≥ 4. Two outside roots
served by uw would force w to see at least two vertices of D and at
most one of Y. Counting the edges left inside D then contradicts the
edge floors for sets of degree-six vertices.
-/

open Finset SimpleGraph

namespace AutoMath.Ramsey310LeafService

open Ramsey310Fifteen (hits hits_comm handshake)

section Counting

variable {X : Type*} [Fintype X] [DecidableEq X]

private def layer (c : X → ℕ) (k : ℕ) := univ.filter fun x => c x = k

variable {c : X → ℕ} {w : X}

/-- The same partition counts all vertices and each individual neighbourhood. -/
private theorem split_card (h4 : 4 ≤ c w) (hpos : ∀ x, 0 < c x)
    (hcap : ∀ x, x ≠ w → c x ≤ 3) (S : Finset X) :
    (S ∩ layer c 1).card + (S ∩ layer c 2).card + (S ∩ layer c 3).card +
      (S ∩ {w}).card = S.card := by
  have one (x : X) (_ : x ∈ S) :
      (if x ∈ layer c 1 then 1 else 0) + (if x ∈ layer c 2 then 1 else 0) +
        (if x ∈ layer c 3 then 1 else 0) + (if x ∈ ({w} : Finset X) then 1 else 0) = 1 := by
    simp only [layer, mem_filter, mem_univ, true_and, mem_singleton]
    by_cases hx : x = w
    · subst x
      rw [ite_eq_left rfl]
      split_ifs <;> omega
    have := hpos x
    have := hcap x hx
    split_ifs <;> omega
  simpa only [sum_add_distrib, ← card_filter, filter_mem_eq_inter, sum_const,
    smul_eq_mul, mul_one] using sum_congr rfl one

variable (H : SimpleGraph X) [DecidableRel H.Adj]

/-- Relative to two per neighbour, each neighbour in Q costs one, each
in D supplies one, and w supplies a−2. A vertex of degree seven needs
four extra units. -/
private theorem seven_row (h4 : 4 ≤ c w) (hcap : ∀ x, x ≠ w → c x ≤ 3)
    (v : X) (hv : H.degree v = 7) (hs : 18 ≤ ∑ x ∈ H.neighborFinset v, c x) :
    4 + hits H (layer c 1) v ≤ hits H (layer c 3) v + (c w - 2) * hits H {w} v := by
  have step (x : X) (_ : x ∈ H.neighborFinset v) :
      c x + (if x ∈ layer c 1 then 1 else 0) ≤
        2 + (if x ∈ layer c 3 then 1 else 0) +
          (c w - 2) * (if x ∈ ({w} : Finset X) then 1 else 0) := by
    simp only [layer, mem_filter, mem_univ, true_and, mem_singleton]
    by_cases hx : x = w
    · subst x
      rw [ite_eq_left rfl, mul_one]
      split_ifs <;> omega
    have := hcap x hx
    rw [ite_eq_right hx, mul_zero]
    split_ifs <;> omega
  have h := sum_le_sum step
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const,
    smul_eq_mul, card_neighborFinset_eq_degree, hv] at h
  simp only [← card_filter, filter_mem_eq_inter] at h
  unfold hits
  omega

/-- Reverse the Q–D and Y–D incidences. Q is independent, so all eight
incidences at each partner are accounted for. The Q–Y terms cancel. -/
private theorem edge_budget (Q Y D : Finset X) (w : X) (a : ℕ)
    (part : ∀ x, hits H Q x + hits H Y x + hits H D x + hits H {w} x = H.degree x)
    (hq : ∀ x ∈ Q, H.degree x = 8) (hi : H.IsIndepSet Q)
    (hd : ∀ x ∈ D, H.degree x = 6)
    (hy : ∀ x ∈ Y, 4 + hits H Q x ≤ hits H D x + (a - 2) * hits H {w} x) :
    2 * (H.induce (D : Set X)).edgeFinset.card + 8 * Q.card + 4 * Y.card + hits H D w ≤
      6 * D.card + hits H Q w + (a - 2) * hits H Y w := by
  have row (x : X) (hx : x ∈ Q) : hits H Y x + hits H D x + hits H {w} x = 8 := by
    have hz : hits H Q x = 0 := by
      apply card_eq_zero.mpr
      apply disjoint_iff_inter_eq_empty.mp
      exact Finset.disjoint_left.mpr fun y hy hy' =>
        hi hx hy' ((H.mem_neighborFinset _ _).mp hy).ne ((H.mem_neighborFinset _ _).mp hy)
    simpa only [hz, zero_add, hq x hx] using part x
  have q := sum_congr rfl row
  rw [sum_add_distrib, sum_add_distrib, hits_comm H Q {w}, sum_singleton,
    sum_const, smul_eq_mul] at q
  have y := sum_le_sum hy
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hits_comm H Y Q, hits_comm H Y {w},
    sum_singleton, sum_const, smul_eq_mul] at y
  have d := sum_congr (s₁ := D) rfl fun x hx => (part x).trans (hd x hx)
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, hits_comm H D Q, hits_comm H D Y,
    handshake, hits_comm H D {w}, sum_singleton, sum_const, smul_eq_mul] at d
  omega

/-- The w terms save at most two units. The elementary floor e ≥ d−8
forces d = 15, where the stronger degree-six floor is needed. -/
private theorem no_profile {a q y d j t b e : ℕ}
    (h4 : 4 ≤ a) (h30 : q + y + d + 1 = 30) (hq : q ≤ 5) (hd : d ≤ q + 10)
    (hw : j + t + b + a = 9) (hb : 2 ≤ b) (ht : b + t ≤ 3)
    (budget : 2 * e + 8 * q + 4 * y + b ≤ 6 * d + j + (a - 2) * t)
    (floor : d ≤ e + 8) (fifteen : d = 15 → 9 ≤ e) : False := by
  have saving : j + (a - 2) * t ≤ b + 2 := by
    rcases (show t = 0 ∨ t = 1 by omega) with h | h <;> rw [h] <;> simp <;> omega
  have tight : d = 15 := by omega
  have := fifteen tight
  omega

private theorem core_contradiction (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (h30 : Fintype.card X = 30) (hdeg : ∀ x, H.degree x + c x = 9)
    (hpos : ∀ x, 0 < c x) (h4 : 4 ≤ c w) (hcap : ∀ x, x ≠ w → c x ≤ 3)
    (hq : (layer c 1).card ≤ 5) (hi : H.IsIndepSet (layer c 1))
    (hd : (layer c 3).card ≤ (layer c 1).card + 10)
    (hs : ∀ v, c v = 2 → 18 ≤ ∑ x ∈ H.neighborFinset v, c x)
    (hb : 2 ≤ hits H (layer c 3) w) (hr : (H.neighborFinset w \ layer c 1).card ≤ 3) :
    False := by
  let Q := layer c 1
  let Y := layer c 2
  let D := layer c 3
  have deg (x : X) (k : ℕ) (hx : x ∈ layer c k) : H.degree x + k = 9 := by
    rw [← show c x = k from (mem_filter.mp hx).2, hdeg]
  have six (x : X) (hx : x ∈ D) : H.degree x = 6 := by have := deg x 3 hx; omega
  have part (x : X) :
      hits H Q x + hits H Y x + hits H D x + hits H {w} x = H.degree x :=
    (split_card h4 hpos hcap (H.neighborFinset x)).trans (card_neighborFinset_eq_degree _ _)
  have budget := edge_budget H Q Y D w (c w) part
    (fun x hx => by have := deg x 1 hx; omega) hi six
    (fun x hx => seven_row H h4 hcap x (by have := deg x 2 hx; omega)
      (hs x (mem_filter.mp hx).2))
  have total := split_card h4 hpos hcap univ
  rw [univ_inter, univ_inter, univ_inter, univ_inter, card_singleton, card_univ, h30] at total
  have slots : hits H Q w + hits H Y w + hits H D w = H.degree w := by
    have hz : hits H {w} w = 0 := by simp [hits]
    simpa only [hz, add_zero] using part w
  have rest : hits H D w + hits H Y w ≤ 3 := by
    have h : (H.neighborFinset w \ Q).card + hits H Q w = H.degree w :=
      (card_sdiff_add_card_inter _ _).trans (card_neighborFinset_eq_degree _ _)
    change (H.neighborFinset w \ Q).card ≤ 3 at hr
    omega
  exact no_profile h4 total hq hd (by rw [slots, hdeg]) hb rest budget
    (Ramsey310SparseCover.induced_bounds H hT hI D).1
    (Ramsey310InternalDegrees.internal_edges H D hT hI h30 six).1

end Counting

open Ramsey310SecondRoot Ramsey310RegularExterior Ramsey310HighPairs Ramsey310SixPairs
open Ramsey310FullRoot (V)
open Ramsey310SevenPairs (partner_exterior)
open Ramsey310EightPairs (mate_count)
open Ramsey310UncappedPairs (served_mates)
open Ramsey310NinePairs (threes full_row partners_stable five_partners three_count_of_high
  served_outside_le_two)
open Ramsey310TenPairs (highMates mem_highMates)

variable {G : SimpleGraph V} [DecidableRel G.Adj] {u w : V}

/-- Each served root has a distinct mate at w. It lies in the root's
full row at u, so it has codegree three with u. -/
private theorem two_threes (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ¬ GoodRoot G u) (hne : u ≠ w)
    (hc : ∀ b, b ≠ u → b ≠ w → (common G u b).card ≤ 3)
    (h2 : (served G u w \ high G).card = 2) :
    2 ≤ (wing G w u ∩ threes G u).card := by
  let F := served G u w \ high G
  have sub : F ⊆ partners G univ w := sdiff_subset.trans inter_subset_right
  have into : F.biUnion (common G w) ⊆ wing G w u ∩ threes G u := by
    intro b hb
    obtain ⟨s, hs, hb⟩ := mem_biUnion.mp hb
    obtain ⟨hsu, hsw⟩ := mem_inter.mp (mem_sdiff.mp hs).1
    have wingB := served_mates hG hr hne.symm (mem_inter.mpr ⟨hsw, hsu⟩) hb
    have hub := (mem_wing.mp wingB).2
    have hsb := (mem_common.mp hb).2
    have hbu : b ≠ u := by
      rintro rfl
      exact ((mem_exterior G).mp (partner_exterior hG hr hsu)).2 hsb.symm
    have hws := ((mem_exterior G).mp (partner_exterior hG hr hsw)).2
    exact mem_inter.mpr ⟨wingB, mem_filter.mpr ⟨(mem_exterior G).mpr ⟨hbu, hub⟩,
      full_row hG hr hn hc hsu hws b (mem_wing.mpr ⟨hsb, hub⟩)⟩⟩
  exact le_trans (le_of_eq ((mate_count hG hr sub).trans h2).symm) (card_le_card into)

/-- A codegree-two second root leaves 36 plus its neighbours' codegree
sum in the joint exterior. Missing the 53 ceiling forces a sum of at least 18. -/
private theorem sum_eighteen (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ¬ GoodRoot G u) (v : exterior G u) (hv : (common G u v).card = 2) :
    18 ≤ ∑ x ∈ (core G u).neighborFinset v, (common G u x).card := by
  have h7 : (core G u).degree v = 7 := by have := degree_add_codegree hr u v; omega
  have h := (missed_ceilings hG hr hn).1 v h7
  rw [exterior_edges hG hr, hv, cross_sum hG] at h
  omega

/-- A leaf u of the high-pair graph that fails the 53/50 test serves
at most one outside root. There is no restriction on the number of
high mates of w. -/
theorem served_outside_le_one (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ¬ GoodRoot G u) (hu : highMates G u = {w}) :
    (served G u w \ high G).card ≤ 1 := by
  have hw : w ∈ highMates G u := by rw [hu]; exact mem_singleton_self _
  obtain ⟨hne, h4⟩ := mem_highMates.mp hw
  have only (x : V) (hx : x ≠ u) (h : 4 ≤ (common G u x).card) : x = w :=
    mem_singleton.mp (hu.subset (mem_highMates.mpr ⟨hx.symm, h⟩))
  have cap3 (x : V) (hx : x ≠ u) (hxw : x ≠ w) : (common G u x).card ≤ 3 := by
    by_contra! h
    exact hxw (only x hx h)
  by_contra! h
  have h2 : (served G u w \ high G).card = 2 :=
    le_antisymm (served_outside_le_two hG hr hn hne h4 only) h
  let p : exterior G u := ⟨w, Ramsey310ElevenPairs.high_exterior hG hw⟩
  let c (x : exterior G u) := (common G u x).card
  let E := Function.Embedding.subtype (· ∈ exterior G u)
  -- Move the partner and degree-six classes between the two vertex types.
  have partner (x : exterior G u) (hx : x ∈ layer c 1) : x.val ∈ partners G univ u :=
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  have mapQ : (layer c 1).map E = partners G univ u := by
    ext x
    rw [mem_map]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact partner z hz
    · intro hx
      exact ⟨⟨x, partner_exterior hG hr hx⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩, rfl⟩
  have mapD : (layer c 3).map E = threes G u := by
    ext x
    rw [mem_map]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact mem_filter.mpr ⟨z.property, (mem_filter.mp hz).2⟩
    · intro hx
      exact ⟨⟨x, (mem_filter.mp hx).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩, rfl⟩
  have mapN : ((core G u).neighborFinset p).map E = wing G w u := core_neighbors u p
  refine core_contradiction (core G u) (c := c) (w := p)
    (core_triangleFree G hG.1 u) (core_indepSetFree G hG.2 u) ?_
    (degree_add_codegree hr u) (codegree_pos hG hr u) h4 ?_ ?_ ?_ ?_
    (sum_eighteen hG hr hn) ?_ ?_
  · rw [card_exterior, Fintype.card_fin, hr u]
  · intro x hx
    exact cap3 x ((mem_exterior G).mp x.property).1 (fun e => hx (Subtype.ext e))
  · rw [← card_map E, mapQ]
    exact five_partners hG hr hn cap3
  · intro x hx y hy _
    exact partners_stable hG hr hn cap3 x (partner x hx) y (partner y hy)
  · rw [← card_map E, mapD, ← card_map E (s := layer c 1), mapQ]
    exact three_count_of_high hG hr hne h4
  · rw [hits, ← card_map E, map_inter, mapN, mapD]
    exact two_threes hG hr hn hne cap3 h2
  · rw [← card_map E, Finset.map_sdiff, mapN, mapQ]
    exact Ramsey310TwoLeaves.nonpartners_le_three hG hr hn hu h2

end AutoMath.Ramsey310LeafService
