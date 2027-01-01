import AutoMath.Ramsey310SecondRoot
import AutoMath.Ramsey310Codegree4Matching

/-!
# Two-root exterior floors in the 9-regular case of R(3,10)

For a root v, a second root x in its exterior has degree 9 - c in the
first core, where c is the codegree. Counting the edges removed at x
leaves 18 + 9c plus the number of edges between the exclusive wings.
Equality at the minimum wing count forces a perfect matching. Every
exterior vertex must then meet a common neighbour, impossible for c ≤ 3.
-/

open Finset SimpleGraph

namespace AutoMath.Ramsey310RegularExterior

open Ramsey310SecondRoot Ramsey310Codegree4Matching
open Ramsey310FullRoot (V links swap_cards no_tri regular_core)

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Neighbours of v that are not neighbours of x. -/
def wing (v x : V) := G.neighborFinset v \ G.neighborFinset x

def common (v x : V) := G.neighborFinset v ∩ G.neighborFinset x

/-- Each edge is oriented from the v-wing to the x-wing, so counted once. -/
def cross (v x : V) : ℕ :=
  ((wing G v x ×ˢ wing G x v).filter fun p => G.Adj p.1 p.2).card

variable {G}

@[simp] theorem mem_wing {v x a : V} : a ∈ wing G v x ↔ G.Adj v a ∧ ¬ G.Adj x a := by
  simp [wing]

@[simp] theorem mem_common {v x a : V} : a ∈ common G v x ↔ G.Adj v a ∧ G.Adj x a := by
  simp [common]

theorem wing_size (hr : G.IsRegularOfDegree 9) (v x : V) :
    (wing G v x).card + (common G v x).card = 9 := by
  rw [wing, common, card_sdiff_add_card_inter, card_neighborFinset_eq_degree, hr v]

/-- The second root is a vertex of the first core, so distinct from v and
nonadjacent to v. Its neighbourhood maps onto its exclusive wing. -/
theorem core_neighbors (v : V) (x : exterior G v) :
    ((core G v).neighborFinset x).map (Function.Embedding.subtype (· ∈ exterior G v)) =
      wing G x v := by
  ext b
  rw [mem_map, mem_wing]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨((core G v).mem_neighborFinset _ _).mp hz, ((mem_exterior G).mp z.property).2⟩
  · rintro ⟨hxb, hvb⟩
    have hb : b ≠ v := fun he => ((mem_exterior G).mp x.property).2 (he ▸ hxb.symm)
    exact ⟨⟨b, (mem_exterior G).mpr ⟨hb, hvb⟩⟩,
      ((core G v).mem_neighborFinset _ _).mpr hxb, rfl⟩

theorem degree_add_codegree (hr : G.IsRegularOfDegree 9) (v : V) (x : exterior G v) :
    (core G v).degree x + (common G v x).card = 9 := by
  rw [← card_neighborFinset_eq_degree, ← card_map (Function.Embedding.subtype
    (fun a => a ∈ exterior G v)), core_neighbors, common, inter_comm]
  exact wing_size hr x v

theorem exterior_order (hr : G.IsRegularOfDegree 9) (v : V) (x : exterior G v) :
    Fintype.card (exterior (core G v) x) = 20 + (common G v x).card := by
  rw [card_exterior, card_exterior, Fintype.card_fin, hr v]
  have := degree_add_codegree hr v x
  omega

theorem first_core_edges (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9) (v : V) :
    (core G v).edgeFinset.card = 99 := by
  have hb := core_balance G hG.1 v
  have hf := Ramsey310Frame.coreEdges_card_add_sum_degree hG.1 v
  exact (Nat.add_right_cancel (hb.trans hf.symm)).trans (regular_core hG hr v).1

/-- For b in the x-wing, every neighbour of b lost on deleting N[v] is
in the v-wing. A common neighbour would complete a triangle with b and x. -/
theorem cross_sum (hG : IsRamsey310 G) (v : V) (x : exterior G v) :
    cross G v x = ∑ b ∈ (core G v).neighborFinset x, (common G v b).card := by
  rw [cross, card_filter, sum_product, sum_comm, ← core_neighbors, sum_map]
  apply sum_congr rfl
  intro b hb
  have hxb : G.Adj x b := ((core G v).mem_neighborFinset _ _).mp hb
  change (∑ a ∈ wing G v x, if G.Adj a b then 1 else 0) = _
  rw [← card_filter]
  apply congrArg Finset.card
  ext a
  simp only [mem_filter, mem_wing, mem_common]
  exact ⟨fun h => ⟨h.1.1, h.2.symm⟩,
    fun h => ⟨⟨h.1, fun e => no_tri hG hxb e h.2⟩, h.2.symm⟩⟩

/-- The second deletion removes nine incidences per wing vertex less the
edges already removed in the first deletion. -/
theorem exterior_edges (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (v : V) (x : exterior G v) :
    (core (core G v) x).edgeFinset.card = 18 + 9 * (common G v x).card + cross G v x := by
  have hb := core_balance (core G v) (core_triangleFree G hG.1 v) x
  rw [first_core_edges hG hr] at hb
  have hs := sum_congr (s₁ := (core G v).neighborFinset x) rfl
    (fun b _ => degree_add_codegree hr v b)
  rw [sum_add_distrib, ← cross_sum hG, sum_const, smul_eq_mul,
    card_neighborFinset_eq_degree] at hs
  have := degree_add_codegree hr v x
  omega

/-- Missing all nine neighbours of the first root would give an independent ten. -/
theorem codegree_pos (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (v : V) (x : exterior G v) : 0 < (common G v x).card := by
  obtain ⟨a, hva, hxa⟩ := (regular_core hG hr v).2 x x.property
  exact card_pos.mpr ⟨a, mem_common.mpr ⟨hva, hxa⟩⟩

/-- Each b in the second wing has a neighbour in the first, since otherwise
b would extend the first root's independent nine. -/
theorem cross_lower (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (v : V) (x : exterior G v) :
    (core G v).degree x ≤ cross G v x := by
  rw [cross_sum hG, ← card_neighborFinset_eq_degree, show ((core G v).neighborFinset x).card =
    ∑ _b ∈ (core G v).neighborFinset x, 1 by simp]
  exact sum_le_sum fun b _ => codegree_pos hG hr v b

/-- A matching leaves no singleton free to miss all the common neighbours:
a singleton cannot touch both ends of a matched edge. -/
theorem matching_touches (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    {v x : V} (he : cross G v x = (wing G v x).card)
    {z : V} (hzv : ¬ G.Adj v z) (hzx : ¬ G.Adj x z) :
    1 ≤ (links G (common G v x) z).card := by
  let A := wing G v x
  let B := wing G x v
  let C := common G v x
  have hAB : Disjoint A B := disjoint_left.mpr fun _ ha hb =>
    (mem_wing.mp ha).2 (mem_wing.mp hb).1
  have hAC : Disjoint A C := disjoint_left.mpr fun _ ha hc =>
    (mem_wing.mp ha).2 (mem_common.mp hc).2
  have hBC : Disjoint B C := disjoint_left.mpr fun _ hb hc =>
    (mem_wing.mp hb).2 (mem_common.mp hc).1
  have hC : C = common G x v := inter_comm _ _
  have hA : A.card + C.card = 9 := wing_size hr v x
  have hB : B.card + C.card = 9 := by
    rw [hC]
    exact wing_size hr x v
  have hl : G.IsIndepSet (↑(A ∪ C) : Set V) := by
    rw [show A ∪ C = G.neighborFinset v from sdiff_union_inter _ _]
    simpa using G.isIndepSet_neighborSet_of_triangleFree hG.1 v
  have hr' : G.IsIndepSet (↑(B ∪ C) : Set V) := by
    rw [hC, show B ∪ common G x v = G.neighborFinset x from sdiff_union_inter _ _]
    simpa using G.isIndepSet_neighborSet_of_triangleFree hG.1 x
  have hi : IndependenceBound G := fun _ h =>
    Ramsey310FullRoot.stable_bound hG (fun _ ha _ hb e => h ha hb e.ne e)
  obtain ⟨f, hf⟩ := cross_edges_form_perfect_matching G hAB hAC hBC hB
    (by omega) hl hr' hi he
  have hd : Disjoint {z} ((A ∪ B) ∪ C) := by
    simp [A, B, C, hzv, hzx]
  have h := exterior_independent_set_bound_of_card_add G hAB hAC hBC hA hl hr' hi f hf
    (X := {z}) (by simp [IsIndepSet]) hd
  rw [no_split_edge_for_singleton G hG.1 f (fun a => (hf a (f a)).mpr rfl),
    card_empty, Nat.add_zero, card_singleton] at h
  simpa [links, C, touched, inter_comm] using h

/-- Each common neighbour has two edges to the roots. Count incidences to
the joint exterior from both ends, under the matching hypothesis. -/
theorem matching_capacity (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (v : V) (x : exterior G v) (he : cross G v x = (wing G v x).card) :
    20 + (common G v x).card ≤ 7 * (common G v x).card := by
  let D := (exterior (core G v) x).map (Function.Embedding.subtype (· ∈ exterior G v))
  have hD : D.card = 20 + (common G v x).card := by
    rw [← exterior_order hr, Fintype.card_coe]
    exact card_map _
  have outside (z : V) (hz : z ∈ D) :
      z ≠ v ∧ z ≠ x.val ∧ ¬ G.Adj v z ∧ ¬ G.Adj x z := by
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hz
    obtain ⟨hbv, hv⟩ := (mem_exterior G).mp b.property
    obtain ⟨hbx, hx⟩ := (mem_exterior (core G v)).mp hb
    exact ⟨hbv, fun e => hbx (Subtype.ext e), hv, hx⟩
  have cap (a : V) (ha : a ∈ common G v x) : (links G D a).card ≤ 7 := by
    obtain ⟨hva, hxa⟩ := mem_common.mp ha
    have hs : {x.val, v} ⊆ G.neighborFinset a := by
      exact insert_subset ((G.mem_neighborFinset _ _).mpr hxa.symm)
        (singleton_subset_iff.mpr ((G.mem_neighborFinset _ _).mpr hva.symm))
    have ht : links G D a ⊆ G.neighborFinset a \ {x.val, v} := by
      intro z hz
      obtain ⟨haz, hzD⟩ := mem_inter.mp hz
      obtain ⟨hv, hx, _⟩ := outside z hzD
      exact mem_sdiff.mpr ⟨haz, by simp [hv, hx]⟩
    refine (card_le_card ht).trans ?_
    rw [card_sdiff_of_subset hs, card_neighborFinset_eq_degree, hr a,
      card_pair_eq_two_iff.mpr ((mem_exterior G).mp x.property).1]
  calc
    20 + (common G v x).card = ∑ _z ∈ D, 1 := by simp [hD]
    _ ≤ ∑ z ∈ D, (links G (common G v x) z).card := by
      apply sum_le_sum
      intro z hz
      obtain ⟨_, _, hv, hx⟩ := outside z hz
      exact matching_touches hG hr he hv hx
    _ = ∑ a ∈ common G v x, (links G D a).card := swap_cards _ _
    _ ≤ ∑ _a ∈ common G v x, 7 := sum_le_sum cap
    _ = _ := by rw [sum_const, smul_eq_mul, Nat.mul_comm]

/-- The capacity test stops at four common neighbours. -/
theorem capacity_threshold (c : ℕ) : 20 + c ≤ 7 * c ↔ 4 ≤ c := by omega

/-- Uniform floor for every pair of distinct nonadjacent roots of codegree
one, two or three. The second root belongs to the actual first core. -/
theorem exterior_floor (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (v : V) (x : exterior G v) (hc : (common G v x).card ≤ 3) :
    28 + 8 * (common G v x).card ≤ (core (core G v) x).edgeFinset.card := by
  have hd := degree_add_codegree hr v x
  have hw := wing_size hr v x
  have hlo := cross_lower hG hr v x
  have hne : cross G v x ≠ (wing G v x).card := by
    intro he
    have := (capacity_threshold _).mp (matching_capacity hG hr v x he)
    omega
  rw [exterior_edges hG hr]
  omega

/-- At c = 4 the 24 exterior vertices fit into 28 incidences. The degree
count gives 59, with equality precisely at five cross edges. This does
not assert that such a graph exists. -/
theorem codegree_four (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (v : V) (x : exterior G v) (hc : (common G v x).card = 4) :
    Fintype.card (exterior (core G v) x) = 24 ∧
    59 ≤ (core (core G v) x).edgeFinset.card ∧
    ((core (core G v) x).edgeFinset.card = 59 ↔ cross G v x = 5) := by
  rw [exterior_order hr, exterior_edges hG hr, hc]
  have hd := degree_add_codegree hr v x
  have hlo := cross_lower hG hr v x
  omega

/-- At **any** first root, apply the second-root charging lemma directly
to the 99-edge first core. No published floor is needed in this case. -/
theorem regular_covering (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9) (v : V) :
    ∃ x : exterior G v,
      let H := core G v
      let J := core H x
      J.CliqueFree 3 ∧ J.IndepSetFree 8 ∧
        ((H.degree x = 8 ∧ (common G v x).card = 1 ∧
          Fintype.card (exterior H x) = 21 ∧ 36 ≤ J.edgeFinset.card ∧ J.edgeFinset.card ≤ 52) ∨
         (H.degree x = 7 ∧ (common G v x).card = 2 ∧
          Fintype.card (exterior H x) = 22 ∧ 44 ≤ J.edgeFinset.card ∧ J.edgeFinset.card ≤ 54) ∨
         (H.degree x = 6 ∧ (common G v x).card = 3 ∧
          Fintype.card (exterior H x) = 23 ∧ 52 ≤ J.edgeFinset.card ∧ J.edgeFinset.card ≤ 54)) := by
  let H := core G v
  have hT : H.CliqueFree 3 := core_triangleFree G hG.1 v
  have hI : H.IndepSetFree 9 := core_indepSetFree G hG.2 v
  have h30 : Fintype.card (exterior G v) = 30 := by
    rw [card_exterior, Fintype.card_fin, hr v]
  have h99 : H.edgeFinset.card = 99 := first_core_edges hG hr v
  have hd (x : exterior G v) : H.degree x ≤ 8 := by
    have hp := codegree_pos hG hr v x
    have hx : H.degree x + (common G v x).card = 9 := degree_add_codegree hr v x
    omega
  obtain ⟨x, h6, h8, hmax⟩ := exists_second_root H hT h30 (by omega) h99.le hd
  refine ⟨x, core_triangleFree H hT x, core_indepSetFree H hI x, ?_⟩
  have hx : H.degree x + (common G v x).card = 9 := degree_add_codegree hr v x
  have hmin := exterior_floor hG hr v x (by omega)
  have horder := exterior_order hr v x
  rcases (by omega : H.degree x = 8 ∨ H.degree x = 7 ∨ H.degree x = 6) with h | h | h
  · refine Or.inl ⟨h, by omega, ?_, ?_, ?_⟩
    · rw [horder, show (common G v x).card = 1 by omega]
    · exact le_trans (by omega) hmin
    · rwa [h] at hmax
  · refine Or.inr (Or.inl ⟨h, by omega, ?_, ?_, ?_⟩)
    · rw [horder, show (common G v x).card = 2 by omega]
    · exact le_trans (by omega) hmin
    · rwa [h] at hmax
  · refine Or.inr (Or.inr ⟨h, by omega, ?_, ?_, ?_⟩)
    · rw [horder, show (common G v x).card = 3 by omega]
    · exact le_trans (by omega) hmin
    · rwa [h] at hmax

end AutoMath.Ramsey310RegularExterior
