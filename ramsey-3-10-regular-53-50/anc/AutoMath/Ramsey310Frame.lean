import Mathlib

/-!
# The frame for R(3,10): shared definition and the covering lemma

Route task 1 of `projects/ramsey-3-10/ROUTE.md` (gap G0).

* `IsRamsey310 G` : `G` is a graph on `Fin 40` with no triangle and no independent 10-set,
  stated with Mathlib's `CliqueFree` and `IndepSetFree`.
* `Ramsey310Frame.degree_le_nine` : every degree is at most 9.
* `Ramsey310Frame.card_edgeFinset_le` : the graph has at most 180 edges.
* `Ramsey310Frame.coreEdges G v` : the edges of the core `G_v = G - N[v]`, i.e. the edges of `G`
  both of whose endpoints are different from `v` and not adjacent to `v`.
* `Ramsey310Frame.coreEdges_card_add_sum_degree` : for a triangle-free graph,
  `e(G_v) + ∑_{x ∈ N(v)} deg x = e(G)`.
* `Ramsey310Frame.covering` : the covering lemma of ROUTE.md §2: either `G` is 9-regular,
  or some vertex `v` has degree `d ≤ 8` and its core has at most `180 - 9 d` edges.

No `decide` over graphs on `Fin 40` is used.
-/

open Finset SimpleGraph

/-- A (3,10;40)-graph: triangle-free with no independent set of size 10. -/
def IsRamsey310 (G : SimpleGraph (Fin 40)) : Prop :=
  G.CliqueFree 3 ∧ G.IndepSetFree 10

namespace Ramsey310Frame

variable {G : SimpleGraph (Fin 40)} [DecidableRel G.Adj]

/-- (a) Every vertex of a (3,10;40)-graph has degree at most 9, because its neighbourhood is an
independent set. -/
theorem degree_le_nine (hG : IsRamsey310 G) (v : Fin 40) : G.degree v ≤ 9 := by
  by_contra h
  obtain ⟨t, ht, hcard⟩ := Finset.exists_subset_card_eq (s := G.neighborFinset v) (n := 10)
    (by rw [card_neighborFinset_eq_degree]; omega)
  have hi := G.isIndepSet_neighborSet_of_triangleFree hG.1 v
  refine hG.2 t ⟨?_, hcard⟩
  intro a ha b hb hab
  exact hi (by simpa using ht ha) (by simpa using ht hb) hab

/-- (b) A (3,10;40)-graph has at most 180 edges (handshake lemma and (a)). -/
theorem card_edgeFinset_le (hG : IsRamsey310 G) : G.edgeFinset.card ≤ 180 := by
  have h1 := G.sum_degrees_eq_twice_card_edges
  have h2 : ∑ v, G.degree v ≤ ∑ _v : Fin 40, 9 :=
    Finset.sum_le_sum fun v _ => degree_le_nine hG v
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h2
  omega

open Classical in
/-- The edges of the core `G_v = G - N[v]`: edges of `G` all of whose endpoints are different
from `v` and not adjacent to `v`. -/
noncomputable def coreEdges (G : SimpleGraph (Fin 40)) [DecidableRel G.Adj] (v : Fin 40) :
    Finset (Sym2 (Fin 40)) :=
  G.edgeFinset.filter (fun e => ∀ x ∈ e, x ≠ v ∧ ¬ G.Adj v x)

/-- Edge count through a vertex of a triangle-free graph on `Fin 40`:
`e(G_v) + ∑_{x ∈ N(v)} deg x = e(G)`. -/
theorem coreEdges_card_add_sum_degree (hT : G.CliqueFree 3) (v : Fin 40) :
    (coreEdges G v).card + ∑ x ∈ G.neighborFinset v, G.degree x = G.edgeFinset.card := by
  classical
  have hind := G.isIndepSet_neighborSet_of_triangleFree hT v
  have hdisj : ((G.neighborFinset v : Finset (Fin 40)) : Set (Fin 40)).PairwiseDisjoint
      (fun x => G.incidenceFinset x) := by
    intro x hx y hy hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro e hex hey
    rw [mem_incidenceFinset] at hex hey
    have hexy : e = s(x, y) := (Sym2.mem_and_mem_iff hxy).mp ⟨hex.2, hey.2⟩
    have hadj : G.Adj x y := by rw [← mem_edgeSet, ← hexy]; exact hex.1
    exact hind (by simpa using hx) (by simpa using hy) hxy hadj
  have hU : G.edgeFinset.filter (fun e => ∃ x ∈ G.neighborFinset v, x ∈ e) =
      (G.neighborFinset v).biUnion (fun x => G.incidenceFinset x) := by
    ext e
    simp only [mem_filter, mem_biUnion, mem_incidenceFinset, incidenceSet, Set.mem_ofPred_eq,
      mem_edgeFinset]
    constructor
    · rintro ⟨he, x, hx, hxe⟩; exact ⟨x, hx, he, hxe⟩
    · rintro ⟨x, hx, he, hxe⟩; exact ⟨he, x, hx, hxe⟩
  have hC : G.edgeFinset.filter (fun e => ¬ ∃ x ∈ G.neighborFinset v, x ∈ e) =
      coreEdges G v := by
    ext e
    simp only [coreEdges, mem_filter]
    constructor
    · rintro ⟨he, hn⟩
      refine ⟨he, fun x hx => ⟨?_, ?_⟩⟩
      · rintro rfl
        obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hx
        exact hn ⟨w, by simpa using he, Sym2.mem_mk_right _ _⟩
      · intro hvx
        exact hn ⟨x, by simpa using hvx, hx⟩
    · rintro ⟨he, hc⟩
      exact ⟨he, fun ⟨x, hxN, hx⟩ => (hc x hx).2 (by simpa using hxN)⟩
  rw [← card_filter_add_card_filter_not (s := G.edgeFinset)
    (p := fun e => ∃ x ∈ G.neighborFinset v, x ∈ e), hU, hC, card_biUnion hdisj]
  simp only [card_incidenceFinset_eq_degree]
  exact add_comm _ _

/-- (c) The covering lemma (ROUTE.md §2, Angeltveit's Proposition 2.1 transferred to order 40):
a (3,10;40)-graph is 9-regular, or it has a vertex `v` of degree `d ≤ 8` whose core
`G_v = G - N[v]` has at most `180 - 9 d` edges. -/
theorem covering (hG : IsRamsey310 G) :
    G.IsRegularOfDegree 9 ∨
      ∃ v, G.degree v ≤ 8 ∧ (coreEdges G v).card ≤ 180 - 9 * G.degree v := by
  classical
  by_contra hcon
  rw [not_or, not_exists] at hcon
  obtain ⟨hreg, hall⟩ := hcon
  have hdeg := degree_le_nine hG
  -- weights `w x = 9 - deg x`, total `W`, and `ε v = ∑_{x ∈ N(v)} w x`
  set W := ∑ x, (9 - G.degree x) with hWdef
  have hE : 2 * G.edgeFinset.card + W = 360 := by
    rw [← G.sum_degrees_eq_twice_card_edges, hWdef, ← sum_add_distrib]
    have : ∀ x : Fin 40, G.degree x + (9 - G.degree x) = 9 := fun x => by
      have := hdeg x; omega
    simp only [this, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hε : ∀ v, ∑ x ∈ G.neighborFinset v, G.degree x +
      ∑ x ∈ G.neighborFinset v, (9 - G.degree x) = 9 * G.degree v := by
    intro v
    rw [← sum_add_distrib]
    have : ∀ x : Fin 40, G.degree x + (9 - G.degree x) = 9 := fun x => by
      have := hdeg x; omega
    simp only [this, sum_const, card_neighborFinset_eq_degree, smul_eq_mul]
    ring
  have key : ∀ v, G.degree v ≤ 8 → W < 2 * ∑ x ∈ G.neighborFinset v, (9 - G.degree x) := by
    intro v hv
    have h1 := hall v
    have h2 := coreEdges_card_add_sum_degree hG.1 v
    have h3 := hε v
    have h4 : 180 - 9 * G.degree v < (coreEdges G v).card := by
      by_contra h; exact h1 ⟨hv, by omega⟩
    omega
  -- a deficient vertex `v`
  obtain ⟨v, hv⟩ : ∃ v, G.degree v ≠ 9 := by
    by_contra h
    push Not at h
    exact hreg h
  have hv8 : G.degree v ≤ 8 := by have := hdeg v; omega
  have hkv := key v hv8
  -- it has a deficient neighbour `u`
  obtain ⟨u, huN, hu⟩ : ∃ u ∈ G.neighborFinset v, 9 - G.degree u ≠ 0 := by
    by_contra h
    push Not at h
    rw [sum_eq_zero h] at hkv
    omega
  have hu8 : G.degree u ≤ 8 := by omega
  have hku := key u hu8
  have hvu : G.Adj v u := by simpa using huN
  -- the neighbourhoods of adjacent `u` and `v` are disjoint
  have hdisj : Disjoint (G.neighborFinset u) (G.neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro x hxu hxv
    rw [mem_neighborFinset] at hxu hxv
    exact hG.1 {v, u, x} (is3Clique_triple_iff.mpr ⟨hvu, hxv, hxu⟩)
  have hsum : ∑ x ∈ G.neighborFinset u, (9 - G.degree x) +
      ∑ x ∈ G.neighborFinset v, (9 - G.degree x) ≤ W := by
    rw [← sum_union hdisj, hWdef]
    exact sum_le_sum_of_subset (subset_univ _)
  omega

end Ramsey310Frame
