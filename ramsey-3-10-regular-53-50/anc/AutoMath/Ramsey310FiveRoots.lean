import AutoMath.Ramsey310FourRoots

/-!
# Five independent second roots at the 52-edge layer

Equality in e(L) ≥ |L| − 8 makes H[L] a matching with isolates. Each
outside vertex must see an isolate, which costs too many incidences when
|L| ≥ 14. This improves the constant from 16 to 22 in the dart count.
-/

open Finset SimpleGraph

namespace AutoMath.Ramsey310FiveRoots

open Ramsey310SecondRoot Ramsey310RegularExterior Ramsey310FourRoots

section Deletion

variable {V : Type*} [Fintype V] [DecidableEq V] (J : SimpleGraph V) [DecidableRel J.Adj]

/-- Deleting an independent set A removes one edge per incidence at A.
Apply the n − k bound to the remaining vertices. -/
private theorem deletion_bound (A : Finset V) (ha : J.IsIndepSet A) (k : ℕ)
    (hf : ∀ S ⊆ univ \ A, ¬ J.IsNIndepSet (k + 1) S) :
    Fintype.card V + ∑ a ∈ A, J.degree a ≤ J.edgeFinset.card + k + A.card := by
  have disj : (A : Set V).PairwiseDisjoint (fun x => J.incidenceFinset x) := by
    intro x hx y hy hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro e hex hey
    rw [mem_incidenceFinset] at hex hey
    have he := (Sym2.mem_and_mem_iff hxy).mp ⟨hex.2, hey.2⟩
    apply ha hx hy hxy
    rw [← mem_edgeSet, ← he]
    exact hex.1
  let R := univ \ A
  let E := J.edgeFinset.filter fun e => e.toFinset ⊆ R
  let D := A.biUnion (fun x => J.incidenceFinset x)
  have hd : D.card = ∑ a ∈ A, J.degree a := by
    unfold D
    rw [card_biUnion disj]
    simp only [card_incidenceFinset_eq_degree]
  have he : E.card = (J.induce (R : Set V)).edgeFinset.card :=
    card_filter_edgeFinset_toFinset_subset (G := J) R
  have hsep : Disjoint E D := by
    refine disjoint_left.mpr fun e he' hd' => ?_
    obtain ⟨x, hx, hxe⟩ := mem_biUnion.mp hd'
    have hmem : x ∈ e := (mem_incidenceFinset.mp hxe).2
    exact (mem_sdiff.mp ((mem_filter.mp he').2 (Sym2.mem_toFinset.mpr hmem))).2 hx
  have hs : E ∪ D ⊆ J.edgeFinset := by
    refine union_subset (filter_subset _ _) ?_
    intro e h
    obtain ⟨x, _, hx⟩ := mem_biUnion.mp h
    exact J.incidenceFinset_subset x hx
  have hcount := card_le_card hs
  rw [card_union_of_disjoint hsep, he, hd] at hcount
  have hr : R.card ≤ (J.induce (R : Set V)).edgeFinset.card + k := by
    by_contra! h
    obtain ⟨S, hS, hi⟩ := independent_of_edges J R (k + 1) (by omega)
    exact hf S hS hi
  have hc : R.card + A.card = Fintype.card V :=
    (card_sdiff_add_card_eq_card (subset_univ A)).trans card_univ
  omega

/-- At equality a vertex of degree two or more would leave an independent
nine after its deletion. -/
theorem degree_le_one (hi : J.IndepSetFree 9) (he : J.edgeFinset.card + 8 = Fintype.card V)
    (x : V) : J.degree x ≤ 1 := by
  have h := deletion_bound J {x} (by simp [isIndepSet_iff]) 8 (fun S _ => hi S)
  rw [sum_singleton, card_singleton] at h
  omega

/-- The nonisolates account for exactly two vertices per edge. -/
theorem count_isolates (hi : J.IndepSetFree 9) (he : J.edgeFinset.card + 8 = Fintype.card V) :
    (univ.filter fun x => J.degree x = 0).card + Fintype.card V = 16 := by
  have h : ∑ x, ((if J.degree x = 0 then 1 else 0) + J.degree x) = Fintype.card V := by
    calc
      _ = ∑ _x : V, 1 := by
        apply sum_congr rfl
        intro x _
        have := degree_le_one J hi he x
        split <;> omega
      _ = _ := by simp
  rw [sum_add_distrib, ← card_filter, J.sum_degrees_eq_twice_card_edges] at h
  omega

end Deletion

section Low

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (L : Finset V)

omit [Fintype V] [DecidableEq V] [DecidableRel H.Adj] in
private theorem map_independent {k : ℕ} {S : Finset L}
    (hi : (H.induce (L : Set V)).IsNIndepSet k S) :
    H.IsNIndepSet k (S.map (Function.Embedding.subtype (· ∈ L))) := by
  refine ⟨?_, by rw [card_map, hi.card_eq]⟩
  intro a ha b hb hab
  obtain ⟨x, hx, rfl⟩ := mem_map.mp ha
  obtain ⟨y, hy, rfl⟩ := mem_map.mp hb
  exact hi.isIndepSet hx hy (fun e => hab (congrArg Subtype.val e))

omit [Fintype V] in
/-- The neighbours of x in L are independent. If all have positive
internal degree, deleting them leaves an independent eight in L,
which can be extended by x. -/
theorem sees_isolate (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (he : (H.induce (L : Set V)).edgeFinset.card + 8 = L.card)
    (x : V) (hx : x ∉ L) :
    ∃ y : L, (H.induce (L : Set V)).degree y = 0 ∧ H.Adj x y := by
  let J := H.induce (L : Set V)
  let A : Finset L := univ.filter fun y => H.Adj x y
  have ha : J.IsIndepSet A := by
    intro y hy z hz hyz
    exact H.isIndepSet_neighborSet_of_triangleFree hT x (mem_filter.mp hy).2
      (mem_filter.mp hz).2 (fun e => hyz (Subtype.ext e))
  have hf : ∀ S ⊆ univ \ A, ¬ J.IsNIndepSet 8 S := by
    intro S hS hi
    let T := S.map (Function.Embedding.subtype (· ∈ L))
    have ht : H.IsNIndepSet 8 T := map_independent H L hi
    have miss : ∀ y ∈ T, y ∈ L ∧ ¬ H.Adj x y := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := mem_map.mp hy
      exact ⟨z.property, fun h => (mem_sdiff.mp (hS hz)).2 (mem_filter.mpr ⟨mem_univ _, h⟩)⟩
    have hn : x ∉ T := fun h => hx (miss x h).1
    refine hI (insert x T) ⟨?_, by rw [card_insert_of_notMem hn, ht.card_eq]⟩
    intro a ha' b hb hab
    rcases mem_insert.mp ha' with rfl | hat <;> rcases mem_insert.mp hb with rfl | hbt
    · exact H.irrefl
    · exact (miss _ hbt).2
    · exact fun e => (miss _ hat).2 e.symm
    · exact ht.isIndepSet hat hbt hab
  have hd := deletion_bound J A ha 7 hf
  have hc : Fintype.card (L : Set V) = L.card := Fintype.card_coe L
  change J.edgeFinset.card + 8 = L.card at he
  by_contra! hn
  have hsum : A.card ≤ ∑ y ∈ A, J.degree y := by
    calc
      _ = ∑ _y ∈ A, 1 := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro y hy
        exact Nat.one_le_iff_ne_zero.mpr fun e => hn y e (mem_filter.mp hy).2
  have hle : Fintype.card (L : Set V) + A.card ≤ J.edgeFinset.card + 7 + A.card :=
    (Nat.add_le_add_left hsum _).trans hd
  omega

/-- For any set of low-degree vertices large enough, the n − 8 bound
is strict. No total edge count is needed. -/
theorem strict_bound (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (h30 : Fintype.card V = 30) (h6 : ∀ x ∈ L, H.degree x ≤ 6) (hl : 14 ≤ L.card) :
    L.card ≤ (H.induce (L : Set V)).edgeFinset.card + 7 := by
  let J := H.induce (L : Set V)
  have hb : L.card ≤ J.edgeFinset.card + 8 :=
    (Ramsey310SparseCover.induced_bounds H hT hI L).1
  change L.card ≤ J.edgeFinset.card + 7
  by_contra! h
  have he : J.edgeFinset.card + 8 = L.card := by omega
  have hj : J.IndepSetFree 9 := fun _ hi => hI _ (map_independent H L hi)
  let I := univ.filter fun y : L => J.degree y = 0
  have hc : Fintype.card (L : Set V) = L.card := Fintype.card_coe L
  have hi : I.card + L.card = 16 := by
    have := count_isolates J hj (he.trans hc.symm)
    rw [hc] at this
    exact this
  have hcover : univ \ L ⊆ I.biUnion (fun y => H.neighborFinset y) := by
    intro x hx
    obtain ⟨y, hy, ha⟩ := sees_isolate H L hT hI he x (mem_sdiff.mp hx).2
    exact mem_biUnion.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, hy⟩,
      (H.mem_neighborFinset _ _).mpr ha.symm⟩
  have hcap : (univ \ L).card ≤ 6 * I.card := by
    calc
      _ ≤ _ := card_le_card hcover
      _ ≤ _ := card_biUnion_le
      _ ≤ ∑ _y ∈ I, 6 := by
        apply sum_le_sum
        intro y _
        rw [card_neighborFinset_eq_degree]
        exact h6 y y.property
      _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
  rw [card_sdiff_of_subset (subset_univ L), card_univ, h30] at hcap
  omega

end Low

section Covering

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- With the original dart weights the margin is at least 22. Use
e ≥ l − 8 up to 13, e ≥ l − 7 at 14–16 and e ≥ 3l − 40 above 16. -/
theorem eight_edges_bound (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (h30 : Fintype.card V = 30) (hm : H.edgeFinset.card = 99)
    (h7 : ∀ x, H.degree x = 7 → 53 < (core H x).edgeFinset.card)
    (h8 : ∀ x, H.degree x = 8 → 51 < (core H x).edgeFinset.card) :
    22 + 14 * (H.induce (eight H : Set V)).edgeFinset.card ≤ 5 * (Q H).card := by
  have hd := dart_bound H hT hI h30 hm h7 h8
  obtain ⟨h₁, h₃⟩ := Ramsey310SparseCover.induced_bounds H hT hI (low H)
  by_cases h14 : 14 ≤ (low H).card
  · have hs := strict_bound H (low H) hT hI h30 (fun _ hx => (mem_filter.mp hx).2) h14
    by_cases h16 : (low H).card ≤ 16 <;> omega
  · omega

theorem q_bound (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (h30 : Fintype.card V = 30) (hm : H.edgeFinset.card = 99)
    (h7 : ∀ x, H.degree x = 7 → 53 < (core H x).edgeFinset.card)
    (h8 : ∀ x, H.degree x = 8 → 51 < (core H x).edgeFinset.card) :
    22 + 14 * (H.induce (Q H : Set V)).edgeFinset.card ≤ 5 * (Q H).card := by
  have hb := eight_edges_bound H hT hI h30 hm h7 h8
  have := q_edges_le H
  omega

/-- Even if Q has edges, deleting one endpoint per edge leaves at least five. -/
theorem independent_five (S : Finset V)
    (hs : 22 + 14 * (H.induce (S : Set V)).edgeFinset.card ≤ 5 * S.card) :
    ∃ T ⊆ S, H.IsNIndepSet 5 T :=
  independent_of_edges H S 5 (by omega)

/-- In a (3,9;30,99)-graph either one second root attains 53/51 or
five independent degree-eight roots each give 52 exterior edges. -/
theorem covering (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (h30 : Fintype.card V = 30) (hm : H.edgeFinset.card = 99) :
    Covers H 5 :=
  covering_of_selection H hT hI h30 fun h7 h8 =>
    independent_five H (Q H) (q_bound H hT hI h30 hm h7 h8)

end Covering

/-- For every first root v in the regular leaf, failure of both single-root
choices forces five pairwise nonadjacent vertices outside N[v]. Each has
codegree one with v and leaves a (3,8;21,52) joint exterior. -/
theorem regular_covering {G : SimpleGraph (Fin 40)} [DecidableRel G.Adj]
    (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9) (v : Fin 40) :
    RegularCovers G v 5 := by
  have h30 : Fintype.card (exterior G v) = 30 := by
    rw [card_exterior, Fintype.card_fin, hr v]
  exact Covers.regular hr v (covering (core G v) (core_triangleFree G hG.1 v)
    (core_indepSetFree G hG.2 v) h30 (first_core_edges hG hr v))

end AutoMath.Ramsey310FiveRoots
