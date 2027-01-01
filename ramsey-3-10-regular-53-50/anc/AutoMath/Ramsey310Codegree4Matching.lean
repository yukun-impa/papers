import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic

/-!
# The five-cross-edge branch at a marked codegree-four pair

The neighborhood shores admit a perfect matching by Hall's theorem. When there
are five cross edges, these are precisely the matching edges. An independent
set in the exterior then obeys the incidence inequality obtained by choosing one
untouched endpoint of each available matching edge.
-/

namespace AutoMath.Ramsey310Codegree4Matching

open Finset

variable {V : Type*} [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The independence number is at most nine, expressed for finite sets. -/
def IndependenceBound : Prop :=
  ∀ S : Finset V, G.IsIndepSet (S : Set V) → S.card ≤ 9

omit [DecidableRel G.Adj] in
theorem indep_union {P Q : Finset V} (hP : G.IsIndepSet (P : Set V))
    (hQ : G.IsIndepSet (Q : Set V))
    (hPQ : ∀ p ∈ P, ∀ q ∈ Q, ¬ G.Adj p q) :
    G.IsIndepSet (↑(P ∪ Q) : Set V) := by
  intro p hp q hq hpq hadj
  rcases mem_union.mp (mem_coe.mp hp) with hp | hp <;>
    rcases mem_union.mp (mem_coe.mp hq) with hq | hq
  · exact hP hp hq hpq hadj
  · exact hPQ p hp q hq hadj
  · exact hPQ q hq p hp hadj.symm
  · exact hQ hp hq hpq hadj

/-- Hall's condition follows by adjoining the common neighbors to any deficient
set and the vertices of the opposite shore that it misses. -/
theorem cross_edges_form_perfect_matching {A B C : Finset V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hSize : B.card + C.card = 9) (hSame : A.card = B.card)
    (hLeft : G.IsIndepSet (↑(A ∪ C) : Set V))
    (hRight : G.IsIndepSet (↑(B ∪ C) : Set V))
    (hα : IndependenceBound G)
    (hEdges : ((A ×ˢ B).filter fun p => G.Adj p.1 p.2).card = A.card) :
    ∃ f : (↑A : Set V) ≃ (↑B : Set V),
      ∀ (a : (↑A : Set V)) (b : (↑B : Set V)),
        G.Adj (a : V) (b : V) ↔ f a = b := by
  let t (a : (↑A : Set V)) := B.filter fun b => G.Adj (a : V) b
  have hall : ∀ S : Finset (↑A : Set V), S.card ≤ (S.biUnion t).card := by
    intro S
    let P := S.image Subtype.val
    let N := S.biUnion t
    let Q := B \ N
    have hPA : P ⊆ A := by
      intro p hp
      obtain ⟨a, _, rfl⟩ := mem_image.mp hp
      exact a.property
    have hNB : N ⊆ B := by
      intro b hb
      obtain ⟨a, _, hab⟩ := mem_biUnion.mp hb
      exact (mem_filter.mp hab).1
    have hQB : Q ⊆ B := sdiff_subset
    have hCardP : P.card = S.card := card_image_of_injective _ Subtype.val_injective
    have hCardQ : Q.card + N.card = B.card := card_sdiff_add_card_eq_card hNB
    have hInd : G.IsIndepSet (↑((P ∪ C) ∪ Q) : Set V) := by
      apply indep_union G
      · exact hLeft.mono (by
          intro p hp
          exact mem_union.mpr ((mem_union.mp (mem_coe.mp hp)).imp (hPA ·) id))
      · exact hRight.mono (fun q hq => mem_union_left C (hQB hq))
      · intro p hp q hq hpq
        rcases mem_union.mp hp with hp | hp
        · obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
          exact (mem_sdiff.mp hq).2 (mem_biUnion.mpr
            ⟨a, ha, mem_filter.mpr ⟨hQB hq, hpq⟩⟩)
        · have hne : p ≠ q := fun he => disjoint_left.mp hBC (hQB hq) (he ▸ hp)
          exact hRight (mem_union_right B hp) (mem_union_left C (hQB hq)) hne hpq
    have hDisj : Disjoint (P ∪ C) Q := by
      rw [disjoint_union_left]
      exact ⟨hAB.mono hPA hQB, hBC.symm.mono_right hQB⟩
    have hs := hα _ hInd
    rw [card_union_of_disjoint hDisj, card_union_of_disjoint (hAC.mono_left hPA),
      hCardP] at hs
    change S.card ≤ N.card
    omega
  obtain ⟨f, hf, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  let g (a : (↑A : Set V)) : (↑B : Set V) := ⟨f a, (mem_filter.mp (hf_mem a)).1⟩
  have hg : Function.Injective g := fun _ _ h => hf (congrArg Subtype.val h)
  have hcards : Fintype.card (↑A : Set V) = Fintype.card (↑B : Set V) := by
    simpa using hSame
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg, hcards⟩)
  let edges := (A ×ˢ B).filter fun p => G.Adj p.1 p.2
  let edgeOf (a : (↑A : Set V)) : V × V := (a.val, f a)
  let matched := univ.image edgeOf
  have hEdgeOf : Function.Injective edgeOf := by
    intro a a' ha
    exact Subtype.val_injective (congrArg Prod.fst ha)
  have hsub : matched ⊆ edges := by
    intro p hp
    obtain ⟨a, _, rfl⟩ := mem_image.mp hp
    have ha := mem_filter.mp (hf_mem a)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨a.property, ha.1⟩, ha.2⟩
  have hsize : matched.card = A.card := by
    rw [show matched = univ.image edgeOf from rfl, card_image_of_injective _ hEdgeOf]
    simp
  have heq : matched = edges := eq_of_subset_of_card_le hsub (by rw [hsize]; exact hEdges.le)
  refine ⟨e, fun a b => ⟨?_, ?_⟩⟩
  · intro hab
    have hp : ((a : V), (b : V)) ∈ edges :=
      mem_filter.mpr ⟨mem_product.mpr ⟨a.property, b.property⟩, hab⟩
    rw [← heq] at hp
    obtain ⟨a', _, ha'⟩ := mem_image.mp hp
    have hea : a' = a := Subtype.val_injective (congrArg Prod.fst ha')
    subst a'
    exact Subtype.val_injective (congrArg Prod.snd ha')
  · intro hab
    have hadj := (mem_filter.mp (hf_mem a)).2
    change g a = b at hab
    have hv : f a = (b : V) := congrArg Subtype.val hab
    rwa [hv] at hadj

theorem five_cross_edges_form_perfect_matching {A B C : Finset V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hA : A.card = 5) (hB : B.card = 5) (hC : C.card = 4)
    (hLeft : G.IsIndepSet (↑(A ∪ C) : Set V))
    (hRight : G.IsIndepSet (↑(B ∪ C) : Set V))
    (hα : IndependenceBound G)
    (hEdges : ((A ×ˢ B).filter fun p => G.Adj p.1 p.2).card = 5) :
    ∃ f : (↑A : Set V) ≃ (↑B : Set V),
      ∀ (a : (↑A : Set V)) (b : (↑B : Set V)),
        G.Adj (a : V) (b : V) ↔ f a = b :=
  cross_edges_form_perfect_matching G hAB hAC hBC (by omega) (hA.trans hB.symm)
    hLeft hRight hα (hEdges.trans hA.symm)

/-- Identify the neighborhood parts of a triangle-free graph with a
five-edge cross graph. -/
theorem rooted_five_cross_edges_form_perfect_matching
    {x y : V} {A B C : Finset V}
    (hTriangle : G.CliqueFree 3)
    (hAdef : ∀ p, p ∈ A ↔ G.Adj x p ∧ ¬ G.Adj y p)
    (hBdef : ∀ p, p ∈ B ↔ G.Adj y p ∧ ¬ G.Adj x p)
    (hCdef : ∀ p, p ∈ C ↔ G.Adj x p ∧ G.Adj y p)
    (hA : A.card = 5) (hB : B.card = 5) (hC : C.card = 4)
    (hα : IndependenceBound G)
    (hEdges : ((A ×ˢ B).filter fun p => G.Adj p.1 p.2).card = 5) :
    ∃ f : (↑A : Set V) ≃ (↑B : Set V),
      ∀ (a : (↑A : Set V)) (b : (↑B : Set V)),
        G.Adj (a : V) (b : V) ↔ f a = b := by
  apply five_cross_edges_form_perfect_matching G _ _ _ hA hB hC _ _ hα hEdges
  · exact disjoint_left.mpr fun a ha hb => ((hAdef a).mp ha).2 ((hBdef a).mp hb).1
  · exact disjoint_left.mpr fun a ha hc => ((hAdef a).mp ha).2 ((hCdef a).mp hc).2
  · exact disjoint_left.mpr fun b hb hc => ((hBdef b).mp hb).2 ((hCdef b).mp hc).1
  · apply (G.isIndepSet_neighborSet_of_triangleFree hTriangle x).mono
    intro p hp
    exact (mem_union.mp (mem_coe.mp hp)).elim (fun ha => ((hAdef p).mp ha).1)
      (fun hc => ((hCdef p).mp hc).1)
  · apply (G.isIndepSet_neighborSet_of_triangleFree hTriangle y).mono
    intro p hp
    exact (mem_union.mp (mem_coe.mp hp)).elim (fun hb => ((hBdef p).mp hb).1)
      (fun hc => ((hCdef p).mp hc).2)

/-- All vertices touched by some member of the finite set `X`. -/
def touched [Fintype V] (X : Finset V) : Finset V :=
  X.biUnion fun v => G.neighborFinset v

/-- The number of matching edges with both endpoints touched by `X`. -/
def splitEdges {A B : Finset V} (f : (↑A : Set V) ≃ (↑B : Set V)) (U : Finset V) :
    Finset (↑A : Set V) :=
  univ.filter fun a => a.val ∈ U ∧ (f a).val ∈ U

/-- Choose all untouched common vertices and one endpoint of every available
matching edge to extend an exterior independent set. -/
theorem exists_matched_extension [Fintype V] {A B C X : Finset V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hLeft : G.IsIndepSet (↑(A ∪ C) : Set V))
    (hRight : G.IsIndepSet (↑(B ∪ C) : Set V))
    (f : (↑A : Set V) ≃ (↑B : Set V))
    (hf : ∀ (a : (↑A : Set V)) (b : (↑B : Set V)),
      G.Adj (a : V) (b : V) ↔ f a = b)
    (hX : G.IsIndepSet (X : Set V)) :
    ∃ Y : Finset V, Y ⊆ (A ∪ B) ∪ C ∧ G.IsIndepSet (↑(X ∪ Y) : Set V) ∧
      Y.card + ((C ∩ touched G X).card + (splitEdges f (touched G X)).card) =
        A.card + C.card := by
  let U := touched G X
  let available := univ.filter fun a : (↑A : Set V) => ¬ (a.val ∈ U ∧ (f a).val ∈ U)
  let choose (a : (↑A : Set V)) : V := if a.val ∈ U then (f a).val else a.val
  let P := available.image choose
  have hChoose : Function.Injective choose := by
    intro a b hab
    by_cases ha : a.val ∈ U <;> by_cases hb : b.val ∈ U <;>
      simp only [choose, ha, hb, ite_true, ite_false] at hab
    · exact f.injective (Subtype.val_injective hab)
    · exact (disjoint_left.mp hAB b.property (hab ▸ (f a).property)).elim
    · exact (disjoint_left.mp hAB a.property (hab.symm ▸ (f b).property)).elim
    · exact Subtype.val_injective hab
  have hPart : ∀ p ∈ P, p ∈ A ∪ B := by
    intro p hp
    obtain ⟨a, _, rfl⟩ := mem_image.mp hp
    by_cases ha : a.val ∈ U
    · simp [choose, ha]
    · simp [choose, ha]
  have hUntouched : ∀ p ∈ P, p ∉ U := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
    have hav := (mem_filter.mp ha).2
    by_cases ht : a.val ∈ U
    · simpa [choose, ht] using fun hm => hav ⟨ht, hm⟩
    · simp [choose, ht]
  have hP : G.IsIndepSet (P : Set V) := by
    intro p hp q hq hpq hadj
    obtain ⟨a, _, rfl⟩ := mem_image.mp (mem_coe.mp hp)
    obtain ⟨b, _, rfl⟩ := mem_image.mp (mem_coe.mp hq)
    have hne : a ≠ b := fun he => hpq (congrArg choose he)
    by_cases ha : a.val ∈ U <;> by_cases hb : b.val ∈ U <;>
      simp only [choose, ha, hb, ite_true, ite_false] at hadj hpq
    · exact hRight (mem_union_left C (f a).property) (mem_union_left C (f b).property)
        hpq hadj
    · exact hne (f.injective ((hf b (f a)).mp hadj.symm).symm)
    · exact hne (f.injective ((hf a (f b)).mp hadj))
    · exact hLeft (mem_union_left C a.property) (mem_union_left C b.property) hpq hadj
  have hCP : Disjoint (C \ U) P := by
    apply disjoint_left.mpr
    intro p hpC hpP
    rcases mem_union.mp (hPart p hpP) with hp | hp
    · exact disjoint_left.mp hAC hp (mem_sdiff.mp hpC).1
    · exact disjoint_left.mp hBC hp (mem_sdiff.mp hpC).1
  have hJoined : G.IsIndepSet (↑((C \ U) ∪ P) : Set V) := by
    apply indep_union G
    · exact hLeft.mono (fun p hp => mem_union_right A (mem_sdiff.mp (mem_coe.mp hp)).1)
    · exact hP
    · intro p hp q hq hadj
      have hpC := (mem_sdiff.mp hp).1
      have hne : p ≠ q := fun he => disjoint_left.mp hCP hp (he ▸ hq)
      rcases mem_union.mp (hPart q hq) with hqa | hqb
      · exact hLeft (mem_union_right A hpC) (mem_union_left C hqa) hne hadj
      · exact hRight (mem_union_right B hpC) (mem_union_left C hqb) hne hadj
  have hJoinedSub : (C \ U) ∪ P ⊆ (A ∪ B) ∪ C :=
    fun p hp => (mem_union.mp hp).elim
      (fun hc => mem_union_right _ (mem_sdiff.mp hc).1)
      (fun hpm => mem_union_left _ (hPart p hpm))
  have hFull : G.IsIndepSet (↑(X ∪ ((C \ U) ∪ P)) : Set V) := by
    apply indep_union G hX hJoined
    intro p hp q hq hadj
    have hqU : q ∈ U := mem_biUnion.mpr ⟨p, hp, G.mem_neighborFinset _ _ |>.mpr hadj⟩
    rcases mem_union.mp hq with hqC | hqP
    · exact (mem_sdiff.mp hqC).2 hqU
    · exact hUntouched q hqP hqU
  have hCountP : P.card = available.card := card_image_of_injective _ hChoose
  have hCountC : (C ∩ U).card + (C \ U).card = C.card :=
    card_inter_add_card_sdiff _ _
  have hCountEdges : (splitEdges f U).card + available.card = A.card := by
    simpa [splitEdges, available] using
      (card_filter_add_card_filter_not (s := (univ : Finset (↑A : Set V)))
        (fun a => a.val ∈ U ∧ (f a).val ∈ U))
  refine ⟨(C \ U) ∪ P, hJoinedSub, hFull, ?_⟩
  rw [card_union_of_disjoint hCP, hCountP]
  change (C \ U).card + available.card + ((C ∩ U).card + (splitEdges f U).card) = _
  omega

/-- Every independent exterior set has size at most the number of touched
common neighbors plus the number of matching edges touched at both ends. -/
theorem exterior_independent_set_bound_of_card_add [Fintype V] {A B C X : Finset V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hSize : A.card + C.card = 9)
    (hLeft : G.IsIndepSet (↑(A ∪ C) : Set V))
    (hRight : G.IsIndepSet (↑(B ∪ C) : Set V))
    (hα : IndependenceBound G)
    (f : (↑A : Set V) ≃ (↑B : Set V))
    (hf : ∀ (a : (↑A : Set V)) (b : (↑B : Set V)),
      G.Adj (a : V) (b : V) ↔ f a = b)
    (hX : G.IsIndepSet (X : Set V)) (hXDisj : Disjoint X ((A ∪ B) ∪ C)) :
    X.card ≤ (C ∩ touched G X).card + (splitEdges f (touched G X)).card := by
  obtain ⟨Y, hY, hi, hcard⟩ := exists_matched_extension G hAB hAC hBC hLeft hRight f hf hX
  have h := hα _ hi
  rw [card_union_of_disjoint (hXDisj.mono_right hY)] at h
  omega

theorem exterior_independent_set_bound [Fintype V] {A B C X : Finset V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hA : A.card = 5) (hC : C.card = 4)
    (hLeft : G.IsIndepSet (↑(A ∪ C) : Set V))
    (hRight : G.IsIndepSet (↑(B ∪ C) : Set V))
    (hα : IndependenceBound G)
    (f : (↑A : Set V) ≃ (↑B : Set V))
    (hf : ∀ (a : (↑A : Set V)) (b : (↑B : Set V)),
      G.Adj (a : V) (b : V) ↔ f a = b)
    (hX : G.IsIndepSet (X : Set V)) (hXDisj : Disjoint X ((A ∪ B) ∪ C)) :
    X.card ≤ (C ∩ touched G X).card + (splitEdges f (touched G X)).card :=
  exterior_independent_set_bound_of_card_add G hAB hAC hBC (by omega)
    hLeft hRight hα f hf hX hXDisj

/-- In a triangle-free graph a row cannot touch both ends of a matching edge. -/
theorem no_split_edge_for_singleton [Fintype V] {A B : Finset V}
    (hTriangle : G.CliqueFree 3) (f : (↑A : Set V) ≃ (↑B : Set V))
    (hf : ∀ a : (↑A : Set V), G.Adj (a : V) (f a : V)) (z : V) :
    splitEdges f (touched G {z}) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro a ha
  have htrace := (mem_filter.mp ha).2
  have h₁ : G.Adj z (a : V) := by simpa [touched] using htrace.1
  have h₂ : G.Adj z (f a : V) := by simpa [touched] using htrace.2
  exact G.isIndepSet_neighborSet_of_triangleFree hTriangle z h₁ h₂ (hf a).ne (hf a)

/-- A seven-row neighborhood of a common neighbor must include a row
touching a second common neighbor. -/
theorem seven_rows_force_mixed_common_neighbor [Fintype V] {A B C X : Finset V}
    (f : (↑A : Set V) ≃ (↑B : Set V)) (hA : A.card = 5) (hX : X.card = 7)
    (hBound : X.card ≤ (C ∩ touched G X).card + (splitEdges f (touched G X)).card)
    (c : V) (hMeet : ∀ z ∈ X, G.Adj z c) :
    ∃ z ∈ X, ∃ c' ∈ C, c' ≠ c ∧ G.Adj z c ∧ G.Adj z c' := by
  by_contra! h
  have hCsub : C ∩ touched G X ⊆ {c} := by
    intro p hp
    obtain ⟨hpC, hpU⟩ := mem_inter.mp hp
    obtain ⟨z, hz, hzp⟩ := mem_biUnion.mp hpU
    by_contra hne
    exact h z hz p hpC (fun he => hne (mem_singleton.mpr he))
      (hMeet z hz) ((G.mem_neighborFinset _ _).mp hzp)
  have hCCount : (C ∩ touched G X).card ≤ 1 := by simpa using card_le_card hCsub
  have hSplitCount : (splitEdges f (touched G X)).card ≤ 5 := by
    simpa [splitEdges, hA] using card_le_card (filter_subset _ (univ : Finset (↑A : Set V)))
  omega

omit [DecidableEq V] in
/-- With 28 common-neighbor incidences over 24 nonempty traces, at least 20
rows have a unique common neighbor. -/
theorem at_least_twenty_singletons {D : Finset V} (cDegree : V → ℕ)
    (hD : D.card = 24) (hPositive : ∀ z ∈ D, 1 ≤ cDegree z)
    (hSum : ∑ z ∈ D, cDegree z = 28) :
    20 ≤ (D.filter fun z => cDegree z = 1).card := by
  have hLocal : ∀ z ∈ D, 2 ≤ cDegree z + (if cDegree z = 1 then 1 else 0) := by
    intro z hz
    have h := hPositive z hz
    split <;> omega
  have h := sum_le_sum hLocal
  have hCount : (∑ z ∈ D, if cDegree z = 1 then 1 else 0) =
      (D.filter fun z => cDegree z = 1).card := by
    simp
  rw [sum_add_distrib, hCount, hSum] at h
  simp [hD] at h
  omega

end AutoMath.Ramsey310Codegree4Matching
