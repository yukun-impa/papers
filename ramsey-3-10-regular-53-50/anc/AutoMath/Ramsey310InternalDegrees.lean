import AutoMath.Ramsey310HighPairs

/-!
# Edges among fifteen or sixteen vertices of degree six

Give each vertex of L weight t − 1, where t is its degree in J = H[L].
An independent set has weight at most s = e(J) + 8 − |L|. If it contains
all neighbours in L of an outside vertex, the bound drops to s − 1.

The theorem `internal_edges` needs only a triangle-free graph on 30
vertices with no independent nine and degree six on L. The application
`failed_root` uses the 99-edge count and the missed 53/50 ceilings.
-/

open Finset SimpleGraph

namespace AutoMath.Ramsey310InternalDegrees

open Ramsey310FourRoots

section Deletion

variable {V : Type*} [Fintype V] [DecidableEq V] (J : SimpleGraph V) [DecidableRel J.Adj]

/-- Construct an independent k-set off A by deleting one endpoint per
remaining edge. Adapted from the private deletion bound in FiveRoots. -/
private theorem independent_off (A : Finset V) (ha : J.IsIndepSet A) (k : ℕ)
    (h : J.edgeFinset.card + k + A.card ≤ Fintype.card V + ∑ a ∈ A, J.degree a) :
    ∃ S ⊆ univ \ A, J.IsNIndepSet k S := by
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
  have hc : R.card + A.card = Fintype.card V :=
    (card_sdiff_add_card_eq_card (subset_univ A)).trans card_univ
  exact independent_of_edges J R k (by omega)

def weight (z : V) : ℤ := (J.degree z : ℤ) - 1

def slack : ℤ := (J.edgeFinset.card : ℤ) + 8 - Fintype.card V

omit [DecidableEq V] in
private theorem weight_sum (A : Finset V) :
    ∑ z ∈ A, weight J z = (↑(∑ z ∈ A, J.degree z) : ℤ) - A.card := by
  simp [weight, sum_sub_distrib]

/-- Every independent set costs at most the slack. -/
theorem independent_weight (hi : J.IndepSetFree 9) (A : Finset V) (ha : J.IsIndepSet A) :
    ∑ z ∈ A, weight J z ≤ slack J := by
  rw [weight_sum, slack]
  by_contra! h
  obtain ⟨S, _, hs⟩ := independent_off J A ha 9 (by omega)
  exact hi S hs

private theorem eight_off (A : Finset V) (ha : J.IsIndepSet A)
    (h : slack J ≤ ∑ z ∈ A, weight J z) :
    ∃ S ⊆ univ \ A, J.IsNIndepSet 8 S := by
  rw [weight_sum, slack] at h
  exact independent_off J A ha 8 (by omega)

end Deletion

section Outside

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

local notation "J" => H.induce (L : Set V)

private def row (y : V) : Finset L := univ.filter fun z => H.Adj y z

omit [Fintype V] [DecidableEq V] in
private theorem row_independent (hT : H.CliqueFree 3) (y : V) :
    (J).IsIndepSet (row H L y) := by
  intro x hx z hz hxz
  exact H.isIndepSet_neighborSet_of_triangleFree hT y (mem_filter.mp hx).2
    (mem_filter.mp hz).2 (fun e => hxz (Subtype.ext e))

omit [Fintype V] in
/-- If A contains all the neighbours of y in L, an independent eight
off A extends by y. This saves one unit even when A strictly contains
the row. -/
private theorem outside_weight (hI : H.IndepSetFree 9) (y : V) (hy : y ∉ L)
    (A : Finset L) (ha : (J).IsIndepSet A) (hs : row H L y ⊆ A) :
    ∑ z ∈ A, weight J z ≤ slack J - 1 := by
  by_contra! h
  obtain ⟨S, hS, hi⟩ := eight_off J A ha (Int.le_of_sub_one_lt h)
  let T := S.map (Function.Embedding.subtype (· ∈ L))
  have ht : H.IsNIndepSet 8 T := map_independent H L hi
  have miss : ∀ x ∈ T, x ∈ L ∧ ¬ H.Adj y x := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := mem_map.mp hx
    exact ⟨z.property, fun e =>
      (mem_sdiff.mp (hS hz)).2 (hs (mem_filter.mpr ⟨mem_univ _, e⟩))⟩
  have hn : y ∉ T := fun h => hy (miss y h).1
  refine hI (insert y T) ⟨?_, by rw [card_insert_of_notMem hn, ht.card_eq]⟩
  intro a ha' b hb hab
  rcases mem_insert.mp ha' with rfl | hat <;> rcases mem_insert.mp hb with rfl | hbt
  · exact H.irrefl
  · exact (miss _ hbt).2
  · exact fun e => (miss _ hat).2 e.symm
  · exact ht.isIndepSet hat hbt hab

private def outside (z : L) := (univ \ L).filter fun y => H.Adj y z

private theorem outside_card (h6 : ∀ z ∈ L, H.degree z = 6) (z : L) :
    (outside H L z).card + (J).degree z = 6 := by
  have he : outside H L z = H.neighborFinset z \ L := by
    ext y
    simp [outside, H.adj_comm y z, and_comm]
  have hd : (J).degree z = (H.neighborFinset z ∩ L).card := by
    have h := congrArg Finset.card (map_neighborFinset_induce (G := H) (s := (L : Set V)) z)
    simp at h
    exact (show (J).degree z = _ from by congr 1; apply Subsingleton.elim).trans h
  rw [he, hd, card_sdiff_add_card_inter, card_neighborFinset_eq_degree, h6 z z.property]

/-- Sum over outside vertices, then over L. An isolate contributes −6. -/
theorem outside_bound (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (h30 : Fintype.card V = 30) (h6 : ∀ z ∈ L, H.degree z = 6) :
    ∑ z, (6 - ((J).degree z : ℤ)) * weight J z ≤
      (30 - (L.card : ℤ)) * (slack J - 1) := by
  have ht : ∑ y ∈ univ \ L, ∑ z ∈ row H L y, weight J z ≤
      ∑ _y ∈ univ \ L, (slack J - 1) :=
    sum_le_sum fun y hy => outside_weight H L hI y (mem_sdiff.mp hy).2 _
      (row_independent H L hT y) (Subset.refl _)
  have hc : (↑(univ \ L).card : ℤ) = 30 - (L.card : ℤ) := by
    have := card_sdiff_add_card_eq_card (subset_univ L)
    rw [card_univ, h30] at this
    omega
  simp only [row, sum_filter, sum_const, nsmul_eq_mul, hc] at ht
  rw [sum_comm] at ht
  refine le_trans (le_of_eq ?_) ht
  apply sum_congr rfl
  intro z _
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hd : (6 - ((J).degree z : ℤ)) = (outside H L z).card := by
    have := outside_card H L h6 z
    omega
  rw [hd]
  rfl

end Outside

section Histogram

variable {V : Type*} [Fintype V] [DecidableEq V] (J : SimpleGraph V) [DecidableRel J.Adj]

/-- Vertices of positive weight in the induced graph. -/
private def heavy := univ.filter fun x => 2 ≤ J.degree x
private def threes := univ.filter fun x => J.degree x = 3
private def isolates := univ.filter fun x => J.degree x = 0

omit [Fintype V] [DecidableRel J.Adj] in
private theorem add_vertex {A : Finset V} (ha : J.IsIndepSet A) {x : V}
    (hm : ∀ y ∈ A, ¬ J.Adj x y) : J.IsIndepSet (insert x A : Finset V) := by
  intro y hy z hz hyz
  rcases mem_insert.mp hy with rfl | hyA <;> rcases mem_insert.mp hz with rfl | hzA
  · exact J.irrefl
  · exact hm _ hzA
  · exact fun e => hm _ hyA e.symm
  · exact ha hyA hzA hyz

omit [Fintype V] [DecidableEq V] [DecidableRel J.Adj] in
private theorem clique_bound (ht : J.CliqueFree 3) {A : Finset V} (ha : J.IsClique A) :
    A.card ≤ 2 := by
  by_contra! h
  obtain ⟨S, hs, hc⟩ := exists_subset_card_eq (s := A) (n := 3) h
  exact ht S ⟨fun _ hx _ hy hxy => ha (hs hx) (hs hy) hxy, hc⟩

private theorem single (hi : J.IndepSetFree 9) (x : V) :
    (J.degree x : ℤ) ≤ slack J + 1 := by
  have h := independent_weight J hi {x} (by simp [isIndepSet_iff])
  rw [sum_singleton, weight] at h
  omega

private theorem pair (hi : J.IndepSetFree 9) {x y : V} (hne : x ≠ y) (hm : ¬ J.Adj x y) :
    weight J x + weight J y ≤ slack J := by
  have hp : J.IsIndepSet ({x, y} : Finset V) :=
    add_vertex J (A := {y}) (by simp [isIndepSet_iff]) (by simpa using hm)
  have h := independent_weight J hi _ hp
  rwa [sum_insert (by simpa using hne), sum_singleton] at h

omit [DecidableEq V] in
private theorem pos {x : V} (hx : x ∈ heavy J) : 1 ≤ weight J x := by
  have : 2 ≤ J.degree x := (mem_filter.mp hx).2
  unfold weight
  omega

/-- At slack one all vertices of internal degree at least two form a clique. -/
private theorem clique_one (hi : J.IndepSetFree 9) (hs : slack J = 1) :
    J.IsClique (heavy J) := by
  intro x hx y hy hne
  by_contra hm
  have := pair J hi hne hm
  have := pos J hx
  have := pos J hy
  omega

/-- When the slack is two, the other heavy vertices not adjacent to x
form a clique, since an independent pair there would extend by x. -/
private theorem misses (ht : J.CliqueFree 3) (hi : J.IndepSetFree 9)
    (hs : slack J = 2) {x : V} (hx : x ∈ heavy J) :
    ((heavy J).erase x \ J.neighborFinset x).card ≤ 2 := by
  apply clique_bound J ht
  intro y hy z hz hyz
  by_contra hm
  obtain ⟨hy', hmy⟩ := mem_sdiff.mp hy
  obtain ⟨hz', hmz⟩ := mem_sdiff.mp hz
  obtain ⟨hyx, hyd⟩ := mem_erase.mp hy'
  obtain ⟨hzx, hzd⟩ := mem_erase.mp hz'
  rw [mem_neighborFinset] at hmy hmz
  have hp : J.IsIndepSet ({y, z} : Finset V) :=
    add_vertex J (A := {z}) (by simp [isIndepSet_iff]) (by simpa using hm)
  have h := independent_weight J hi _ (add_vertex J hp (x := x) (by simp [hmy, hmz]))
  rw [sum_insert (by simp [Ne.symm hyx, Ne.symm hzx]),
    sum_insert (by simpa using hyz), sum_singleton] at h
  have := pos J hx
  have := pos J hyd
  have := pos J hzd
  omega

/-- The heavy neighbours of x are independent. Together with the
non-neighbour clique this leaves at most five heavy vertices. -/
private theorem heavy_bound (ht : J.CliqueFree 3) (hi : J.IndepSetFree 9)
    (hs : slack J = 2) : (heavy J).card ≤ 5 := by
  by_contra! h
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (heavy J).card by omega)
  let N := (heavy J).erase x ∩ J.neighborFinset x
  have hn : J.IsIndepSet N := by
    intro a ha b hb hab
    exact J.isIndepSet_neighborSet_of_triangleFree ht x
      ((J.mem_neighborFinset _ _).mp (mem_inter.mp ha).2)
      ((J.mem_neighborFinset _ _).mp (mem_inter.mp hb).2) hab
  have hc : (N.card : ℤ) ≤ slack J := calc
    _ = ∑ _z ∈ N, (1 : ℤ) := by simp
    _ ≤ ∑ z ∈ N, weight J z :=
      sum_le_sum fun _ hz => pos J (mem_erase.mp (mem_inter.mp hz).1).2
    _ ≤ _ := independent_weight J hi N hn
  have hm := misses J ht hi hs hx
  have he := card_sdiff_add_card_inter ((heavy J).erase x) (J.neighborFinset x)
  rw [← card_erase_add_one hx] at h
  unfold N at hc
  omega

/-- A vertex of degree three already uses two units. All other heavy
vertices must be its neighbours, so together they use at most two more. -/
private theorem three_bound (ht : J.CliqueFree 3) (hi : J.IndepSetFree 9)
    (hs : slack J = 2) {x : V} (hx : J.degree x = 3) :
    ∑ z ∈ heavy J, weight J z ≤ 4 := by
  have hd : x ∈ heavy J := mem_filter.mpr ⟨mem_univ _, by omega⟩
  have hw : weight J x = 2 := by simp [weight, hx]
  have adj {y : V} (hy : y ∈ (heavy J).erase x) : J.Adj x y := by
    obtain ⟨hne, hy⟩ := mem_erase.mp hy
    by_contra hm
    have := pair J hi hne.symm hm
    have := pos J hy
    omega
  have he := independent_weight J hi ((heavy J).erase x)
    (fun _ ha _ hb => J.isIndepSet_neighborSet_of_triangleFree ht x (adj ha) (adj hb))
  rw [← add_sum_erase _ _ hd]
  omega

/-- Write p for the number of heavy vertices, q for the number of threes
and i for the number of isolates. The degrees are at most three. Then
2e − n = p + q − i, and the outside sum is 4p + 2q − 6i. -/
private theorem counts (hi : J.IndepSetFree 9) (hs : slack J ≤ 2) :
    2 * (J.edgeFinset.card : ℤ) - Fintype.card V =
      (heavy J).card + ((threes J).card : ℤ) - (isolates J).card ∧
    ∑ z ∈ heavy J, weight J z = (heavy J).card + ((threes J).card : ℤ) ∧
    ∑ z, (6 - (J.degree z : ℤ)) * weight J z =
      4 * ((heavy J).card : ℤ) + 2 * (threes J).card - 6 * (isolates J).card := by
  have hw := weight_sum J univ
  rw [J.sum_degrees_eq_twice_card_edges, card_univ, Nat.cast_mul, Nat.cast_ofNat] at hw
  rw [← hw]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [heavy, threes, isolates, sum_filter, ← sum_boole, mul_sum,
      ← sum_add_distrib, ← sum_sub_distrib] <;>
    apply sum_congr rfl <;> intro x _ <;>
    have hx : J.degree x ≤ 3 := by have := single J hi x; omega
  all_goals
    unfold weight
    interval_cases J.degree x <;> norm_num

/-- At slack one the clique bound forces too few isolates to offset
the positive contributions to the outside sum. -/
private theorem exclude_one (ht : J.CliqueFree 3) (hi : J.IndepSetFree 9)
    (hn : 15 ≤ Fintype.card V) (hs : slack J = 1)
    (hout : ∑ z, (6 - (J.degree z : ℤ)) * weight J z ≤ 0) : False := by
  have hp := clique_bound J ht (clique_one J hi hs)
  have hq : (threes J).card = 0 := by
    by_contra! h
    obtain ⟨z, hz⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    have hz' : J.degree z = 3 := (mem_filter.mp hz).2
    have := single J hi z
    omega
  obtain ⟨he, _, ho⟩ := counts J hi (by omega)
  unfold slack at hs
  omega

/-- The three surviving histograms (i, n₁, n₂, q) are (0,14,0,2),
(0,13,2,1), (1,10,5,0). Here p = n₂ + q. -/
private theorem residual (ht : J.CliqueFree 3) (hi : J.IndepSetFree 9)
    (hn : Fintype.card V = 16) (hs : slack J = 2)
    (hout : ∑ z, (6 - (J.degree z : ℤ)) * weight J z ≤ 14) :
    let i := (isolates J).card
    let p := (heavy J).card
    let q := (threes J).card
    (i = 0 ∧ p = 2 ∧ q = 2) ∨ (i = 0 ∧ p = 3 ∧ q = 1) ∨
    (i = 1 ∧ p = 5 ∧ q = 0) := by
  have hp := heavy_bound J ht hi hs
  have hq : (threes J).card ≤ (heavy J).card := by
    apply card_le_card
    intro x hx
    have : J.degree x = 3 := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩
  obtain ⟨he, hw, ho⟩ := counts J hi (by omega)
  have hh : J.edgeFinset.card = 10 := by unfold slack at hs; omega
  by_cases h : (threes J).card = 0
  · omega
  obtain ⟨z, hz⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  have := three_bound J ht hi hs (x := z) (mem_filter.mp hz).2
  omega

private theorem cycle_degree (hi : J.IndepSetFree 9)
    (hs : slack J = 2) (hq : (threes J).card = 0) (x : V) : J.degree x ≤ 2 := by
  have := single J hi x
  have hn : J.degree x ≠ 3 := fun h =>
    (card_pos.mpr (show (threes J).Nonempty from ⟨x, mem_filter.mpr ⟨mem_univ _, h⟩⟩)).ne' hq
  omega

/-- In the five-cycle histogram, all neighbours of a heavy vertex are
heavy. Indeed, among its four peers it misses at most two. -/
private theorem cycle_closed (ht : J.CliqueFree 3) (hi : J.IndepSetFree 9)
    (hs : slack J = 2) (hp : (heavy J).card = 5) (hq : (threes J).card = 0)
    {x : V} (hx : x ∈ heavy J) : J.neighborFinset x ⊆ heavy J := by
  have hm := misses J ht hi hs hx
  have he := card_sdiff_add_card_inter ((heavy J).erase x) (J.neighborFinset x)
  rw [card_erase_of_mem hx, hp] at he
  have hd := cycle_degree J hi hs hq x
  have eq : (heavy J).erase x ∩ J.neighborFinset x = J.neighborFinset x :=
    eq_of_subset_of_card_le inter_subset_right (by rw [card_neighborFinset_eq_degree]; omega)
  exact eq ▸ (show (heavy J).erase x ∩ J.neighborFinset x ⊆ heavy J from
    inter_subset_left.trans (erase_subset _ _))

/-- Enlarge an independent row missing the isolate. A maximal extension
still avoiding isolates must dominate the cycle. One cycle vertex cannot
dominate all five. Deleting the enlarged row will leave an independent eight. -/
private theorem extend_cycle (ht : J.CliqueFree 3) (hi : J.IndepSetFree 9)
    (hs : slack J = 2) (hp : (heavy J).card = 5) (hq : (threes J).card = 0)
    (A : Finset V) (ha : J.IsIndepSet A) (hm : ∀ z ∈ A, 0 ≤ weight J z) :
    ∃ B : Finset V, A ⊆ B ∧ J.IsIndepSet B ∧ 2 ≤ ∑ z ∈ B, weight J z := by
  let F := univ.filter fun B : Finset V =>
    A ⊆ B ∧ J.IsIndepSet B ∧ ∀ z ∈ B, 0 ≤ weight J z
  have hin : A ∈ F := mem_filter.mpr ⟨mem_univ _, Subset.rfl, ha, hm⟩
  obtain ⟨B, hb, hmax⟩ := exists_max_image F card ⟨A, hin⟩
  obtain ⟨hab, hbi, hbm⟩ := (mem_filter.mp hb).2
  refine ⟨B, hab, hbi, ?_⟩
  let D := B ∩ heavy J
  have cover : heavy J ⊆ D.biUnion (fun z => insert z (J.neighborFinset z)) := by
    intro x hx
    by_cases hxb : x ∈ B
    · exact mem_biUnion.mpr ⟨x, mem_inter.mpr ⟨hxb, hx⟩, mem_insert_self _ _⟩
    by_cases h : ∃ z ∈ B, J.Adj x z
    · obtain ⟨z, hz, hxz⟩ := h
      have hd := cycle_closed J ht hi hs hp hq hx ((J.mem_neighborFinset _ _).mpr hxz)
      exact mem_biUnion.mpr ⟨z, mem_inter.mpr ⟨hz, hd⟩,
        mem_insert_of_mem ((J.mem_neighborFinset _ _).mpr hxz.symm)⟩
    push Not at h
    have he : insert x B ∈ F := by
      refine mem_filter.mpr ⟨mem_univ _, hab.trans (subset_insert _ _), add_vertex J hbi h, ?_⟩
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact le_trans (by decide : (0 : ℤ) ≤ 1) (pos J hx)
      · exact hbm z hz
    have := hmax _ he
    rw [card_insert_of_notMem hxb] at this
    omega
  have hc : (heavy J).card ≤ D.card * 3 := calc
    _ ≤ ∑ z ∈ D, (insert z (J.neighborFinset z)).card := (card_le_card cover).trans card_biUnion_le
    _ ≤ ∑ _z ∈ D, 3 := by
      apply sum_le_sum
      intro z _
      apply (card_insert_le _ _).trans
      rw [card_neighborFinset_eq_degree]
      have := cycle_degree J hi hs hq z
      omega
    _ = _ := by simp
  have hw : (D.card : ℤ) ≤ ∑ z ∈ B, weight J z := calc
    _ = ∑ _z ∈ D, (1 : ℤ) := by simp
    _ ≤ ∑ z ∈ D, weight J z := sum_le_sum fun _ hz => pos J (mem_inter.mp hz).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_left (fun z hz _ => hbm z hz)
  omega

end Histogram

section Bounds

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (L : Finset V)

local notation "J" => H.induce (L : Set V)

/-- In either histogram without isolates, take an outside neighbour of
a degree-three vertex. Its row has weight at least two. -/
private theorem no_three (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (h6 : ∀ z ∈ L, H.degree z = 6) (hs : slack J = 2)
    (hi : (isolates J).card = 0) (hq : 0 < (threes J).card) : False := by
  obtain ⟨z, hz⟩ := card_pos.mp hq
  have hd : (J).degree z = 3 := (mem_filter.mp hz).2
  have hc := outside_card H L h6 z
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (outside H L z).card by omega)
  obtain ⟨hy', hyz⟩ := mem_filter.mp hy
  have hm : z ∈ row H L y := mem_filter.mpr ⟨mem_univ _, hyz⟩
  have hw : 2 ≤ ∑ x ∈ row H L y, weight J x := calc
    _ = ∑ x ∈ ({z} : Finset L), weight J x := by simp [weight, hd]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg (singleton_subset_iff.mpr hm)
      intro x _ _
      have hn : (J).degree x ≠ 0 := by
        intro h
        exact (card_pos.mpr (show (isolates J).Nonempty from
          ⟨x, mem_filter.mpr ⟨mem_univ _, h⟩⟩)).ne' hi
      unfold weight
      omega
  have hu := outside_weight H L hI y (mem_sdiff.mp hy').2 _
    (row_independent H L hT y) (Subset.refl _)
  rw [hs] at hu
  exact absurd (hw.trans hu) (by decide)

/-- Some outside vertex misses the unique isolate, as 14 > 6. Extend
its row on the five-cycle before applying the outside bound. -/
private theorem no_cycle (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (h30 : Fintype.card V = 30) (h6 : ∀ z ∈ L, H.degree z = 6)
    (hn : L.card = 16) (hs : slack J = 2)
    (hi : (isolates J).card = 1) (hp : (heavy J).card = 5)
    (hq : (threes J).card = 0) : False := by
  obtain ⟨z, hz⟩ := card_eq_one.mp hi
  have hmiss : ¬ univ \ L ⊆ H.neighborFinset z := by
    intro h
    have := card_le_card h
    rw [card_sdiff_of_subset (subset_univ _), card_univ, h30, hn,
      card_neighborFinset_eq_degree, h6 z z.property] at this
    omega
  obtain ⟨y, hy, hym⟩ := not_subset.mp hmiss
  have hm : ∀ x ∈ row H L y, 0 ≤ weight J x := by
    intro x hx
    have hn' : (J).degree x ≠ 0 := by
      intro he
      have h : x ∈ isolates J := mem_filter.mpr ⟨mem_univ _, he⟩
      rw [hz, mem_singleton] at h
      subst x
      exact hym ((H.mem_neighborFinset _ _).mpr ((mem_filter.mp hx).2).symm)
    unfold weight
    omega
  have ht : (J).CliqueFree 3 := (cliqueFree_induce_iff H _ 3).mpr hT.cliqueFreeOn
  have hj : (J).IndepSetFree 9 := fun _ h => hI _ (map_independent H L h)
  obtain ⟨B, hB, hb, hw⟩ := extend_cycle J ht hj hs hp hq _ (row_independent H L hT y) hm
  have hu := outside_weight H L hI y (mem_sdiff.mp hy).2 B hb hB
  rw [hs] at hu
  exact absurd (hw.trans hu) (by decide)

/-- The hypotheses are local to H and L. No edge count on H, lower
bound on degrees outside L or cap on common neighbours is needed. -/
theorem internal_edges (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (h30 : Fintype.card V = 30) (h6 : ∀ z ∈ L, H.degree z = 6) :
    (L.card = 15 → 9 ≤ (J).edgeFinset.card) ∧
    (L.card = 16 → 11 ≤ (J).edgeFinset.card) := by
  have ht : (J).CliqueFree 3 := (cliqueFree_induce_iff H _ 3).mpr hT.cliqueFreeOn
  have hj : (J).IndepSetFree 9 := fun _ h => hI _ (map_independent H L h)
  have hc : Fintype.card (L : Set V) = L.card := Fintype.card_coe L
  have ho := outside_bound H L hT hI h30 h6
  have h2 (hn : 15 ≤ L.card) : 2 ≤ slack J := by
    have h1 := Ramsey310FiveRoots.strict_bound H L hT hI h30
      (fun x hx => (h6 x hx).le) (by omega)
    by_contra! h
    have hs : slack J = 1 := by unfold slack at h ⊢; omega
    apply exclude_one J ht hj (by omega) hs
    simpa only [hs, sub_self, mul_zero] using ho
  constructor
  · intro hn
    have hb := h2 (by omega)
    unfold slack at hb
    omega
  intro hn
  have hb := h2 (by omega)
  by_contra! h
  have hs : slack J = 2 := by unfold slack at hb ⊢; omega
  rw [hs, hn] at ho
  norm_num at ho
  rcases residual J ht hj (by omega) hs ho with ⟨hi, _, hq⟩ | ⟨hi, _, hq⟩ | ⟨hi, hp, hq⟩
  · exact no_three H L hT hI h6 hs hi (by omega)
  · exact no_three H L hT hI h6 hs hi (by omega)
  · exact no_cycle H L hT hI h30 h6 hn hs hi hp hq

end Bounds

open Ramsey310SecondRoot Ramsey310RegularExterior Ramsey310HighPairs
open Ramsey310CappedCover

/-- At a failed 53/50 root outside the endpoints of high-codegree pairs,
the 15-vertex case has exactly nine edges in L. The 16-vertex case has
eleven or twelve. The previously known third profile is unchanged. -/
theorem failed_root {G : SimpleGraph (Fin 40)} [DecidableRel G.Adj]
    (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    {v : Fin 40} (hv : v ∉ high G) (hn : ¬ GoodRoot G v) :
    let H := core G v
    let e := (H.induce (low H : Set (exterior G v))).edgeFinset.card
    ((low H).card = 15 ∧ (seven H).card = 12 ∧ (eight H).card = 3 ∧ e = 9) ∨
    ((low H).card = 16 ∧ (seven H).card = 10 ∧ (eight H).card = 4 ∧ (e = 11 ∨ e = 12)) ∨
    ((low H).card = 17 ∧ (seven H).card = 8 ∧ (eight H).card = 5) := by
  intro H e
  have ht : H.CliqueFree 3 := core_triangleFree G hG.1 v
  have hi : H.IndepSetFree 9 := core_indepSetFree G hG.2 v
  have h30 : Fintype.card (exterior G v) = 30 := by
    rw [card_exterior, Fintype.card_fin, hr v]
  have hm : H.edgeFinset.card = 99 := first_core_edges hG hr v
  have h6 (x : exterior G v) : 6 ≤ H.degree x := by
    have := cap hv ((mem_exterior G).mp x.property).1.symm
    have := degree_add_codegree hr v x
    unfold H
    omega
  obtain ⟨h7, h8⟩ := missed_ceilings hG hr hn
  have hx := fun x ha => (eight_neighbors H ht hm h6 h8 x ha).1
  have hy := seven_neighbors H ht hm h6 h7
  obtain ⟨hl, hY⟩ := class_sizes H ht hi h30 hm h6
  obtain ⟨hlo, hhi⟩ := profile H ht hi h30 hm h6 hx hy
  have hu : e ≤ 3 * (eight H).card := low_edges H ht hi h30 hm h6 hx hy
  obtain ⟨h15, h16⟩ := internal_edges H (low H) ht hi h30
    (fun z hz => le_antisymm (mem_filter.mp hz).2 (h6 z))
  change (low H).card = 15 → 9 ≤ e at h15
  change (low H).card = 16 → 11 ≤ e at h16
  omega

end AutoMath.Ramsey310InternalDegrees
