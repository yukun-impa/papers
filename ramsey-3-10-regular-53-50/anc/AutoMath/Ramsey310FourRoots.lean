import AutoMath.Ramsey310SparseCover
import AutoMath.Ramsey310RegularExterior

/-!
# Four independent second roots in the 99-edge case

For a triangle-free H of order 30 and size 99 with independence number at
most eight, write Jₓ for H − N[x]. If neither the 53-edge ceiling at order
22 nor the 51-edge ceiling at order 21 is attained, the degree-eight
vertices with exactly 52 edges in Jₓ contain an independent four.
-/

open Finset SimpleGraph

namespace AutoMath.Ramsey310FourRoots

open Ramsey310SecondRoot Ramsey310RegularExterior

/-! ## Dart charges

Use (K,C,a₇,a₈,t,u) = (142,−22,3,5,5,1) in the sparse covering argument.
All charges below are doubled. At a degree-eight vertex the reference
neighbour sum is 99 − 1 − 52 = 46. A vertex with sum 47 may overspend by
one slope, but an edge joining two degree-eight vertices pays 28.
-/

private def budget (i : ℕ) : ℤ :=
  284 + (i : ℤ) * (-44) + if i ≤ 6 then 16 else 0

private def slope (i : ℕ) : ℤ := if i = 7 then 6 else if i = 8 then 10 else 0
private def limit (i : ℕ) : ℤ := if i = 7 then 45 else 46
private def base (i : ℕ) : ℤ := (budget i - slope i * limit i) / i
private def charge (i j : ℕ) : ℤ := base i + slope i * j

private def cost (i j : ℕ) : ℤ :=
  (if i ≤ 6 ∧ j ≤ 6 then 12 else 0) + (if i = 8 ∧ j = 8 then 28 else 0)

/-- The budget covers an isolate. All positive degrees divide exactly. -/
private theorem budgets : ∀ v : Fin 9, let i := v.val
    let z := (i : ℤ) * base i + slope i * limit i
    z ≤ budget i ∧ (0 < i → z = budget i) := by
  decide +kernel

/-- All 36 unordered pairs of positive degrees. -/
private theorem pairs : ∀ u v : Fin 8, u ≤ v →
    let i := u.val + 1
    let j := v.val + 1
    cost i j ≤ charge i j + charge j i := by
  decide +kernel

private theorem pair_bound {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (hi' : i ≤ 8) (hj' : j ≤ 8) :
    cost i j ≤ charge i j + charge j i := by
  have sorted (a b : ℕ) (ha : 0 < a) (hb : b ≤ 8) (hab : a ≤ b) :
      cost a b ≤ charge a b + charge b a := by
    have h := pairs ⟨a - 1, by omega⟩ ⟨b - 1, by omega⟩ (show a - 1 ≤ b - 1 by omega)
    simpa only [Fin.val_mk, show a - 1 + 1 = a by omega,
      show b - 1 + 1 = b by omega] using h
  rcases le_total i j with h | h
  · exact sorted i j hi hj' h
  · simpa only [cost, and_comm, add_comm] using sorted j i hj hi' h

section Core

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

def low : Finset V := univ.filter fun x => H.degree x ≤ 6
def eight : Finset V := univ.filter fun x => H.degree x = 8

/-- Second roots at the exceptional edge count. -/
def Q : Finset V := (eight H).filter fun x => (core H x).edgeFinset.card = 52

@[simp] theorem mem_Q {x : V} :
    x ∈ Q H ↔ H.degree x = 8 ∧ (core H x).edgeFinset.card = 52 := by
  simp [Q, eight]

/-- Doubled charge left on an edge after paying for the edges inside L. -/
def surplus (i j : ℕ) : ℤ :=
  charge i j + charge j i - if i ≤ 6 ∧ j ≤ 6 then 12 else 0

/-- The surplus as a function of the unordered edge. -/
def edgeSurplus : Sym2 V → ℤ :=
  Sym2.lift ⟨fun x y => surplus (H.degree x) (H.degree y),
    by intro x y; simp only [surplus, add_comm, and_comm]⟩

/-- Keep the whole surplus when grouping opposite darts. -/
private theorem total_by_edge :
    (H.induce (low H : Set V)).edgeFinset.card * (12 : ℤ) +
      ∑ e ∈ H.edgeFinset, edgeSurplus H e =
        ∑ d : H.Dart, charge (H.degree d.fst) (H.degree d.snd) := by
  have maps : ∀ d ∈ (univ : Finset H.Dart), d.edge ∈ H.edgeFinset :=
    fun d _ => mem_edgeFinset.mpr d.edge_mem
  rw [← card_filter_edgeFinset_toFinset_subset (G := H) (low H),
    ← nsmul_eq_mul, ← sum_const, sum_filter, ← sum_add_distrib,
    ← sum_fiberwise_of_maps_to maps]
  apply sum_congr rfl
  intro e
  refine Sym2.inductionOn e ?_
  intro x y he
  have hxy : H.Adj x y := mem_edgeFinset.mp he
  let d : H.Dart := ⟨(x, y), hxy⟩
  rw [show s(x, y) = d.edge from rfl, d.edge_fiber, sum_pair d.symm_ne.symm]
  simp only [Dart.edge, d, Finset.subset_iff, Sym2.mem_toFinset, Sym2.ball, low,
    mem_filter, mem_univ, true_and, edgeSurplus, Sym2.lift_mk, surplus]
  rw [add_comm, sub_add_cancel]
  rfl

/-- At degrees seven and eight, deleting a closed neighbourhood leaves
at least 54 and 52 edges respectively. Only Q can exceed the budget. -/
private theorem vertex_budget (hT : H.CliqueFree 3) (hm : H.edgeFinset.card = 99)
    (x : V) (hd : H.degree x ≤ 8)
    (h7 : H.degree x = 7 → 53 < (core H x).edgeFinset.card)
    (h8 : H.degree x = 8 → 51 < (core H x).edgeFinset.card) :
    ∑ y ∈ H.neighborFinset x, charge (H.degree x) (H.degree y) ≤
      budget (H.degree x) + if x ∈ Q H then 10 else 0 := by
  have hb : (H.degree x : ℤ) * base (H.degree x) + slope (H.degree x) * limit (H.degree x) ≤
      budget (H.degree x) := (budgets ⟨H.degree x, by omega⟩).1
  have he := core_balance H hT x
  simp only [charge, sum_add_distrib, sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree,
    ← mul_sum, ← Nat.cast_sum, mem_Q]
  unfold limit at hb
  unfold slope at hb ⊢
  split_ifs at hb ⊢ <;> omega

private theorem total_upper (hT : H.CliqueFree 3) (h30 : Fintype.card V = 30)
    (hm : H.edgeFinset.card = 99) (hd : ∀ x, H.degree x ≤ 8)
    (h7 : ∀ x, H.degree x = 7 → 53 < (core H x).edgeFinset.card)
    (h8 : ∀ x, H.degree x = 8 → 51 < (core H x).edgeFinset.card) :
    ∑ d : H.Dart, charge (H.degree d.fst) (H.degree d.snd) ≤
      -192 + (low H).card * (16 : ℤ) + (Q H).card * (10 : ℤ) := by
  rw [← Finset.sum_fiberwise (univ : Finset H.Dart) (fun d => d.fst)]
  calc
    _ ≤ ∑ x, (budget (H.degree x) + if x ∈ Q H then 10 else 0) := by
      apply sum_le_sum
      intro x _
      rw [H.dart_fst_fiber, sum_image (fun _ _ _ _ h => H.dartOfNeighborSet_injective x h)]
      change ∑ y : H.neighborSet x, charge (H.degree x) (H.degree y) ≤ _
      refine le_trans (le_of_eq ?_) (vertex_budget H hT hm x (hd x) (h7 x) (h8 x))
      rw [← (H.neighborFinset x).sum_coe_sort]
      exact Fintype.sum_equiv
        (Equiv.subtypeEquivRight (fun _ => (H.mem_neighborFinset x _).symm)) _ _ fun _ => rfl
    _ = _ := by
      have hl : (∑ x, if H.degree x ≤ 6 then (16 : ℤ) else 0) = (low H).card * (16 : ℤ) := by
        rw [← sum_filter, low, sum_const, nsmul_eq_mul]
      have hq : (∑ x, if x ∈ Q H then (10 : ℤ) else 0) = (Q H).card * (10 : ℤ) := by
        rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
      simp only [budget, sum_add_distrib, hl, hq, sum_const, card_univ, h30, nsmul_eq_mul,
        ← sum_mul, ← Nat.cast_sum, H.sum_degrees_eq_twice_card_edges, hm,
        Nat.cast_mul, Nat.cast_ofNat]
      norm_num

omit [DecidableEq V] in
theorem degree_le_eight (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9) (x : V) :
    H.degree x ≤ 8 := by
  by_contra! h
  obtain ⟨T, hT', hc⟩ := exists_subset_card_eq (s := H.neighborFinset x) (n := 9)
    (by rw [card_neighborFinset_eq_degree]; omega)
  have hi := H.isIndepSet_neighborSet_of_triangleFree hT x
  exact hI T ⟨fun _ hy _ hz hyz => hi (by simpa using hT' hy) (by simpa using hT' hz) hyz, hc⟩

private theorem surplus_lower (hd : ∀ x, H.degree x ≤ 8) (e : Sym2 V) (he : e ∈ H.edgeFinset) :
    (if e.toFinset ⊆ eight H then 28 else 0 : ℤ) ≤ edgeSurplus H e := by
  revert he
  refine Sym2.inductionOn e ?_
  intro x y he
  have hxy : H.Adj x y := mem_edgeFinset.mp he
  have h := pair_bound hxy.degree_pos_left hxy.degree_pos_right (hd x) (hd y)
  simp only [Finset.subset_iff, Sym2.mem_toFinset, Sym2.ball, eight, mem_filter,
    mem_univ, true_and, edgeSurplus, Sym2.lift_mk, surplus]
  unfold cost at h
  omega

/-- Sum of the doubled internal payments and all remaining edge surpluses. -/
theorem surplus_upper (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (h30 : Fintype.card V = 30) (hm : H.edgeFinset.card = 99)
    (h7 : ∀ x, H.degree x = 7 → 53 < (core H x).edgeFinset.card)
    (h8 : ∀ x, H.degree x = 8 → 51 < (core H x).edgeFinset.card) :
    (H.induce (low H : Set V)).edgeFinset.card * (12 : ℤ) +
      ∑ e ∈ H.edgeFinset, edgeSurplus H e ≤
        -192 + (low H).card * (16 : ℤ) + (Q H).card * (10 : ℤ) := by
  rw [total_by_edge]
  exact total_upper H hT h30 hm (degree_le_eight H hT hI) h7 h8

/-- Every individual edge has to fit in the remaining doubled budget. -/
theorem dart_bound_at_edge (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (h30 : Fintype.card V = 30) (hm : H.edgeFinset.card = 99)
    (h7 : ∀ x, H.degree x = 7 → 53 < (core H x).edgeFinset.card)
    (h8 : ∀ x, H.degree x = 8 → 51 < (core H x).edgeFinset.card)
    {x y : V} (ha : H.Adj x y) :
    (H.induce (low H : Set V)).edgeFinset.card * (12 : ℤ) + surplus (H.degree x) (H.degree y) ≤
      -192 + (low H).card * (16 : ℤ) + (Q H).card * (10 : ℤ) := by
  have hn (e : Sym2 V) (he : e ∈ H.edgeFinset) : 0 ≤ edgeSurplus H e := by
    have h := surplus_lower H (degree_le_eight H hT hI) e he
    split at h <;> omega
  have he : s(x, y) ∈ H.edgeFinset := mem_edgeFinset.mpr ha
  exact (add_le_add_right (single_le_sum hn he) _).trans (surplus_upper H hT hI h30 hm h7 h8)

/-- Compare the two dart totals before applying any density bound to L. -/
theorem dart_bound (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (h30 : Fintype.card V = 30) (hm : H.edgeFinset.card = 99)
    (h7 : ∀ x, H.degree x = 7 → 53 < (core H x).edgeFinset.card)
    (h8 : ∀ x, H.degree x = 8 → 51 < (core H x).edgeFinset.card) :
    96 + 6 * (H.induce (low H : Set V)).edgeFinset.card +
      14 * (H.induce (eight H : Set V)).edgeFinset.card ≤ 8 * (low H).card + 5 * (Q H).card := by
  have hl : (H.induce (eight H : Set V)).edgeFinset.card * (28 : ℤ) ≤
      ∑ e ∈ H.edgeFinset, edgeSurplus H e := by
    rw [← card_filter_edgeFinset_toFinset_subset (G := H) (eight H),
      ← nsmul_eq_mul, ← sum_const, sum_filter]
    exact sum_le_sum (surplus_lower H (degree_le_eight H hT hI))
  have h := surplus_upper H hT hI h30 hm h7 h8
  omega

theorem q_edges_le :
    (H.induce (Q H : Set V)).edgeFinset.card ≤ (H.induce (eight H : Set V)).edgeFinset.card := by
  rw [← card_filter_edgeFinset_toFinset_subset (G := H) (Q H),
    ← card_filter_edgeFinset_toFinset_subset (G := H) (eight H)]
  have hsub : Q H ⊆ eight H := filter_subset _ _
  apply card_le_card
  intro e he
  exact mem_filter.mpr ⟨(mem_filter.mp he).1, (mem_filter.mp he).2.trans hsub⟩

/-- Even the entire degree-eight class can be counted on the left.
The two bounds on e(L) contribute 5(|L| − 8) + (3|L| − 40). -/
theorem eight_edges_bound (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (h30 : Fintype.card V = 30) (hm : H.edgeFinset.card = 99)
    (h7 : ∀ x, H.degree x = 7 → 53 < (core H x).edgeFinset.card)
    (h8 : ∀ x, H.degree x = 8 → 51 < (core H x).edgeFinset.card) :
    16 + 14 * (H.induce (eight H : Set V)).edgeFinset.card ≤ 5 * (Q H).card := by
  have h := dart_bound H hT hI h30 hm h7 h8
  obtain ⟨h₁, h₃⟩ := Ramsey310SparseCover.induced_bounds H hT hI (low H)
  omega

theorem q_bound (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (h30 : Fintype.card V = 30) (hm : H.edgeFinset.card = 99)
    (h7 : ∀ x, H.degree x = 7 → 53 < (core H x).edgeFinset.card)
    (h8 : ∀ x, H.degree x = 8 → 51 < (core H x).edgeFinset.card) :
    16 + 14 * (H.induce (Q H : Set V)).edgeFinset.card ≤ 5 * (Q H).card := by
  have hb := eight_edges_bound H hT hI h30 hm h7 h8
  have := q_edges_le H
  omega

/-! ## Extracting four independent vertices -/

/-- Even with no internal edges, three vertices have insufficient budget. -/
example : ¬ (16 + 14 * (0 : ℕ) ≤ 5 * 3) := by decide

/-- Deleting one endpoint per internal edge leaves at least |S| − e(S)
independent vertices. -/
theorem independent_of_edges (S : Finset V) (k : ℕ)
    (hs : k + (H.induce (S : Set V)).edgeFinset.card ≤ S.card) :
    ∃ T ⊆ S, H.IsNIndepSet k T := by
  let E := H.edgeFinset.filter fun e => e.toFinset ⊆ S
  let removed := E.image fun e => e.out.1
  have he : E.card = (H.induce (S : Set V)).edgeFinset.card :=
    card_filter_edgeFinset_toFinset_subset (G := H) S
  have hr : removed.card ≤ E.card := card_image_le
  have hsize : k ≤ (S \ removed).card := by
    have h : S.card ≤ (S \ removed).card + removed.card := card_le_card_sdiff_add_card
    omega
  obtain ⟨T, ht, hc⟩ := exists_subset_card_eq hsize
  refine ⟨T, ht.trans sdiff_subset, ?_, hc⟩
  intro x hx y hy _ hxy
  obtain ⟨hxS, hx'⟩ := mem_sdiff.mp (ht hx)
  obtain ⟨hyS, hy'⟩ := mem_sdiff.mp (ht hy)
  have h : s(x, y) ∈ E := by
    simp only [E, mem_filter, mem_edgeFinset, mem_edgeSet, Finset.subset_iff,
      Sym2.mem_toFinset, Sym2.ball]
    exact ⟨hxy, hxS, hyS⟩
  have hm : s(x, y).out.1 ∈ removed := mem_image_of_mem _ h
  rcases Sym2.mem_iff.mp (Sym2.out_fst_mem s(x, y)) with e | e
  · exact hx' (e ▸ hm)
  · exact hy' (e ▸ hm)

/-- Delete one endpoint of each internal edge. At most e(S) vertices
are lost, and the charge inequality ensures at least four survive. -/
theorem independent_four (S : Finset V)
    (hs : 16 + 14 * (H.induce (S : Set V)).edgeFinset.card ≤ 5 * S.card) :
    ∃ T ⊆ S, H.IsNIndepSet 4 T :=
  independent_of_edges H S 4 (by omega)

/-- The graph induced outside N[x] is a (3,8)-graph of order n. -/
def IsExterior38 (x : V) (n : ℕ) : Prop :=
  Fintype.card (exterior H x) = n ∧ (core H x).CliqueFree 3 ∧ (core H x).IndepSetFree 8

/-- Either a single second root meets the 53/51 ceilings, or k independent
second roots each give an order-21 exterior with exactly 52 edges. -/
def Covers (k : ℕ) : Prop :=
    (∃ x, H.degree x = 7 ∧ IsExterior38 H x 22 ∧ (core H x).edgeFinset.card ≤ 53) ∨
    (∃ x, H.degree x = 8 ∧ IsExterior38 H x 21 ∧ (core H x).edgeFinset.card ≤ 51) ∨
    (∃ S, H.IsNIndepSet k S ∧ ∀ x ∈ S,
      H.degree x = 8 ∧ IsExterior38 H x 21 ∧ (core H x).edgeFinset.card = 52)

theorem covering_of_selection (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (h30 : Fintype.card V = 30) {k : ℕ}
    (select : (∀ x, H.degree x = 7 → 53 < (core H x).edgeFinset.card) →
      (∀ x, H.degree x = 8 → 51 < (core H x).edgeFinset.card) →
      ∃ S ⊆ Q H, H.IsNIndepSet k S) : Covers H k := by
  have ext (x : V) {i : ℕ} (hx : H.degree x = i) : IsExterior38 H x (30 - (i + 1)) :=
    ⟨by rw [card_exterior, h30, hx], core_triangleFree H hT x, core_indepSetFree H hI x⟩
  by_cases h7 : ∃ x, H.degree x = 7 ∧ (core H x).edgeFinset.card ≤ 53
  · obtain ⟨x, hd, he⟩ := h7
    exact Or.inl ⟨x, hd, ext x hd, he⟩
  right
  by_cases h8 : ∃ x, H.degree x = 8 ∧ (core H x).edgeFinset.card ≤ 51
  · obtain ⟨x, hd, he⟩ := h8
    exact Or.inl ⟨x, hd, ext x hd, he⟩
  push Not at h7 h8
  obtain ⟨S, hS, hi⟩ := select h7 h8
  refine Or.inr ⟨S, hi, fun x hx => ?_⟩
  obtain ⟨hd, he⟩ := (mem_Q H).mp (hS hx)
  exact ⟨hd, ext x hd, he⟩

/-- Unconditional selection in a (3,9;30,99)-graph. In the third case
each of the four roots individually gives an order-21 exterior. -/
theorem covering (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (h30 : Fintype.card V = 30) (hm : H.edgeFinset.card = 99) :
    Covers H 4 :=
  covering_of_selection H hT hI h30 fun h7 h8 =>
    independent_four H (Q H) (q_bound H hT hI h30 hm h7 h8)

end Core

/-- The covering with codegrees and independence in the ambient graph. -/
def RegularCovers (G : SimpleGraph (Fin 40)) [DecidableRel G.Adj] (v : Fin 40) (k : ℕ) : Prop :=
    let H := core G v
    (∃ x : exterior G v, H.degree x = 7 ∧ (common G v x).card = 2 ∧
      IsExterior38 H x 22 ∧ (core H x).edgeFinset.card ≤ 53) ∨
    (∃ x : exterior G v, H.degree x = 8 ∧ (common G v x).card = 1 ∧
      IsExterior38 H x 21 ∧ (core H x).edgeFinset.card ≤ 51) ∨
    (∃ S : Finset (exterior G v),
      G.IsNIndepSet k (S.map (Function.Embedding.subtype (· ∈ exterior G v))) ∧
      ∀ x ∈ S, H.degree x = 8 ∧ (common G v x).card = 1 ∧
        IsExterior38 H x 21 ∧ (core H x).edgeFinset.card = 52)

theorem Covers.regular {G : SimpleGraph (Fin 40)} [DecidableRel G.Adj]
    (hr : G.IsRegularOfDegree 9) (v : Fin 40) {k : ℕ} (h : Covers (core G v) k) :
    RegularCovers G v k := by
  have hc (x : exterior G v) {d : ℕ} (hd : (core G v).degree x = d) :
      (common G v x).card = 9 - d := by
    have hsum := degree_add_codegree hr v x
    rw [hd] at hsum
    omega
  rcases h with ⟨x, hd, he⟩ | ⟨x, hd, he⟩ | ⟨S, hi, hs⟩
  · exact Or.inl ⟨x, hd, hc x hd, he⟩
  · exact Or.inr (Or.inl ⟨x, hd, hc x hd, he⟩)
  · refine Or.inr (Or.inr ⟨S, ⟨?_, by rw [card_map, hi.card_eq]⟩, ?_⟩)
    · intro a ha b hb hab
      obtain ⟨x, hx, rfl⟩ := mem_map.mp ha
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hb
      exact hi.isIndepSet hx hy (fun e => hab (congrArg Subtype.val e))
    · intro x hx
      obtain ⟨hd, he⟩ := hs x hx
      exact ⟨hd, hc x hd, he⟩

/-- Every first root v in the regular leaf has a cheap second root or
four distinct second roots, pairwise nonadjacent in G. All lie outside
N[v]. The exteriors are induced after deleting both closed neighbourhoods. -/
theorem regular_covering {G : SimpleGraph (Fin 40)} [DecidableRel G.Adj]
    (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9) (v : Fin 40) :
    RegularCovers G v 4 := by
  have h30 : Fintype.card (exterior G v) = 30 := by
    rw [card_exterior, Fintype.card_fin, hr v]
  exact Covers.regular hr v (covering (core G v) (core_triangleFree G hG.1 v)
    (core_indepSetFree G hG.2 v) h30 (first_core_edges hG hr v))

end AutoMath.Ramsey310FourRoots
