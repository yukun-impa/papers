import AutoMath.Ramsey310FiveRoots

/-!
# Six independent second roots at the 52-edge layer

If there are only five exceptional roots after paying for internal edges,
very little of the dart budget is left. The resulting degree restrictions
force an isolate among the low vertices and sharpen their density bound.
-/

open Finset SimpleGraph

namespace AutoMath.Ramsey310SixRoots

open Ramsey310SecondRoot Ramsey310RegularExterior Ramsey310FourRoots

/-- After the payment of twelve inside L, all three kinds of forbidden
edges cost more than the six remaining units. -/
private theorem penalties : surplus 8 7 = 10 ∧ surplus 8 8 = 28 ∧
    ∀ i : Fin 6, ∀ j : Fin 7, 0 < i.val → 0 < j.val → 10 ≤ surplus i.val j.val := by
  decide +kernel

section Core

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- A full neighbourhood is an independent eight. An isolate of H[L]
outside this neighbourhood would extend that eight. -/
theorem sees_all_isolates (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    {x : V} (hx : H.degree x = 8) (hn : H.neighborFinset x ⊆ low H)
    {z : V} (hz : ∀ y ∈ low H, ¬ H.Adj z y) : z ∈ H.neighborFinset x := by
  by_contra miss
  have hi := H.isIndepSet_neighborSet_of_triangleFree hT x
  refine hI (insert z (H.neighborFinset x))
    ⟨?_, by rw [card_insert_of_notMem miss, card_neighborFinset_eq_degree, hx]⟩
  intro a ha b hb hab
  rcases mem_insert.mp ha with rfl | haN <;> rcases mem_insert.mp hb with rfl | hbN
  · exact H.irrefl
  · exact hz _ (hn hbN)
  · exact fun e => hz _ (hn haN) e.symm
  · exact hi (by simpa using haN) (by simpa using hbN) hab

omit [DecidableEq V] in
/-- In the small-surplus case every degree-eight vertex has all its neighbours in L,
and every vertex below degree six is isolated in L. -/
private theorem restrictions (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (hs : ∀ x y, H.Adj x y → surplus (H.degree x) (H.degree y) ≤ 6) :
    (∀ x, H.degree x = 8 → H.neighborFinset x ⊆ low H) ∧
    (∀ z, H.degree z ≤ 5 → ∀ y ∈ low H, ¬ H.Adj z y) := by
  obtain ⟨h78, h88, hlow⟩ := penalties
  constructor
  · intro x hx y hy
    have h := hs x y ((H.mem_neighborFinset x y).mp hy)
    rw [hx] at h
    have hd := degree_le_eight H hT hI y
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_contra! hgt
    rcases show H.degree y = 7 ∨ H.degree y = 8 by omega with h7 | h8
    · rw [h7, h78] at h
      omega
    · rw [h8, h88] at h
      omega
  · intro z hz y hy hzy
    have dy : H.degree y ≤ 6 := (mem_filter.mp hy).2
    have h : 10 ≤ surplus (H.degree z) (H.degree y) :=
      hlow ⟨H.degree z, Nat.lt_succ_of_le hz⟩ ⟨H.degree y, Nat.lt_succ_of_le dy⟩
        hzy.degree_pos_left hzy.degree_pos_right
    have := hs z y hzy
    omega

omit [Fintype V] in
/-- Delete an isolate inside L. The remaining induced graph has
independence number at most seven, saving two in the edge bound. -/
theorem isolate_bound (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (L : Finset V) {z : V} (hz : z ∈ L) (hiso : ∀ y ∈ L, ¬ H.Adj z y) :
    3 * L.card ≤ (H.induce (L : Set V)).edgeFinset.card + 38 := by
  let J := H.induce (L : Set V)
  let v : L := ⟨z, hz⟩
  have ht : J.CliqueFree 3 := (cliqueFree_induce_iff H _ 3).mpr hT.cliqueFreeOn
  have hi : J.IndepSetFree 9 := by
    unfold J
    rw [induce_eq_coe_induce_top]
    intro S hs
    exact hI _ ((isNIndepSet_induce (G := H) (F := (L : Set V))).mp hs)
  have hd : J.degree v = 0 := by
    rw [← card_neighborFinset_eq_degree, card_eq_zero, eq_empty_iff_forall_notMem]
    intro y hy
    exact hiso _ y.property ((J.mem_neighborFinset _ _).mp hy)
  have hc : Fintype.card (L : Set V) = L.card := Fintype.card_coe L
  have hb := (Ramsey310SparseCover.edge_bounds (core J v) 7
    (core_triangleFree J ht v) (core_indepSetFree J hi v)).2
  rw [card_exterior, hc, hd] at hb
  have he := core_balance J ht v
  change 3 * L.card ≤ J.edgeFinset.card + 38
  omega

/-- The eight neighbours of q have total degree 47. If all are in L
they fall one short of the maximum possible sum. -/
theorem neighbor_deficit_one (hT : H.CliqueFree 3)
    (hm : H.edgeFinset.card = 99) {q : V} (hq : q ∈ Q H)
    (hn : H.neighborFinset q ⊆ low H) :
    ∑ y ∈ H.neighborFinset q, (6 - H.degree y) = 1 := by
  obtain ⟨hd, he⟩ := (mem_Q H).mp hq
  have ht : (∑ y ∈ H.neighborFinset q, (6 - H.degree y)) +
      (∑ y ∈ H.neighborFinset q, H.degree y) = 48 := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _y ∈ H.neighborFinset q, 6 :=
        sum_congr rfl fun _ hy => Nat.sub_add_cancel (mem_filter.mp (hn hy)).2
      _ = _ := by rw [sum_const, card_neighborFinset_eq_degree, hd]; rfl
  have hb := core_balance H hT q
  omega

/-- When every vertex below degree six is isolated in L, all positive
deficits occur in the neighbourhood of q. -/
private theorem deficit_one (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (hm : H.edgeFinset.card = 99) {q : V} (hq : q ∈ Q H)
    (hn : H.neighborFinset q ⊆ low H)
    (hz : ∀ z, H.degree z ≤ 5 → ∀ y ∈ low H, ¬ H.Adj z y) :
    ∑ y, (6 - H.degree y) = 1 := by
  have hd := ((mem_Q H).mp hq).1
  have hs : ∑ y ∈ H.neighborFinset q, (6 - H.degree y) = ∑ y, (6 - H.degree y) := by
    apply sum_subset (subset_univ _)
    intro y _ hy
    have hl : ¬ H.degree y ≤ 5 :=
      fun h => hy (sees_all_isolates H hT hI hd hn (hz y h))
    omega
  exact hs.symm.trans (neighbor_deficit_one H hT hm hq hn)

omit [DecidableEq V] in
/-- A single unit of deficit gives one vertex of degree five and no
other vertex of degree below six. -/
theorem unique_five (hf : ∑ y, (6 - H.degree y) = 1) :
    ∃ z, H.degree z = 5 ∧ ∀ y, y ≠ z → 6 ≤ H.degree y := by
  obtain ⟨z, hz, hp⟩ := exists_ne_zero_of_sum_ne_zero (hf.trans_ne (by decide))
  have hu := sum_le_one_iff.mp hf.le
  have hd := (hu z z hz hz hp hp).2
  refine ⟨z, by omega, fun y hne => ?_⟩
  by_contra! h
  exact hne (hu y z (mem_univ y) hz (by omega) hp).1

omit [DecidableEq V] in
/-- Compare degrees to seven. A low vertex contributes one plus its
deficit from six, and each degree-eight vertex offsets one. -/
theorem degree_balance (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (h30 : Fintype.card V = 30) (hm : H.edgeFinset.card = 99) :
    (low H).card + (∑ y, (6 - H.degree y)) = 12 + (eight H).card := by
  have hs : (∑ y, (H.degree y + (if H.degree y ≤ 6 then 1 else 0) + (6 - H.degree y))) =
      ∑ y, (7 + if H.degree y = 8 then 1 else 0) := by
    apply sum_congr rfl
    intro y _
    have hd := degree_le_eight H hT hI y
    split_ifs <;> omega
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, H.sum_degrees_eq_twice_card_edges,
    hm, ← card_filter, ← card_filter, sum_const, smul_eq_mul, card_univ, h30] at hs
  unfold low eight
  omega

omit [DecidableEq V] in
/-- Compare degrees to seven. Each low vertex contributes a unit of
shortfall, with one extra unit in total, and each eight offsets one. -/
theorem low_count (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (h30 : Fintype.card V = 30) (hm : H.edgeFinset.card = 99)
    (hf : ∑ y, (6 - H.degree y) = 1) :
    (low H).card = 11 + (eight H).card := by
  have := degree_balance H hT hI h30 hm
  omega

/-- With five exceptional roots these are the only size and edge-count
pairs left by the previous density bounds. -/
private theorem low_cases {l e : ℕ} (h₁ : l ≤ e + 8) (h₃ : 3 * l ≤ e + 40)
    (hstrict : 14 ≤ l → l ≤ e + 7) (hd : 96 + 6 * e ≤ 8 * l + 25) :
    (l = 12 ∧ e = 4) ∨ (l = 13 ∧ e = 5) ∨ (l = 15 ∧ e = 8) ∨ (l = 16 ∧ e = 9) := by
  have hlo : 12 ≤ l := by omega
  have hhi : l ≤ 16 := by omega
  interval_cases l <;> omega

/-- If |Q| = 5 the doubled surplus on each edge is at most six. This
forces |L| ≥ 16, but the last possible pair (16,9) violates the bound
from deleting the degree-five isolate. -/
theorem not_five (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (h30 : Fintype.card V = 30) (hm : H.edgeFinset.card = 99)
    (h7 : ∀ x, H.degree x = 7 → 53 < (core H x).edgeFinset.card)
    (h8 : ∀ x, H.degree x = 8 → 51 < (core H x).edgeFinset.card) :
    (Q H).card ≠ 5 := by
  intro hq
  obtain ⟨h₁, h₃⟩ := Ramsey310SparseCover.induced_bounds H hT hI (low H)
  have hstrict := Ramsey310FiveRoots.strict_bound H (low H) hT hI h30
    (fun _ hy => (mem_filter.mp hy).2)
  have hd := dart_bound H hT hI h30 hm h7 h8
  have casesL := low_cases h₁ h₃ hstrict (by omega)
  have hs (x y : V) (ha : H.Adj x y) : surplus (H.degree x) (H.degree y) ≤ 6 := by
    have := dart_bound_at_edge H hT hI h30 hm h7 h8 ha
    omega
  obtain ⟨hn, hz⟩ := restrictions H hT hI hs
  obtain ⟨q, hq'⟩ := card_pos.mp (show 0 < (Q H).card by omega)
  have hf := deficit_one H hT hI hm hq' (hn q ((mem_Q H).mp hq').1) hz
  obtain ⟨z, h5, _⟩ := unique_five H hf
  have hzL : z ∈ low H := mem_filter.mpr ⟨mem_univ _, show H.degree z ≤ 6 by omega⟩
  have hiso := isolate_bound H hT hI (low H) hzL (hz z h5.le)
  have hl := low_count H hT hI h30 hm hf
  have hsub : (Q H).card ≤ (eight H).card := card_le_card (filter_subset _ _)
  omega

/-- Even after deleting an endpoint of each internal edge, six survive. -/
theorem q_bound (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (h30 : Fintype.card V = 30) (hm : H.edgeFinset.card = 99)
    (h7 : ∀ x, H.degree x = 7 → 53 < (core H x).edgeFinset.card)
    (h8 : ∀ x, H.degree x = 8 → 51 < (core H x).edgeFinset.card) :
    6 + (H.induce (Q H : Set V)).edgeFinset.card ≤ (Q H).card := by
  have := Ramsey310FiveRoots.q_bound H hT hI h30 hm h7 h8
  have hn := not_five H hT hI h30 hm h7 h8
  omega

/-- In a (3,9;30,99)-graph, choose one order-22 exterior with at most
53 edges, one order-21 exterior with at most 51 edges, or six independent
roots each giving an order-21 exterior with exactly 52 edges. -/
theorem covering (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (h30 : Fintype.card V = 30) (hm : H.edgeFinset.card = 99) :
    Covers H 6 :=
  covering_of_selection H hT hI h30 fun h7 h8 =>
    independent_of_edges H (Q H) 6 (q_bound H hT hI h30 hm h7 h8)

end Core

/-- The same selection for each first root v, with codegrees and
independence of the six second roots in the ambient graph. -/
theorem regular_covering {G : SimpleGraph (Fin 40)} [DecidableRel G.Adj]
    (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9) (v : Fin 40) :
    RegularCovers G v 6 := by
  have h30 : Fintype.card (exterior G v) = 30 := by
    rw [card_exterior, Fintype.card_fin, hr v]
  exact Covers.regular hr v (covering (core G v) (core_triangleFree G hG.1 v)
    (core_indepSetFree G hG.2 v) h30 (first_core_edges hG hr v))

end AutoMath.Ramsey310SixRoots
