import AutoMath.Ramsey310SixRoots
import AutoMath.Ramsey310ExactCover

/-!
# The 53/51 covering at 99 edges

If both single choices fail, summing the penalties supplies an
exceptional root with all its neighbours in L, even if |Q| is large.
All degree deficits outside that neighbourhood are paid for by edges
inside L. Comparing with the degree sum then eliminates the exceptional
alternative entirely.
-/

open Finset SimpleGraph

namespace AutoMath.Ramsey310Core99

open Ramsey310SecondRoot Ramsey310RegularExterior Ramsey310FourRoots Ramsey310SixRoots

/-- Units of ten in the doubled table, assigned to the tail of a dart.
A low tail charges its deficit on every internal edge. An eight charges
one for each neighbour outside L. -/
private def rate (i j : ℕ) : ℕ :=
  if j ≤ 6 then 6 - i else if i = 8 then 1 else 0

/-- The two tails can claim their penalties simultaneously. In particular
5–5 pays 20 and 8–8 pays 28, both enough for two units. -/
private theorem table : ∀ i j : Fin 9, 0 < i.val → 0 < j.val →
    (10 : ℤ) * (↑(rate i.val j.val) + ↑(rate j.val i.val)) ≤ surplus i.val j.val := by
  decide +kernel

section Core

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

private def penalty (x : V) := ∑ y ∈ H.neighborFinset x, rate (H.degree x) (H.degree y)

private theorem penalty_le_surplus (hd : ∀ x, H.degree x ≤ 8) :
    (10 : ℤ) * ↑(∑ x, penalty H x) ≤ ∑ e ∈ H.edgeFinset, edgeSurplus H e := by
  let f (d : H.Dart) := rate (H.degree d.fst) (H.degree d.snd)
  have hs : ∑ x, penalty H x = ∑ d : H.Dart, f d := by
    rw [← Finset.sum_fiberwise (univ : Finset H.Dart) (fun d => d.fst)]
    apply sum_congr rfl
    intro x _
    rw [H.dart_fst_fiber, sum_image (fun _ _ _ _ h => H.dartOfNeighborSet_injective x h)]
    unfold penalty
    rw [← (H.neighborFinset x).sum_coe_sort]
    exact Fintype.sum_equiv
      (Equiv.subtypeEquivRight (fun _ => H.mem_neighborFinset x _)) _ _ fun _ => rfl
  have maps : ∀ d ∈ (univ : Finset H.Dart), d.edge ∈ H.edgeFinset :=
    fun d _ => mem_edgeFinset.mpr d.edge_mem
  rw [hs, ← sum_fiberwise_of_maps_to maps, Nat.cast_sum, mul_sum]
  apply sum_le_sum
  intro e
  refine Sym2.inductionOn e ?_
  intro x y he
  have hxy : H.Adj x y := mem_edgeFinset.mp he
  let d : H.Dart := ⟨(x, y), hxy⟩
  rw [show s(x, y) = d.edge from rfl, d.edge_fiber, sum_pair d.symm_ne.symm, Nat.cast_add]
  exact table ⟨H.degree x, Nat.lt_succ_of_le (hd x)⟩ ⟨H.degree y, Nat.lt_succ_of_le (hd y)⟩
    hxy.degree_pos_left hxy.degree_pos_right

/-- If the total penalty is smaller than |Q| some exceptional root has
no neighbours outside L. -/
private theorem exists_low_neighborhood (hp : (∑ x, penalty H x) < (Q H).card) :
    ∃ q ∈ Q H, H.neighborFinset q ⊆ low H := by
  by_contra hn
  apply hp.not_ge
  calc
    _ = ∑ _q ∈ Q H, 1 := by simp
    _ ≤ ∑ q ∈ Q H, penalty H q := by
      apply sum_le_sum
      intro q hq
      have hd := ((mem_Q H).mp hq).1
      have hmiss : ¬ H.neighborFinset q ⊆ low H := fun h => hn ⟨q, hq, h⟩
      obtain ⟨y, hy, hyl⟩ := Finset.not_subset.mp hmiss
      have dy : ¬ H.degree y ≤ 6 := fun h => hyl (mem_filter.mpr ⟨mem_univ _, h⟩)
      have h : rate (H.degree q) (H.degree y) ≤ penalty H q :=
        single_le_sum (f := fun z => rate (H.degree q) (H.degree z)) (fun _ _ => Nat.zero_le _) hy
      simpa only [rate, ite_eq_right dy, hd, ite_true] using h
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

omit [DecidableEq V] in
/-- Any vertex whose deficit exceeds its penalty must be an isolate in L. -/
private theorem unpaid_isolate {z : V} (hu : penalty H z < 6 - H.degree z) :
    z ∈ low H ∧ ∀ y ∈ low H, ¬ H.Adj z y := by
  refine ⟨mem_filter.mpr ⟨mem_univ _, show H.degree z ≤ 6 by omega⟩, ?_⟩
  intro y hy ha
  have hd : H.degree y ≤ 6 := (mem_filter.mp hy).2
  have h : rate (H.degree z) (H.degree y) ≤ penalty H z :=
    single_le_sum (f := fun w => rate (H.degree z) (H.degree w)) (fun _ _ => Nat.zero_le _)
      ((H.mem_neighborFinset z y).mpr ha)
  rw [rate, ite_eq_left hd] at h
  omega

/-- At most one unit of deficit can escape the penalties. It must lie
in the neighbourhood of any exceptional root whose neighbours are low. -/
private theorem deficit_le (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (hm : H.edgeFinset.card = 99) (hp : (∑ x, penalty H x) < (Q H).card) :
    (∑ y, (6 - H.degree y)) ≤ (∑ y, penalty H y) + 1 := by
  obtain ⟨q, hq, hn⟩ := exists_low_neighborhood H hp
  have hsum : (∑ y, if y ∈ H.neighborFinset q then 6 - H.degree y else 0) = 1 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    exact neighbor_deficit_one H hT hm hq hn
  rw [← hsum, ← sum_add_distrib]
  apply sum_le_sum
  intro z _
  split
  · omega
  · rename_i hz
    by_contra! h
    rw [add_zero] at h
    exact hz (sees_all_isolates H hT hI ((mem_Q H).mp hq).1 hn (unpaid_isolate H h).2)

private theorem budget (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (h30 : Fintype.card V = 30) (hm : H.edgeFinset.card = 99)
    (h7 : ∀ x, H.degree x = 7 → 53 < (core H x).edgeFinset.card)
    (h8 : ∀ x, H.degree x = 8 → 51 < (core H x).edgeFinset.card) :
    96 + 6 * (H.induce (low H : Set V)).edgeFinset.card + 5 * (∑ x, penalty H x) ≤
      8 * (low H).card + 5 * (Q H).card := by
  have hl := penalty_le_surplus H (degree_le_eight H hT hI)
  have hu := surplus_upper H hT hI h30 hm h7 h8
  omega

/-- The previous margin leaves at least five more exceptional roots than
penalty units. If the penalties cover all deficits then |L| ≥ 17. If
they miss one, |L| ≥ 16 and the isolate improves the density bound.
Either way the budget is exceeded. -/
theorem exists_second_root (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (h30 : Fintype.card V = 30) (hm : H.edgeFinset.card = 99) :
    ∃ x, (H.degree x = 7 ∧ (core H x).edgeFinset.card ≤ 53) ∨
         (H.degree x = 8 ∧ (core H x).edgeFinset.card ≤ 51) := by
  by_contra! hn
  have hb := budget H hT hI h30 hm (fun x => (hn x).1) (fun x => (hn x).2)
  obtain ⟨h₁, h₃⟩ := Ramsey310SparseCover.induced_bounds H hT hI (low H)
  have hs := Ramsey310FiveRoots.strict_bound H (low H) hT hI h30
    (fun _ hy => (mem_filter.mp hy).2)
  have hgap : 5 + (∑ x, penalty H x) ≤ (Q H).card := by
    by_cases h14 : 14 ≤ (low H).card
    · specialize hs h14
      by_cases h16 : (low H).card ≤ 16 <;> omega
    · omega
  have hsub : (Q H).card ≤ (eight H).card := card_le_card (filter_subset _ _)
  have hbalance := degree_balance H hT hI h30 hm
  have hshort : (∑ x, penalty H x) < ∑ y, (6 - H.degree y) := by omega
  have hdef := deficit_le H hT hI hm (by omega)
  obtain ⟨z, hz⟩ : ∃ z, penalty H z < 6 - H.degree z := by
    by_contra! h
    exact hshort.not_ge (sum_le_sum fun z _ => h z)
  obtain ⟨hzL, hi⟩ := unpaid_isolate H hz
  have hstrong := isolate_bound H hT hI (low H) hzL hi
  omega

/-- The 53/51 covering now includes the 99-edge case. -/
theorem covering (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (h30 : Fintype.card V = 30) (hm : H.edgeFinset.card = 99) :
    ∃ x, let J := core H x
      J.CliqueFree 3 ∧ J.IndepSetFree 8 ∧
        ((H.degree x = 7 ∧ Fintype.card (exterior H x) = 22 ∧ J.edgeFinset.card ≤ 53) ∨
         (H.degree x = 8 ∧ Fintype.card (exterior H x) = 21 ∧ J.edgeFinset.card ≤ 51)) := by
  obtain ⟨x, hx⟩ := exists_second_root H hT hI h30 hm
  refine ⟨x, core_triangleFree H hT x, core_indepSetFree H hI x, ?_⟩
  rcases hx with ⟨h, hu⟩ | ⟨h, hu⟩
  · exact Or.inl ⟨h, by rw [card_exterior, h30, h], hu⟩
  · exact Or.inr ⟨h, by rw [card_exterior, h30, h], hu⟩

end Core

/-- Every first root in the regular leaf admits an exterior of order 22
with 45–53 edges or of order 21 with 38–51 edges. -/
theorem regular_covering {G : SimpleGraph (Fin 40)} [DecidableRel G.Adj]
    (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9) (v : Fin 40) :
    ∃ x : exterior G v,
      let H := core G v
      let J := core H x
      J.CliqueFree 3 ∧ J.IndepSetFree 8 ∧
        ((H.degree x = 7 ∧ (common G v x).card = 2 ∧
          Fintype.card (exterior H x) = 22 ∧ 45 ≤ J.edgeFinset.card ∧ J.edgeFinset.card ≤ 53) ∨
         (H.degree x = 8 ∧ (common G v x).card = 1 ∧
          Fintype.card (exterior H x) = 21 ∧ 38 ≤ J.edgeFinset.card ∧ J.edgeFinset.card ≤ 51)) := by
  let H := core G v
  have h30 : Fintype.card (exterior G v) = 30 := by
    rw [card_exterior, Fintype.card_fin, hr v]
  obtain ⟨x, ht, hi, hx⟩ := covering H (core_triangleFree G hG.1 v)
    (core_indepSetFree G hG.2 v) h30 (first_core_edges hG hr v)
  refine ⟨x, ht, hi, ?_⟩
  have hc : H.degree x + (common G v x).card = 9 := degree_add_codegree hr v x
  rcases hx with ⟨hd, hn, hu⟩ | ⟨hd, hn, hu⟩
  · have h2 : (common G v x).card = 2 := by omega
    refine Or.inl ⟨hd, h2, hn, ?_, hu⟩
    simpa only [h2] using Ramsey310PrivateMates.exterior_floor hG hr v x (by omega)
  · have h1 : (common G v x).card = 1 := by omega
    exact Or.inr ⟨hd, h1, hn, Ramsey310ExactCover.exterior_floor hG hr v x h1, hu⟩

end AutoMath.Ramsey310Core99
