import AutoMath.Ramsey310SecondRoot

/-!
# Second roots for 30-vertex cores with 95 through 98 edges

Two lower bounds on the edges induced by vertices of degree at most six
allow a larger vertex bonus than in Ramsey310LowDegree. The two ceilings
are 53 at order 22 and 51 at order 21. The 99-edge case is separate.
-/

open Finset SimpleGraph

namespace AutoMath.Ramsey310SparseCover

open Ramsey310SecondRoot

section Density

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- With independence number at most k we have e ≥ n − k and e ≥ 3n − 5k.
Deleting the closed neighbourhood of a minimum-degree vertex of degree d
costs one unit of k and deletes at least d² edges. -/
theorem edge_bounds (k : ℕ) (hT : H.CliqueFree 3) (hI : H.IndepSetFree (k + 1)) :
    Fintype.card V ≤ H.edgeFinset.card + k ∧
    3 * Fintype.card V ≤ H.edgeFinset.card + 5 * k := by
  induction k generalizing V with
  | zero =>
    have : IsEmpty V := ⟨fun v => hI {v} ⟨by simp [isIndepSet_iff], by simp⟩⟩
    simp
  | succ k ih =>
    cases isEmpty_or_nonempty V with
    | inl h => simp
    | inr h =>
      obtain ⟨x, _, hmin⟩ := exists_min_image univ (fun v => H.degree v) univ_nonempty
      have deleted : H.degree x * H.degree x ≤ ∑ y ∈ H.neighborFinset x, H.degree y := by
        calc
          _ = ∑ _y ∈ H.neighborFinset x, H.degree x := by
            rw [sum_const, smul_eq_mul, card_neighborFinset_eq_degree]
          _ ≤ _ := sum_le_sum fun y _ => hmin y (mem_univ _)
      obtain ⟨h₁, h₃⟩ := ih (core H x) (core_triangleFree H hT x) (core_indepSetFree H hI x)
      rw [card_exterior] at h₁ h₃
      have balance := core_balance H hT x
      have step (d : ℕ) : d ≤ d * d ∧ 3 * d ≤ d * d + 2 := by
        by_cases hd : d ≤ 2
        · interval_cases d <;> decide
        have := Nat.mul_le_mul_right d (show 3 ≤ d by omega)
        omega
      have := step (H.degree x)
      omega

omit [Fintype V] in
/-- Both bounds apply inside any set of vertices of a (3,9)-graph. -/
theorem induced_bounds (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9) (S : Finset V) :
    let J := H.induce (S : Set V)
    S.card ≤ J.edgeFinset.card + 8 ∧ 3 * S.card ≤ J.edgeFinset.card + 40 := by
  have ht : (H.induce (S : Set V)).CliqueFree 3 :=
    (cliqueFree_induce_iff H _ 3).mpr hT.cliqueFreeOn
  have hi : (H.induce (S : Set V)).IndepSetFree 9 := by
    intro T h
    let emb : S ↪ V := Function.Embedding.subtype _
    refine hI (T.map emb) ⟨?_, by rw [card_map, h.card_eq]⟩
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
    exact h.isIndepSet ha hb (fun e => hxy (congrArg emb e))
  have hcard : Fintype.card (S : Set V) = S.card := Fintype.card_coe S
  simpa only [hcard] using edge_bounds (H.induce (S : Set V)) 8 ht hi

end Density

/-! ## A certificate for two exterior ceilings

The unscaled charge out of degree i toward degree j is
(K + (t + 3u) [i ≤ 6])/i + C + aᵢ (j − (m − 1 − Bᵢ)/i).
Only degrees seven and eight have slopes. Multiplication by 840 clears
every positive degree denominator. The table checks exact division.
-/

/-- The affine charge parameters and the two multipliers for the edge bounds. -/
structure Weights where
  K : ℤ
  C : ℤ
  a7 : ℤ
  a8 : ℤ
  t : ℤ
  u : ℤ

namespace Weights

variable (w : Weights)

private def bonus : ℤ := 840 * (w.t + 3 * w.u)
private def price : ℤ := 840 * (w.t + w.u)

private def budget (i : ℕ) : ℤ :=
  840 * w.K + i * (840 * w.C) + if i ≤ 6 then w.bonus else 0

private def slope (i : ℕ) : ℤ :=
  if i = 7 then 840 * w.a7 else if i = 8 then 840 * w.a8 else 0

private def limit (m B7 B8 i : ℕ) := m - 1 - (if i = 7 then B7 else B8)

private def base (m B7 B8 i : ℕ) : ℤ :=
  (w.budget i - w.slope i * limit m B7 B8 i) / i

private def charge (m B7 B8 i j : ℕ) : ℤ := w.base m B7 B8 i + w.slope i * j

private def cost (i j : ℕ) : ℤ := if i ≤ 6 ∧ j ≤ 6 then w.price else 0

/-- Lower bound minus upper bound, in unscaled units. -/
def margin (m : ℕ) : ℤ := -(8 * w.t + 40 * w.u) - (30 * w.K + 2 * m * w.C)

/-- At degree zero the sum sent is zero. At every positive degree we also
require equality in the budget test when the neighbour sum hits its limit. -/
def Valid (m B7 B8 : ℕ) : Prop :=
  (0 ≤ w.t ∧ 0 ≤ w.u ∧ 0 < w.margin m) ∧
  (∀ v : Fin 9, let i := v.val
    0 ≤ w.slope i ∧
    let z := (i : ℤ) * w.base m B7 B8 i + w.slope i * limit m B7 B8 i
    z ≤ w.budget i ∧ (0 < i → z = w.budget i)) ∧
  (∀ v z : Fin 8, v ≤ z →
    let i := v.val + 1
    let j := z.val + 1
    w.cost i j ≤ w.charge m B7 B8 i j + w.charge m B7 B8 j i)

end Weights

private def row (m : ℕ) : Weights :=
  if m = 95 then ⟨54, -9, 2, 2, 0, 2⟩
  else if m = 96 then ⟨84, -14, 2, 3, 0, 4⟩
  else if m = 97 then ⟨108, -18, 3, 4, 0, 6⟩
  else ⟨104, -17, 3, 4, 1, 5⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private theorem tables : ∀ p : Fin 4, let m := p.val + 95
    (row m).Valid m 53 51 ∧
    (row m).margin m = (if m = 95 then 10 else if m = 96 then 8 else if m = 97 then 12 else 4) := by
  unfold Weights.Valid
  decide +kernel

namespace Weights

variable {w : Weights} {m B7 B8 : ℕ}

private theorem pair_bound (ht : w.Valid m B7 B8) {i j : ℕ}
    (hi : 0 < i) (hj : 0 < j) (hi' : i ≤ 8) (hj' : j ≤ 8) :
    w.cost i j ≤ w.charge m B7 B8 i j + w.charge m B7 B8 j i := by
  have sorted (a b : ℕ) (ha : 0 < a) (hb : b ≤ 8) (hab : a ≤ b) :
      w.cost a b ≤ w.charge m B7 B8 a b + w.charge m B7 B8 b a := by
    have h := ht.2.2 ⟨a - 1, by omega⟩ ⟨b - 1, by omega⟩ (show a - 1 ≤ b - 1 by omega)
    simpa only [Fin.val_mk, show a - 1 + 1 = a by omega,
      show b - 1 + 1 = b by omega] using h
  rcases le_total i j with h | h
  · exact sorted i j hi hj' h
  · simpa only [cost, and_comm, add_comm] using sorted j i hj hi' h

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

private def low : Finset V := univ.filter fun x => H.degree x ≤ 6

/-- Collect the two opposite darts at each edge, including the edges with zero cost. -/
private theorem total_lower (ht : w.Valid m B7 B8) (hd : ∀ x, H.degree x ≤ 8) :
    (H.induce (low H : Set V)).edgeFinset.card * w.price ≤
      ∑ d : H.Dart, w.charge m B7 B8 (H.degree d.fst) (H.degree d.snd) := by
  have maps : ∀ d ∈ (univ : Finset H.Dart), d.edge ∈ H.edgeFinset :=
    fun d _ => mem_edgeFinset.mpr d.edge_mem
  rw [← card_filter_edgeFinset_toFinset_subset (G := H) (low H),
    ← nsmul_eq_mul, ← sum_const, sum_filter, ← sum_fiberwise_of_maps_to maps]
  apply sum_le_sum
  intro e
  refine Sym2.inductionOn e ?_
  intro x y he
  have hxy : H.Adj x y := mem_edgeFinset.mp he
  let d : H.Dart := ⟨(x, y), hxy⟩
  rw [show s(x, y) = d.edge from rfl, d.edge_fiber, sum_pair d.symm_ne.symm]
  simp only [Dart.edge, d, Finset.subset_iff, Sym2.mem_toFinset, Sym2.ball, low,
    mem_filter, mem_univ, true_and]
  exact pair_bound ht hxy.degree_pos_left hxy.degree_pos_right (hd x) (hd y)

omit [DecidableEq V] in
private theorem vertex_budget (ht : w.Valid m B7 B8) (x : V) (hd : H.degree x ≤ 8)
    (hs : 0 < w.slope (H.degree x) →
      ∑ y ∈ H.neighborFinset x, H.degree y ≤ limit m B7 B8 (H.degree x)) :
    ∑ y ∈ H.neighborFinset x, w.charge m B7 B8 (H.degree x) (H.degree y) ≤
      w.budget (H.degree x) := by
  obtain ⟨ha, hb, _⟩ := ht.2.1 ⟨H.degree x, by omega⟩
  simp only [charge, sum_add_distrib, sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree,
    ← mul_sum, ← Nat.cast_sum]
  apply le_trans _ hb
  apply add_le_add_right
  rcases ha.eq_or_lt with h | h
  · simp only [← h, zero_mul, le_refl]
  · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs h) ha

/-- Collect darts by tail. If all eligible roots fail, the closed-neighbourhood
identity bounds the neighbour degree sum at every positive slope. -/
private theorem total_upper (ht : w.Valid m B7 B8) (hT : H.CliqueFree 3)
    (h30 : Fintype.card V = 30) (hm : H.edgeFinset.card = m) (hd : ∀ x, H.degree x ≤ 8)
    (hn : ∀ x, (H.degree x = 7 → B7 < (core H x).edgeFinset.card) ∧
               (H.degree x = 8 → B8 < (core H x).edgeFinset.card)) :
    ∑ d : H.Dart, w.charge m B7 B8 (H.degree d.fst) (H.degree d.snd) ≤
      30 * (840 * w.K) + 2 * (m : ℤ) * (840 * w.C) + (low H).card * w.bonus := by
  rw [← Finset.sum_fiberwise (univ : Finset H.Dart) (fun d => d.fst)]
  calc
    _ ≤ ∑ x, w.budget (H.degree x) := by
      apply sum_le_sum
      intro x _
      rw [H.dart_fst_fiber, sum_image (fun _ _ _ _ h => H.dartOfNeighborSet_injective x h)]
      change ∑ y : H.neighborSet x, w.charge m B7 B8 (H.degree x) (H.degree y) ≤ _
      refine le_trans ?_ (vertex_budget H ht x (hd x) ?_)
      · apply le_of_eq
        rw [← (H.neighborFinset x).sum_coe_sort]
        exact Fintype.sum_equiv
          (Equiv.subtypeEquivRight (fun _ => (H.mem_neighborFinset x _).symm)) _ _ fun _ => rfl
      · intro ha
        have he := core_balance H hT x
        obtain ⟨h7, h8⟩ := hn x
        unfold slope at ha
        unfold limit
        split_ifs at ha ⊢ <;> omega
    _ = _ := by
      have hc : (∑ x, if H.degree x ≤ 6 then w.bonus else 0) = (low H).card * w.bonus := by
        rw [← sum_filter, low, sum_const, nsmul_eq_mul]
      simp only [budget, sum_add_distrib, hc, sum_const, card_univ, h30, nsmul_eq_mul,
        ← sum_mul, ← Nat.cast_sum, H.sum_degrees_eq_twice_card_edges, hm,
        Nat.cast_mul, Nat.cast_ofNat]

/-- Multiply the two induced edge bounds by t and u. The internal edges
pay at least the budget plus 840 times the certified margin. -/
private theorem budget_lt_price (ht : w.Valid m B7 B8) (hT : H.CliqueFree 3)
    (hI : H.IndepSetFree 9) :
    30 * (840 * w.K) + 2 * (m : ℤ) * (840 * w.C) + (low H).card * w.bonus <
      (H.induce (low H : Set V)).edgeFinset.card * w.price := by
  obtain ⟨ht0, hu0, hgap⟩ := ht.1
  let e : ℤ := (H.induce (low H : Set V)).edgeFinset.card
  have h : ((low H).card : ℤ) ≤ e + 8 ∧ 3 * ((low H).card : ℤ) ≤ e + 40 := by
    dsimp [e]
    exact_mod_cast induced_bounds H hT hI (low H)
  have h₁ := mul_le_mul_of_nonneg_right h.1 ht0
  have h₃ := mul_le_mul_of_nonneg_right h.2 hu0
  unfold bonus price
  unfold margin at hgap
  dsimp [e] at h₁ h₃
  linarith only [h₁, h₃, hgap]

/-- A valid charge table guarantees the two-order selection on the graph itself. -/
theorem select (ht : w.Valid H.edgeFinset.card B7 B8) (hT : H.CliqueFree 3)
    (hI : H.IndepSetFree 9) (h30 : Fintype.card V = 30) :
    ∃ x, (H.degree x = 7 ∧ (core H x).edgeFinset.card ≤ B7) ∨
         (H.degree x = 8 ∧ (core H x).edgeFinset.card ≤ B8) := by
  have hd (x : V) : H.degree x ≤ 8 := by
    by_contra! h
    obtain ⟨T, hT', hc⟩ := exists_subset_card_eq (s := H.neighborFinset x) (n := 9)
      (by rw [card_neighborFinset_eq_degree]; omega)
    have hi := H.isIndepSet_neighborSet_of_triangleFree hT x
    exact hI T ⟨fun _ hy _ hz hyz => hi (by simpa using hT' hy) (by simpa using hT' hz) hyz, hc⟩
  by_contra! hn
  exact (budget_lt_price H ht hT hI).not_ge
    ((total_lower H ht hd).trans (total_upper H ht hT h30 rfl hd hn))

end Weights

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- Select a second root in the 95–98 edge range, with no census hypotheses. -/
theorem exists_second_root (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (h30 : Fintype.card V = 30) (hlo : 95 ≤ H.edgeFinset.card) (hhi : H.edgeFinset.card ≤ 98) :
    ∃ x, (H.degree x = 7 ∧ (core H x).edgeFinset.card ≤ 53) ∨
         (H.degree x = 8 ∧ (core H x).edgeFinset.card ≤ 51) := by
  let m := H.edgeFinset.card
  have ht : (row m).Valid m 53 51 := by
    have h := (tables ⟨m - 95, by omega⟩).1
    simpa only [Fin.val_mk, show m - 95 + 95 = m by omega] using h
  exact Weights.select H ht hT hI h30

/-- Outside the selected closed neighbourhood lies an induced (3,8)-graph
of order 22 with at most 53 edges or of order 21 with at most 51 edges. -/
theorem covering (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (h30 : Fintype.card V = 30) (hlo : 95 ≤ H.edgeFinset.card) (hhi : H.edgeFinset.card ≤ 98) :
    ∃ x, let J := core H x
      J.CliqueFree 3 ∧ J.IndepSetFree 8 ∧
        ((H.degree x = 7 ∧ Fintype.card (exterior H x) = 22 ∧ J.edgeFinset.card ≤ 53) ∨
         (H.degree x = 8 ∧ Fintype.card (exterior H x) = 21 ∧ J.edgeFinset.card ≤ 51)) := by
  obtain ⟨x, hx⟩ := exists_second_root H hT hI h30 hlo hhi
  refine ⟨x, core_triangleFree H hT x, core_indepSetFree H hI x, ?_⟩
  rcases hx with ⟨h, hu⟩ | ⟨h, hu⟩
  · exact Or.inl ⟨h, by rw [card_exterior, h30, h], hu⟩
  · exact Or.inr ⟨h, by rw [card_exterior, h30, h], hu⟩

/-- Apply the selection at any degree-nine first root whose core has 95–98 edges. -/
theorem joint_covering {G : SimpleGraph (Fin 40)} [DecidableRel G.Adj]
    (hG : IsRamsey310 G) (v : Fin 40) (hv : G.degree v = 9)
    (hlo : 95 ≤ (core G v).edgeFinset.card) (hhi : (core G v).edgeFinset.card ≤ 98) :
    ∃ x : exterior G v,
      let H := core G v
      let J := core H x
      J.CliqueFree 3 ∧ J.IndepSetFree 8 ∧
        ((H.degree x = 7 ∧ Fintype.card (exterior H x) = 22 ∧ J.edgeFinset.card ≤ 53) ∨
         (H.degree x = 8 ∧ Fintype.card (exterior H x) = 21 ∧ J.edgeFinset.card ≤ 51)) := by
  have h30 : Fintype.card (exterior G v) = 30 := by
    rw [card_exterior, Fintype.card_fin, hv]
  exact covering (core G v) (core_triangleFree G hG.1 v) (core_indepSetFree G hG.2 v) h30 hlo hhi

end AutoMath.Ramsey310SparseCover
