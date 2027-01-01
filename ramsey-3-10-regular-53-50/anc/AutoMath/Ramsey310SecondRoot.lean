import AutoMath.Ramsey310FullRoot

/-!
# A second root in the order-30 covering for R(3,10)

The dart count is shared by the covering for 86–99 edges and the two-order
covering at 99 edges. Only the application below uses two published edge floors.
-/

open Finset SimpleGraph

namespace AutoMath.Ramsey310SecondRoot

/-- The edge ceiling after removing a second root of degree six, seven or eight. -/
def B (i : ℕ) : ℕ :=
  if i = 6 then 54 else if i = 7 then 54 else if i = 8 then 52 else 0

private def K (m : ℕ) : ℤ := if m ≤ 97 then 96 else 140

private def a (m i : ℕ) : ℤ :=
  if i = 6 then 1 else if i = 7 then (if m ≤ 97 then 3 else 2)
  else if i = 8 then (if m ≤ 97 then 3 else 4) else 0

private theorem K_pos (m : ℕ) : 0 < K m := by
  unfold K
  split_ifs <;> decide

private theorem a_nonneg (m i : ℕ) : 0 ≤ a m i := by
  unfold a
  split_ifs <;> decide

private theorem a_of_lt_six (m i : ℕ) (h : i < 6) : a m i = 0 := by
  unfold a
  split_ifs <;> omega

/-- Coefficients for the order-30 dart count. Only vertices with positive
slope are eligible as roots. -/
structure Charge where
  K : ℤ
  a : ℕ → ℤ
  B : ℕ → ℕ
  K_pos : 0 < K
  a_nonneg : ∀ i, 0 ≤ a i

/-- Numerator of the charge sent from degree i to degree j in an m-edge core.
Division by i shares the budget among the outgoing darts. -/
def Charge.C (q : Charge) (m i j : ℕ) : ℤ :=
  q.K + q.a i * ((i : ℤ) * j + q.B i + 1 - m)

private def Charge.dart (q : Charge) (m i j : ℕ) : ℚ := (q.C m i j : ℚ) / i

/-- The two directions of every possible edge must beat the average budget.
Clear denominators and check just the 36 sorted pairs. -/
def Charge.Pairs (q : Charge) (m : ℕ) : Prop :=
  ∀ u v : Fin 8, u ≤ v →
    let i := u.val + 1
    let j := v.val + 1
    (30 : ℤ) * q.K * i * j < (m : ℤ) * ((j : ℤ) * q.C m i j + (i : ℤ) * q.C m j i)

private def rangeCharge (m : ℕ) : Charge :=
  ⟨K m, a m, B, K_pos m, a_nonneg m⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem charge_table :
    ∀ p : Fin 14, (rangeCharge (p.val + 86)).Pairs (p.val + 86) := by
  unfold Charge.Pairs
  decide +kernel

private theorem Charge.edge_charge (q : Charge) {m i j : ℕ} (ht : q.Pairs m)
    (hi : 0 < i) (hj : 0 < j) (hi' : i ≤ 8) (hj' : j ≤ 8) :
    (30 : ℚ) * q.K < (m : ℚ) * (q.dart m i j + q.dart m j i) := by
  have sorted (u v : ℕ) (hu : 0 < u) (hv : v ≤ 8) (huv : u ≤ v) :
      (30 : ℤ) * q.K * u * v < (m : ℤ) * ((v : ℤ) * q.C m u v + (u : ℤ) * q.C m v u) := by
    have h := ht ⟨u - 1, by omega⟩ ⟨v - 1, by omega⟩
      (show u - 1 ≤ v - 1 by omega)
    simpa only [Fin.val_mk, show u - 1 + 1 = u by omega,
      show v - 1 + 1 = v by omega] using h
  have hInt : (30 : ℤ) * q.K * i * j <
      (m : ℤ) * ((j : ℤ) * q.C m i j + (i : ℤ) * q.C m j i) := by
    rcases le_total i j with h | h
    · exact sorted i j hi hj' h
    · simpa only [mul_right_comm (30 * q.K), add_comm] using sorted j i hj hi' h
  have hQ : (30 : ℚ) * q.K * i * j <
      (m : ℚ) * ((j : ℚ) * q.C m i j + (i : ℚ) * q.C m j i) := by exact_mod_cast hInt
  have hiQ : (0 : ℚ) < i := by exact_mod_cast hi
  have hjQ : (0 : ℚ) < j := by exact_mod_cast hj
  rw [Charge.dart, Charge.dart, div_add_div _ _ hiQ.ne' hjQ.ne', ← mul_div_assoc,
    lt_div_iff₀ (mul_pos hiQ hjQ)]
  simpa only [mul_assoc, mul_comm (q.C m i j : ℚ), mul_comm (q.C m j i : ℚ)] using hQ

section FiniteGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj]

/-- The vertices outside the closed neighbourhood of a root. -/
def exterior (x : V) : Finset V := univ \ insert x (H.neighborFinset x)

@[simp] theorem mem_exterior {x y : V} : y ∈ exterior H x ↔ y ≠ x ∧ ¬ H.Adj x y := by
  simp [exterior, not_or]

/-- The induced graph outside the closed neighbourhood of a root. -/
abbrev core (x : V) : SimpleGraph (exterior H x) := H.induce (exterior H x : Set V)

theorem card_exterior (x : V) :
    Fintype.card (exterior H x) = Fintype.card V - (H.degree x + 1) := by
  rw [Fintype.card_coe, exterior, card_sdiff_of_subset (subset_univ _),
    card_insert_of_notMem (by simp), card_neighborFinset_eq_degree, card_univ]

private theorem card_core_eq_filter (x : V) :
    (core H x).edgeFinset.card =
      (H.edgeFinset.filter fun e => ∀ y ∈ e, y ≠ x ∧ ¬ H.Adj x y).card := by
  classical
  rw [← card_filter_edgeFinset_toFinset_subset (G := H) (exterior H x)]
  congr 1
  ext e
  simp only [mem_filter, Finset.subset_iff, Sym2.mem_toFinset, mem_exterior]

/-- The edges deleted at a root are counted by the degrees of its neighbours. -/
theorem core_balance (hT : H.CliqueFree 3) (x : V) :
    (core H x).edgeFinset.card + ∑ y ∈ H.neighborFinset x, H.degree y = H.edgeFinset.card := by
  classical
  have hind := H.isIndepSet_neighborSet_of_triangleFree hT x
  have hdisj : ((H.neighborFinset x : Finset V) : Set V).PairwiseDisjoint
      (fun y => H.incidenceFinset y) := by
    intro y hy z hz hyz
    rw [Function.onFun, Finset.disjoint_left]
    intro e hey hez
    rw [mem_incidenceFinset] at hey hez
    have he : e = s(y, z) := (Sym2.mem_and_mem_iff hyz).mp ⟨hey.2, hez.2⟩
    have hadj : H.Adj y z := by rw [← mem_edgeSet, ← he]; exact hey.1
    exact hind (by simpa using hy) (by simpa using hz) hyz hadj
  have hU : H.edgeFinset.filter (fun e => ∃ y ∈ H.neighborFinset x, y ∈ e) =
      (H.neighborFinset x).biUnion (fun y => H.incidenceFinset y) := by
    ext e
    simp only [mem_filter, mem_biUnion, mem_incidenceFinset, incidenceSet,
      Set.mem_ofPred_eq, mem_edgeFinset]
    exact ⟨fun ⟨he, y, hy, hye⟩ => ⟨y, hy, he, hye⟩,
      fun ⟨y, hy, he, hye⟩ => ⟨he, y, hy, hye⟩⟩
  have hC : H.edgeFinset.filter (fun e => ¬ ∃ y ∈ H.neighborFinset x, y ∈ e) =
      H.edgeFinset.filter (fun e => ∀ y ∈ e, y ≠ x ∧ ¬ H.Adj x y) := by
    ext e
    simp only [mem_filter]
    constructor
    · rintro ⟨he, hn⟩
      refine ⟨he, fun y hy => ⟨?_, ?_⟩⟩
      · rintro rfl
        obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hy
        exact hn ⟨w, by simpa using he, Sym2.mem_mk_right _ _⟩
      · intro hxy
        exact hn ⟨y, (H.mem_neighborFinset x y).mpr hxy, hy⟩
    · rintro ⟨he, hc⟩
      exact ⟨he, fun ⟨y, hy, hye⟩ => (hc y hye).2 ((H.mem_neighborFinset x y).mp hy)⟩
  rw [← card_filter_add_card_filter_not (s := H.edgeFinset)
    (p := fun e => ∃ y ∈ H.neighborFinset x, y ∈ e), hU, hC, card_biUnion hdisj,
    card_core_eq_filter]
  simp only [card_incidenceFinset_eq_degree]
  exact add_comm _ _

private theorem sum_darts (f : V → V → ℚ) :
    ∑ d : H.Dart, f d.fst d.snd = ∑ x, ∑ y ∈ H.neighborFinset x, f x y := by
  classical
  rw [← Finset.sum_fiberwise (univ : Finset H.Dart) (fun d => d.fst)]
  refine sum_congr rfl fun x _ => ?_
  rw [H.dart_fst_fiber, sum_image (fun _ _ _ _ h => H.dartOfNeighborSet_injective x h)]
  change ∑ y : H.neighborSet x, f x y = _
  rw [← (H.neighborFinset x).sum_coe_sort]
  exact Fintype.sum_equiv
    (Equiv.subtypeEquivRight (fun _ => (H.mem_neighborFinset x _).symm)) _ _ fun _ => rfl

omit [DecidableEq V] in
private theorem Charge.vertex_budget (q : Charge) {m i : ℕ} (x : V) (hi : i = H.degree x)
    (h : 0 < q.a i → (∑ y ∈ H.neighborFinset x, H.degree y) + q.B i + 1 ≤ m) :
    ∑ y ∈ H.neighborFinset x, q.dart m i (H.degree y) ≤ (q.K : ℚ) := by
  by_cases hz : i = 0
  · have hn : H.neighborFinset x = ∅ :=
      card_eq_zero.mp (by rw [card_neighborFinset_eq_degree, ← hi, hz])
    simpa [hn] using (show (0 : ℚ) ≤ (q.K : ℚ) by exact_mod_cast q.K_pos.le)
  have hiQ : (0 : ℚ) < i := by exact_mod_cast (Nat.pos_of_ne_zero hz)
  change (∑ y ∈ H.neighborFinset x, (q.C m i (H.degree y) : ℚ) / i) ≤ _
  rw [← Finset.sum_div, div_le_iff₀ hiQ]
  let offset : ℚ := (q.B i : ℚ) + 1 - m
  let slope : ℚ := q.a i
  have hterm (j : ℕ) : (q.C m i j : ℚ) = q.K + (slope * i) * j + slope * offset := by
    simp only [Charge.C, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_one]
    dsimp [slope, offset]
    ring
  have hsum : ∑ y ∈ H.neighborFinset x, (q.C m i (H.degree y) : ℚ) =
      (i : ℚ) * q.K + slope * (i : ℚ) *
        ((↑(∑ y ∈ H.neighborFinset x, H.degree y) : ℚ) + offset) := by
    simp_rw [hterm, sum_add_distrib]
    rw [← mul_sum, sum_const, sum_const, card_neighborFinset_eq_degree, ← hi]
    simp only [nsmul_eq_mul, ← Nat.cast_sum]
    ring
  have hnonpos : slope * (i : ℚ) *
      ((↑(∑ y ∈ H.neighborFinset x, H.degree y) : ℚ) + offset) ≤ 0 := by
    by_cases ha : 0 < q.a i
    · have hs : (0 : ℚ) ≤ (q.a i : ℚ) := by exact_mod_cast q.a_nonneg i
      have hb : (↑(∑ y ∈ H.neighborFinset x, H.degree y) : ℚ) + offset ≤ 0 := by
        have hq : (↑(∑ y ∈ H.neighborFinset x, H.degree y) : ℚ) + q.B i + 1 ≤ m := by
          exact_mod_cast h ha
        dsimp [offset]
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hs hiQ.le) hb
    · simp [slope, le_antisymm (not_lt.mp ha) (q.a_nonneg i)]
  rw [hsum]
  linarith only [hnonpos]

/-- Sum the outgoing budgets, then sum the strict pair bounds over darts.
Reversal is a permutation, so the latter sum counts each charge twice. -/
theorem Charge.exists_root (q : Charge) (hT : H.CliqueFree 3) (hV : Fintype.card V = 30)
    (hm : 0 < H.edgeFinset.card) (hdeg : ∀ x, H.degree x ≤ 8) (ht : q.Pairs H.edgeFinset.card) :
    ∃ x, 0 < q.a (H.degree x) ∧ (core H x).edgeFinset.card ≤ q.B (H.degree x) := by
  classical
  by_contra! hn
  let m := H.edgeFinset.card
  let f (d : H.Dart) := q.dart m (H.degree d.fst) (H.degree d.snd)
  have hbudget : ∑ d : H.Dart, f d ≤ (30 : ℚ) * q.K := by
    rw [show (∑ d : H.Dart, f d) =
      ∑ x, ∑ y ∈ H.neighborFinset x, q.dart m (H.degree x) (H.degree y) from
        sum_darts H (fun x y => q.dart m (H.degree x) (H.degree y))]
    calc
      _ ≤ ∑ _x : V, (q.K : ℚ) := by
        apply sum_le_sum
        intro x _
        apply q.vertex_budget H x rfl
        intro ha
        have hfail := hn x ha
        have hbal := core_balance H hT x
        omega
      _ = _ := by simp [hV, nsmul_eq_mul]
  have hcard : Fintype.card H.Dart = 2 * m := H.dart_card_eq_twice_card_edges
  have hnonempty : (univ : Finset H.Dart).Nonempty := card_pos.mp (by rw [card_univ, hcard]; omega)
  have hlower := sum_lt_sum_of_nonempty hnonempty
    (fun d _ => q.edge_charge ht d.adj.degree_pos_left d.adj.degree_pos_right
      (hdeg d.fst) (hdeg d.snd))
  change (∑ _d : H.Dart, (30 : ℚ) * q.K) <
    ∑ d : H.Dart, (m : ℚ) * (f d + f d.symm) at hlower
  have hsymm : ∑ d : H.Dart, f d.symm = ∑ d : H.Dart, f d :=
    Equiv.sum_comp (Function.Involutive.toPerm (fun (d : H.Dart) => d.symm) Dart.symm_involutive) f
  rw [show (∑ d : H.Dart, (m : ℚ) * (f d + f d.symm)) =
      (m : ℚ) * ((∑ d : H.Dart, f d) + (∑ d : H.Dart, f d)) by
      rw [← mul_sum, sum_add_distrib, hsymm]] at hlower
  simp only [sum_const, card_univ, hcard, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat] at hlower
  have hmQ : (0 : ℚ) ≤ m := Nat.cast_nonneg m
  have hh := mul_le_mul_of_nonneg_left (add_le_add hbudget hbudget) hmQ
  linarith only [hlower, hh]

/-- Every triangle-free graph of order 30, with 86–99 edges and degrees at most eight,
has a vertex of degree 6, 7 or 8 whose exterior has at most B edges. -/
theorem exists_second_root (hT : H.CliqueFree 3) (hV : Fintype.card V = 30)
    (hm : 86 ≤ H.edgeFinset.card) (hm' : H.edgeFinset.card ≤ 99)
    (hdeg : ∀ x, H.degree x ≤ 8) :
    ∃ x, 6 ≤ H.degree x ∧ H.degree x ≤ 8 ∧ (core H x).edgeFinset.card ≤ B (H.degree x) := by
  let m := H.edgeFinset.card
  have ht : (rangeCharge m).Pairs m := by
    have h := charge_table ⟨m - 86, by omega⟩
    simpa only [Fin.val_mk, show m - 86 + 86 = m by omega] using h
  obtain ⟨x, ha, hx⟩ := (rangeCharge m).exists_root H hT hV (by omega) hdeg ht
  refine ⟨x, ?_, hdeg x, hx⟩
  change 0 < a m (H.degree x) at ha
  by_contra! h
  rw [a_of_lt_six m _ h] at ha
  exact lt_irrefl _ ha

/-- Triangle-freeness is inherited by the exterior. -/
theorem core_triangleFree (hT : H.CliqueFree 3) (x : V) : (core H x).CliqueFree 3 :=
  (cliqueFree_induce_iff H _ 3).mpr hT.cliqueFreeOn

/-- An independent set in the exterior can be enlarged by adjoining the root. -/
theorem core_indepSetFree {k : ℕ} (hfree : H.IndepSetFree (k + 1)) (x : V) :
    (core H x).IndepSetFree k := by
  intro t ht
  let emb : exterior H x ↪ V := Function.Embedding.subtype _
  have hsub : t.map emb ⊆ exterior H x := by
    intro y hy
    obtain ⟨w, _, rfl⟩ := mem_map.mp hy
    exact w.property
  have hx : x ∉ t.map emb := fun hx => ((mem_exterior H).mp (hsub hx)).1 rfl
  refine hfree (insert x (t.map emb)) ⟨?_, by rw [card_insert_of_notMem hx, card_map, ht.card_eq]⟩
  intro y hy z hz hyz
  rcases mem_insert.mp hy with rfl | hy <;> rcases mem_insert.mp hz with rfl | hz
  · exact H.irrefl
  · exact ((mem_exterior H).mp (hsub hz)).2
  · exact fun e => ((mem_exterior H).mp (hsub hy)).2 e.symm
  · obtain ⟨u, hu, rfl⟩ := mem_map.mp hy
    obtain ⟨w, hw, rfl⟩ := mem_map.mp hz
    exact ht.isIndepSet hu hw (fun eq => hyz (congrArg emb eq))

omit [DecidableEq V] in
private theorem degree_le_eight (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9) (x : V) :
    H.degree x ≤ 8 := by
  by_contra! h
  obtain ⟨t, ht, hc⟩ := Finset.exists_subset_card_eq (s := H.neighborFinset x) (n := 9)
    (by rw [card_neighborFinset_eq_degree]; omega)
  have hind := H.isIndepSet_neighborSet_of_triangleFree hT x
  exact hI t ⟨fun _ hy _ hz hyz => hind (by simpa using ht hy) (by simpa using ht hz) hyz, hc⟩

end FiniteGraph

/-- Goedgebeur and Radziszowski, *New computational upper bounds for Ramsey
numbers R(3,k)*, EJC 20(1) P30 (2013), arXiv:1210.5826v4, Table 4, p. 11, row n = 30.
Only the lower-bound direction of e(3,9,30) = 86 is used. -/
def GRTable4Floor30 : Prop :=
  ∀ {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj],
    Fintype.card V = 30 → H.CliqueFree 3 → H.IndepSetFree 9 → 86 ≤ H.edgeFinset.card

open Ramsey310FullRoot in
/-- Starting at a degree-nine root, the second root lies in its order-30 core. The
joint exterior is a (3,8)-graph with the stated order and edge ceiling. -/
theorem covering {G : SimpleGraph (Fin 40)} [DecidableRel G.Adj]
    (gr5 : GRTable5Floor) (gr4 : GRTable4Floor30) (hG : IsRamsey310 G) :
    ∃ v, G.degree v = 9 ∧ (∀ u, G.degree u = 9 → load G v ≤ load G u) ∧
      let H := core G v
      86 ≤ H.edgeFinset.card ∧ H.edgeFinset.card ≤ ceiling G.edgeFinset.card ∧
        ∃ x : exterior G v,
          let J := core H x
          J.CliqueFree 3 ∧ J.IndepSetFree 8 ∧
            ((H.degree x = 6 ∧ Fintype.card (exterior H x) = 23 ∧ J.edgeFinset.card ≤ 54) ∨
             (H.degree x = 7 ∧ Fintype.card (exterior H x) = 22 ∧ J.edgeFinset.card ≤ 54) ∨
             (H.degree x = 8 ∧ Fintype.card (exterior H x) = 21 ∧ J.edgeFinset.card ≤ 52)) := by
  obtain ⟨v, hv, htop, hload⟩ := Ramsey310FullRoot.covering gr5 hG
  let H := core G v
  have hT : H.CliqueFree 3 := core_triangleFree G hG.1 v
  have hI : H.IndepSetFree 9 := core_indepSetFree G hG.2 v
  have h30 : Fintype.card (exterior G v) = 30 := by rw [card_exterior, hv, Fintype.card_fin]
  have hlo := gr4 H h30 hT hI
  have hbalance := core_balance G hG.1 v
  have hframe := Ramsey310Frame.coreEdges_card_add_sum_degree hG.1 v
  have heq : H.edgeFinset.card = (Ramsey310Frame.coreEdges G v).card :=
    Nat.add_right_cancel (hbalance.trans hframe.symm)
  have hceil : H.edgeFinset.card ≤ ceiling G.edgeFinset.card := heq.trans_le htop
  have hhi : H.edgeFinset.card ≤ 99 := hceil.trans (by unfold ceiling; split_ifs <;> decide)
  obtain ⟨x, hx₁, hx₂, hxE⟩ := exists_second_root H hT h30 hlo hhi (degree_le_eight H hT hI)
  refine ⟨v, hv, hload, hlo, hceil, x, core_triangleFree H hT x, core_indepSetFree H hI x, ?_⟩
  change (H.degree x = 6 ∧ Fintype.card (exterior H x) = 23 ∧ (core H x).edgeFinset.card ≤ 54) ∨
    (H.degree x = 7 ∧ Fintype.card (exterior H x) = 22 ∧ (core H x).edgeFinset.card ≤ 54) ∨
    (H.degree x = 8 ∧ Fintype.card (exterior H x) = 21 ∧ (core H x).edgeFinset.card ≤ 52)
  have horder := card_exterior H x
  simp only [Fintype.card_coe] at h30 horder ⊢
  rw [h30] at horder
  rcases (by omega : H.degree x = 6 ∨ H.degree x = 7 ∨ H.degree x = 8) with hd | hd | hd
  · exact Or.inl ⟨hd, by rw [horder, hd], by rwa [hd] at hxE⟩
  · exact Or.inr (Or.inl ⟨hd, by rw [horder, hd], by rwa [hd] at hxE⟩)
  · exact Or.inr (Or.inr ⟨hd, by rw [horder, hd], by rwa [hd] at hxE⟩)

end AutoMath.Ramsey310SecondRoot
