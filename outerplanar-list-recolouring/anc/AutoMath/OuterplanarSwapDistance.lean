import Mathlib

/-!
# Lower bound for a walk exchanging colours on a matching

This is the counting argument of Cambie, Cames van Batenburg and Cranston,
*Optimally reconfiguring list and correspondence colourings*, Observation 5
as used in Proposition 3(3). The endpoints and matching are supplied.
The walk uses exactly the indices and unique-change condition of
`AutoMath.Statements.OuterplanarRecolouring`.
-/

namespace AutoMath.OuterplanarRecolouring

open Finset

variable {V K : Type*} {G : SimpleGraph V} {M : V → V} {a b : V → K} {m μ : ℕ}

namespace SwapDistance

/-- The frozen walk predicate with arbitrary vertex and colour types. -/
abbrev Walk (G : SimpleGraph V) (a b : V → K) (m : ℕ) : Prop :=
  ∃ f : Fin (m + 1) → V → K,
    f 0 = a ∧ f (Fin.last m) = b ∧ (∀ i u v, G.Adj u v → f i u ≠ f i v) ∧
    ∀ i : Fin m, ∃! v, f i.castSucc v ≠ f i.succ v

variable {f : Fin (m + 1) → V → K} {move : Fin m → V}

/-- Different colours at two state indices force a move in the intervening steps. -/
theorem move_between (step : ∀ (i : Fin m) v, f i.castSucc v ≠ f i.succ v → move i = v)
    {v : V} {s t : Fin (m + 1)} (le : s ≤ t) (ne : f s v ≠ f t v) :
    ∃ i : Fin m, s ≤ i.castSucc ∧ i.succ ≤ t ∧ move i = v := by
  induction t using Fin.induction with
  | zero => exact (ne (congrArg (fun j => f j v) (Fin.le_zero_iff.mp le))).elim
  | succ i ih =>
    have h : s ≠ i.succ := fun e => ne (congrArg (fun j => f j v) e)
    have hs := Fin.le_castSucc_iff.mpr (lt_of_le_of_ne le h)
    by_cases same : f i.castSucc v = f i.succ v
    · obtain ⟨j, hj, hji, hv⟩ := ih hs (fun e => ne (e.trans same))
      exact ⟨j, hj, hji.trans Fin.castSucc_lt_succ.le, hv⟩
    · exact ⟨i, hs, le_rfl, step i v same⟩

/-- If w has not moved through step i and holds v's target colour,
properness forces a move at v strictly later than i. -/
theorem move_again (step : ∀ (i : Fin m) v, f i.castSucc v ≠ f i.succ v → move i = v)
    (proper : ∀ i u v, G.Adj u v → f i u ≠ f i v)
    {v w : V} (edge : G.Adj v w) (target : f (Fin.last m) v = f 0 w)
    {i : Fin m} (early : ∀ j, move j = w → i < j) :
    ∃ j, i < j ∧ move j = v := by
  have still : f 0 w = f i.succ w := by
    by_contra ne
    obtain ⟨j, _, hj, hit⟩ := move_between step (Fin.zero_le _) ne
    exact (early j hit).not_ge (Fin.succ_le_succ_iff.mp hj)
  have ne : f i.succ v ≠ f (Fin.last m) v := by
    rw [target, still]
    exact proper _ _ _ edge
  obtain ⟨j, hj, _, hit⟩ := move_between step (Fin.le_last _) ne
  exact ⟨j, Fin.succ_le_castSucc_iff.mp hj, hit⟩

variable [Fintype V] [DecidableEq V]

/-- Sum the pair charges in both orientations. A fixed vertex occurs twice
and a matched edge occurs twice, so the totals on both sides are doubled. -/
theorem count (inv : Function.Involutive M)
    (size : (univ.filter fun v => M v ≠ v).card = 2 * μ)
    (moves : V → ℕ) (total : ∑ v, moves v = m)
    (once : ∀ v, 1 ≤ moves v)
    (pair : ∀ v, M v ≠ v → 3 ≤ moves v + moves (M v)) :
    Fintype.card V + μ ≤ m := by
  have charge (v : V) : 2 + (if M v ≠ v then 1 else 0) ≤ moves v + moves (M v) := by
    split
    · exact pair v ‹M v ≠ v›
    · exact (Nat.add_le_add (once v) (once (M v)) : 1 + 1 ≤ _)
  have reindex : ∑ v, moves (M v) = m :=
    (Equiv.sum_comp (Function.Involutive.toPerm M inv) moves).trans total
  have bound := sum_le_sum (s := univ) (fun v _ => charge v)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, sum_boole, size,
    sum_add_distrib, total, reindex] at bound
  change Fintype.card V * 2 + 2 * μ ≤ m + m at bound
  omega

end SwapDistance

/-- The matching need not be maximum. Properness at both endpoints is
already included in the walk. No bound on the palette is used. -/
theorem swap_distance [Fintype V] [DecidableEq V]
    (matching : Function.Involutive M ∧ ∀ v, M v ≠ v → G.Adj v (M v))
    (size : (univ.filter fun v => M v ≠ v).card = 2 * μ)
    (diff : ∀ v, a v ≠ b v) (swap : ∀ v, M v ≠ v → b v = a (M v))
    (walk : SwapDistance.Walk G a b m) : Fintype.card V + μ ≤ m := by
  obtain ⟨f, rfl, rfl, proper, unique⟩ := walk
  choose move changed using fun i => (unique i).exists
  have step (i : Fin m) (v : V) (h : f i.castSucc v ≠ f i.succ v) : move i = v :=
    (unique i).unique (changed i) h
  let times (v : V) := univ.filter fun i => move i = v
  have total : ∑ v, (times v).card = m := by
    have maps : Set.MapsTo move (↑(univ : Finset (Fin m))) (univ : Finset V) :=
      fun _ _ => mem_univ _
    simpa only [card_univ, Fintype.card_fin] using (card_eq_sum_card_fiberwise maps).symm
  have hit (v : V) : (times v).Nonempty := by
    obtain ⟨i, _, _, hi⟩ := SwapDistance.move_between step (Fin.zero_le _) (diff v)
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  have once (v : V) : 1 ≤ (times v).card := card_pos.mpr (hit v)
  apply SwapDistance.count matching.1 size (fun v => (times v).card) total once
  let first (v : V) := (times v).min' (hit v)
  have atFirst (v : V) : first v ∈ times v := min'_mem _ _
  have left : Function.LeftInverse move first := fun v => (mem_filter.mp (atFirst v)).2
  have twice (v w : V) (edge : G.Adj v w) (target : f (Fin.last m) v = f 0 w)
      (lt : first v < first w) : 2 ≤ (times v).card := by
    have early (j : Fin m) (hj : move j = w) : first v < j :=
      lt.trans_le (min'_le (times w) j (mem_filter.mpr ⟨mem_univ _, hj⟩))
    obtain ⟨j, hj, hv⟩ := SwapDistance.move_again step proper edge target early
    exact one_lt_card.mpr ⟨first v, atFirst v, j, mem_filter.mpr ⟨mem_univ _, hv⟩, hj.ne⟩
  intro v hv
  have distinct : first v ≠ first (M v) := left.injective.ne hv.symm
  have edge := matching.2 v hv
  rcases lt_or_gt_of_ne distinct with lt | gt
  · exact Nat.add_le_add (twice v (M v) edge (swap v hv) lt) (once (M v))
  · have rev := swap (M v) (by rw [matching.1 v]; exact hv.symm)
    rw [matching.1 v] at rev
    exact Nat.add_le_add (once v) (twice (M v) v edge.symm rev gt)

/-- The lower half of the frozen statement for the supplied proper endpoints. -/
theorem ordinaryLowerOfSwap {n k : ℕ} {G : SimpleGraph (Fin n)} {M : Fin n → Fin n}
    (matching : Function.Involutive M ∧ ∀ v, M v ≠ v → G.Adj v (M v))
    (size : (univ.filter fun v => M v ≠ v).card = 2 * μ)
    {a b : Fin n → Fin k} (ha : ∀ u v, G.Adj u v → a u ≠ a v)
    (hb : ∀ u v, G.Adj u v → b u ≠ b v)
    (diff : ∀ v, a v ≠ b v) (swap : ∀ v, M v ≠ v → b v = a (M v)) :
    ∃ a b : Fin n → Fin k, (∀ u v, G.Adj u v → a u ≠ a v) ∧
      (∀ u v, G.Adj u v → b u ≠ b v) ∧ ∀ m,
      (∃ f : Fin (m + 1) → Fin n → Fin k,
        f 0 = a ∧ f (Fin.last m) = b ∧ (∀ i u v, G.Adj u v → f i u ≠ f i v) ∧
        ∀ i : Fin m, ∃! v, f i.castSucc v ≠ f i.succ v) → n + μ ≤ m := by
  refine ⟨a, b, ha, hb, fun m walk => ?_⟩
  simpa only [Fintype.card_fin] using swap_distance matching size diff swap walk

namespace SwapDistance

/- Small checks include actual walks, so the bounds are attained. -/

private theorem empty_walk (G : SimpleGraph (Fin 0)) (a : Fin 0 → K) :
    IsLeast {m | Walk G a a m} 0 := by
  refine ⟨⟨fun _ => a, rfl, rfl, fun _ u => Fin.elim0 u, fun i => Fin.elim0 i⟩, ?_⟩
  intro m (walk : Walk G a a m)
  exact swap_distance (M := id) (μ := 0) ⟨fun _ => rfl, fun v => Fin.elim0 v⟩
    (by simp) (fun v => Fin.elim0 v) (fun v => Fin.elim0 v) walk

private theorem single_swap :
    IsLeast {m | Walk ⊤ ![(0 : Fin 3), 1] ![1, 0] m} 3 := by
  constructor
  · exact ⟨![![0, 1], ![2, 1], ![2, 0], ![1, 0]], rfl, rfl,
      by decide, by unfold ExistsUnique; decide⟩
  · intro m (walk : Walk ⊤ ![(0 : Fin 3), 1] ![1, 0] m)
    exact swap_distance (M := ![1, 0]) (μ := 1) ⟨by unfold Function.Involutive; decide, by decide⟩
      (by decide) (by decide) (by decide) walk

private abbrev edgeAndIsolate : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel fun i j => i = 0 ∧ j = 1

private theorem swap_with_unmatched :
    IsLeast {m | Walk edgeAndIsolate ![(0 : Fin 3), 1, 0] ![1, 0, 1] m} 4 := by
  constructor
  · exact ⟨![![0, 1, 0], ![0, 2, 0], ![0, 2, 1], ![1, 2, 1], ![1, 0, 1]], rfl, rfl,
      by decide, by unfold ExistsUnique; decide⟩
  · intro m (walk : Walk edgeAndIsolate ![(0 : Fin 3), 1, 0] ![1, 0, 1] m)
    exact swap_distance (M := ![1, 0, 2]) (μ := 1) ⟨by unfold Function.Involutive; decide, by decide⟩
      (by decide) (by decide) (by decide) walk

end SwapDistance

end AutoMath.OuterplanarRecolouring
