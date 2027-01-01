import AutoMath.Ramsey310RegularExterior

/-!
# Two exterior orders suffice for the regular leaf of R(3,10)

At 99 edges the second root can be chosen to have degree seven or eight.
This trades the degree-six option for one extra edge at order 21.
-/

open SimpleGraph

namespace AutoMath.Ramsey310TwoOrders

open Ramsey310SecondRoot Ramsey310RegularExterior

/-- Vary the order-21 ceiling while fixing the weights and the order-22 ceiling. -/
def coefficients (b : ℕ) : Charge where
  K := 150
  a i := if i = 7 then 2 else if i = 8 then 5 else 0
  B i := if i = 7 then 54 else if i = 8 then b else 0
  K_pos := by decide
  a_nonneg := by intro i; split_ifs <;> decide

theorem pairs_53 : (coefficients 53).Pairs 99 := by
  unfold Charge.Pairs
  decide +kernel

/-- At 52 the same coefficients fail exactly at (5,8) and (6,8).
The margins here are signed, with both degree denominators cleared. -/
theorem margins_52 :
    ∀ u v : Fin 8, u ≤ v →
      let i := u.val + 1
      let j := v.val + 1
      let q := coefficients 52
      let δ := 99 * ((j : ℤ) * q.C 99 i j + (i : ℤ) * q.C 99 j i) - 30 * q.K * i * j
      if i = 5 ∧ j = 8 then δ = -1800 else if i = 6 ∧ j = 8 then δ = -2160 else 0 < δ := by
  decide +kernel

/-- Even retuning the weights cannot lower this ceiling in the pair test
if neither five nor six is eligible. Twice the (5,8) margin plus five
times the (6,8) margin would be at most -96 K. -/
theorem ceiling_eight_ge_53 (q : Charge) (h5 : q.a 5 = 0) (h6 : q.a 6 = 0)
    (ht : q.Pairs 99) : 53 ≤ q.B 8 := by
  by_contra! h
  have hb : (q.B 8 : ℤ) ≤ 52 := by omega
  have h58 := ht 4 7 (by decide)
  have h68 := ht 5 7 (by decide)
  norm_num [Charge.C, h5, h6] at h58 h68
  linarith only [h58, h68, q.K_pos, mul_le_mul_of_nonneg_left hb (q.a_nonneg 8)]

/-- The other ceiling is also sharp for this test. At 53 the (6,7)
and (7,7) margins would have to lie on opposite sides of zero or both vanish. -/
theorem ceiling_seven_ge_54 (q : Charge) (h6 : q.a 6 = 0)
    (ht : q.Pairs 99) : 54 ≤ q.B 7 := by
  by_contra! h
  have hb : (q.B 7 : ℤ) ≤ 53 := by omega
  have h67 := ht 5 6 (by decide)
  have h77 := ht 6 6 (by decide)
  norm_num [Charge.C, h6] at h67 h77
  linarith only [h67, h77, mul_le_mul_of_nonneg_left hb (q.a_nonneg 7)]

/-- The selection itself needs no independence-number assumption on the first core. -/
theorem exists_second_root_99 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hT : H.CliqueFree 3)
    (h30 : Fintype.card V = 30) (h99 : H.edgeFinset.card = 99) (hd : ∀ x, H.degree x ≤ 8) :
    ∃ x, (H.degree x = 7 ∧ (core H x).edgeFinset.card ≤ 54) ∨
         (H.degree x = 8 ∧ (core H x).edgeFinset.card ≤ 53) := by
  obtain ⟨x, ha, hx⟩ := (coefficients 53).exists_root H hT h30 (by omega) hd
    (by rw [h99]; exact pairs_53)
  have h : H.degree x = 7 ∨ H.degree x = 8 := by
    by_contra! hn
    simp [coefficients, hn.1, hn.2] at ha
  refine ⟨x, ?_⟩
  rcases h with h | h
  · exact Or.inl ⟨h, by simpa [coefficients, h] using hx⟩
  · exact Or.inr ⟨h, by simpa [coefficients, h] using hx⟩

/-- For every first root in the regular leaf, the twice-induced exterior
is a (3,8)-graph in one of two ranges. The codegree is a conclusion. -/
theorem regular_covering {G : SimpleGraph (Fin 40)} [DecidableRel G.Adj]
    (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9) (v : Fin 40) :
    ∃ x : exterior G v,
      let H := core G v
      let J := core H x
      J.CliqueFree 3 ∧ J.IndepSetFree 8 ∧
        ((H.degree x = 7 ∧ (common G v x).card = 2 ∧
          Fintype.card (exterior H x) = 22 ∧ 44 ≤ J.edgeFinset.card ∧ J.edgeFinset.card ≤ 54) ∨
         (H.degree x = 8 ∧ (common G v x).card = 1 ∧
          Fintype.card (exterior H x) = 21 ∧ 36 ≤ J.edgeFinset.card ∧ J.edgeFinset.card ≤ 53)) := by
  let H := core G v
  have hT : H.CliqueFree 3 := core_triangleFree G hG.1 v
  have hI : H.IndepSetFree 9 := core_indepSetFree G hG.2 v
  have h30 : Fintype.card (exterior G v) = 30 := by
    rw [card_exterior, Fintype.card_fin, hr v]
  have h99 : H.edgeFinset.card = 99 := first_core_edges hG hr v
  have hd (x : exterior G v) : H.degree x ≤ 8 := by
    have hp := codegree_pos hG hr v x
    have hx : H.degree x + (common G v x).card = 9 := degree_add_codegree hr v x
    omega
  obtain ⟨x, hx⟩ := exists_second_root_99 H hT h30 h99 hd
  refine ⟨x, core_triangleFree H hT x, core_indepSetFree H hI x, ?_⟩
  have hc : H.degree x + (common G v x).card = 9 := degree_add_codegree hr v x
  have horder := exterior_order hr v x
  rcases hx with ⟨h, hmax⟩ | ⟨h, hmax⟩
  · have h2 : (common G v x).card = 2 := by omega
    have hmin := exterior_floor hG hr v x (by omega)
    rw [h2] at horder hmin
    exact Or.inl ⟨h, h2, horder, hmin, hmax⟩
  · have h1 : (common G v x).card = 1 := by omega
    have hmin := exterior_floor hG hr v x (by omega)
    rw [h1] at horder hmin
    exact Or.inr ⟨h, h1, horder, hmin, hmax⟩

end AutoMath.Ramsey310TwoOrders
