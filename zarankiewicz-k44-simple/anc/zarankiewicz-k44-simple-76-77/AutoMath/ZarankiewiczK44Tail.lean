import AutoMath.ZarankiewiczK44Leave

/-!
# The eight-row K₄,₄-free maximum for every n ≥ 63

A column of weight k uses one unit of capacity at each of its k.choose 4
row quartets. We keep any t columns of the 36-column packing from
`n23plus/build_4n36.py` and fill with unused copies of quartets. A repeated
triple can extend the matrix indefinitely without using any capacity.
The two supporting lines of k.choose 4 at 4 give the matching upper bounds.
-/

namespace AutoMath.ZarankiewiczK44Eight

open Finset

/-- Distinct labels allow several new columns with the same four rows. -/
def fourSlots {m : ℕ} (M : BMat 8 m) (H : Finset (Fin m)) :
    Finset (Σ _ : Finset (Fin 8), ℕ) :=
  quads.sigma fun Q => range (3 - cov M H Q)

/-- Count all unused and used units of capacity over the 70 quartets. -/
theorem fourSlots_card_add {m : ℕ} (M : BMat 8 m) (hM : K44Free M) (H : Finset (Fin m)) :
    (fourSlots M H).card + ∑ j ∈ H, (colSize M j).choose 4 = 210 := by
  have h := leave M H hM ∅ (by simp)
  simp only [empty_subset, filter_true, ite_true, card_empty, Nat.sub_zero] at h
  rw [show 3 * (8 : ℕ).choose 4 = 210 by decide] at h
  simp only [fourSlots, card_sigma, card_range]
  exact h

/-- Retaining t five-columns leaves exactly 210 − 5t four-columns available. -/
theorem fourSlots_card {m : ℕ} (M : BMat 8 m) (hM : K44Free M) (H : Finset (Fin m))
    (h5 : ∀ j ∈ H, colSize M j = 5) :
    (fourSlots M H).card = 210 - 5 * H.card := by
  have h := fourSlots_card_add M hM H
  have hf : ∀ j ∈ H, (colSize M j).choose 4 = 5 := by
    intro j hj
    rw [h5 j hj]
    decide
  rw [sum_const_nat hf] at h
  omega

/-- Among all available columns, only copies of Q itself can cover Q. -/
theorem fourSlots_cover {m : ℕ} (M : BMat 8 m) (H : Finset (Fin m))
    (Q : Finset (Fin 8)) (hQ : Q ∈ quads) :
    (∑ x ∈ fourSlots M H, if Q ⊆ x.1 then 1 else 0) = 3 - cov M H Q := by
  rw [fourSlots, sum_sigma, sum_eq_single_of_mem Q hQ]
  · simp
  · intro R hR hne
    have hn : ¬ Q ⊆ R := fun h => hne (eq_of_subset_of_card_le h (by
      rw [(mem_powersetCard.mp hR).2, (mem_powersetCard.mp hQ).2])).symm
    simp [hn]

/-- One fixed support for all padding columns. -/
def tailTriple : Finset (Fin 8) := {0, 1, 2}

private theorem triple_card : tailTriple.card = 3 := by decide

/-- Any selection S of unused copies is safe. The sum identity specifies the
multiset of resulting columns, including b copies of the same triple. -/
theorem complete_columns {m n b : ℕ} (M : BMat 8 m) (hM : K44Free M)
    (H : Finset (Fin m)) (S : Finset (Σ _ : Finset (Fin 8), ℕ))
    (hS : S ⊆ fourSlots M H) (hn : H.card + S.card + b = n) :
    ∃ N : BMat 8 n, K44Free N ∧ ∀ f : Finset (Fin 8) → ℕ,
      ∑ j, f (col N j) = (∑ j ∈ H, f (col M j)) + (∑ x ∈ S, f x.1) + b * f tailTriple := by
  let e : Fin n ≃ ((↥H ⊕ ↥S) ⊕ Fin b) := Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, hn])
  let C : ((↥H ⊕ ↥S) ⊕ Fin b) → Finset (Fin 8) :=
    Sum.elim (Sum.elim (fun j => col M j.val) (fun x => x.val.1)) (fun _ => tailTriple)
  let N : BMat 8 n := fun i j => decide (i ∈ C (e j))
  have hc (j : Fin n) : col N j = C (e j) := by
    ext i
    simp [col, N]
  have hs (f : Finset (Fin 8) → ℕ) :
      ∑ j, f (col N j) = (∑ j ∈ H, f (col M j)) + (∑ x ∈ S, f x.1) + b * f tailTriple := by
    simp_rw [hc]
    rw [e.sum_comp (fun x => f (C x)), Fintype.sum_sum_type, Fintype.sum_sum_type]
    dsimp only [C, Sum.elim_inl, Sum.elim_inr]
    rw [sum_coe_sort H (fun j => f (col M j)), sum_coe_sort S (fun x => f x.1),
      sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  refine ⟨N, (k44Free_iff N).mpr ?_, hs⟩
  intro Q hQ
  have ht : ¬ Q ⊆ tailTriple := by
    intro h
    have := card_le_card h
    rw [triple_card, (mem_powersetCard.mp hQ).2] at this
    omega
  have hcommon : common N Q = ∑ j, if Q ⊆ col N j then 1 else 0 := by
    rw [common, ← card_filter]
    refine congrArg card (filter_congr fun j _ => ?_)
    simp [col, subset_iff]
  have hnew : (∑ x ∈ S, if Q ⊆ x.1 then 1 else 0) ≤ 3 - cov M H Q :=
    (sum_le_sum_of_subset hS).trans_eq (fourSlots_cover M H Q hQ)
  rw [hcommon, hs (fun R => if Q ⊆ R then 1 else 0), ite_eq_right ht, mul_zero, add_zero,
    ← card_filter]
  change cov M H Q + _ ≤ 3
  have := cov_le M H hM Q hQ
  omega

/-- Add any feasible number of four-columns to the retained five-columns,
then any number of triples. -/
theorem complete_fives {m n : ℕ} (M : BMat 8 m) (hM : K44Free M)
    (H : Finset (Fin m)) (h5 : ∀ j ∈ H, colSize M j = 5)
    (a b : ℕ) (ha : a ≤ 210 - 5 * H.card) (hn : H.card + a + b = n) :
    ∃ N : BMat 8 n, K44Free N ∧ ones N = 5 * H.card + 4 * a + 3 * b := by
  rw [← fourSlots_card M hM H h5] at ha
  obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq ha
  obtain ⟨N, hN, hs⟩ := complete_columns (n := n) (b := b) M hM H S hS (by rw [hcard, hn])
  refine ⟨N, hN, ?_⟩
  have h4 : ∀ x ∈ S, x.1.card = 4 := by
    simp only [fourSlots, subset_iff, mem_sigma, mem_powersetCard] at hS
    exact fun x hx => (hS hx).1.2
  rw [ones_eq_sum]
  change ∑ j, (col N j).card = _
  have h5' : ∀ j ∈ H, (col M j).card = 5 := h5
  rw [hs card, sum_const_nat h5', sum_const_nat h4, hcard, triple_card]
  omega

/-- The bounds at weights 4,5 and 3,4, with signed subtraction at small k. -/
theorem tail_column_bounds (k : ℕ) (hk : k ≤ 8) :
    4 * ((k : ℤ) - 4) + 1 ≤ (k.choose 4 : ℤ) ∧ k ≤ k.choose 4 + 3 := by
  interval_cases k <;> decide

/-- Both linear upper bounds hold for every n, independently of the packing. -/
theorem tail_upper {n : ℕ} (M : BMat 8 n) (hM : K44Free M) :
    4 * ones M ≤ 15 * n + 210 ∧ ones M ≤ 3 * n + 210 := by
  have hb (j : Fin n) := tail_column_bounds (colSize M j)
    (by unfold colSize; exact (card_filter_le _ _).trans (by simp))
  have h4 : ∑ j, 4 * colSize M j ≤ ∑ j, ((colSize M j).choose 4 + 15) := by
    refine sum_le_sum fun j _ => ?_
    have := (hb j).1
    omega
  have h3 : ∑ j, colSize M j ≤ ∑ j, ((colSize M j).choose 4 + 3) :=
    sum_le_sum fun j _ => (hb j).2
  rw [← mul_sum] at h4
  simp only [sum_add_distrib, sum_const, smul_eq_mul, card_univ, Fintype.card_fin] at h4 h3
  have h := fourSlots_card_add M hM univ
  rw [ones_eq_sum]
  omega

/-- `research/search/zarankiewicz-k44/artifacts/8x36-180.txt`, with the first
column in the most significant bit, as in `ofRows`. -/
def packing36 : BMat 8 36 := ofRows
  #[0b111111111111111111111110000000000000,
    0b111111111111000000000001111111111100,
    0b111111100000111111100001111111000011,
    0b111000011110111100011101111000111011,
    0b110100010000100011111111000111111111,
    0b000111011101011011011010110110110110,
    0b001010101011010110110110101101101111,
    0b000001100111101101101111011011011101]

theorem packing36_spec : K44Free packing36 ∧ ∀ j, colSize packing36 j = 5 := by
  refine ⟨(k44Free_iff _).mpr (by decide +kernel), by decide +kernel⟩

/-- The Roman and Čulík formulas on the tail. -/
def tailValue (n : ℕ) : ℕ :=
  if n ≤ 210 then 4 * n + (210 - n) / 4 else 3 * n + 210

/-- A single construction for the whole tail. The natural-number subtraction
makes t zero above 210, where every available four-column is used. -/
theorem tail_lower (n : ℕ) (hn : 63 ≤ n) :
    ∃ M : BMat 8 n, K44Free M ∧ ones M = tailValue n := by
  let t := (210 - n) / 4
  let a := min n 210 - t
  let b := n - 210
  have ht : t ≤ (univ : Finset (Fin 36)).card := by
    rw [card_univ, Fintype.card_fin]
    omega
  obtain ⟨H, _, hH⟩ := exists_subset_card_eq ht
  have ha : a ≤ 210 - 5 * H.card := by omega
  have hsum : H.card + a + b = n := by omega
  obtain ⟨M, hM, hw⟩ := complete_fives packing36 packing36_spec.1 H
    (fun j _ => packing36_spec.2 j) a b ha hsum
  refine ⟨M, hM, ?_⟩
  unfold tailValue
  split <;> omega

/-- Exact maximum for every number of columns starting at 63. -/
theorem exact_ge_63 (n : ℕ) (hn : 63 ≤ n) :
    (∃ M : BMat 8 n, K44Free M ∧ ones M = tailValue n) ∧
      ∀ M : BMat 8 n, K44Free M → ones M ≤ tailValue n := by
  refine ⟨tail_lower n hn, fun M hM => ?_⟩
  have h := tail_upper M hM
  unfold tailValue
  split <;> omega

/-- The first piece, including the endpoint at 210. -/
theorem exact_63_210 (n : ℕ) (h1 : 63 ≤ n) (h2 : n ≤ 210) :
    (∃ M : BMat 8 n, K44Free M ∧ ones M = 4 * n + (210 - n) / 4) ∧
      ∀ M : BMat 8 n, K44Free M → ones M ≤ 4 * n + (210 - n) / 4 := by
  simpa only [tailValue, h2, ite_true] using exact_ge_63 n h1

/-- The second piece, also including 210. -/
theorem exact_ge_210 (n : ℕ) (hn : 210 ≤ n) :
    (∃ M : BMat 8 n, K44Free M ∧ ones M = 3 * n + 210) ∧
      ∀ M : BMat 8 n, K44Free M → ones M ≤ 3 * n + 210 := by
  have h : tailValue n = 3 * n + 210 := by unfold tailValue; split <;> omega
  rw [← h]
  exact exact_ge_63 n (by omega)

end AutoMath.ZarankiewiczK44Eight
