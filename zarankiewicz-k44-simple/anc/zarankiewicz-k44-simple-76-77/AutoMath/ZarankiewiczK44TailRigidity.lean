import AutoMath.ZarankiewiczK44Tail

/-!
# Column sizes at equality in the Roman and Čulík ranges on eight rows

The errors of a supporting line for binomial(k,4) and the unused quartet
capacity account for the full slack. Columns are counted by index, so
several columns can have the same support. The first supporting line
gives necessary alternatives without assuming either one is realizable.
-/

namespace AutoMath.ZarankiewiczK44Eight

open Finset

variable {n : ℕ}

/-- Unused capacity, counting each quartet with its deficiency. -/
def unusedQuartets (M : BMat 8 n) : ℕ := ∑ Q ∈ quads, (3 - cov M univ Q)

/-- Number of column indices having size k. -/
def tailCount (M : BMat 8 n) (k : ℕ) : ℕ := (univ.filter fun j => colSize M j = k).card

private theorem capacity (M : BMat 8 n) (hM : K44Free M) :
    unusedQuartets M + ∑ j, (colSize M j).choose 4 = 210 := by
  simpa only [unusedQuartets, fourSlots, card_sigma, card_range] using
    fourSlots_card_add M hM univ

private theorem saturated (M : BMat 8 n) (hM : K44Free M) (hu : unusedQuartets M = 0) :
    ∀ Q ∈ quads, cov M univ Q = 3 := by
  intro Q hQ
  have hl : 3 - cov M univ Q ≤ unusedQuartets M :=
    single_le_sum (f := fun R => 3 - cov M univ R) (fun _ _ => Nat.zero_le _) hQ
  have := cov_le M univ hM Q hQ
  omega

private theorem size_le_eight (M : BMat 8 n) (j : Fin n) : colSize M j ≤ 8 := by
  simpa [col, colSize] using card_le_univ (col M j)

/-- For a supporting line a*k - b, the hypothesis ensures the subtraction in
each error term is exact, including at sizes below the contact points. -/
private theorem slack_add (M : BMat 8 n) (hM : K44Free M) (a b : ℕ)
    (h : ∀ k ≤ 8, a * k ≤ k.choose 4 + b) :
    unusedQuartets M + (∑ j, ((colSize M j).choose 4 + b - a * colSize M j)) +
      a * ones M = 210 + n * b := by
  have he (j : Fin n) := Nat.sub_add_cancel (h _ (size_le_eight M j))
  rw [ones_eq_sum, mul_sum, add_assoc, ← sum_add_distrib]
  simp_rw [he]
  rw [sum_add_distrib, ← add_assoc, capacity M hM, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- Once only sizes 3,4,5 remain, count columns, ones and covered quartets. -/
private theorem counts (M : BMat 8 n) (hM : K44Free M)
    (hs : ∀ j, colSize M j = 3 ∨ colSize M j = 4 ∨ colSize M j = 5) :
    tailCount M 3 + tailCount M 4 + tailCount M 5 = n ∧
    ones M + tailCount M 3 = 4 * n + tailCount M 5 ∧
    unusedQuartets M + tailCount M 4 + 5 * tailCount M 5 = 210 := by
  have group (f : ℕ → ℕ) : ∑ j, f (colSize M j) =
      tailCount M 3 * f 3 + tailCount M 4 * f 4 + tailCount M 5 * f 5 := by
    simp only [tailCount, card_filter, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rcases hs j with h | h | h <;> simp [h]
  have ht := group (fun _ => 1)
  have hw := group id
  have hq := group (fun k => k.choose 4)
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at ht
  simp only [id_eq, ← ones_eq_sum] at hw
  rw [show (3 : ℕ).choose 4 = 0 by decide, show (4 : ℕ).choose 4 = 1 by decide,
    show (5 : ℕ).choose 4 = 5 by decide] at hq
  have := capacity M hM
  omega

/-- Necessary conditions through 210. A single triple spends three units
of slack, leaving every quartet covered three times. -/
structure RomanProfile (M : BMat 8 n) : Prop where
  slack : unusedQuartets M + (∑ j, ((colSize M j).choose 4 + 15 - 4 * colSize M j)) =
    (210 - n) % 4
  sizes : ∀ j, colSize M j = 3 ∨ colSize M j = 4 ∨ colSize M j = 5
  alternatives :
    (tailCount M 3 = 0 ∧ tailCount M 5 = (210 - n) / 4 ∧
      tailCount M 4 = n - (210 - n) / 4 ∧ unusedQuartets M = (210 - n) % 4) ∨
    (tailCount M 3 = 1 ∧ (210 - n) % 4 = 3 ∧ tailCount M 5 = (210 - n) / 4 + 1 ∧
      tailCount M 4 = n - (210 - n) / 4 - 2 ∧ unusedQuartets M = 0 ∧
      ∀ Q ∈ quads, cov M univ Q = 3)

theorem roman_profile (M : BMat 8 n) (hM : K44Free M) (hn : n ≤ 210)
    (hw : ones M = tailValue n) : RomanProfile M := by
  rw [tailValue, ite_eq_left hn] at hw
  have h := slack_add M hM 4 15 (fun k hk => by
    have := (tail_column_bounds k hk).1
    omega)
  have he : unusedQuartets M + (∑ j, ((colSize M j).choose 4 + 15 - 4 * colSize M j)) =
      (210 - n) % 4 := by omega
  have hs (j : Fin n) : colSize M j = 3 ∨ colSize M j = 4 ∨ colSize M j = 5 := by
    have hl := single_le_sum (f := fun i => (colSize M i).choose 4 + 15 - 4 * colSize M i)
      (fun _ _ => Nat.zero_le _) (mem_univ j)
    have valid (k : ℕ) (hk : k ≤ 8) : k.choose 4 + 15 - 4 * k ≤ 3 →
        k = 3 ∨ k = 4 ∨ k = 5 := by interval_cases k <;> decide
    exact valid _ (size_le_eight M j) (by omega)
  refine ⟨he, hs, ?_⟩
  obtain ⟨ht, hw', hq⟩ := counts M hM hs
  by_cases h3 : tailCount M 3 = 0
  · left
    omega
  · right
    exact ⟨by omega, by omega, by omega, by omega, by omega, saturated M hM (by omega)⟩

/-- Necessary conditions from 210 onwards, including the exact multiplicity
of every support of size four. -/
structure CulikProfile (M : BMat 8 n) : Prop where
  sizes : ∀ j, colSize M j = 3 ∨ colSize M j = 4
  fours : tailCount M 4 = 210
  triples : tailCount M 3 = n - 210
  copies : ∀ Q ∈ quads, (univ.filter fun j => col M j = Q).card = 3

theorem culik_profile (M : BMat 8 n) (hM : K44Free M) (hn : 210 ≤ n)
    (hw : ones M = tailValue n) : CulikProfile M := by
  have hw' : ones M = 3 * n + 210 := by rw [hw, tailValue]; split <;> omega
  have h := slack_add M hM 1 3 (fun k hk => by simpa using (tail_column_bounds k hk).2)
  simp only [one_mul] at h
  have hs (j : Fin n) : colSize M j = 3 ∨ colSize M j = 4 := by
    have hl := single_le_sum (f := fun i => (colSize M i).choose 4 + 3 - colSize M i)
      (fun _ _ => Nat.zero_le _) (mem_univ j)
    have valid (k : ℕ) (hk : k ≤ 8) : k.choose 4 + 3 - k = 0 →
        k = 3 ∨ k = 4 := by interval_cases k <;> decide
    exact valid _ (size_le_eight M j) (by omega)
  obtain ⟨ht, hw'', hq⟩ := counts M hM (fun j => (hs j).imp_right Or.inl)
  refine ⟨hs, by omega, by omega, ?_⟩
  intro Q hQ
  rw [← saturated M hM (by omega) Q hQ, cov]
  refine congrArg card (filter_congr fun j _ => ⟨fun hj => hj ▸ Subset.rfl, fun hj => ?_⟩)
  apply (eq_of_subset_of_card_le hj _).symm
  rw [(mem_powersetCard.mp hQ).2]
  change colSize M j ≤ 4
  rcases hs j with h3 | h4 <;> omega

/-- Exact maximum and rigidity together, with both conclusions at n = 210. -/
theorem exact_ge_63_rigidity (n : ℕ) (hn : 63 ≤ n) :
    (∃ M : BMat 8 n, K44Free M ∧ ones M = tailValue n) ∧
    (∀ M : BMat 8 n, K44Free M → ones M ≤ tailValue n) ∧
    ∀ M : BMat 8 n, K44Free M → ones M = tailValue n →
      (n ≤ 210 → RomanProfile M) ∧ (210 ≤ n → CulikProfile M) := by
  obtain ⟨lower, upper⟩ := exact_ge_63 n hn
  exact ⟨lower, upper, fun M hM hw =>
    ⟨fun h => roman_profile M hM h hw, fun h => culik_profile M hM h hw⟩⟩

end AutoMath.ZarankiewiczK44Eight
