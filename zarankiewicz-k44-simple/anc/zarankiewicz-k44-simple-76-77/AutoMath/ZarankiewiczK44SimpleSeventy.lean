import AutoMath.ZarankiewiczK44SimpleSixtySeven

/-!
# Eight rows and distinct columns at widths 69 and 70

At width at least 69, excess 34 over four ones per column leaves at
most five units of error in the quartet count. This restricts the
sizes enough for the two moments of the fives to exclude that excess.
Deleting mask 248 from the previous core makes room for 37 fours.
-/

namespace AutoMath.ZarankiewiczK44Eight

open Finset

namespace SimpleSeventy

/-- A six costs six units and a pair costs seven. The only sizes
affordable under the weight hypothesis are three, four and five. -/
private theorem sizes {n : ℕ} (M : BMat 8 n) (hM : K44Free M)
    (hn : 69 ≤ n) (hw : 4 * n + 34 ≤ ones M) :
    ∀ j, colSize M j = 3 ∨ colSize M j = 4 ∨ colSize M j = 5 := by
  have cap : (∑ j, (colSize M j).choose 4) ≤ 210 := by
    have h := leave M univ hM ∅ (by simp)
    simp only [empty_subset, filter_true, ite_true, card_empty, Nat.sub_zero] at h
    exact (Nat.le_add_left _ _).trans h.le
  let err (k : ℕ) := k.choose 4 + 15 - 4 * k
  have facts (j : Fin n) :
      err (colSize M j) + 4 * colSize M j = (colSize M j).choose 4 + 15 ∧
      (err (colSize M j) ≤ 5 → colSize M j = 3 ∨ colSize M j = 4 ∨ colSize M j = 5) := by
    have h8 : colSize M j ≤ 8 := by simpa [col, colSize] using card_le_univ (col M j)
    unfold err
    interval_cases colSize M j <;> decide
  have total := sum_congr (s₁ := univ) rfl fun j _ => (facts j).1
  rw [sum_add_distrib, ← mul_sum, ← ones_eq_sum, sum_add_distrib, sum_const,
    smul_eq_mul, card_univ, Fintype.card_fin] at total
  have budget : (∑ j, err (colSize M j)) + n ≤ 74 := by omega
  intro j
  have h := single_le_sum (f := fun i => err (colSize M i)) (fun _ _ => Nat.zero_le _)
    (mem_univ j)
  exact (facts j).2 (by omega)

end SimpleSeventy

/-- With t threes, g fours and f fives, a counterexample would have
f ≥ 34 + t. Hence 13f + 3g ≥ 3n + 340 + 7t ≥ 547. -/
theorem simple_upper_ge_69 {n : ℕ} (M : BMat 8 n) (hn : 69 ≤ n)
    (hM : K44Free M) (hs : Function.Injective (col M)) : ones M ≤ 4 * n + 33 := by
  by_contra! hw
  have sz := SimpleSeventy.sizes M hM hn hw
  let J (k : ℕ) := univ.filter fun j => colSize M j = k
  have count : (J 3).card + (J 4).card + (J 5).card = n := by
    simp only [J, card_filter, ← sum_add_distrib]
    rw [sum_const_nat (m := 1) ?_, card_univ, Fintype.card_fin, mul_one]
    intro j _
    rcases sz j with h | h | h <;> simp [h]
  have weight : ones M + (J 3).card = 4 * n + (J 5).card := by
    rw [ones_eq_sum, show 4 * n = ∑ _ : Fin n, (4 : ℕ) by simp [mul_comm]]
    simp only [J, card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rcases sz j with h | h | h <;> simp [h]
  have need : 34 + (J 3).card ≤ (J 5).card := by omega
  have hk (k : ℕ) : ∀ j ∈ J k, colSize M j = k := fun _ hj => (mem_filter.mp hj).2
  have lower := SimpleSixtySeven.moment_lower M _ (hk 5) hs.injOn
  have upper := SimpleSixtySeven.moment_upper M _ _ hM hs (hk 5) (hk 4)
  have bound : 13 * (J 5).card + 3 * (J 4).card ≤ 546 := by omega
  omega

namespace SimpleSeventy

/-- The 33 fives followed by all quartets of core load below three,
once each in increasing mask order. Bit i represents row i. -/
def masks : Array ℕ :=
  SimpleSixtySeven.masks.extract 0 33 ++
  #[15, 27, 30, 39, 43, 45, 51, 53, 57, 58, 60, 78, 85, 90, 106, 114, 120, 139, 142,
    147, 149, 153, 154, 156, 172, 180, 184, 195, 201, 209, 210, 216, 225, 226, 228, 232, 240]

private theorem masks_size : masks.size = 70 := by decide

def witness (n : ℕ) (hi : n ≤ 70) : BMat 8 n :=
  fun i j => (masks[j.val]'(by rw [masks_size]; exact lt_of_lt_of_le j.isLt hi)).testBit i.val

theorem core_histogram :
    (∀ j, colSize (witness 33 (by decide)) j = 5) ∧
    ∀ k : Fin 4, (quads.filter fun Q => common (witness 33 (by decide)) Q = k.val).card =
      ![3, 2, 32, 33] k := by decide +kernel

private theorem certify {n w : ℕ} {M : BMat 8 n}
    (h : (∀ Q ∈ quads, common M Q ≤ 3) ∧ (univ.image (col M)).card = n ∧ ones M = w) :
    K44Free M ∧ Function.Injective (col M) ∧ ones M = w := by
  have him : (univ.image (col M)).card = (univ : Finset (Fin n)).card := by
    rw [h.2.1, card_univ, Fintype.card_fin]
  exact ⟨(k44Free_iff M).mpr h.1,
    fun j k e => card_image_iff.mp him (mem_univ j) (mem_univ k) e, h.2.2⟩

theorem checked69 :
    K44Free (witness 69 (by decide)) ∧ Function.Injective (col (witness 69 (by decide))) ∧
      ones (witness 69 (by decide)) = 309 := by
  apply certify
  decide +kernel

theorem checked70 :
    K44Free (witness 70 le_rfl) ∧ Function.Injective (col (witness 70 le_rfl)) ∧
      ones (witness 70 le_rfl) = 313 := by
  apply certify
  decide +kernel

end SimpleSeventy

/-- The sharp bound for 69 pairwise distinct columns. -/
theorem simple_exact_69 :
    (∃ M : BMat 8 69, K44Free M ∧ Function.Injective (col M) ∧ ones M = 309) ∧
      ∀ M : BMat 8 69, K44Free M → Function.Injective (col M) → ones M ≤ 309 :=
  ⟨⟨_, SimpleSeventy.checked69⟩, fun M => simple_upper_ge_69 M le_rfl⟩

/-- The sharp bound for 70 pairwise distinct columns. -/
theorem simple_exact_70 :
    (∃ M : BMat 8 70, K44Free M ∧ Function.Injective (col M) ∧ ones M = 313) ∧
      ∀ M : BMat 8 70, K44Free M → Function.Injective (col M) → ones M ≤ 313 :=
  ⟨⟨_, SimpleSeventy.checked70⟩, fun M => simple_upper_ge_69 M (by decide)⟩

end AutoMath.ZarankiewiczK44Eight
