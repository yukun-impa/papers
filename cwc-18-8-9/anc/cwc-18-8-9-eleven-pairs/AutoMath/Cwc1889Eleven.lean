import AutoMath.Cwc1889Opposite

/-! Opposite sign tails for eleven complementary pairs. The rows of
16I − FᵀF measure all remaining squared projections without choosing
a completion of the twelve given rows. -/

namespace AutoMath.Cwc1889Eleven

open Finset Matrix Cwc1889Opposite

set_option autoImplicit false

section Projections

variable {B : Finset Tail} (tails : ∀ z ∈ B, Signs z)
    (pair : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x ⬝ᵥ y ≤ 0)

include tails pair

/-- Nonnegative weights make all off-diagonal terms nonpositive. -/
theorem weighted_sum_sq_le (a : Tail → ℤ) (ha : ∀ z, 0 ≤ a z) :
    (∑ z ∈ B, a z • z) ⬝ᵥ (∑ z ∈ B, a z • z) ≤ 16 * ∑ z ∈ B, (a z) ^ 2 := by
  rw [sum_dotProduct, Finset.mul_sum]
  refine sum_le_sum fun x hx => ?_
  rw [smul_dotProduct, smul_eq_mul, dotProduct_sum, ← sum_erase_add _ _ hx,
    dotProduct_smul, smul_eq_mul, (tails x hx).self_dot]
  have off : ∑ y ∈ B.erase x, x ⬝ᵥ (a y • y) ≤ 0 := by
    refine sum_nonpos fun y hy => ?_
    obtain ⟨ne, mem⟩ := mem_erase.mp hy
    rw [dotProduct_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (ha y) (pair x hx y mem ne.symm)
  calc
    _ ≤ a x * (a x * 16) := mul_le_mul_of_nonneg_left (add_le_of_nonpos_left off) (ha x)
    _ = _ := by rw [← mul_assoc, ← pow_two, mul_comm]

/-- Weight each tail by the positive part of its dot with w. The dot of
w with the weighted sum is then the sum S of squared positive parts.
Cauchy gives S² ≤ (w·w) 16 S. -/
theorem positive_sq_le (w : Tail) :
    ∑ z ∈ B, (max 0 (w ⬝ᵥ z)) ^ 2 ≤ 16 * (w ⬝ᵥ w) := by
  let a : Tail → ℤ := fun z => max 0 (w ⬝ᵥ z)
  let v : Tail := ∑ z ∈ B, a z • z
  let S := ∑ z ∈ B, (a z) ^ 2
  have proj : w ⬝ᵥ v = S := by
    dsimp only [v, S]
    rw [dotProduct_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [dotProduct_smul, smul_eq_mul, pow_two]
    rcases le_total 0 (w ⬝ᵥ z) with h | h
    · simp only [a, max_eq_right h]
    · simp only [a, max_eq_left h, zero_mul]
  have ww : 0 ≤ w ⬝ᵥ w := sum_nonneg fun j _ => mul_self_nonneg (w j)
  change S ≤ _
  by_cases pos : 0 < S
  · have cs : (w ⬝ᵥ v) ^ 2 ≤ (w ⬝ᵥ w) * (v ⬝ᵥ v) := by
      simpa only [dotProduct, pow_two] using sum_mul_sq_le_sq_mul_sq univ w v
    have vv : v ⬝ᵥ v ≤ 16 * S := weighted_sum_sq_le tails pair a (fun _ => le_max_left _ _)
    rw [proj, pow_two] at cs
    refine le_of_mul_le_mul_right (cs.trans ?_) pos
    rw [mul_comm 16, mul_assoc]
    exact mul_le_mul_of_nonneg_left vv ww
  · exact (le_of_not_gt pos).trans (mul_nonneg (by decide) ww)

/-- Sum the bounds for w and −w to include both signs of the dot. -/
theorem sum_sq_le (w : Tail) :
    ∑ z ∈ B, (w ⬝ᵥ z) ^ 2 ≤ 32 * (w ⬝ᵥ w) := by
  have h := add_le_add (positive_sq_le tails pair w) (positive_sq_le tails pair (-w))
  rw [neg_dotProduct_neg, ← add_mul, ← sum_add_distrib] at h
  refine le_trans (le_of_eq (sum_congr rfl fun z _ => ?_)) h
  rw [neg_dotProduct]
  rcases le_total 0 (w ⬝ᵥ z) with hz | hz
  · rw [max_eq_right hz, max_eq_left (neg_nonpos.mpr hz), zero_pow (by decide), add_zero]
  · rw [max_eq_left hz, max_eq_right (neg_nonneg.mpr hz), neg_sq, zero_pow (by decide), zero_add]

end Projections

abbrev Rows := Matrix (Fin 12) (Fin 16) ℤ
abbrev Square := Matrix (Fin 16) (Fin 16) ℤ

variable (F : Rows)

/-- Row zero is the constant row, so it is excluded from the count. -/
def zerosAt (z : Tail) : ℕ :=
  ((univ.erase (0 : Fin 12)).filter fun i => F i ⬝ᵥ z = 0).card

def zeroDots (B : Finset Tail) : ℕ := ∑ z ∈ B, zerosAt F z

def residual : Square := (16 : ℤ) • (1 : Square) - Fᵀ * F

theorem residual_symm : (residual F)ᵀ = residual F := by
  simp only [residual, transpose_sub, transpose_smul, transpose_one,
    transpose_mul, transpose_transpose]

variable (signs : ∀ i, Signs (F i)) (first : F 0 = 1)
    (rows : F * Fᵀ = (16 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ))

include rows in
theorem residual_sq : residual F * residual F = (16 : ℤ) • residual F := by
  have zero : F * residual F = 0 := by
    rw [residual, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
      ← Matrix.mul_assoc, rows, Matrix.smul_mul, Matrix.one_mul, sub_self]
  unfold residual at *
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc, zero,
    Matrix.mul_zero, sub_zero]

include signs in
theorem residual_diag (i : Fin 16) : residual F i i = 4 := by
  have sq (r : Fin 12) : F r i * F r i = 1 := by
    rcases signs r i with h | h <;> rw [h] <;> decide
  rw [residual, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq]
  norm_num [Matrix.mul_apply, sq]

include signs rows in
theorem residual_row_sq (i : Fin 16) :
    residual F i ⬝ᵥ residual F i = 64 := by
  change (residual F * (residual F)ᵀ) i i = _
  rw [residual_symm, residual_sq F rows, Matrix.smul_apply, smul_eq_mul, residual_diag F signs]
  decide

include first rows in
theorem row_balanced {r : Fin 12} (hr : r ≠ 0) : ∑ j, F r j = 0 := by
  have h : F r ⬝ᵥ F 0 = 0 := by
    change (F * Fᵀ) r 0 = 0
    rw [rows, Matrix.smul_apply, Matrix.one_apply_ne hr, smul_zero]
  rwa [first, dotProduct_one] at h

include signs first rows

/-- The constant dot vanishes. Among the other eleven rows, each nonzero
dot contributes exactly sixteen to the squared norm of Fz. -/
theorem selected_sq {z : Tail} (hz : Signs z) (bz : ∑ j, z j = 0)
    (small : ∀ i : Fin 12, i ≠ 0 → |F i ⬝ᵥ z| ≤ 4) :
    (F *ᵥ z) ⬝ᵥ (F *ᵥ z) = 176 - 16 * (zerosAt F z : ℤ) := by
  have term (i : Fin 12) (hi : i ∈ univ.erase (0 : Fin 12)) :
      (F i ⬝ᵥ z) ^ 2 = 16 - if F i ⬝ᵥ z = 0 then 16 else 0 := by
    have ne := (mem_erase.mp hi).1
    have hd := four_dvd_dot (signs i) hz (row_balanced F first rows ne) bz
    have bound := abs_le.mp (small i ne)
    have h : F i ⬝ᵥ z = -4 ∨ F i ⬝ᵥ z = 0 ∨ F i ⬝ᵥ z = 4 := by omega
    rcases h with e | e | e <;> rw [e] <;> decide
  change ∑ i, (F i ⬝ᵥ z) * (F i ⬝ᵥ z) = _
  simp only [← pow_two]
  rw [← sum_erase_add _ _ (mem_univ (0 : Fin 12)), first, one_dotProduct, bz,
    sum_congr rfl term, sum_sub_distrib, ← sum_filter, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  unfold zerosAt
  norm_num
  omega

/-- Since RᵀR = 16R, ‖Rz‖² is 16 times the difference
16‖z‖² − ‖Fz‖². -/
theorem residual_energy {z : Tail} (hz : Signs z) (bz : ∑ j, z j = 0)
    (small : ∀ i : Fin 12, i ≠ 0 → |F i ⬝ᵥ z| ≤ 4) :
    ∑ i, (residual F i ⬝ᵥ z) ^ 2 = 256 * (5 + (zerosAt F z : ℤ)) := by
  simp only [pow_two]
  change (residual F *ᵥ z) ⬝ᵥ (residual F *ᵥ z) = _
  rw [← dotProduct_transpose_mulVec (residual F) z, mulVec_mulVec,
    residual_symm, residual_sq F rows, smul_mulVec, dotProduct_smul, smul_eq_mul,
    residual, sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, hz.self_dot,
    dotProduct_transpose_mulVec, selected_sq F signs first rows hz bz small]
  omega

variable (B : Finset Tail) (tails : ∀ z ∈ B, Signs z)
    (balanced : ∀ z ∈ B, ∑ j, z j = 0)
    (pair : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x ⬝ᵥ y ≤ 0)
    (small : ∀ z ∈ B, ∀ i : Fin 12, i ≠ 0 → |F i ⬝ᵥ z| ≤ 4)

include tails balanced small in
theorem total_energy :
    ∑ z ∈ B, ∑ i, (residual F i ⬝ᵥ z) ^ 2 =
      256 * (5 * (B.card : ℤ) + (zeroDots F B : ℤ)) := by
  rw [sum_congr rfl (fun z hz => residual_energy F signs first rows
    (tails z hz) (balanced z hz) (small z hz)), ← Finset.mul_sum, sum_add_distrib,
    sum_const, nsmul_eq_mul, mul_comm _ (5 : ℤ), zeroDots, Nat.cast_sum]

include tails balanced pair small

/-- Eleven representative rows and the constant row suffice. Each of
the sixteen residual rows contributes at most 32 × 64. -/
theorem opposite_zero_dots : 5 * B.card + zeroDots F B ≤ 128 := by
  have cap : ∑ i, ∑ z ∈ B, (residual F i ⬝ᵥ z) ^ 2 ≤ 32768 := by
    calc
      _ ≤ ∑ _ : Fin 16, (32 : ℤ) * 64 := by
        refine sum_le_sum fun i _ => ?_
        have h := sum_sq_le tails pair (residual F i)
        rwa [residual_row_sq F signs rows i] at h
      _ = _ := by norm_num
  rw [sum_comm, total_energy F signs first rows B tails balanced small] at cap
  omega

/-- At the maximum allowed cardinality there are at most three zero dots. -/
theorem opposite_le_25 : B.card ≤ 25 ∧ (B.card = 25 → zeroDots F B ≤ 3) := by
  have h := opposite_zero_dots F signs first rows B tails balanced pair small
  omega

end AutoMath.Cwc1889Eleven
