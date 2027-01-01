import AutoMath.Cwc1889Completion
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring

/-! Weighted bound for the opposite tails and extras with twelve paired rows.
An extra occupies a signed completion row at level 14, ruling out every
level-eight opposite hit on that direction. -/

namespace AutoMath.Cwc1889Extras

open Finset Matrix Cwc1889Opposite Cwc1889Completion

set_option autoImplicit false

private theorem neg_signs {x : Tail} (hx : Signs x) : Signs (-x) := by
  intro j
  rw [Pi.neg_apply]
  rcases hx j with e | e <;> rw [e] <;> decide

/-- The triangle inequality for Hamming distance, in dot products. -/
theorem dot_lower {w x y : Tail} (hw : Signs w) (hx : Signs x) (hy : Signs y) :
    w ⬝ᵥ x + w ⬝ᵥ y - 16 ≤ x ⬝ᵥ y := by
  have point (j : Fin 16) : w j * x j + w j * y j - 1 ≤ x j * y j := by
    rcases hw j with a | a <;> rcases hx j with b | b <;> rcases hy j with c | c <;>
      rw [a, b, c] <;> decide
  simpa [dotProduct, sum_sub_distrib, sum_add_distrib] using
    sum_le_sum (s := univ) (fun j _ => point j)

/-- Each row exhausts the full sum of squares in its own coordinate. -/
theorem rows_orthogonal (F : Frame) {i j : Fin 16} (ne : i ≠ j) :
    F.H i ⬝ᵥ F.H j = 0 := by
  have h := F.sum_sq_dots (F.signs j)
  rw [← sum_erase_add _ _ (mem_univ j), (F.signs j).self_dot] at h
  have zero : ∑ k ∈ univ.erase j, (F.H k ⬝ᵥ F.H j) ^ 2 = 0 :=
    add_right_cancel (h.trans (show (256 : ℤ) = 0 + 16 ^ 2 by decide))
  exact (sum_sq_eq_zero_iff _ _).mp zero i (mem_erase.mpr ⟨ne, mem_univ i⟩)

private theorem orient {x : Tail} (hx : Signs x) (z : Tail) :
    ∃ u : Tail, Signs u ∧ u ⬝ᵥ z = |x ⬝ᵥ z| ∧ (u = x ∨ u = -x) := by
  rcases le_total 0 (x ⬝ᵥ z) with h | h
  · exact ⟨x, hx, (abs_of_nonneg h).symm, Or.inl rfl⟩
  · exact ⟨-x, neg_signs hx, by rw [neg_dotProduct, abs_of_nonpos h], Or.inr rfl⟩

/-- Orient both rows toward z. They agree at exactly eight positions,
and each agreement contributes at most two to the sum of dots. -/
theorem abs_add_abs_le (F : Frame) {i j : Fin 16} (ne : i ≠ j)
    {z : Tail} (hz : Signs z) :
    |F.H i ⬝ᵥ z| + |F.H j ⬝ᵥ z| ≤ 16 := by
  obtain ⟨u, hu, du, su⟩ := orient (F.signs i) z
  obtain ⟨v, hv, dv, sv⟩ := orient (F.signs j) z
  have orth : u ⬝ᵥ v = 0 := by
    rcases su with a | a <;> rcases sv with b | b <;>
      simp only [a, b, neg_dotProduct, dotProduct_neg, rows_orthogonal F ne, neg_zero]
  have h := dot_lower hz hu hv
  rw [orth, dotProduct_comm z u, dotProduct_comm z v, du, dv] at h
  omega

private theorem energy_le (F : Frame) (S : Finset (Fin 16)) (z : Tail) (a : ℤ)
    (small : ∀ i ∈ S, |F.H i ⬝ᵥ z| ≤ a) :
    ∑ i ∈ S, (F.H i ⬝ᵥ z) ^ 2 ≤ (S.card : ℤ) * a ^ 2 := by
  rw [← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun i hi => sq_le_sq.mpr ((small i hi).trans (le_abs_self a))

/-- If one absolute dot a reaches 8, the other two are at most 16 - a. -/
private theorem three_squares {a : ℤ} (lo : 8 ≤ a) (hi : a ≤ 13) :
    a ^ 2 + 2 * (16 - a) ^ 2 ≤ 192 := by
  calc
    _ = 192 + (a - 8) * (3 * a - 40) := by ring
    _ ≤ 192 := add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega))

/-- An extra has at least 204 units of energy on the three remaining rows.
A maximum absolute dot of at most 13 would allow at most 192. -/
theorem extra_signed_hit (F : Frame) (Q : Finset (Fin 16)) (size : Q.card = 13)
    {z : Tail} (hz : Signs z) (small : ∀ i ∈ Q, |F.H i ⬝ᵥ z| ≤ 2) :
    ∃ i ∈ univ \ Q, 14 ≤ F.H i ⬝ᵥ z ∨ 14 ≤ (-F.H i) ⬝ᵥ z := by
  let R := univ \ Q
  have three : R.card = 3 := by
    dsimp only [R]
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, size]
  have floor : 204 ≤ ∑ i ∈ R, (F.H i ⬝ᵥ z) ^ 2 := by
    have total := F.sum_sq_dots hz
    rw [← sum_sdiff (subset_univ Q)] at total
    have upper := energy_le F Q z 2 small
    rw [size] at upper
    dsimp only [R]
    norm_num at upper
    omega
  by_contra miss
  have top (i) (hi : i ∈ R) : |F.H i ⬝ᵥ z| ≤ 13 := by
    have h : ¬(14 ≤ F.H i ⬝ᵥ z ∨ 14 ≤ (-F.H i) ⬝ᵥ z) := fun hit => miss ⟨i, hi, hit⟩
    rw [neg_dotProduct] at h
    rw [abs_le]
    omega
  by_cases high : ∃ i ∈ R, 8 ≤ |F.H i ⬝ᵥ z|
  · obtain ⟨i, hi, lo⟩ := high
    have bound := energy_le F (R.erase i) z (16 - |F.H i ⬝ᵥ z|) (by
      intro j hj
      exact le_sub_iff_add_le.mpr (abs_add_abs_le F (mem_erase.mp hj).1 hz))
    rw [card_erase_of_mem hi, three] at bound
    rw [← sum_erase_add _ _ hi, ← sq_abs (F.H i ⬝ᵥ z)] at floor
    have upper := three_squares lo (top i hi)
    norm_num at bound
    omega
  · have bound := energy_le F R z 8 (fun i hi =>
      le_of_not_ge fun h => high ⟨i, hi, h⟩)
    rw [three] at bound
    norm_num at bound
    omega

private def hits (S : Finset Tail) (k : ℤ) (w : Tail) : Finset Tail :=
  S.filter fun z => k ≤ w ⬝ᵥ z

/-- A direction hit by an extra admits just that extra and no opposite hits.
Without an extra there are at most four opposite hits. -/
private theorem weighted_hits {B E : Finset Tail} (tails : ∀ z ∈ B, Signs z)
    (pair : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x ⬝ᵥ y ≤ 0)
    (extras : ∀ z ∈ E, Signs z)
    (epair : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → x ⬝ᵥ y ≤ 4)
    (cross : ∀ x ∈ E, ∀ y ∈ B, x ⬝ᵥ y ≤ 4)
    {w : Tail} (hw : Signs w) :
    (hits B 8 w).card + 4 * (hits E 14 w).card ≤ 4 := by
  by_cases empty : hits E 14 w = ∅
  · rw [empty, card_empty, mul_zero, add_zero]
    exact hits_le_four tails pair hw.self_dot
  obtain ⟨x, hx⟩ := ne_empty_iff_nonempty.mp empty
  obtain ⟨xm, xh⟩ := mem_filter.mp hx
  have conflict {y : Tail} (hy : Signs y) (hit : 8 ≤ w ⬝ᵥ y) : 4 < x ⬝ᵥ y := by
    have lower := dot_lower hw (extras x xm) hy
    omega
  have blocked : hits B 8 w = ∅ := by
    refine eq_empty_of_forall_notMem fun y hy => ?_
    obtain ⟨ym, yh⟩ := mem_filter.mp hy
    exact (conflict (tails y ym) yh).not_ge (cross x xm y ym)
  have alone : hits E 14 w ⊆ {x} := by
    intro y hy
    obtain ⟨ym, yh⟩ := mem_filter.mp hy
    rw [mem_singleton]
    by_contra ne
    exact (conflict (extras y ym) (by omega)).not_ge (epair x xm y ym (Ne.symm ne))
  have one := card_le_card alone
  rw [card_singleton] at one
  rw [blocked, card_empty]
  omega

private def direction (F : Frame) (d : Fin 16 × Bool) : Tail :=
  if d.2 then F.H d.1 else -F.H d.1

/-- Summing hit counts over both signs covers S, even with multiple hits. -/
private theorem count_hits (F : Frame) (R : Finset (Fin 16)) (S : Finset Tail) (k : ℤ)
    (hit : ∀ z ∈ S, ∃ i ∈ R, k ≤ F.H i ⬝ᵥ z ∨ k ≤ (-F.H i) ⬝ᵥ z) :
    S.card ≤ ∑ d ∈ R ×ˢ (univ : Finset Bool), (hits S k (direction F d)).card := by
  classical
  have cover : S ⊆ (R ×ˢ (univ : Finset Bool)).biUnion (fun d => hits S k (direction F d)) := by
    intro z hz
    obtain ⟨i, hi, h | h⟩ := hit z hz
    · exact mem_biUnion.mpr ⟨(i, true), mem_product.mpr ⟨hi, mem_univ _⟩,
        mem_filter.mpr ⟨hz, h⟩⟩
    · exact mem_biUnion.mpr ⟨(i, false), mem_product.mpr ⟨hi, mem_univ _⟩,
        mem_filter.mpr ⟨hz, h⟩⟩
  exact (card_le_card cover).trans card_biUnion_le

/-- Twelve paired rows and the constant suffice. Extras must have small
absolute dot against all thirteen rows, including the constant. -/
theorem weighted_le_24_of_rows (A : Rows) (signs : ∀ r, Signs (A r)) (first : A 0 = 1)
    (rows : A * Aᵀ = (16 : ℤ) • (1 : Matrix (Fin 13) (Fin 13) ℤ))
    (B : Finset Tail) (tails : ∀ z ∈ B, Signs z)
    (balanced : ∀ z ∈ B, ∑ j, z j = 0)
    (pair : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x ⬝ᵥ y ≤ 0)
    (small : ∀ z ∈ B, ∀ r : Fin 13, r ≠ 0 → |A r ⬝ᵥ z| ≤ 4)
    (E : Finset Tail) (extras : ∀ z ∈ E, Signs z)
    (esmall : ∀ z ∈ E, ∀ r : Fin 13, |A r ⬝ᵥ z| ≤ 2)
    (epair : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → x ⬝ᵥ y ≤ 4)
    (cross : ∀ x ∈ E, ∀ y ∈ B, x ⬝ᵥ y ≤ 4) :
    B.card + 4 * E.card ≤ 24 := by
  obtain ⟨F, h0, keep⟩ := complete A signs first rows
  let Q := univ.image (Fin.castAdd 3 : Fin 13 → Fin 16)
  let R := univ \ Q
  have size : Q.card = 13 := by
    dsimp only [Q]
    rw [card_image_of_injective _ (Fin.castAdd_injective _ _), card_univ, Fintype.card_fin]
  have six : (R ×ˢ (univ : Finset Bool)).card = 6 := by
    dsimp only [R]
    rw [card_product, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      size, card_univ, Fintype.card_bool]
  have b := count_hits F R B 8 (by
    intro z hz
    have hit := F.signed_hit (Q.erase F.ones) (tails z hz) (balanced z hz) (by
      intro i hi
      obtain ⟨ne, hq⟩ := mem_erase.mp hi
      obtain ⟨r, _, rfl⟩ := mem_image.mp hq
      rw [keep]
      apply small z hz r
      rintro rfl
      exact ne h0.symm)
    have mem : F.ones ∈ Q := by rw [h0]; exact mem_image_of_mem _ (mem_univ _)
    rwa [insert_erase mem] at hit)
  have e := count_hits F R E 14 (by
    intro z hz
    apply extra_signed_hit F Q size (extras z hz)
    intro i hi
    obtain ⟨r, _, rfl⟩ := mem_image.mp hi
    rw [keep]
    exact esmall z hz r)
  refine (Nat.add_le_add b (Nat.mul_le_mul_left 4 e)).trans ?_
  rw [Finset.mul_sum, ← sum_add_distrib]
  calc
    _ ≤ ∑ _d ∈ R ×ˢ (univ : Finset Bool), 4 := by
      refine sum_le_sum fun d _ => weighted_hits tails pair extras epair cross ?_
      unfold direction
      split
      · exact F.signs _
      · exact neg_signs (F.signs _)
    _ = 24 := by rw [sum_const, six]; rfl

end AutoMath.Cwc1889Extras
