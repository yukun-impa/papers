import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-! The opposite 01 section when twelve pair rows belong to a supplied
order-16 Hadamard matrix. All dot products are over the integers. -/

namespace AutoMath.Cwc1889Opposite

open Finset Matrix

set_option autoImplicit false

abbrev Tail := Fin 16 → ℤ

def Signs (x : Tail) : Prop := ∀ j, x j = 1 ∨ x j = -1

/-- A supplied Hadamard matrix with a designated all-ones row. -/
structure Frame where
  H : Matrix (Fin 16) (Fin 16) ℤ
  signs : ∀ i, Signs (H i)
  ones : Fin 16
  normalized : H ones = 1
  columns : Hᵀ * H = (16 : ℤ) • (1 : Matrix (Fin 16) (Fin 16) ℤ)

theorem Signs.self_dot {x : Tail} (hx : Signs x) : x ⬝ᵥ x = 16 := by
  have h : ∀ j, x j * x j = 1 := by
    intro j
    rcases hx j with e | e <;> rw [e] <;> decide
  simp [dotProduct, h]

/-- For balanced signs, summing (xⱼ + 1)(yⱼ + 1) gives the dot product
plus 16, and each such term is either zero or four. -/
theorem four_dvd_dot {x y : Tail} (hx : Signs x) (hy : Signs y)
    (bx : ∑ j, x j = 0) (by' : ∑ j, y j = 0) : 4 ∣ x ⬝ᵥ y := by
  have h : (4 : ℤ) ∣ ∑ j, (x j * y j + x j + y j + 1) := by
    refine dvd_sum fun j _ => ?_
    rcases hx j with e | e <;> rcases hy j with f | f <;> rw [e, f] <;> decide
  simp only [sum_add_distrib, bx, by', add_zero] at h
  rw [show (∑ _ : Fin 16, (1 : ℤ)) = 16 by simp] at h
  unfold dotProduct
  omega

/-- Expand ‖Hz‖² as zᵀ(HᵀH)z. -/
theorem Frame.sum_sq_dots (F : Frame) {z : Tail} (hz : Signs z) :
    ∑ i, (F.H i ⬝ᵥ z) ^ 2 = 256 := by
  simp only [pow_two]
  change (F.H *ᵥ z) ⬝ᵥ (F.H *ᵥ z) = 256
  rw [← dotProduct_transpose_mulVec F.H z, mulVec_mulVec, F.columns,
    smul_mulVec, one_mulVec, dotProduct_smul, hz.self_dot]
  norm_num

/-- The constant row accounts for all the energy of its own projections. -/
theorem Frame.balanced (F : Frame) {i : Fin 16} (hi : i ≠ F.ones) :
    ∑ j, F.H i j = 0 := by
  have h := F.sum_sq_dots (F.signs F.ones)
  rw [← sum_erase_add _ _ (mem_univ F.ones), (F.signs F.ones).self_dot] at h
  have hz : ∑ k ∈ univ.erase F.ones, (F.H k ⬝ᵥ F.H F.ones) ^ 2 = 0 :=
    add_right_cancel (h.trans (show (256 : ℤ) = 0 + 16 ^ 2 by decide))
  have e := (sum_sq_eq_zero_iff _ _).mp hz i (mem_erase.mpr ⟨hi, mem_univ i⟩)
  rwa [F.normalized, dotProduct_one] at e

/-- Without a hit, every nonconstant row would contribute at most 16,
leaving only 240 of the required 256. -/
theorem Frame.signed_hit (F : Frame) (P : Finset (Fin 16)) {z : Tail}
    (hz : Signs z) (bz : ∑ j, z j = 0) (small : ∀ i ∈ P, |F.H i ⬝ᵥ z| ≤ 4) :
    ∃ i ∈ univ \ insert F.ones P, 8 ≤ F.H i ⬝ᵥ z ∨ 8 ≤ (-F.H i) ⬝ᵥ z := by
  by_contra miss
  have bound : ∀ i ∈ univ.erase F.ones, |F.H i ⬝ᵥ z| ≤ 4 := by
    intro i hi
    by_cases hp : i ∈ P
    · exact small i hp
    have ne := (mem_erase.mp hi).1
    have rem : i ∈ univ \ insert F.ones P := by simp [ne, hp]
    have h : ¬(8 ≤ F.H i ⬝ᵥ z ∨ 8 ≤ (-F.H i) ⬝ᵥ z) := fun hit => miss ⟨i, rem, hit⟩
    rw [neg_dotProduct] at h
    have hd := four_dvd_dot (F.signs i) hz (F.balanced ne) bz
    rw [abs_le]
    omega
  have total := F.sum_sq_dots hz
  have hzero : F.H F.ones ⬝ᵥ z = 0 := by rw [F.normalized, one_dotProduct, bz]
  rw [← sum_erase_add _ _ (mem_univ F.ones), hzero] at total
  have upper := sum_le_card_nsmul (univ.erase F.ones) (fun i => (F.H i ⬝ᵥ z) ^ 2)
    (4 ^ 2) fun i hi => sq_le_sq.mpr ((bound i hi).trans (le_abs_self 4))
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at upper
  norm_num at total upper
  omega

/-- Five tails hitting one direction give a sum of squared length at most
80 and dot at least 40 with a vector of squared length 16. -/
theorem hits_le_four {B : Finset Tail} (signs : ∀ x ∈ B, Signs x)
    (pair : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x ⬝ᵥ y ≤ 0)
    {w : Tail} (hw : w ⬝ᵥ w = 16) :
    (B.filter fun z => 8 ≤ w ⬝ᵥ z).card ≤ 4 := by
  by_contra many
  obtain ⟨S, hS, size⟩ := exists_subset_card_eq
    (s := B.filter fun z => 8 ≤ w ⬝ᵥ z) (n := 5) (by omega)
  have sub : S ⊆ B := hS.trans (filter_subset _ _)
  let v : Tail := ∑ z ∈ S, z
  have length : v ⬝ᵥ v ≤ 80 := by
    dsimp only [v]
    rw [sum_dotProduct]
    calc
      _ ≤ ∑ _ ∈ S, (16 : ℤ) := by
        refine sum_le_sum fun x hx => ?_
        rw [dotProduct_sum, ← sum_erase_add _ _ hx, (signs x (sub hx)).self_dot]
        refine add_le_of_nonpos_left (sum_nonpos fun y hy => ?_)
        obtain ⟨ne, mem⟩ := mem_erase.mp hy
        exact pair x (sub hx) y (sub mem) ne.symm
      _ = 80 := by norm_num [size]
  have projection : 40 ≤ w ⬝ᵥ v := by
    dsimp only [v]
    rw [dotProduct_sum]
    calc
      (40 : ℤ) = ∑ _ ∈ S, (8 : ℤ) := by norm_num [size]
      _ ≤ _ := sum_le_sum fun z hz => (mem_filter.mp (hS hz)).2
  have cs : (w ⬝ᵥ v) ^ 2 ≤ (w ⬝ᵥ w) * (v ⬝ᵥ v) := by
    simpa only [dotProduct, pow_two] using sum_mul_sq_le_sq_mul_sq univ w v
  rw [hw] at cs
  have impossible : (40 : ℤ) ^ 2 ≤ 16 * 80 :=
    (pow_le_pow_left₀ (by decide) projection 2).trans
      (cs.trans (mul_le_mul_of_nonneg_left length (by decide)))
  norm_num at impossible

/-- For any twelve designated nonconstant rows P of the supplied frame,
the opposite section B has at most 24 balanced tails. -/
theorem opposite_le_24 (F : Frame) (P : Finset (Fin 16)) (hp : P.card = 12)
    (hn : F.ones ∉ P) (B : Finset Tail) (signs : ∀ z ∈ B, Signs z)
    (balanced : ∀ z ∈ B, ∑ j, z j = 0)
    (pair : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x ⬝ᵥ y ≤ 0)
    (small : ∀ z ∈ B, ∀ i ∈ P, |F.H i ⬝ᵥ z| ≤ 4) :
    B.card ≤ 24 := by
  classical
  let R := univ \ insert F.ones P
  have size : R.card = 3 := by
    dsimp only [R]
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_insert_of_notMem hn, hp]
  let hits := fun w : Tail => B.filter fun z => 8 ≤ w ⬝ᵥ z
  let both := fun i => hits (F.H i) ∪ hits (-F.H i)
  have cover : B ⊆ R.biUnion both := by
    intro z hz
    obtain ⟨i, hi, hit⟩ := F.signed_hit P (signs z hz) (balanced z hz) (small z hz)
    refine mem_biUnion.mpr ⟨i, hi, mem_union.mpr ?_⟩
    exact hit.imp (fun h => mem_filter.mpr ⟨hz, h⟩) (fun h => mem_filter.mpr ⟨hz, h⟩)
  have cap : ∀ i ∈ R, (both i).card ≤ 8 := by
    intro i _
    have hw := (F.signs i).self_dot
    have neg : (-F.H i) ⬝ᵥ (-F.H i) = 16 := by rw [neg_dotProduct_neg, hw]
    exact (card_union_le _ _).trans
      (Nat.add_le_add (hits_le_four signs pair hw) (hits_le_four signs pair neg))
  calc
    B.card ≤ (R.biUnion both).card := card_le_card cover
    _ ≤ R.card * 8 := card_biUnion_le_card_mul R both 8 cap
    _ = 24 := by rw [size]

end AutoMath.Cwc1889Opposite
