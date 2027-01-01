import AutoMath.Cwc1889Opposite
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin

/-! Complete thirteen orthogonal sign rows of length sixteen over the integers.
The three appended rows realize the residual Gram matrix via the four sign
triples of product one. This supplies the frame for the opposite section. -/

namespace AutoMath.Cwc1889Completion

open Finset Matrix Cwc1889Opposite

set_option autoImplicit false

abbrev Rows := Matrix (Fin 13) (Fin 16) ℤ
abbrev Square := Matrix (Fin 16) (Fin 16) ℤ

/-- The product of signs records the parity of the minus signs. Modulo four,
the sum is the number of terms minus one plus that product. -/
private theorem sign_parity (f : Fin 13 → ℤ) (hf : ∀ r, f r = 1 ∨ f r = -1)
    (s : Finset (Fin 13)) :
    ((∏ r ∈ s, f r) = 1 ∨ (∏ r ∈ s, f r) = -1) ∧
    4 ∣ (∑ r ∈ s, f r) - (s.card : ℤ) + 1 - ∏ r ∈ s, f r := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert r s h ih =>
    rw [prod_insert h, sum_insert h, card_insert_of_notMem h, Nat.cast_add, Nat.cast_one]
    obtain ⟨hp, hd⟩ := ih
    rcases hf r with e | e <;> rcases hp with p | p <;>
      rw [p] at hd <;> rw [e, p] <;> norm_num <;> omega

/-- An orthogonal set of rows. Normalization is only needed at the end. -/
structure Core where
  A : Rows
  signs : ∀ r, Signs (A r)
  rows : A * Aᵀ = (16 : ℤ) • (1 : Matrix (Fin 13) (Fin 13) ℤ)

namespace Core

variable (C : Core)

def d (j : Fin 16) : ℤ := ∏ r, C.A r j

def residual : Square := (16 : ℤ) • (1 : Square) - C.Aᵀ * C.A

def K : Square := diagonal C.d * C.residual * diagonal C.d

theorem d_sign (j : Fin 16) : C.d j = 1 ∨ C.d j = -1 :=
  (sign_parity (fun r => C.A r j) (fun r => C.signs r j) univ).1

theorem d_sq (j : Fin 16) : C.d j * C.d j = 1 := by
  rcases C.d_sign j with h | h <;> rw [h] <;> decide

theorem diagonal_sq : diagonal C.d * diagonal C.d = 1 := by
  rw [diagonal_mul_diagonal]
  simp only [C.d_sq]
  rfl

theorem K_apply (i j : Fin 16) : C.K i j = C.d i * C.d j * C.residual i j := by
  rw [K, mul_diagonal, diagonal_mul, mul_right_comm]

theorem K_symm : C.Kᵀ = C.K := by
  simp only [K, residual, transpose_mul, diagonal_transpose, transpose_sub, transpose_smul,
    transpose_one, transpose_transpose, Matrix.mul_assoc]

theorem K_sq : C.K * C.K = (16 : ℤ) • C.K := by
  have zero : C.A * C.residual = 0 := by
    rw [residual, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
      ← Matrix.mul_assoc, C.rows, Matrix.smul_mul, Matrix.one_mul, sub_self]
  have rr : C.residual * C.residual = (16 : ℤ) • C.residual := by
    unfold residual at *
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc, zero,
      Matrix.mul_zero, sub_zero]
  rw [K, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal C.d),
    ← Matrix.mul_assoc (diagonal C.d), C.diagonal_sq, Matrix.one_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc (diagonal C.d) C.residual C.residual, rr, Matrix.mul_smul,
    Matrix.smul_mul]

theorem K_diag (i : Fin 16) : C.K i i = 3 := by
  have sq (r : Fin 13) : C.A r i * C.A r i = 1 := by
    rcases C.signs r i with h | h <;> rw [h] <;> decide
  rw [C.K_apply, C.d_sq, one_mul, residual, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply_eq]
  norm_num [Matrix.mul_apply, sq]

theorem K_mod (i j : Fin 16) : 4 ∣ C.K i j + 1 := by
  by_cases hij : i = j
  · subst j
    rw [C.K_diag]
    decide
  have signs (r : Fin 13) : C.A r i * C.A r j = 1 ∨ C.A r i * C.A r j = -1 := by
    rcases C.signs r i with h | h <;> rcases C.signs r j with g | g <;> rw [h, g] <;> decide
  obtain ⟨hp, hd⟩ := sign_parity _ signs univ
  rw [prod_mul_distrib] at hp hd
  rw [C.K_apply, residual, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij,
    smul_zero, zero_sub, Matrix.mul_apply]
  simp only [d, transpose_apply]
  rw [card_univ, Fintype.card_fin] at hd
  rcases hp with h | h <;> rw [h] at hd ⊢ <;> norm_num <;> omega

def column (i : Fin 16) : Tail := C.Kᵀ i

theorem column_dot (i j : Fin 16) :
    C.column i ⬝ᵥ C.column j = 16 * C.K i j := by
  change (C.Kᵀ * C.K) i j = _
  rw [C.K_symm, C.K_sq, Matrix.smul_apply, smul_eq_mul]

theorem column_sq (i : Fin 16) : C.column i ⬝ᵥ C.column i = 48 := by
  rw [C.column_dot, C.K_diag]
  decide

/-- Cauchy bounds the entries by three. Parity then leaves just two values. -/
theorem entries (i j : Fin 16) : C.K i j = 3 ∨ C.K i j = -1 := by
  have cs : (C.column i ⬝ᵥ C.column j) ^ 2 ≤
      (C.column i ⬝ᵥ C.column i) * (C.column j ⬝ᵥ C.column j) := by
    simpa only [dotProduct, pow_two] using sum_mul_sq_le_sq_mul_sq univ (C.column i) (C.column j)
  rw [C.column_sq, C.column_sq, C.column_dot, ← pow_two, sq_le_sq,
    abs_of_pos (by decide : (0 : ℤ) < 48), abs_le] at cs
  have hd := C.K_mod i j
  omega

theorem three_iff (i j : Fin 16) : C.K i j = 3 ↔ C.column i = C.column j := by
  constructor
  · intro h
    have zero : (C.column i - C.column j) ⬝ᵥ (C.column i - C.column j) = 0 := by
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, C.column_sq, C.column_sq,
        dotProduct_comm (C.column j) (C.column i), C.column_dot, h]
      decide
    rw [dotProduct] at zero
    simp only [← pow_two] at zero
    funext r
    exact sub_eq_zero.mp ((sum_sq_eq_zero_iff _ _).mp zero r (mem_univ r))
  · intro h
    have eq := C.column_dot i j
    rw [h, C.column_sq] at eq
    omega

/-- Each column contributes one per position and an extra eight for each
copy of itself. Its squared norm is 48 = 16 + 8 × 4. -/
theorem class_size (i : Fin 16) :
    (univ.filter fun j => C.column j = C.column i).card = 4 := by
  have h : (48 : ℤ) = ∑ j, (1 + if C.column j = C.column i then (8 : ℤ) else 0) := by
    rw [← C.column_sq i, dotProduct]
    refine sum_congr rfl fun j _ => ?_
    change C.K j i * C.K j i = _
    simp only [← C.three_iff]
    rcases C.entries j i with e | e <;> rw [e] <;> decide
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, nsmul_eq_mul] at h
  omega

theorem class_count : (univ.image C.column).card = 4 := by
  have h : (univ : Finset (Fin 16)).card = ∑ _ ∈ univ.image C.column, 4 := by
    rw [card_eq_sum_card_image C.column univ]
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact C.class_size i
  rw [card_univ, Fintype.card_fin, sum_const, smul_eq_mul] at h
  omega

/-- Number the four distinct columns. -/
theorem labeling : ∃ label : Fin 16 → Fin 4, ∀ i j,
    C.K i j = if label i = label j then 3 else -1 := by
  let e : ↥(univ.image C.column) ≃ Fin 4 :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, C.class_count])
  refine ⟨fun i => e ⟨C.column i, mem_image_of_mem _ (mem_univ i)⟩, fun i j => ?_⟩
  simp only [e.injective.eq_iff, Subtype.mk.injEq, ← C.three_iff]
  rcases C.entries i j with h | h <;> rw [h] <;> decide

end Core

/-- The all-plus triple and the three triples with a single plus. -/
def triple (a : Fin 4) (r : Fin 3) : ℤ := if a = 0 ∨ a = r.succ then 1 else -1

theorem triple_sign : ∀ a r, triple a r = 1 ∨ triple a r = -1 := by decide

theorem triple_prod : ∀ a, ∏ r, triple a r = 1 := by
  simp only [Fin.prod_univ_three]
  decide

theorem triple_dot : ∀ a b, triple a ⬝ᵥ triple b = if a = b then 3 else -1 := by
  simp only [dotProduct, Fin.sum_univ_three]
  decide

/-- Realize K with sign triples, then undo the orientation of the columns. -/
theorem Core.missing_rows (C : Core) :
    ∃ W : Matrix (Fin 3) (Fin 16) ℤ, (∀ r, Signs (W r)) ∧ Wᵀ * W = C.residual := by
  obtain ⟨label, hlabel⟩ := C.labeling
  let T : Matrix (Fin 3) (Fin 16) ℤ := Matrix.of fun r j => triple (label j) r
  have gram : Tᵀ * T = C.K := by
    ext i j
    rw [hlabel]
    exact triple_dot (label i) (label j)
  refine ⟨T * diagonal C.d, ?_, ?_⟩
  · intro r j
    rw [mul_diagonal]
    have ht : T r j = 1 ∨ T r j = -1 := triple_sign (label j) r
    rcases ht with h | h <;> rcases C.d_sign j with g | g <;> rw [h, g] <;> decide
  · rw [transpose_mul, diagonal_transpose, ← Matrix.mul_assoc, Matrix.mul_assoc _ Tᵀ T,
      gram, Core.K, ← Matrix.mul_assoc, ← Matrix.mul_assoc, C.diagonal_sq,
      Matrix.one_mul, Matrix.mul_assoc, C.diagonal_sq, Matrix.mul_one]

/-- Complete A in order, with the original first row still designated. -/
theorem complete (A : Rows) (signs : ∀ r, Signs (A r)) (first : A 0 = 1)
    (rows : A * Aᵀ = (16 : ℤ) • (1 : Matrix (Fin 13) (Fin 13) ℤ)) :
    ∃ F : Frame, F.ones = Fin.castAdd 3 (0 : Fin 13) ∧
      ∀ r : Fin 13, F.H (Fin.castAdd 3 r) = A r := by
  obtain ⟨W, hw, gram⟩ := Core.missing_rows ⟨A, signs, rows⟩
  let H : Square := Matrix.of (Fin.append A W)
  have keep (r : Fin 13) : H (Fin.castAdd 3 r) = A r := Fin.append_left A W r
  have added (r : Fin 3) : H (Fin.natAdd 13 r) = W r := Fin.append_right A W r
  have allSigns (i : Fin 16) : Signs (H i) := by
    cases i using Fin.addCases (m := 13) (n := 3) with
    | left r => rw [keep]; exact signs r
    | right r => rw [added]; exact hw r
  have columns : Hᵀ * H = (16 : ℤ) • (1 : Square) := by
    calc
      _ = Aᵀ * A + Wᵀ * W := by
        ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_add (a := 13) (b := 3)]
        simp only [transpose_apply, keep, added, Matrix.add_apply, Matrix.mul_apply]
      _ = _ := by
        change Wᵀ * W = (16 : ℤ) • (1 : Square) - Aᵀ * A at gram
        rw [gram, add_sub_cancel]
  exact ⟨⟨H, allSigns, Fin.castAdd 3 0, (keep 0).trans first, columns⟩, rfl, keep⟩

/-- The twelve nonconstant rows alone suffice for the opposite 01 bound.
No choice of completing rows is required in the hypotheses. -/
theorem opposite_le_24_of_rows (A : Rows) (signs : ∀ r, Signs (A r)) (first : A 0 = 1)
    (rows : A * Aᵀ = (16 : ℤ) • (1 : Matrix (Fin 13) (Fin 13) ℤ))
    (B : Finset Tail) (tails : ∀ z ∈ B, Signs z)
    (balanced : ∀ z ∈ B, ∑ j, z j = 0)
    (pair : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x ⬝ᵥ y ≤ 0)
    (small : ∀ z ∈ B, ∀ r : Fin 13, r ≠ 0 → |A r ⬝ᵥ z| ≤ 4) :
    B.card ≤ 24 := by
  obtain ⟨F, h0, keep⟩ := complete A signs first rows
  let P : Finset (Fin 16) := (univ.erase (0 : Fin 13)).image (Fin.castAdd 3)
  have inj : Function.Injective (Fin.castAdd 3 : Fin 13 → Fin 16) := Fin.castAdd_injective _ _
  have size : P.card = 12 := by
    dsimp only [P]
    rw [card_image_of_injective _ inj, card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin]
  have hn : F.ones ∉ P := by
    rw [h0]
    intro h
    obtain ⟨r, hr, e⟩ := mem_image.mp h
    exact (mem_erase.mp hr).1 (inj e)
  apply opposite_le_24 F P size hn B tails balanced pair
  intro z hz i hi
  obtain ⟨r, hr, rfl⟩ := mem_image.mp hi
  rw [keep]
  exact small z hz r (mem_erase.mp hr).1

end AutoMath.Cwc1889Completion
