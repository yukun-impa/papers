import AutoMath.Cwc1889Eleven
import AutoMath.Cwc1889Completion
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! Hall's completion with four missing rows at order sixteen (see Verheiden,
1978 thesis, §3.3, pp. 24–26). Construct one more sign row over the integers,
then apply the three-row completion. -/

namespace AutoMath.Cwc1889ElevenCompletion

open Finset Matrix Cwc1889Opposite Cwc1889Eleven

set_option autoImplicit false

section Extension

variable (F : Rows) (signs : ∀ i, Signs (F i))
    (rows : F * Fᵀ = (16 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ))

include rows in
theorem residual_dot (i j : Fin 16) :
    residual F i ⬝ᵥ residual F j = 16 * residual F i j := by
  change (residual F * (residual F)ᵀ) i j = _
  rw [residual_symm, residual_sq F rows, Matrix.smul_apply, smul_eq_mul]

include rows in
theorem orthogonal (a : Fin 12) (i : Fin 16) : F a ⬝ᵥ residual F i = 0 := by
  have zero : F * residual F = 0 := by
    rw [residual, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
      ← Matrix.mul_assoc, rows, Matrix.smul_mul, Matrix.one_mul, sub_self]
  change (F * (residual F)ᵀ) a i = 0
  rw [residual_symm, zero, Matrix.zero_apply]

include signs in
/-- The two products of signs against column k multiply to the product
between i and j. Their sum minus that product is one modulo four in
each row. The twelve ones and the diagonal correction vanish modulo four. -/
theorem residual_mod (i j k : Fin 16) :
    4 ∣ residual F i k + residual F j k - residual F i j := by
  have h : (4 : ℤ) ∣ ∑ r, (F r i * F r k + F r j * F r k - F r i * F r j - 1) := by
    refine dvd_sum fun r _ => ?_
    rcases signs r i with hi | hi <;> rcases signs r j with hj | hj <;>
      rcases signs r k with hk | hk <;> rw [hi, hj, hk] <;> decide
  rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib,
    show (∑ _ : Fin 12, (1 : ℤ)) = 12 by simp] at h
  simp only [residual, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, transpose_apply]
  omega

private theorem orient {x t : ℤ} (h : x = t ∨ x = -t) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ x = s * t := by
  rcases h with h | h
  · exact ⟨1, Or.inl rfl, by rw [one_mul, h]⟩
  · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul, h]⟩

/-- Divide an orthogonal vector with coordinates ±c by its common scale. -/
private theorem unscale (c : ℤ) (hc : c ≠ 0) (d : Tail)
    (hd : ∀ k, d k = c ∨ d k = -c) (hz : ∀ a, F a ⬝ᵥ d = 0) :
    ∃ w : Tail, Signs w ∧ ∀ a, F a ⬝ᵥ w = 0 := by
  let w : Tail := fun k => if d k = c then 1 else -1
  have scaled : c • w = d := by
    funext k
    simp only [Pi.smul_apply, smul_eq_mul, w]
    split
    next h => rw [mul_one, h]
    next h => rw [mul_neg_one, (hd k).resolve_left h]
  refine ⟨w, ?_, fun a => ?_⟩
  · intro k
    dsimp only [w]
    split <;> simp
  · have h := hz a
    rw [← scaled, dotProduct_smul, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hc

include signs rows

theorem residual_entries (i j : Fin 16) :
    2 ∣ residual F i j ∧ |residual F i j| ≤ 4 := by
  have hd := residual_mod F signs i i j
  rw [residual_diag F signs] at hd
  have cs : (residual F i ⬝ᵥ residual F j) ^ 2 ≤
      (residual F i ⬝ᵥ residual F i) * (residual F j ⬝ᵥ residual F j) := by
    simpa only [dotProduct, pow_two] using
      sum_mul_sq_le_sq_mul_sq univ (residual F i) (residual F j)
  rw [residual_row_sq F signs rows, residual_row_sq F signs rows,
    residual_dot F rows, ← pow_two, sq_le_sq, abs_of_pos (by decide : (0 : ℤ) < 64),
    abs_le] at cs
  rw [abs_le]
  omega

/-- A signed difference at an entry of magnitude t. The same formula
gives squared norm 64 for t = 2 and equality of signed rows for t = 4. -/
theorem difference_sq (i j : Fin 16) (s t : ℤ) (hs : s = 1 ∨ s = -1)
    (hij : residual F i j = s * t) :
    (residual F i - s • residual F j) ⬝ᵥ (residual F i - s • residual F j) =
      128 - 32 * t := by
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub]
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul,
    residual_row_sq F signs rows, dotProduct_comm (residual F j) (residual F i),
    residual_dot F rows i j, hij]
  rcases hs with rfl | rfl <;> simp only [one_mul, neg_one_mul] <;> omega

/-- With an entry ±2 the signed difference has every coordinate 2 modulo
four. The sixteen lower bounds of four on the squares exhaust its norm. -/
theorem of_two (i j : Fin 16) (hij : residual F i j = 2 ∨ residual F i j = -2) :
    ∃ w : Tail, Signs w ∧ ∀ a, F a ⬝ᵥ w = 0 := by
  obtain ⟨s, hs, h⟩ := orient hij
  let d : Tail := residual F i - s • residual F j
  have mod4 (k : Fin 16) : 4 ∣ d k - 2 := by
    have ht := residual_mod F signs i j k
    have he := (residual_entries F signs rows j k).1
    simp only [d, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rcases hs with rfl | rfl <;> simp only [one_mul, neg_one_mul] <;> omega
  have lower : ∀ k ∈ univ, (2 : ℤ) ^ 2 ≤ d k ^ 2 := by
    intro k _
    rw [sq_le_sq, abs_of_pos (by decide : (0 : ℤ) < 2), le_abs]
    have := mod4 k
    omega
  have total : ∑ _ : Fin 16, (2 : ℤ) ^ 2 = ∑ k, d k ^ 2 := by
    have sq : d ⬝ᵥ d = 128 - 32 * 2 := difference_sq F signs rows i j s 2 hs h
    simp only [pow_two]
    change (∑ _ : Fin 16, (2 : ℤ) * 2) = d ⬝ᵥ d
    rw [sq]
    norm_num
  refine unscale F 2 (by decide) d (fun k => ?_) (fun a => ?_)
  · exact sq_eq_sq_iff_eq_or_eq_neg.mp ((sum_eq_sum_iff_of_le lower).mp total k (mem_univ k)).symm
  · dsimp only [d]
    rw [dotProduct_sub, dotProduct_smul, orthogonal F rows,
      orthogonal F rows, smul_zero, sub_zero]

/-- Equality in the row dot bound forces agreement up to sign. -/
theorem parallel_of_four (i j : Fin 16) (hij : residual F i j = 4 ∨ residual F i j = -4) :
    residual F i = residual F j ∨ residual F i = -residual F j := by
  obtain ⟨s, hs, h⟩ := orient hij
  have eq := difference_sq F signs rows i j s 4 hs h
  rw [show (128 : ℤ) - 32 * 4 = 0 by decide, dotProduct_self_eq_zero, sub_eq_zero] at eq
  rcases hs with rfl | rfl
  · left
    rwa [one_smul] at eq
  · right
    rwa [neg_smul, one_smul] at eq

def rowSupport (i : Fin 16) : Finset (Fin 16) := univ.filter fun k => residual F i k ≠ 0

/-- If the only nonzero entries are ±4, every support containing k
equals the support of row k. Sum one row per distinct support. -/
theorem of_four (four : ∀ i k, residual F i k ≠ 0 →
    residual F i k = 4 ∨ residual F i k = -4) :
    ∃ w : Tail, Signs w ∧ ∀ a, F a ⬝ᵥ w = 0 := by
  have same (i k : Fin 16) (h : residual F i k ≠ 0) : rowSupport F i = rowSupport F k := by
    rcases parallel_of_four F signs rows i k (four i k h) with e | e <;>
      ext j <;> simp [rowSupport, e]
  let S := univ.image (rowSupport F)
  let rep := Function.invFun (rowSupport F)
  have represents (t) (ht : t ∈ S) : rowSupport F (rep t) = t := by
    obtain ⟨i, _, e⟩ := mem_image.mp ht
    exact Function.invFun_eq ⟨i, e⟩
  refine unscale F 4 (by decide) (∑ t ∈ S, residual F (rep t)) (fun k => ?_) (fun a => ?_)
  · have hk : rowSupport F k ∈ S := mem_image_of_mem _ (mem_univ k)
    have nonzero : residual F (rep (rowSupport F k)) k ≠ 0 := by
      have mem : k ∈ rowSupport F (rep (rowSupport F k)) := by
        rw [represents _ hk]
        simp [rowSupport, residual_diag F signs]
      exact (mem_filter.mp mem).2
    have other (t) (ht : t ∈ S) (ne : t ≠ rowSupport F k) : residual F (rep t) k = 0 := by
      by_contra h
      exact ne ((represents t ht).symm.trans (same (rep t) k h))
    rw [Finset.sum_apply, sum_eq_single_of_mem _ hk other]
    exact four _ k nonzero
  · rw [dotProduct_sum]
    exact sum_eq_zero fun _ _ => orthogonal F rows _ _

/-- Adjoin one orthogonal sign row. No normalization is needed here. -/
theorem extend : ∃ w : Tail, Signs w ∧ ∀ a, F a ⬝ᵥ w = 0 := by
  by_cases two : ∃ i j, residual F i j = 2 ∨ residual F i j = -2
  · obtain ⟨i, j, h⟩ := two
    exact of_two F signs rows i j h
  apply of_four F signs rows
  intro i j ne
  have no : ¬(residual F i j = 2 ∨ residual F i j = -2) := fun h => two ⟨i, j, h⟩
  obtain ⟨even, bound⟩ := residual_entries F signs rows i j
  rw [abs_le] at bound
  omega

end Extension

/-- Complete twelve orthogonal sign rows in order. Row zero remains the
designated constant of the order-sixteen frame. -/
theorem complete (F : Rows) (signs : ∀ i, Signs (F i)) (first : F 0 = 1)
    (rows : F * Fᵀ = (16 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ)) :
    ∃ H : Frame, H.ones = Fin.castAdd 4 (0 : Fin 12) ∧
      ∀ r : Fin 12, H.H (Fin.castAdd 4 r) = F r := by
  obtain ⟨w, hw, hz⟩ := extend F signs rows
  let A : Cwc1889Completion.Rows := Matrix.of (Fin.snoc (α := fun _ => Tail) F w)
  have keep (r : Fin 12) : A r.castSucc = F r := Fin.snoc_castSucc (α := fun _ => Tail) w F r
  have last : A (Fin.last 12) = w := Fin.snoc_last (α := fun _ => Tail) w F
  have allSigns (r : Fin 13) : Signs (A r) := by
    cases r using Fin.lastCases with
    | last => rw [last]; exact hw
    | cast i => rw [keep]; exact signs i
  have gram : A * Aᵀ = (16 : ℤ) • (1 : Matrix (Fin 13) (Fin 13) ℤ) := by
    ext r t
    rw [Matrix.smul_apply]
    change A r ⬝ᵥ A t = _
    by_cases eq : r = t
    · subst t
      rw [(allSigns r).self_dot, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [Matrix.one_apply_ne eq, smul_zero]
    cases r using Fin.lastCases <;> cases t using Fin.lastCases
    · exact (eq rfl).elim
    · rw [last, keep, dotProduct_comm, hz]
    · rw [keep, last, hz]
    · rename_i i j
      rw [keep, keep]
      change (F * Fᵀ) i j = 0
      have ne : i ≠ j := fun e => eq (congrArg Fin.castSucc e)
      rw [rows, Matrix.smul_apply, Matrix.one_apply_ne ne, smul_zero]
  obtain ⟨H, h0, retain⟩ :=
    Cwc1889Completion.complete A allSigns ((keep 0).trans first) gram
  exact ⟨H, h0, fun r => (retain r.castSucc).trans (keep r)⟩

end AutoMath.Cwc1889ElevenCompletion
