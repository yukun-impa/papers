import AutoMath.Cwc1889ElevenParity
import AutoMath.Cwc1889Extras

/-! At energy five, three of the remaining rows have constant product.
The resulting balanced four-row product controls the sum of absolute
dots against every sign tail in the same frame. -/

namespace AutoMath.Cwc1889ElevenProduct

open Finset Matrix Cwc1889Opposite Cwc1889Eleven Cwc1889ElevenParity

set_option autoImplicit false

/-- The four sign rows appended to F. -/
def W (H : Frame) (i : Fin 4) : Tail := H.H (Fin.natAdd 12 i)

section Columns

variable (H : Frame)

/-- Recover the tail, scaled by four, from the integral coefficients. -/
theorem synthesis {z : Tail} (hz : Signs z) (bz : ∑ a, z a = 0) (a : Fin 16) :
    ∑ r, H.H r a * coeff H z r = 4 * z a := by
  have scale : H.H *ᵥ z = (4 : ℤ) • coeff H z := by
    funext r
    exact (four_mul_coeff H hz bz r).symm
  have h : H.Hᵀ *ᵥ (H.H *ᵥ z) = H.Hᵀ *ᵥ ((4 : ℤ) • coeff H z) := by rw [scale]
  rw [mulVec_mulVec, H.columns, smul_mulVec, one_mulVec, mulVec_smul] at h
  have ha : 16 * z a = 4 * (∑ r, H.H r a * coeff H z r) := congrFun h a
  omega

/-- Subtract the weighted column difference from the column product
minus one. A sign change contributes zero modulo four for an odd
coefficient and two for an even one. -/
private def changeTerm (x y c : ℤ) : ℤ := x * y - 1 - (x * c - y * c)

private theorem odd_term {x y c : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1)
    (hc : c = 1 ∨ c = -1) : 4 ∣ changeTerm x y c := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    rcases hc with rfl | rfl <;> decide

/-- Distinct columns differ in eight rows. For any two columns their dot
minus sixteen and the difference of the two synthesis sums vanish mod four. -/
private theorem column_change {z : Tail} (hz : Signs z) (bz : ∑ a, z a = 0)
    (a b : Fin 16) :
    (4 : ℤ) ∣ ∑ r, changeTerm (H.H r a) (H.H r b) (coeff H z r) := by
  have col : ∑ r, H.H r a * H.H r b = 16 * (1 : Square) a b := by
    change (H.Hᵀ * H.H) a b = _
    rw [H.columns, Matrix.smul_apply, smul_eq_mul]
  simp only [changeTerm, sum_sub_distrib, col, synthesis H hz bz,
    show (∑ _ : Fin 16, (1 : ℤ)) = 16 by simp]
  omega

/-- For signs, ∑ (xᵢ − 1) is twice the negative count up to sign.
If divisible by four, the product is one. -/
private theorem product_one (x : Fin 4 → ℤ) (hx : ∀ i, x i = 1 ∨ x i = -1)
    (s : Finset (Fin 4)) (hd : (4 : ℤ) ∣ ∑ i ∈ s, (x i - 1)) :
    ∏ i ∈ s, x i = 1 := by
  have parity (t : Finset (Fin 4)) :
      ((∏ i ∈ t, x i) = 1 ∨ (∏ i ∈ t, x i) = -1) ∧
      4 ∣ (∑ i ∈ t, (x i - 1)) - ((∏ i ∈ t, x i) - 1) := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [prod_insert hi, sum_insert hi]
      obtain ⟨hp, hm⟩ := ih
      rcases hx i with e | e <;> rcases hp with p | p <;>
        rw [p] at hm <;> rw [e, p] <;> norm_num at hm ⊢ <;> omega
  obtain ⟨hp, hm⟩ := parity s
  omega

variable (F : Rows) (keep : ∀ r : Fin 12, H.H (Fin.castAdd 4 r) = F r)
    (signs : ∀ i, Signs (F i)) (first : F 0 = 1)
    (rows : F * Fᵀ = (16 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ))
    {z : Tail} (hz : Signs z) (bz : ∑ a, z a = 0)
    (small : ∀ i : Fin 12, i ≠ 0 → |F i ⬝ᵥ z| ≤ 4) (reg : zerosAt F z = 0)

include keep first hz bz small reg

/-- The eleven nonconstant given rows and the unit row have odd
coefficients. Row zero never changes. Only the other three rows
remain in the column comparison. -/
theorem triple_constant {j : Fin 4} (unit : UnitAt (remaining H z) j) (a b : Fin 16) :
    ∏ i ∈ univ.erase j, W H i a = ∏ i ∈ univ.erase j, W H i b := by
  let d := fun r => changeTerm (H.H r a) (H.H r b) (coeff H z r)
  have allRows : (4 : ℤ) ∣ ∑ r, d r := column_change H hz bz a b
  rw [Fin.sum_univ_add (a := 12) (b := 4)] at allRows
  have given : (4 : ℤ) ∣ ∑ r : Fin 12, d (Fin.castAdd 4 r) := by
    refine dvd_sum fun r _ => ?_
    by_cases h : r = 0
    · simp only [d, h, keep, first]
      simp [changeTerm]
    exact odd_term (H.signs _ a) (H.signs _ b) (selected_sign H F keep hz bz small reg r h)
  have one : 4 ∣ d (Fin.natAdd 12 j) := by
    have hj : remaining H z j ^ 2 = (1 : ℤ) ^ 2 := unit.1
    exact odd_term (H.signs _ a) (H.signs _ b) (sq_eq_sq_iff_eq_or_eq_neg.mp hj)
  rw [← sum_erase_add _ (fun i : Fin 4 => d (Fin.natAdd 12 i)) (mem_univ j)] at allRows
  have even : (4 : ℤ) ∣ ∑ i ∈ univ.erase j,
      (d (Fin.natAdd 12 i) - (W H i a * W H i b - 1)) := by
    refine dvd_sum fun i hi => ?_
    have he := unit.2 i (mem_erase.mp hi).1
    unfold remaining at he
    unfold d changeTerm W
    rcases H.signs (Fin.natAdd 12 i) a with x | x <;>
      rcases H.signs (Fin.natAdd 12 i) b with y | y <;>
      rw [x, y] <;> simp only [one_mul, neg_one_mul] <;> omega
  rw [sum_sub_distrib] at even
  have hp : ∏ i ∈ univ.erase j, (W H i a * W H i b) = 1 := by
    refine product_one _ (fun i => ?_) _ (by omega)
    unfold W
    rcases H.signs (Fin.natAdd 12 i) a with x | x <;>
      rcases H.signs (Fin.natAdd 12 i) b with y | y <;> rw [x, y] <;> decide
  have sq : (∏ i ∈ univ.erase j, W H i b) * (∏ i ∈ univ.erase j, W H i b) = 1 := by
    rw [← prod_mul_distrib]
    refine prod_eq_one fun i _ => ?_
    unfold W
    rcases H.signs (Fin.natAdd 12 i) b with e | e <;> rw [e] <;> decide
  rw [prod_mul_distrib] at hp
  rw [← mul_one (∏ i ∈ univ.erase j, W H i a), ← sq, ← mul_assoc, hp, one_mul]

include signs rows in
/-- The full product is a constant times the unit row, which is
orthogonal to the given all-ones row. -/
theorem product_balanced : ∑ a, ∏ i, W H i a = 0 := by
  have energy := remaining_energy H F keep signs first rows hz bz small
  rw [reg, Nat.cast_zero, add_zero] at energy
  obtain ⟨j, unit⟩ := profile _ energy
  have bal : ∑ a, W H j a = 0 := by
    have ne : Fin.natAdd 12 j ≠ Fin.castAdd 4 (0 : Fin 12) := by
      intro h
      have e := congrArg Fin.val h
      simp at e
    have orth := Cwc1889Extras.rows_orthogonal H ne
    rwa [keep, first, dotProduct_one] at orth
  have atCol (a : Fin 16) :
      ∏ i, W H i a = (∏ i ∈ univ.erase j, W H i 0) * W H j a := by
    rw [← prod_erase_mul _ _ (mem_univ j), triple_constant H F keep first hz bz small reg unit a 0]
  rw [sum_congr rfl (fun a _ => atCol a), ← Finset.mul_sum, bal, mul_zero]

end Columns

/-- At each site the excess over the square is four exactly when
the product is negative. The second expression sums linearly. -/
theorem four_signs (v : Fin 4 → ℤ) (hv : ∀ i, v i = 1 ∨ v i = -1) :
    4 * |∑ i, v i| = (∑ i, v i) ^ 2 + 4 * (if ∏ i, v i = -1 then 1 else 0) ∧
    4 * (if ∏ i, v i = -1 then (1 : ℤ) else 0) = 2 - 2 * ∏ i, v i := by
  rw [Fin.sum_univ_four, Fin.prod_univ_four]
  rcases hv 0 with a | a <;> rcases hv 1 with b | b <;>
    rcases hv 2 with c | c <;> rcases hv 3 with d | d <;>
    rw [a, b, c, d] <;> decide

section Orientations

variable (H : Frame) (bal : ∑ a, ∏ i, W H i a = 0)

include bal

/-- Every orientation has squared length 64 and eight negative-product
sites. Thus the sum of absolute entries is always 24. -/
theorem oriented_abs (s : Fin 4 → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    ∑ a, |(∑ i, s i • W H i) a| = 24 := by
  let V := fun i => s i • W H i
  let S : Tail := ∑ i, V i
  have signs (i : Fin 4) : Signs (V i) := by
    intro a
    change s i * H.H (Fin.natAdd 12 i) a = 1 ∨ s i * H.H (Fin.natAdd 12 i) a = -1
    rcases hs i with e | e <;> rcases H.signs (Fin.natAdd 12 i) a with h | h <;>
      rw [e, h] <;> decide
  have orth (i k : Fin 4) (ne : k ≠ i) : V i ⬝ᵥ V k = 0 := by
    have diff : Fin.natAdd 12 i ≠ Fin.natAdd 12 k := by
      intro e
      exact ne (Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))).symm
    unfold V W
    rw [smul_dotProduct, dotProduct_smul, Cwc1889Extras.rows_orthogonal H diff,
      smul_zero, smul_zero]
  have sq : ∑ a, S a ^ 2 = 64 := by
    simp only [pow_two]
    change S ⬝ᵥ S = 64
    unfold S
    rw [sum_dotProduct]
    calc
      _ = ∑ _ : Fin 4, (16 : ℤ) := by
        refine sum_congr rfl fun i _ => ?_
        rw [dotProduct_sum, sum_eq_single_of_mem i (mem_univ i) (fun k _ => orth i k),
          (signs i).self_dot]
      _ = 64 := by norm_num
  have product : ∑ a, ∏ i, V i a = 0 := by
    simp only [V, Pi.smul_apply, smul_eq_mul, prod_mul_distrib, ← Finset.mul_sum, bal, mul_zero]
  have site (a : Fin 16) : 4 * |S a| = S a ^ 2 + (2 - 2 * ∏ i, V i a) := by
    obtain ⟨h, lin⟩ := four_signs (fun i => V i a) (fun i => signs i a)
    rw [show S a = ∑ i, V i a from Finset.sum_apply _ _ _, h, lin]
  have total := sum_congr (s₁ := univ) rfl (fun a _ => site a)
  rw [← Finset.mul_sum, sum_add_distrib, sq, sum_sub_distrib, ← Finset.mul_sum,
    product, show (∑ _ : Fin 16, (2 : ℤ)) = 32 by norm_num] at total
  change ∑ a, |S a| = 24
  omega

/-- Align each row with u. The dot of their sum with u is bounded by
the sum of its absolute entries, with no balance requirement on u. -/
theorem abs_dots_of_balanced_product (u : Tail) (hu : Signs u) :
    ∑ i, |W H i ⬝ᵥ u| ≤ 24 := by
  let s := fun i => if 0 ≤ W H i ⬝ᵥ u then (1 : ℤ) else -1
  have hs (i) : s i = 1 ∨ s i = -1 := by
    unfold s
    split <;> simp
  let S : Tail := ∑ i, s i • W H i
  calc
    _ = S ⬝ᵥ u := by
      unfold S
      rw [sum_dotProduct]
      refine sum_congr rfl fun i _ => ?_
      rw [smul_dotProduct, smul_eq_mul]
      unfold s
      split
      next h => rw [one_mul, abs_of_nonneg h]
      next h => rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
    _ ≤ ∑ a, |S a| := by
      refine sum_le_sum fun a _ => ?_
      rcases hu a with e | e
      · rw [e, mul_one]
        exact le_abs_self _
      · rw [e, mul_neg_one]
        exact neg_le_abs _
    _ = 24 := oriented_abs H bal s hs

end Orientations

/-- A single opposite tail of residual energy five bounds all sign
tails on the same four rows, independently of the choice of completion. -/
theorem uniform_abs_dots (H : Frame) (F : Rows)
    (keep : ∀ r : Fin 12, H.H (Fin.castAdd 4 r) = F r)
    (signs : ∀ i, Signs (F i)) (first : F 0 = 1)
    (rows : F * Fᵀ = (16 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ))
    {z : Tail} (hz : Signs z) (bz : ∑ a, z a = 0)
    (small : ∀ i : Fin 12, i ≠ 0 → |F i ⬝ᵥ z| ≤ 4) (reg : zerosAt F z = 0)
    (u : Tail) (hu : Signs u) :
    ∑ i, |W H i ⬝ᵥ u| ≤ 24 :=
  abs_dots_of_balanced_product H (product_balanced H F keep signs first rows hz bz small reg) u hu

/-- The two extra profiles, in arbitrary row order, given by their
unnormalized absolute dots. -/
def MixedProfile (H : Frame) (u : Tail) : Prop :=
  (∀ i, |W H i ⬝ᵥ u| = 8) ∨
  ∃ j, |W H j ⬝ᵥ u| = 10 ∧ ∀ i, i ≠ j → |W H i ⬝ᵥ u| = 6

theorem MixedProfile.large {H : Frame} {u : Tail} (p : MixedProfile H u) :
    24 < ∑ i, |W H i ⬝ᵥ u| := by
  rcases p with eight | ⟨j, ten, six⟩
  · rw [sum_congr rfl (fun i _ => eight i)]
    norm_num
  · rw [← sum_erase_add _ _ (mem_univ j), ten,
      sum_congr rfl (fun i hi => six i (mem_erase.mp hi).1)]
    norm_num [card_erase_of_mem (mem_univ j)]

/-- The sum of the three pairwise products of signs is −1 mod four.
This gives even dots when x = y and opposite residues when x ⟂ y. -/
private theorem three_dots {x y u : Tail} (hx : Signs x) (hy : Signs y) (hu : Signs u) :
    4 ∣ x ⬝ᵥ u + y ⬝ᵥ u + x ⬝ᵥ y := by
  have h : (4 : ℤ) ∣ ∑ a, (x a * u a + y a * u a + x a * y a + 1) := by
    refine dvd_sum fun a _ => ?_
    rcases hx a with e | e <;> rcases hy a with f | f <;> rcases hu a with g | g <;>
      rw [e, f, g] <;> decide
  simp only [sum_add_distrib, show (∑ _ : Fin 16, (1 : ℤ)) = 16 by simp] at h
  unfold dotProduct
  omega

/-- An extra with all given absolute dots at most two either hits a
signed remaining row at level 14 or has one of the two mixed profiles. -/
theorem mixed_of_no_hit (H : Frame) (F : Rows)
    (keep : ∀ r : Fin 12, H.H (Fin.castAdd 4 r) = F r)
    (u : Tail) (hu : Signs u) (tiny : ∀ r, |F r ⬝ᵥ u| ≤ 2)
    (miss : ∀ i, |W H i ⬝ᵥ u| < 14) : MixedProfile H u := by
  let d := fun i => |W H i ⬝ᵥ u|
  have energy : (∑ r, (F r ⬝ᵥ u) ^ 2) + ∑ i, d i ^ 2 = 256 := by
    have h := H.sum_sq_dots hu
    rw [Fin.sum_univ_add (a := 12) (b := 4)] at h
    simpa only [keep, d, W, sq_abs] using h
  have floor : 208 ≤ ∑ i, d i ^ 2 := by
    have cost : ∑ r, (F r ⬝ᵥ u) ^ 2 ≤ ∑ _ : Fin 12, (2 : ℤ) ^ 2 :=
      sum_le_sum fun r _ => sq_le_sq.mpr ((tiny r).trans (le_abs_self 2))
    norm_num at cost
    omega
  have cap (s : Finset (Fin 4)) (m : ℤ) (le : ∀ i ∈ s, d i ≤ m) :
      (∑ i ∈ s, d i ^ 2) ≤ (s.card : ℤ) * m ^ 2 ∧
      ((∑ i ∈ s, d i ^ 2) = (s.card : ℤ) * m ^ 2 → ∀ i ∈ s, d i = m) := by
    have point (i) (hi : i ∈ s) := pow_le_pow_left₀ (abs_nonneg _) (le i hi) 2
    rw [← nsmul_eq_mul, ← sum_const]
    refine ⟨sum_le_sum point, fun eq i hi => ?_⟩
    have same := sq_eq_sq_iff_eq_or_eq_neg.mp ((sum_eq_sum_iff_of_le point).mp eq i hi)
    have nn : 0 ≤ d i := abs_nonneg _
    have := le i hi
    omega
  obtain ⟨j, hj, top⟩ := exists_max_image univ d univ_nonempty
  have lo : 8 ≤ d j := by
    by_contra low
    have bound := (cap univ 7 (fun i hi => (top i hi).trans (by omega))).1
    norm_num at bound
    omega
  have sj : Signs (W H j) := H.signs _
  have value : d j = W H j ⬝ᵥ u ∨ d j = -(W H j ⬝ᵥ u) :=
    (le_total 0 (W H j ⬝ᵥ u)).imp abs_of_nonneg abs_of_nonpos
  have choices : d j = 8 ∨ d j = 10 ∨ d j = 12 := by
    have even := three_dots sj sj hu
    rw [sj.self_dot] at even
    have hi : d j < 14 := miss j
    omega
  rcases choices with eight | high
  · -- A dot of magnitude eight forces every given dot to vanish modulo four.
    have zero (r : Fin 12) : F r ⬝ᵥ u = 0 := by
      have ne : Fin.natAdd 12 j ≠ Fin.castAdd 4 r := by
        intro e
        have := congrArg Fin.val e
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega
      have h := three_dots sj (H.signs (Fin.castAdd 4 r)) hu
      unfold W at h
      rw [Cwc1889Extras.rows_orthogonal H ne, keep] at h
      have := abs_le.mp (tiny r)
      unfold W at value
      omega
    simp [zero] at energy
    left
    exact fun i => (cap univ 8 (fun k hk => (top k hk).trans_eq eight)).2
      (by norm_num [energy]) i (mem_univ i)
  · -- At ten, all three other dots must reach six. At twelve the energy is too low.
    have bound := cap (univ.erase j) (16 - d j) (by
      intro i hi
      have ne : Fin.natAdd 12 i ≠ Fin.natAdd 12 j := fun e =>
        (mem_erase.mp hi).1 (Fin.ext (Nat.add_left_cancel (congrArg Fin.val e)))
      exact le_sub_iff_add_le.mpr (Cwc1889Extras.abs_add_abs_le H ne hu))
    rw [← sum_erase_add _ _ hj] at floor
    rcases high with ten | twelve
    · norm_num [card_erase_of_mem hj, ten] at floor bound
      exact Or.inr ⟨j, ten, bound.2 (by omega)⟩
    · norm_num [card_erase_of_mem hj, twelve] at floor bound
      omega

section Exclusions

variable (H : Frame) (F : Rows) (keep : ∀ r : Fin 12, H.H (Fin.castAdd 4 r) = F r)
    (signs : ∀ i, Signs (F i)) (first : F 0 = 1)
    (rows : F * Fᵀ = (16 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ))

include keep signs first rows

theorem no_mixed_profile {z : Tail} (hz : Signs z) (bz : ∑ a, z a = 0)
    (small : ∀ i : Fin 12, i ≠ 0 → |F i ⬝ᵥ z| ≤ 4) (reg : zerosAt F z = 0)
    (u : Tail) (hu : Signs u) : ¬ MixedProfile H u :=
  fun p => (not_lt_of_ge (uniform_abs_dots H F keep signs first rows hz bz small reg u hu)) p.large

variable (B : Finset Tail) (tails : ∀ z ∈ B, Signs z)
    (balanced : ∀ z ∈ B, ∑ a, z a = 0)
    (pair : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x ⬝ᵥ y ≤ 0)
    (small : ∀ z ∈ B, ∀ i : Fin 12, i ≠ 0 → |F i ⬝ᵥ z| ≤ 4)

include tails balanced pair small

/-- A violation of the uniform inequality forces at least one zero
dot per opposite tail. Each tail then costs at least six of 128. -/
theorem opposite_le_21_of_large (u : Tail) (hu : Signs u)
    (large : 24 < ∑ i, |W H i ⬝ᵥ u|) : B.card ≤ 21 := by
  have lower : B.card ≤ zeroDots F B := by
    calc
      _ = ∑ _ ∈ B, 1 := by simp
      _ ≤ ∑ z ∈ B, zerosAt F z := by
        refine sum_le_sum fun z hz => Nat.one_le_iff_ne_zero.mpr fun reg => ?_
        exact (not_lt_of_ge (uniform_abs_dots H F keep signs first rows
          (tails z hz) (balanced z hz) (small z hz) reg u hu)) large
  have cap := opposite_zero_dots F signs first rows B tails balanced pair small
  omega

/-- Either extra profile in any one completion suffices. No distances
to the extra or relations between different extras are needed. -/
theorem opposite_le_21 (u : Tail) (hu : Signs u) (p : MixedProfile H u) :
    B.card ≤ 21 :=
  opposite_le_21_of_large H F keep signs first rows B tails balanced pair small u hu p.large

/-- Apply the bound directly to an extra that misses all level-14 hits. -/
theorem opposite_le_21_of_no_hit (u : Tail) (hu : Signs u) (tiny : ∀ r, |F r ⬝ᵥ u| ≤ 2)
    (miss : ∀ i, |W H i ⬝ᵥ u| < 14) : B.card ≤ 21 :=
  opposite_le_21 H F keep signs first rows B tails balanced pair small u hu
    (mixed_of_no_hit H F keep u hu tiny miss)

end Exclusions

end AutoMath.Cwc1889ElevenProduct
