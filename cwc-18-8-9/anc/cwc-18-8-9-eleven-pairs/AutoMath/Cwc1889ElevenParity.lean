import AutoMath.Cwc1889ElevenCompletion

/-! Exclude 25 opposite tails for eleven pairs. Completing the twelve rows
separates the residual energy into four integer squares. At energy five
the location of the unit is forced by parity. -/

namespace AutoMath.Cwc1889ElevenParity

open Finset Matrix Cwc1889Opposite Cwc1889Eleven

set_option autoImplicit false

section Coordinates

variable (H : Frame)

def coeff (z : Tail) : Tail := fun i => (H.H i ⬝ᵥ z) / 4

/-- The last four entries of the normalized transform. -/
def remaining (z : Tail) (i : Fin 4) : ℤ := coeff H z (Fin.natAdd 12 i)

theorem four_mul_coeff {z : Tail} (hz : Signs z) (bz : ∑ j, z j = 0) (i : Fin 16) :
    4 * coeff H z i = H.H i ⬝ᵥ z := by
  unfold coeff
  by_cases hi : i = H.ones
  · rw [hi, H.normalized, one_dotProduct, bz]
    decide
  have hd := four_dvd_dot (H.signs i) hz (H.balanced hi) bz
  omega

theorem coeff_dot {x y : Tail} (hx : Signs x) (bx : ∑ j, x j = 0)
    (hy : Signs y) (by' : ∑ j, y j = 0) :
    coeff H x ⬝ᵥ coeff H y = x ⬝ᵥ y := by
  have scale {z : Tail} (hz : Signs z) (bz : ∑ j, z j = 0) :
      H.H *ᵥ z = (4 : ℤ) • coeff H z := by
    funext i
    exact (four_mul_coeff H hz bz i).symm
  have h : (H.H *ᵥ x) ⬝ᵥ (H.H *ᵥ y) = 16 * (x ⬝ᵥ y) := by
    rw [← dotProduct_transpose_mulVec H.H y, mulVec_mulVec, H.columns,
      smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm y x]
  rw [scale hx bx, scale hy by', smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul] at h
  omega

theorem coeff_cap {B : Finset Tail} (tails : ∀ z ∈ B, Signs z)
    (balanced : ∀ z ∈ B, ∑ j, z j = 0)
    (pair : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x ⬝ᵥ y ≤ 0) (i : Fin 16) :
    ∑ z ∈ B, coeff H z i ^ 2 ≤ 32 := by
  have h := sum_sq_le tails pair (H.H i)
  have scale (z : Tail) (hz : z ∈ B) :
      (H.H i ⬝ᵥ z) ^ 2 = 16 * coeff H z i ^ 2 := by
    rw [← four_mul_coeff H (tails z hz) (balanced z hz), mul_pow]
    rfl
  rw [(H.signs i).self_dot, sum_congr rfl scale, ← Finset.mul_sum] at h
  omega

variable (F : Rows) (keep : ∀ r : Fin 12, H.H (Fin.castAdd 4 r) = F r)

include keep

/-- A zero dot on a selected nonconstant row costs one extra unit
in the four remaining coordinates. -/
theorem remaining_energy (signs : ∀ i, Signs (F i)) (first : F 0 = 1)
    (rows : F * Fᵀ = (16 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ))
    {z : Tail} (hz : Signs z) (bz : ∑ j, z j = 0)
    (small : ∀ i : Fin 12, i ≠ 0 → |F i ⬝ᵥ z| ≤ 4) :
    ∑ i, remaining H z i ^ 2 = 5 + (zerosAt F z : ℤ) := by
  have given : ∑ i, (F i ⬝ᵥ z) ^ 2 = 176 - 16 * (zerosAt F z : ℤ) := by
    simp only [pow_two]
    exact selected_sq F signs first rows hz bz small
  have scale (i : Fin 4) :
      (H.H (Fin.natAdd 12 i) ⬝ᵥ z) ^ 2 = 16 * remaining H z i ^ 2 := by
    rw [← four_mul_coeff H hz bz, mul_pow]
    rfl
  have h := H.sum_sq_dots hz
  rw [Fin.sum_univ_add (a := 12) (b := 4)] at h
  simp only [keep, given, scale, ← Finset.mul_sum] at h
  omega

theorem selected_sign {z : Tail} (hz : Signs z) (bz : ∑ j, z j = 0)
    (small : ∀ i : Fin 12, i ≠ 0 → |F i ⬝ᵥ z| ≤ 4) (reg : zerosAt F z = 0)
    (i : Fin 12) (hi : i ≠ 0) :
    coeff H z (Fin.castAdd 4 i) = 1 ∨ coeff H z (Fin.castAdd 4 i) = -1 := by
  have ne : F i ⬝ᵥ z ≠ 0 := by
    intro e
    have pos : 0 < zerosAt F z := card_pos.mpr
      ⟨i, mem_filter.mpr ⟨mem_erase.mpr ⟨hi, mem_univ i⟩, e⟩⟩
    omega
  have h := four_mul_coeff H hz bz (Fin.castAdd 4 i)
  rw [keep] at h
  have bound := abs_le.mp (small i hi)
  omega

/-- The full dot is even and the first twelve terms have odd sum
(one zero and eleven signs). -/
theorem remaining_odd (first : F 0 = 1) {x y : Tail}
    (hx : Signs x) (bx : ∑ j, x j = 0) (sx : ∀ i : Fin 12, i ≠ 0 → |F i ⬝ᵥ x| ≤ 4)
    (rx : zerosAt F x = 0)
    (hy : Signs y) (by' : ∑ j, y j = 0) (sy : ∀ i : Fin 12, i ≠ 0 → |F i ⬝ᵥ y| ≤ 4)
    (ry : zerosAt F y = 0) :
    ¬ 2 ∣ remaining H x ⬝ᵥ remaining H y := by
  let p := fun i : Fin 12 => coeff H x (Fin.castAdd 4 i) * coeff H y (Fin.castAdd 4 i)
  have odd : (2 : ℤ) ∣ ∑ i ∈ univ.erase (0 : Fin 12), (p i - 1) := by
    refine dvd_sum fun i hi => ?_
    have ne := (mem_erase.mp hi).1
    unfold p
    rcases selected_sign H F keep hx bx sx rx i ne with a | a <;>
      rcases selected_sign H F keep hy by' sy ry i ne with b | b <;>
      rw [a, b] <;> decide
  have zero : p 0 = 0 := by simp [p, coeff, keep, first, one_dotProduct, bx]
  rw [sum_sub_distrib, sum_const, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at odd
  have h := coeff_dot H hx bx hy by'
  rw [dotProduct, Fin.sum_univ_add (a := 12) (b := 4)] at h
  change ∑ i, p i + remaining H x ⬝ᵥ remaining H y = x ⬝ᵥ y at h
  rw [← sum_erase_add _ _ (mem_univ (0 : Fin 12)), zero] at h
  have even := four_dvd_dot hx hy bx by'
  omega

end Coordinates

/-- Only squares 0, 1, 4 fit in a budget of eight. -/
private theorem small_square {a : ℤ} (h : a ^ 2 ≤ 8) :
    a ^ 2 = 0 ∨ a ^ 2 = 1 ∨ a ^ 2 = 4 := by
  have lt : |a| < 3 := by
    by_contra hn
    have bad : (3 : ℤ) ^ 2 ≤ a ^ 2 := sq_le_sq.mpr (by
      rw [abs_of_pos (by decide : (0 : ℤ) < 3)]
      exact le_of_not_gt hn)
    omega
  rw [← sq_abs]
  have nn := abs_nonneg a
  have cases : |a| = 0 ∨ |a| = 1 ∨ |a| = 2 := by omega
  rcases cases with e | e | e <;> rw [e] <;> decide

def UnitAt (v : Fin 4 → ℤ) (j : Fin 4) : Prop :=
  v j ^ 2 = 1 ∧ ∀ i, i ≠ j → 2 ∣ v i

/-- Energy five forces a single square four and a single square one. -/
theorem profile (v : Fin 4 → ℤ) (h : ∑ i, v i ^ 2 = 5) : ∃ j, UnitAt v j := by
  obtain ⟨k, hk⟩ : ∃ k, v k ^ 2 = 4 := by
    by_contra miss
    have upper : ∑ i, v i ^ 2 ≤ ∑ _ : Fin 4, (1 : ℤ) := by
      refine sum_le_sum fun i hi => ?_
      have le := single_le_sum (fun l _ => sq_nonneg (v l)) hi
      have ne : v i ^ 2 ≠ 4 := fun e => miss ⟨i, e⟩
      have := small_square (a := v i) (by omega)
      omega
    norm_num at upper
    omega
  rw [← sum_erase_add _ _ (mem_univ k), hk] at h
  obtain ⟨j, hj, ne⟩ : ∃ j ∈ univ.erase k, v j ≠ 0 := by
    by_contra miss
    have zero : ∑ i ∈ univ.erase k, v i ^ 2 = 0 :=
      (sum_sq_eq_zero_iff _ _).mpr fun i hi => by
        by_contra hn
        exact miss ⟨i, hi, hn⟩
    omega
  have unit : v j ^ 2 = 1 := by
    have le := single_le_sum (fun l _ => sq_nonneg (v l)) hj
    have pos := sq_pos_of_ne_zero ne
    omega
  rw [← sum_erase_add _ _ hj, unit] at h
  have zero : ∑ i ∈ (univ.erase k).erase j, v i ^ 2 = 0 := by omega
  refine ⟨j, unit, fun i hij => ?_⟩
  by_cases e : i = k
  · have alt := sq_eq_sq_iff_eq_or_eq_neg.mp (show v k ^ 2 = (2 : ℤ) ^ 2 from hk)
    rw [e]
    omega
  rw [(sum_sq_eq_zero_iff _ _).mp zero i (mem_erase.mpr
    ⟨hij, mem_erase.mpr ⟨e, mem_univ i⟩⟩)]
  exact dvd_zero _

theorem unit_agrees {v w : Fin 4 → ℤ} {j k : Fin 4}
    (hv : UnitAt v j) (hw : UnitAt w k) (odd : ¬ 2 ∣ v ⬝ᵥ w) : j = k := by
  by_contra ne
  apply odd
  refine dvd_sum fun i _ => ?_
  by_cases e : i = j
  · exact dvd_mul_of_dvd_right (hw.2 i (e ▸ ne)) _
  exact dvd_mul_of_dvd_left (hv.2 i e) _

section Counting

variable {B : Finset Tail} {t : Tail → ℕ} {v : Tail → Fin 4 → ℤ}
    (size : B.card = 25) (few : ∑ z ∈ B, t z ≤ 3)
    (energy : ∀ z ∈ B, ∑ i, v z i ^ 2 = 5 + (t z : ℤ))
    (cap : ∀ i, ∑ z ∈ B, v z i ^ 2 ≤ 32)

include size few in
theorem many_regular : 22 ≤ (B.filter fun z => t z = 0).card := by
  have h : ∑ _ ∈ B, 1 ≤ ∑ z ∈ B, ((if t z = 0 then 1 else 0) + t z) := by
    refine sum_le_sum fun z _ => ?_
    split <;> omega
  rw [sum_add_distrib, ← sum_filter] at h
  simp only [sum_const, smul_eq_mul, mul_one, size] at h
  omega

include few energy in
private theorem square_cases (z : Tail) (hz : z ∈ B) (i : Fin 4) :
    v z i ^ 2 = 0 ∨ v z i ^ 2 = 1 ∨ v z i ^ 2 = 4 := by
  have ht := (single_le_sum (f := t) (fun _ _ => Nat.zero_le _) hz).trans few
  have le := single_le_sum (fun l _ => sq_nonneg (v z l)) (mem_univ i)
  rw [energy z hz] at le
  apply small_square
  omega

include size few energy cap in
/-- At the common unit coordinate j there is room for at most two
squares four. The other three coordinates need at least two such
exceptions. Equality forces their excess and all three column totals. -/
theorem saturation (j : Fin 4) (unit : ∀ z ∈ B, t z = 0 → UnitAt (v z) j) :
    (B.filter fun z => v z j ^ 2 = 4).card = 2 ∧
    (∀ z ∈ B, v z j ^ 2 = 4 → t z = 1) ∧
    ∀ i ∈ univ.erase j, ∑ z ∈ B, v z i ^ 2 = 32 := by
  let e := fun z => if v z j ^ 2 = 4 then (1 : ℤ) else 0
  let R := univ.erase j
  have count : ∑ z ∈ B, e z = ((B.filter fun z => v z j ^ 2 = 4).card : ℤ) := by
    simp only [e, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have atJ : ∑ z ∈ B, ((if t z = 0 then (1 : ℤ) else 0) + 4 * e z) ≤ 32 := by
    refine le_trans (sum_le_sum fun z hz => ?_) (cap j)
    have nn := sq_nonneg (v z j)
    have u : t z = 0 → v z j ^ 2 = 1 := fun h => (unit z hz h).1
    unfold e
    split <;> split <;> omega
  rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum] at atJ
  have many := many_regular size few
  have rest (z : Tail) (hz : z ∈ B) :
      ∑ i ∈ R, v z i ^ 2 + v z j ^ 2 = 5 + (t z : ℤ) := by
    rw [← energy z hz]
    exact sum_erase_add _ _ (mem_univ j)
  have lower : ∀ z ∈ B, 4 - 2 * e z ≤ ∑ i ∈ R, v z i ^ 2 := by
    intro z hz
    have h := rest z hz
    have cases := square_cases few energy z hz j
    have u : t z = 0 → v z j ^ 2 = 1 := fun h => (unit z hz h).1
    unfold e
    split <;> omega
  have upper : ∀ i ∈ R, ∑ z ∈ B, v z i ^ 2 ≤ 32 := fun i _ => cap i
  have lo := sum_le_sum lower
  have hi := sum_le_sum upper
  have minCost : ∑ z ∈ B, (4 - 2 * e z) = 100 - 2 * ∑ z ∈ B, e z := by
    rw [sum_sub_distrib, ← Finset.mul_sum]
    norm_num [size]
  have maxCost : ∑ _ ∈ R, (32 : ℤ) = 96 := by
    norm_num [R, card_erase_of_mem (mem_univ j)]
  rw [sum_comm] at hi
  have k : ∑ z ∈ B, e z = 2 := by omega
  refine ⟨by omega, ?_, ?_⟩
  · have tight := (sum_eq_sum_iff_of_le lower).mp (by omega)
    intro z hz exc
    have h := tight z hz
    rw [show e z = 1 by simp [e, exc]] at h
    have := rest z hz
    omega
  · apply (sum_eq_sum_iff_of_le upper).mp
    rw [sum_comm]
    omega

include few energy in
/-- Off the common unit coordinate, regular tails contribute zero
modulo four. Each of at most three others contributes zero or one.
If the sum is 32, every residue must vanish. -/
theorem saturated_four (i j : Fin 4) (ne : i ≠ j)
    (unit : ∀ z ∈ B, t z = 0 → UnitAt (v z) j)
    (sat : ∑ z ∈ B, v z i ^ 2 = 32) (z : Tail) (hz : z ∈ B) :
    4 ∣ v z i ^ 2 := by
  let r := fun x => v x i ^ 2 % 4
  have bound : ∑ x ∈ B, r x ≤ (∑ x ∈ B, t x : ℕ) := by
    rw [Nat.cast_sum]
    refine sum_le_sum fun x hx => ?_
    unfold r
    by_cases h : t x = 0
    · have hd : 4 ∣ v x i ^ 2 := pow_dvd_pow_of_dvd ((unit x hx h).2 i ne) 2
      omega
    have := square_cases few energy x hx i
    omega
  have hd : (4 : ℤ) ∣ ∑ x ∈ B, (v x i ^ 2 - r x) := by
    refine dvd_sum fun x _ => ?_
    unfold r
    omega
  rw [sum_sub_distrib, sat] at hd
  have nn (x : Tail) (_ : x ∈ B) : 0 ≤ r x := Int.emod_nonneg _ (by decide)
  have le := single_le_sum nn hz
  have nonneg := nn z hz
  unfold r at *
  omega

include size few energy cap in
theorem exclude_25 (odd : ∀ x ∈ B, t x = 0 → ∀ y ∈ B, t y = 0 →
    ¬ 2 ∣ v x ⬝ᵥ v y) : False := by
  have reg (x : Tail) (hx : x ∈ B) (rx : t x = 0) : ∃ j, UnitAt (v x) j :=
    profile (v x) (by rw [energy x hx, rx, Nat.cast_zero, add_zero])
  obtain ⟨x, hx⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 22) (many_regular size few))
  obtain ⟨mem, rx⟩ := mem_filter.mp hx
  obtain ⟨j, hj⟩ := reg x mem rx
  have unit (y : Tail) (hy : y ∈ B) (ry : t y = 0) : UnitAt (v y) j := by
    obtain ⟨k, hk⟩ := reg y hy ry
    rw [unit_agrees hj hk (odd x mem rx y hy ry)]
    exact hk
  obtain ⟨two, excess, sat⟩ := saturation size few energy cap j unit
  obtain ⟨z, hz⟩ := card_pos.mp (two.symm ▸ (by decide : 0 < 2) :
    0 < (B.filter fun z => v z j ^ 2 = 4).card)
  obtain ⟨hzB, exc⟩ := mem_filter.mp hz
  have h := energy z hzB
  rw [← sum_erase_add _ _ (mem_univ j), exc, excess z hzB exc] at h
  have hd : (4 : ℤ) ∣ ∑ i ∈ univ.erase j, v z i ^ 2 := by
    refine dvd_sum fun i hi => ?_
    exact saturated_four few energy i j (mem_erase.mp hi).1 unit (sat i hi) z hzB
  omega

end Counting

/-- Eleven complementary pairs suffice to bound the opposite section
by 24. Only the eleven representatives and the constant row are given. -/
theorem opposite_le_24 (F : Rows) (signs : ∀ i, Signs (F i)) (first : F 0 = 1)
    (rows : F * Fᵀ = (16 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ))
    (B : Finset Tail) (tails : ∀ z ∈ B, Signs z)
    (balanced : ∀ z ∈ B, ∑ j, z j = 0)
    (pair : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x ⬝ᵥ y ≤ 0)
    (small : ∀ z ∈ B, ∀ i : Fin 12, i ≠ 0 → |F i ⬝ᵥ z| ≤ 4) :
    B.card ≤ 24 := by
  obtain ⟨upper, few⟩ := opposite_le_25 F signs first rows B tails balanced pair small
  by_contra many
  have size : B.card = 25 := by omega
  obtain ⟨H, _, keep⟩ := Cwc1889ElevenCompletion.complete F signs first rows
  refine exclude_25 (v := remaining H) size (few size) ?_ ?_ ?_
  · exact fun z hz => remaining_energy H F keep signs first rows
      (tails z hz) (balanced z hz) (small z hz)
  · exact fun i => coeff_cap H tails balanced pair (Fin.natAdd 12 i)
  · exact fun x hx rx y hy ry => remaining_odd H F keep first
      (tails x hx) (balanced x hx) (small x hx) rx
      (tails y hy) (balanced y hy) (small y hy) ry

end AutoMath.Cwc1889ElevenParity
