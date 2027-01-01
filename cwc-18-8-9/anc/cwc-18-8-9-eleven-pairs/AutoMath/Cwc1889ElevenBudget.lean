import AutoMath.Cwc1889ElevenHits

/-! Joint budget for the opposite tails and nonempty mixed extras
in one completion of the eleven pairs. The ordinary-extra bound
enters only in the final count. -/

namespace AutoMath.Cwc1889ElevenBudget

open Finset Matrix Cwc1889Opposite Cwc1889Eleven Cwc1889ElevenParity
  Cwc1889ElevenProduct Cwc1889ElevenRotation Cwc1889ElevenHits

set_option autoImplicit false

/-- Charge on a signed, doubled direction with dot d. -/
def charge (d : ℤ) : ℤ := if 16 ≤ d then 3 else if 12 ≤ d then 1 else 0

/-- Apply the four sign patterns to the integral residual coefficients. -/
def transform (p : ℤ) (v : Fin 4 → ℤ) (i : Fin 4) : ℤ := pattern p i ⬝ᵥ v

theorem transform_energy {p : ℤ} (hp : p = 1 ∨ p = -1) (v : Fin 4 → ℤ) :
    ∑ i, transform p v i ^ 2 = 4 * ∑ i, v i ^ 2 := by
  rcases hp with rfl | rfl <;>
    simp [transform, pattern, dotProduct, Fin.sum_univ_four] <;> ring

theorem transform_parity (p : ℤ) (v : Fin 4 → ℤ) (i : Fin 4) :
    2 ∣ transform p v i - transform p v 0 := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl <;>
    simp [transform, pattern, dotProduct, Fin.sum_univ_four, neg_mul] <;> omega

/-- If all magnitudes are below four, even entries give at most 16.
In the odd case the energy is four plus eight per magnitude three. -/
theorem large_or_three (v : Fin 4 → ℤ) (par : ∀ i, 2 ∣ v i - v 0)
    (energy : 24 ≤ ∑ i, v i ^ 2) :
    (∃ i, 4 ≤ |v i|) ∨ 3 ≤ (univ.filter fun i => |v i| = 3).card := by
  by_cases high : ∃ i, 4 ≤ |v i|
  · exact Or.inl high
  right
  have small (i) : |v i| < 4 := lt_of_not_ge (fun h => high ⟨i, h⟩)
  by_cases even : 2 ∣ v 0
  · have cap : ∑ i, v i ^ 2 ≤ ∑ _ : Fin 4, (2 : ℤ) ^ 2 := by
      refine sum_le_sum fun i _ => sq_le_sq.mpr ?_
      have := par i
      have h := abs_lt.mp (small i)
      rw [abs_le, abs_of_pos (by decide : (0 : ℤ) < 2)]
      omega
    norm_num at cap
    omega
  have sq (i) : v i ^ 2 = 1 + if |v i| = 3 then 8 else 0 := by
    have := par i
    have h := abs_lt.mp (small i)
    have cases : |v i| = 1 ∨ |v i| = 3 := by
      rcases le_total 0 (v i) with pos | neg
      · rw [abs_of_nonneg pos]
        omega
      · rw [abs_of_nonpos neg]
        omega
    rw [← sq_abs]
    rcases cases with e | e <;> rw [e] <;> decide
  rw [sum_congr rfl (fun i _ => sq i), sum_add_distrib, ← sum_filter,
    sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, card_univ, Fintype.card_fin] at energy
  omega

private theorem both_signs (x : ℤ) :
    charge (4 * x) + charge (-(4 * x)) =
      if 4 ≤ |x| then 3 else if |x| = 3 then 1 else 0 := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
    unfold charge
    split_ifs <;> omega
  · rw [abs_of_nonpos h]
    unfold charge
    split_ifs <;> omega

theorem transform_charge {p : ℤ} (hp : p = 1 ∨ p = -1) (v : Fin 4 → ℤ)
    (energy : 6 ≤ ∑ i, v i ^ 2) :
    3 ≤ ∑ i, (charge (4 * transform p v i) + charge (-(4 * transform p v i))) := by
  simp only [both_signs]
  let x := transform p v
  have lower : 24 ≤ ∑ i, x i ^ 2 := by
    rw [transform_energy hp]
    omega
  rcases large_or_three x (transform_parity p v) lower with ⟨j, hj⟩ | many
  · have nn (i : Fin 4) (_ : i ∈ univ) :
        0 ≤ (if 4 ≤ |x i| then (3 : ℤ) else if |x i| = 3 then 1 else 0) := by
      split_ifs <;> decide
    have hit := single_le_sum nn (mem_univ j)
    rw [ite_eq_left hj] at hit
    exact hit
  · have h : (3 : ℤ) ≤ ∑ i, if |x i| = 3 then (1 : ℤ) else 0 := by
      rw [sum_boole]
      omega
    refine h.trans (sum_le_sum fun i _ => ?_)
    change (if |x i| = 3 then (1 : ℤ) else 0) ≤
      if 4 ≤ |x i| then 3 else if |x i| = 3 then 1 else 0
    split_ifs <;> decide

variable (H : Frame)

theorem rotated_scale {z : Tail} (hz : Signs z) (bz : ∑ j, z j = 0)
    (p : ℤ) (i : Fin 4) :
    rotated H p i ⬝ᵥ z = 4 * transform p (remaining H z) i := by
  rw [rotated, combine, sum_dotProduct, transform, dotProduct, Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_dotProduct, smul_eq_mul, W, ← four_mul_coeff H hz bz, remaining]
  ring

/-- The four pairs of signs are disjoint by orthogonality. -/
private theorem sum_directions {p : ℤ} (hp : p = 1 ∨ p = -1) (f : Tail → ℤ) :
    ∑ w ∈ directions H p, f w = ∑ i, (f (rotated H p i) + f (-rotated H p i)) := by
  rw [directions, sum_biUnion]
  · refine sum_congr rfl fun i _ => sum_pair ?_
    intro e
    have h := congrArg (fun w => rotated H p i ⬝ᵥ w) e
    simp [dotProduct_neg, rotated_dot H hp] at h
  · intro i _ j _ ne
    refine disjoint_left.mpr fun w hi hj => ?_
    simp only [mem_insert, mem_singleton] at hi hj
    have zero : rotated H p i ⬝ᵥ w = 0 := by
      rcases hj with e | e <;> simp [e, dotProduct_neg, rotated_dot H hp, ne]
    rcases hi with e | e <;> simp [e, dotProduct_neg, rotated_dot H hp] at zero

/-- Each opposite tail pays at least three units across all eight directions. -/
theorem tail_charge {p : ℤ} (hp : p = 1 ∨ p = -1) {z : Tail}
    (hz : Signs z) (bz : ∑ j, z j = 0) (energy : 6 ≤ ∑ i, remaining H z i ^ 2) :
    3 ≤ ∑ w ∈ directions H p, charge (w ⬝ᵥ z) := by
  rw [sum_directions H hp]
  simp only [neg_dotProduct, rotated_scale H hz bz]
  exact transform_charge hp _ energy

/-- The squared positive part pays for a charge at either threshold. -/
theorem charge_sq (d : ℤ) : 256 * charge d ≤ 3 * (max 0 d) ^ 2 := by
  unfold charge
  split
  next h =>
    have := pow_le_pow_left₀ (by decide : (0 : ℤ) ≤ 16) (h.trans (le_max_right 0 d)) 2
    omega
  split
  next h =>
    have := pow_le_pow_left₀ (by decide : (0 : ℤ) ≤ 12) (h.trans (le_max_right 0 d)) 2
    omega
  have := sq_nonneg (max 0 d)
  omega

/-- Conditions on a mixed extra relative to B. Only the profile
with one ten requires a constraint on the sum of u. -/
def MixedExtra (B : Finset Tail) (u : Tail) : Prop :=
  ((∀ i, |W H i ⬝ᵥ u| = 8) ∧ (∀ z ∈ B, u ⬝ᵥ z ≤ 4)) ∨
  ((∃ k, |W H k ⬝ᵥ u| = 10 ∧ ∀ i, i ≠ k → |W H i ⬝ᵥ u| = 6) ∧
    |∑ j, u j| = 2 ∧ (∀ z ∈ B, u ⬝ᵥ z ≤ 2))

theorem MixedExtra.profile {H : Frame} {B : Finset Tail} {u : Tail}
    (h : MixedExtra H B u) : MixedProfile H u :=
  h.imp And.left And.left

section Directions

variable {B : Finset Tail} (tails : ∀ z ∈ B, Signs z)
    (balanced : ∀ z ∈ B, ∑ j, z j = 0)
    (pair : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x ⬝ᵥ y ≤ 0)

include tails pair

/-- A doubled direction has squared length 64, hence capacity twelve. -/
theorem direction_charge {p : ℤ} (hp : p = 1 ∨ p = -1) {w : Tail}
    (hw : w ∈ directions H p) : ∑ z ∈ B, charge (w ⬝ᵥ z) ≤ 12 := by
  have ww : w ⬝ᵥ w = 64 := by
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hw
    rw [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp [rotated_dot H hp]
  have cap := positive_sq_le tails pair w
  rw [ww] at cap
  have cost := sum_le_sum (s := B) (fun z _ => charge_sq (w ⬝ᵥ z))
  rw [← Finset.mul_sum, ← Finset.mul_sum] at cost
  omega

include balanced in
/-- The four-eights profile allows no charge. The other profile
allows only unit charges at level twelve and at most two of those. -/
theorem assigned_charge (first : H.ones = 0) {u : Tail} (hu : Signs u)
    (extra : MixedExtra H B u) : ∑ z ∈ B, charge (G H u ⬝ᵥ z) ≤ 2 := by
  rcases extra with ⟨eight, sep⟩ | ⟨ten, bu, sep⟩
  · have bound := eight_bound H hu eight B sep
    refine le_trans (le_of_eq (sum_eq_zero ?_)) (by decide : (0 : ℤ) ≤ 2)
    intro z hz
    have := bound z hz
    unfold charge
    split_ifs <;> omega
  · obtain ⟨bound, hits⟩ := ten_bounds H first hu ten bu B tails balanced pair sep
    have cost (z) (hz : z ∈ B) :
        charge (G H u ⬝ᵥ z) = if 12 ≤ G H u ⬝ᵥ z then 1 else 0 := by
      have := bound z hz
      rw [charge, ite_eq_right (by omega)]
    rw [sum_congr rfl cost, sum_boole]
    exact Int.ofNat_le.mpr hits

end Directions

/-- Arithmetic for b opposite tails, m ordinary extras and t mixed extras.
The ordinary bound is an independent hypothesis. -/
theorem count_le_26 {b m t : ℕ} (opposite : b ≤ 21)
    (ordinary : b + 4 * m ≤ 32) (joint : 3 * b + 10 * t ≤ 96) :
    b + m + t ≤ 26 := by
  by_cases h : b = 21 <;> omega

section Families

variable (firstH : H.ones = 0) (F : Rows)
    (keep : ∀ r : Fin 12, H.H (Fin.castAdd 4 r) = F r)
    (signs : ∀ i, Signs (F i)) (first : F 0 = 1)
    (rows : F * Fᵀ = (16 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ))
    (B : Finset Tail) (tails : ∀ z ∈ B, Signs z)
    (balanced : ∀ z ∈ B, ∑ j, z j = 0)
    (pair : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x ⬝ᵥ y ≤ 0)
    (small : ∀ z ∈ B, ∀ i : Fin 12, i ≠ 0 → |F i ⬝ᵥ z| ≤ 4)
    (E : Finset Tail) (nonempty : E.Nonempty)
    (extras : ∀ u ∈ E, Signs u) (mixed : ∀ u ∈ E, MixedExtra H B u)
    (sep : ∀ u ∈ E, ∀ v ∈ E, u ≠ v → u ⬝ᵥ v ≤ 4)

include firstH keep signs first rows tails balanced pair small nonempty extras mixed sep

/-- A single mixed extra raises the minimum residual energy to six.
Each mixed extra occupies a distinct direction, reducing its capacity
by ten. Count the same charges by opposite tails and by directions. -/
theorem joint_budget : 3 * B.card + 10 * E.card ≤ 96 := by
  have profiles (u) (hu : u ∈ E) : MixedProfile H u := (mixed u hu).profile
  obtain ⟨p, hp, maps⟩ := common_rotation H E extras profiles
  have lower : ∑ _ ∈ B, (3 : ℤ) ≤
      ∑ z ∈ B, ∑ w ∈ directions H p, charge (w ⬝ᵥ z) := by
    obtain ⟨u, hu⟩ := nonempty
    refine sum_le_sum fun z hz => tail_charge H hp (tails z hz) (balanced z hz) ?_
    have ne : zerosAt F z ≠ 0 := fun reg =>
      no_mixed_profile H F keep signs first rows (tails z hz) (balanced z hz)
        (small z hz) reg u (extras u hu) (profiles u hu)
    rw [remaining_energy H F keep signs first rows (tails z hz) (balanced z hz) (small z hz)]
    omega
  have sub : E.image (G H) ⊆ directions H p := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hw
    exact maps hu
  have upper : ∑ w ∈ directions H p, ((∑ z ∈ B, charge (w ⬝ᵥ z)) +
      if w ∈ E.image (G H) then 10 else 0) ≤ ∑ _ ∈ directions H p, (12 : ℤ) := by
    refine sum_le_sum fun w hw => ?_
    split
    next assigned =>
      obtain ⟨u, hu, rfl⟩ := mem_image.mp assigned
      have := assigned_charge H tails balanced pair firstH (extras u hu) (mixed u hu)
      omega
    rw [add_zero]
    exact direction_charge H tails pair hp hw
  rw [sum_const, nsmul_eq_mul, sum_comm] at lower
  rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr sub,
    sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, directions_card H hp,
    card_image_of_injOn (G_injOn H E extras profiles sep)] at upper
  omega

/-- Conditional count only. The ordinary-extra inequality must be supplied. -/
theorem total_le_26 (m : ℕ) (ordinary : B.card + 4 * m ≤ 32) :
    B.card + m + E.card ≤ 26 := by
  obtain ⟨u, hu⟩ := nonempty
  exact count_le_26 (opposite_le_21 H F keep signs first rows B tails balanced pair small
    u (extras u hu) (mixed u hu).profile) ordinary
    (joint_budget H firstH F keep signs first rows B tails balanced pair small E
      ⟨u, hu⟩ extras mixed sep)

end Families

end AutoMath.Cwc1889ElevenBudget
