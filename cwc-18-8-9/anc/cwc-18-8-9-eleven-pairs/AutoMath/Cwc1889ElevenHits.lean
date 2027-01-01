import AutoMath.Cwc1889ElevenRotation

/-! Opposite tails hitting the doubled direction of one mixed extra.
For three level-12 hits, the sum would be too close to 2G − 3u
for the even coordinate differences to account for their total. -/

namespace AutoMath.Cwc1889ElevenHits

open Finset Matrix Cwc1889Opposite Cwc1889ElevenProduct Cwc1889ElevenRotation

set_option autoImplicit false

private theorem sub_self_dot (x y : Tail) :
    (x - y) ⬝ᵥ (x - y) = x ⬝ᵥ x + y ⬝ᵥ y - 2 * (x ⬝ᵥ y) := by
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm y x]
  ring

/-- A nonzero even coordinate has magnitude at least two. This bounds
the dot against any signs, including the constant row. -/
private theorem even_cost {v z : Tail} (even : ∀ j, 2 ∣ v j) (hz : Signs z) :
    2 * |v ⬝ᵥ z| ≤ v ⬝ᵥ v := by
  unfold dotProduct
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by decide : (0 : ℤ) ≤ 2)).trans ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  have one : |z j| = 1 := by rcases hz j with e | e <;> rw [e] <;> decide
  rw [abs_mul, one, mul_one, ← pow_two]
  by_cases zero : v j = 0
  · simp [zero]
  have big : 2 ≤ |v j| := by
    have := even j
    rw [le_abs]
    omega
  simpa only [← pow_two, sq_abs] using mul_le_mul_of_nonneg_right big (abs_nonneg (v j))

variable (H : Frame) {u : Tail}

private theorem err_even (u : Tail) (j : Fin 16) : 2 ∣ err H u j := by
  have h : (2 : ℤ) ∣ ∑ i, (a H u i * W H i j - 1) := by
    refine dvd_sum fun i _ => ?_
    have hw : Signs (W H i) := H.signs _
    rcases a_sign H u i with s | s <;> rcases hw j with w | w <;> rw [s, w] <;> decide
  rw [sum_sub_distrib, show (∑ _ : Fin 4, (1 : ℤ)) = 4 by simp] at h
  simp only [err, G, combine, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  omega

/-- Either mixed profile has squared error at most 16, so the
correction to the doubled dot costs at most eight. -/
theorem dot_le_twelve (hu : Signs u) (p : MixedProfile H u)
    {z : Tail} (hz : Signs z) (sep : u ⬝ᵥ z ≤ 2) : G H u ⬝ᵥ z ≤ 12 := by
  have cost := even_cost (err_even H u) hz
  have sq := err_sq H hu p
  simp only [pow_two] at sq
  change err H u ⬝ᵥ err H u = 0 ∨ err H u ⬝ᵥ err H u = 16 at sq
  have bound : |err H u ⬝ᵥ z| ≤ 8 := by omega
  rw [err, sub_dotProduct, smul_dotProduct, smul_eq_mul, abs_le] at bound
  omega

/-- For four eights the error vanishes identically. -/
theorem G_eq_double (hu : Signs u) (eight : ∀ i, |W H i ⬝ᵥ u| = 8) :
    G H u = (2 : ℤ) • u := by
  have zero : ∑ j, (G H u j - 2 * u j) ^ 2 = 0 := by
    simp only [pow_two]
    change (G H u - (2 : ℤ) • u) ⬝ᵥ (G H u - (2 : ℤ) • u) = 0
    rw [sub_self_dot]
    simp only [smul_dotProduct, dotProduct_smul, hu.self_dot, G_self, G_dot, eight]
    norm_num
  funext j
  exact sub_eq_zero.mp ((sum_sq_eq_zero_iff _ _).mp zero j (mem_univ j))

/-- No sum hypothesis on u or balance or separation within B is needed. -/
theorem eight_bound (hu : Signs u) (eight : ∀ i, |W H i ⬝ᵥ u| = 8)
    (B : Finset Tail) (sep : ∀ z ∈ B, u ⬝ᵥ z ≤ 4) :
    ∀ z ∈ B, G H u ⬝ᵥ z ≤ 8 := by
  intro z hz
  rw [G_eq_double H hu eight, smul_dotProduct, smul_eq_mul]
  have := sep z hz
  omega

private theorem G_balanced (first : H.ones = 0) (u : Tail) : G H u ⬝ᵥ 1 = 0 := by
  rw [G, combine, sum_dotProduct]
  refine sum_eq_zero fun i _ => ?_
  have bal : ∑ j, W H i j = 0 := H.balanced (i := Fin.natAdd 12 i) (by
    rw [first]
    intro e
    have := congrArg Fin.val e
    simp at this)
  rw [smul_dotProduct, dotProduct_one, bal, smul_zero]

/-- For one ten and three sixes, at most two opposite tails can attain
the pointwise bound. Only the sum of u and the pairwise and individual
conditions on B are needed in addition to the profile and frame. -/
theorem ten_bounds (first : H.ones = 0) (hu : Signs u)
    (profile : ∃ k, |W H k ⬝ᵥ u| = 10 ∧ ∀ i, i ≠ k → |W H i ⬝ᵥ u| = 6)
    (bu : |∑ j, u j| = 2) (B : Finset Tail) (tails : ∀ z ∈ B, Signs z)
    (balanced : ∀ z ∈ B, ∑ j, z j = 0)
    (pair : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x ⬝ᵥ y ≤ 0)
    (sep : ∀ z ∈ B, u ⬝ᵥ z ≤ 2) :
    (∀ z ∈ B, G H u ⬝ᵥ z ≤ 12) ∧ (B.filter fun z => 12 ≤ G H u ⬝ᵥ z).card ≤ 2 := by
  refine ⟨fun z hz => dot_le_twelve H hu (Or.inr profile) (tails z hz) (sep z hz), ?_⟩
  by_contra many
  obtain ⟨T, hits, size⟩ := exists_subset_card_eq
    (s := B.filter fun z => 12 ≤ G H u ⬝ᵥ z) (n := 3) (by omega)
  have sub : T ⊆ B := hits.trans (filter_subset _ _)
  let S : Tail := ∑ z ∈ T, z
  let Q : Tail := (2 : ℤ) • G H u - (3 : ℤ) • u
  have gu : G H u ⬝ᵥ u = 28 := by
    obtain ⟨k, ten, six⟩ := profile
    rw [G_dot, ← sum_erase_add _ _ (mem_univ k), ten,
      sum_congr rfl (fun i hi => six i (mem_erase.mp hi).1)]
    norm_num [card_erase_of_mem (mem_univ k)]
  have qq : Q ⬝ᵥ Q = 64 := by
    unfold Q
    rw [sub_self_dot]
    simp only [smul_dotProduct, dotProduct_smul, G_self, hu.self_dot, gu]
    norm_num
  have ss : S ⬝ᵥ S ≤ 48 := by
    have h := Cwc1889Eleven.weighted_sum_sq_le (B := T) (fun z hz => tails z (sub hz))
      (fun x hx y hy => pair x (sub hx) y (sub hy)) (fun _ => 1) (fun _ => by decide)
    simpa [S, size] using h
  have qs : 54 ≤ Q ⬝ᵥ S := by
    unfold S
    rw [dotProduct_sum, show (54 : ℤ) = ∑ _ ∈ T, (18 : ℤ) by norm_num [size]]
    refine sum_le_sum fun z hz => ?_
    have hit := (mem_filter.mp (hits hz)).2
    have bound := sep z (sub hz)
    simp only [Q, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    omega
  have close : (S - Q) ⬝ᵥ (S - Q) ≤ 4 := by
    rw [sub_self_dot, dotProduct_comm S Q]
    omega
  -- Each z + u is even, so S + 3u − 2G is even as well.
  have even (j) : 2 ∣ (S - Q) j := by
    have h : (2 : ℤ) ∣ ∑ z ∈ T, (z j + u j) := by
      refine dvd_sum fun z hz => ?_
      have := tails z (sub hz) j
      have := hu j
      omega
    rw [sum_add_distrib, sum_const, size, nsmul_eq_mul] at h
    simp only [S, Q, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    omega
  have bs : S ⬝ᵥ 1 = 0 := by
    unfold S
    rw [sum_dotProduct]
    exact sum_eq_zero fun z hz => by rw [dotProduct_one, balanced z (sub hz)]
  have total : |(S - Q) ⬝ᵥ 1| = 6 := by
    rw [sub_dotProduct, bs]
    unfold Q
    rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, G_balanced H first, dotProduct_one]
    norm_num [smul_eq_mul, abs_mul, bu]
  have cost := even_cost even (show Signs 1 from fun _ => Or.inl rfl)
  rw [total] at cost
  omega

end AutoMath.Cwc1889ElevenHits
