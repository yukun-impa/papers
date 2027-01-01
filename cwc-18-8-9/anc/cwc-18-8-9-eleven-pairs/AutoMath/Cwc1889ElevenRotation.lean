import AutoMath.Cwc1889ElevenProduct
import Mathlib.Data.Fin.VecNotation
import Mathlib.InformationTheory.Hamming

/-! Mixed extras for eleven pairs. We double the rotated rows to work
over the integers. All mixed sign tails in one completion use the same
rotation, and separation makes the assigned signed rows distinct. -/

namespace AutoMath.Cwc1889ElevenRotation

open Finset Matrix Cwc1889Opposite Cwc1889ElevenProduct

set_option autoImplicit false

variable (H : Frame)

/-- Orient the four rows toward u. Neither mixed profile has a zero dot. -/
def a (u : Tail) (i : Fin 4) : ℤ := if 0 ≤ W H i ⬝ᵥ u then 1 else -1

def combine (s : Fin 4 → ℤ) : Tail := ∑ i, s i • W H i

/-- Twice the assigned rotated row, with its sign. -/
def G (u : Tail) : Tail := combine H (a H u)

def parity (u : Tail) : ℤ := ∏ i, a H u i

def sites (u : Tail) : Finset (Fin 16) := univ.filter fun j => 4 ∣ G H u j

/-- Twice the correction from the rotated row. -/
def err (u : Tail) : Tail := (2 : ℤ) • u - G H u

theorem a_sign (u : Tail) (i : Fin 4) : a H u i = 1 ∨ a H u i = -1 := by
  unfold a
  split <;> simp

/-- Orthogonality transfers from the four rows to their coefficient vectors. -/
theorem combine_dot (s t : Fin 4 → ℤ) :
    combine H s ⬝ᵥ combine H t = 16 * (s ⬝ᵥ t) := by
  unfold combine
  rw [sum_dotProduct, dotProduct, Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_dotProduct, dotProduct_sum, sum_eq_single_of_mem i (mem_univ i)]
  · have hw : Signs (W H i) := H.signs _
    rw [dotProduct_smul, hw.self_dot, smul_eq_mul, smul_eq_mul]
    ring
  · intro k _ ne
    have diff : Fin.natAdd 12 i ≠ Fin.natAdd 12 k := fun e =>
      ne (Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))).symm
    rw [dotProduct_smul, W, W, Cwc1889Extras.rows_orthogonal H diff, smul_zero]

theorem G_self (u : Tail) : G H u ⬝ᵥ G H u = 64 := by
  have sq (i) : a H u i * a H u i = 1 := by
    rcases a_sign H u i with e | e <;> rw [e] <;> decide
  rw [G, combine_dot]
  norm_num [dotProduct, sq]

theorem G_dot (u : Tail) : G H u ⬝ᵥ u = ∑ i, |W H i ⬝ᵥ u| := by
  rw [G, combine, sum_dotProduct]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_dotProduct, smul_eq_mul, a]
  split
  next h => rw [one_mul, abs_of_nonneg h]
  next h => rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]

variable {u v : Tail}

/-- The two profiles give aligned dot sums 32 and 28 respectively. -/
theorem err_sq (hu : Signs u) (pu : MixedProfile H u) :
    (∑ j, err H u j ^ 2) = 0 ∨ (∑ j, err H u j ^ 2) = 16 := by
  have energy : ∑ j, err H u j ^ 2 = 128 - 4 * ∑ i, |W H i ⬝ᵥ u| := by
    simp only [pow_two]
    change err H u ⬝ᵥ err H u = _
    rw [err, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, dotProduct_smul, smul_dotProduct, hu.self_dot, G_self,
      dotProduct_comm u (G H u), G_dot]
    simp only [smul_eq_mul]
    ring
  rw [energy]
  rcases pu with eight | ⟨j, ten, six⟩
  · rw [sum_congr rfl (fun i _ => eight i)]
    norm_num
  · rw [← sum_erase_add _ _ (mem_univ j), ten,
      sum_congr rfl (fun i hi => six i (mem_erase.mp hi).1)]
    norm_num [card_erase_of_mem (mem_univ j)]

/-- At a multiple of four the error from twice a sign has magnitude at least two. -/
theorem sites_card (hu : Signs u) (pu : MixedProfile H u) : (sites H u).card ≤ 4 := by
  have cost : ∑ _ ∈ sites H u, (4 : ℤ) ≤ ∑ j, err H u j ^ 2 := by
    refine le_trans (b := ∑ j ∈ sites H u, err H u j ^ 2) (sum_le_sum ?_)
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => sq_nonneg _))
    intro j hj
    have hd := (mem_filter.mp hj).2
    have bound : 2 ≤ |err H u j| := by
      change 2 ≤ |2 * u j - G H u j|
      rw [le_abs]
      rcases hu j with h | h <;> omega
    exact sq_le_sq.mpr (by simpa using bound : |(2 : ℤ)| ≤ |err H u j|)
  rw [sum_const, nsmul_eq_mul] at cost
  have := err_sq H hu pu
  omega

private theorem four_product (s : Fin 4 → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    ((∏ i, s i) = 1 ∨ (∏ i, s i) = -1) ∧ (4 ∣ ∑ i, s i ↔ ∏ i, s i = 1) := by
  rw [Fin.prod_univ_four, Fin.sum_univ_four]
  rcases hs 0 with b | b <;> rcases hs 1 with c | c <;>
    rcases hs 2 with d | d <;> rcases hs 3 with e | e <;>
    rw [b, c, d, e] <;> decide

theorem parity_sign (u : Tail) : parity H u = 1 ∨ parity H u = -1 :=
  (four_product _ (a_sign H u)).1

private theorem column_sign (j : Fin 16) :
    (∏ i, W H i j) = 1 ∨ (∏ i, W H i j) = -1 :=
  (four_product (fun i => W H i j) (fun i => H.signs (Fin.natAdd 12 i) j)).1

/-- The sites are exactly the columns whose four-row product equals the
product of the coefficient signs. This does not need a profile hypothesis. -/
theorem mem_sites (u : Tail) (j : Fin 16) :
    j ∈ sites H u ↔ parity H u = ∏ i, W H i j := by
  have h := (four_product (fun i => a H u i * W H i j) (by
    intro i
    have hw : Signs (W H i) := H.signs _
    rcases a_sign H u i with e | e <;> rcases hw j with f | f <;> rw [e, f] <;> decide)).2
  rw [prod_mul_distrib] at h
  simp only [sites, mem_filter, mem_univ, true_and, G, combine, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, h, parity]
  have hp : (∏ i, a H u i) = 1 ∨ (∏ i, a H u i) = -1 := parity_sign H u
  rcases hp with e | e <;> rcases column_sign H j with f | f <;> rw [e, f] <;> decide

theorem sites_compl (diff : parity H u ≠ parity H v) : sites H u = (sites H v)ᶜ := by
  ext j
  rw [mem_compl, mem_sites, mem_sites]
  have := parity_sign H u
  have := parity_sign H v
  have := column_sign H j
  omega

/-- Opposite products would partition sixteen sites into two sets of size at most four. -/
theorem parity_eq (hu : Signs u) (pu : MixedProfile H u) (hv : Signs v)
    (pv : MixedProfile H v) : parity H u = parity H v := by
  by_contra diff
  have left := sites_card H hu pu
  have right := sites_card H hv pv
  rw [sites_compl H diff, card_compl, Fintype.card_fin] at left
  omega

theorem sites_eq (hu : Signs u) (pu : MixedProfile H u) (hv : Signs v)
    (pv : MixedProfile H v) : sites H u = sites H v := by
  ext j
  rw [mem_sites, mem_sites, parity_eq H hu pu hv pv]

/-- At a mismatch the two squared errors from a common centre cost at
least eight, irrespective of the signs of either correction. -/
private theorem mismatch_cost (x y g : ℤ) (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    8 * (if x ≠ y then 1 else 0) ≤ (2 * x - g) ^ 2 + (2 * y - g) ^ 2 := by
  have h : (2 * x - g) ^ 2 + (2 * y - g) ^ 2 =
      8 * (if x ≠ y then 1 else 0) + 2 * (x + y - g) ^ 2 := by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num <;> ring
  rw [h]
  exact le_add_of_nonneg_right (mul_nonneg (by decide) (sq_nonneg _))

theorem same_G_dist (hu : Signs u) (pu : MixedProfile H u) (hv : Signs v)
    (pv : MixedProfile H v) (same : G H u = G H v) : hammingDist u v ≤ 4 := by
  have cost : ∑ j, 8 * (if u j ≠ v j then (1 : ℤ) else 0) ≤
      ∑ j, (err H u j ^ 2 + err H v j ^ 2) := by
    refine sum_le_sum fun j _ => ?_
    rw [err, err, same]
    exact mismatch_cost _ _ _ (hu j) (hv j)
  rw [← Finset.mul_sum, sum_boole, sum_add_distrib] at cost
  have := err_sq H hu pu
  have := err_sq H hv pv
  unfold hammingDist
  omega

theorem signs_dot (hu : Signs u) (hv : Signs v) :
    u ⬝ᵥ v = 16 - 2 * (hammingDist u v : ℤ) := by
  have point (j) : u j * v j = 1 - 2 * (if u j ≠ v j then 1 else 0) := by
    rcases hu j with x | x <;> rcases hv j with y | y <;> rw [x, y] <;> decide
  simp only [dotProduct, point, sum_sub_distrib, ← Finset.mul_sum, sum_boole, hammingDist]
  simp

/-- Representatives with first coefficient +1. The fourth coefficient
is fixed by the required product p and the two middle signs. -/
def pattern (p : ℤ) : Fin 4 → Fin 4 → ℤ :=
  ![![1, 1, 1, p], ![1, 1, -1, -p], ![1, -1, 1, -p], ![1, -1, -1, p]]

/-- Four doubled rows. Dividing by two would give squared length 16. -/
def rotated (p : ℤ) (i : Fin 4) : Tail := combine H (pattern p i)

theorem rotated_dot {p : ℤ} (hp : p = 1 ∨ p = -1) (i j : Fin 4) :
    rotated H p i ⬝ᵥ rotated H p j = if i = j then 64 else 0 := by
  have gram : ∀ k l, pattern p k ⬝ᵥ pattern p l = if k = l then 4 else 0 := by
    simp only [dotProduct, Fin.sum_univ_four]
    rcases hp with rfl | rfl <;> decide
  rw [rotated, rotated, combine_dot, gram]
  split <;> decide

private theorem pattern_cover (s : Fin 4 → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    ∃ i, s = pattern (∏ k, s k) i ∨ s = -pattern (∏ k, s k) i := by
  have vec : s = ![s 0, s 1, s 2, s 3] := by
    funext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi with rfl | rfl | rfl | rfl <;> rfl
  rw [Fin.prod_univ_four]
  rcases hs 0 with b | b <;> rcases hs 1 with c | c <;>
    rcases hs 2 with d | d <;> rcases hs 3 with e | e <;>
    rw [b, c, d, e] at vec ⊢ <;> rw [vec] <;> simp only [funext_iff] <;> decide

def directions (p : ℤ) : Finset Tail :=
  univ.biUnion fun i => {rotated H p i, -rotated H p i}

theorem G_mem (u : Tail) : G H u ∈ directions H (parity H u) := by
  obtain ⟨i, hi⟩ := pattern_cover _ (a_sign H u)
  refine mem_biUnion.mpr ⟨i, mem_univ i, ?_⟩
  change a H u = pattern (parity H u) i ∨ a H u = -pattern (parity H u) i at hi
  rw [mem_insert, mem_singleton, G]
  rcases hi with h | h
  · exact Or.inl (congrArg (combine H) h)
  · right
    rw [h]
    simp only [rotated, combine, Pi.neg_apply, neg_smul, sum_neg_distrib]

/-- Each doubled row gives two distinct signs. Orthogonality keeps the
four pairs disjoint. -/
theorem directions_card {p : ℤ} (hp : p = 1 ∨ p = -1) :
    (directions H p).card = 8 := by
  have two (i : Fin 4) : ({rotated H p i, -rotated H p i} : Finset Tail).card = 2 := by
    apply card_pair
    intro eq
    have h := congrArg (fun w => rotated H p i ⬝ᵥ w) eq
    simp [dotProduct_neg, rotated_dot H hp] at h
  rw [directions, card_biUnion]
  · simp [two]
  · intro i _ j _ ne
    refine disjoint_left.mpr fun w hi hj => ?_
    simp only [mem_insert, mem_singleton] at hi hj
    have zero : rotated H p i ⬝ᵥ w = 0 := by
      rcases hj with e | e <;> simp [e, dotProduct_neg, rotated_dot H hp, ne]
    rcases hi with e | e <;> simp [e, dotProduct_neg, rotated_dot H hp] at zero

variable (E : Finset Tail) (tails : ∀ u ∈ E, Signs u)
    (mixed : ∀ u ∈ E, MixedProfile H u)
    (pair : ∀ u ∈ E, ∀ v ∈ E, u ≠ v → u ⬝ᵥ v ≤ 4)

include tails mixed

/-- The product is common even without pairwise separation. For an
empty family either parity works. -/
theorem common_parity :
    ∃ p : ℤ, (p = 1 ∨ p = -1) ∧ ∀ u ∈ E, parity H u = p := by
  rcases E.eq_empty_or_nonempty with empty | ⟨v, hv⟩
  · exact ⟨1, Or.inl rfl, by simp [empty]⟩
  exact ⟨parity H v, parity_sign H v,
    fun u hu => parity_eq H (tails u hu) (mixed u hu) (tails v hv) (mixed v hv)⟩

include pair in
/-- A common signed row forces distance at most four, whereas distinct
tails in E must have distance at least six. -/
theorem G_injOn : Set.InjOn (G H) E := by
  intro u hu v hv same
  by_contra ne
  have d := same_G_dist H (tails u hu) (mixed u hu) (tails v hv) (mixed v hv) same
  have sep := pair u hu v hv ne
  rw [signs_dot (tails u hu) (tails v hv)] at sep
  omega

/-- One four-row frame suffices for the whole family, including the empty case. -/
theorem common_rotation :
    ∃ p : ℤ, (p = 1 ∨ p = -1) ∧ Set.MapsTo (G H) E (directions H p) := by
  obtain ⟨p, hp, common⟩ := common_parity H E tails mixed
  refine ⟨p, hp, fun u hu => ?_⟩
  rw [← common u hu]
  exact G_mem H u

include pair in
/-- Separated mixed extras occupy distinct signed directions of the common rotation. -/
theorem mixed_le_eight : E.card ≤ 8 := by
  obtain ⟨p, hp, maps⟩ := common_rotation H E tails mixed
  exact (card_le_card_of_injOn (G H) maps (G_injOn H E tails mixed pair)).trans_eq
    (directions_card H hp)

end AutoMath.Cwc1889ElevenRotation
