import AutoMath.Cwc1889ElevenBudget
import Batteries.Tactic.OpenPrivate

/-! All extra sign tails for eleven complementary pairs. In one completion,
the tails hitting an appended signed row at level 14 use the ordinary
budget. The others use the rotated budget in that same completion. -/

namespace AutoMath.Cwc1889ElevenExtras

open Finset Matrix Cwc1889Opposite Cwc1889Eleven Cwc1889ElevenProduct Cwc1889ElevenBudget
open private count_hits weighted_hits direction neg_signs from AutoMath.Cwc1889Extras
open private three_dots from AutoMath.Cwc1889ElevenProduct

set_option autoImplicit false

/-- Count level-eight opposite hits and level-fourteen ordinary extras
on both signs of each of the four appended rows. -/
theorem ordinary_le_32 (H : Frame) (firstH : H.ones = 0) (F : Rows)
    (keep : ∀ r : Fin 12, H.H (Fin.castAdd 4 r) = F r)
    (B : Finset Tail) (tails : ∀ z ∈ B, Signs z)
    (balanced : ∀ z ∈ B, ∑ j, z j = 0)
    (pair : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x ⬝ᵥ y ≤ 0)
    (small : ∀ z ∈ B, ∀ r : Fin 12, r ≠ 0 → |F r ⬝ᵥ z| ≤ 4)
    (M : Finset Tail) (extras : ∀ u ∈ M, Signs u)
    (hit : ∀ u ∈ M, ∃ i, 14 ≤ |W H i ⬝ᵥ u|)
    (sep : ∀ u ∈ M, ∀ v ∈ M, u ≠ v → u ⬝ᵥ v ≤ 4)
    (cross : ∀ u ∈ M, ∀ z ∈ B, u ⬝ᵥ z ≤ 4) :
    B.card + 4 * M.card ≤ 32 := by
  let Q := univ.image (Fin.castAdd 4 : Fin 12 → Fin 16)
  let R := univ \ Q
  have size : Q.card = 12 := by
    dsimp only [Q]
    rw [card_image_of_injective _ (Fin.castAdd_injective _ _), card_univ, Fintype.card_fin]
  have eight : (R ×ˢ (univ : Finset Bool)).card = 8 := by
    dsimp only [R]
    rw [card_product, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      size, card_univ, Fintype.card_bool]
  have b := count_hits H R B 8 (by
    intro z hz
    have h := H.signed_hit (Q.erase H.ones) (tails z hz) (balanced z hz) (by
      intro i hi
      obtain ⟨ne, hq⟩ := mem_erase.mp hi
      obtain ⟨r, _, rfl⟩ := mem_image.mp hq
      rw [keep]
      apply small z hz r
      rintro rfl
      exact ne firstH.symm)
    have mem : H.ones ∈ Q := by
      rw [firstH]
      exact mem_image_of_mem (Fin.castAdd 4) (mem_univ (0 : Fin 12))
    rwa [insert_erase mem] at h)
  have m := count_hits H R M 14 (by
    intro u hu
    obtain ⟨i, high⟩ := hit u hu
    refine ⟨Fin.natAdd 12 i, mem_sdiff.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · intro h
      obtain ⟨r, _, eq⟩ := mem_image.mp h
      have := congrArg Fin.val eq
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    · rw [neg_dotProduct]
      rw [W, le_abs] at high
      omega)
  refine (Nat.add_le_add b (Nat.mul_le_mul_left 4 m)).trans ?_
  rw [Finset.mul_sum, ← sum_add_distrib]
  calc
    _ ≤ ∑ _d ∈ R ×ˢ (univ : Finset Bool), 4 := by
      refine sum_le_sum fun d _ => weighted_hits tails pair extras sep cross ?_
      unfold direction
      split
      · exact H.signs _
      · exact neg_signs (H.signs _)
    _ = 32 := by rw [sum_const, eight]; rfl

/-- The constant dot and a dot of magnitude ten sum to zero modulo
four. With the constant dot bounded by two, its magnitude must be two. -/
theorem sum_of_ten (H : Frame) (firstH : H.ones = 0) {u : Tail} (hu : Signs u)
    (tiny : |∑ j, u j| ≤ 2) {k : Fin 4} (ten : |W H k ⬝ᵥ u| = 10) :
    |∑ j, u j| = 2 := by
  have ne : Fin.natAdd 12 k ≠ H.ones := by
    rw [firstH]
    intro e
    have := congrArg Fin.val e
    simp at this
  have h := three_dots (H.signs (Fin.natAdd 12 k)) (H.signs H.ones) hu
  rw [Cwc1889Extras.rows_orthogonal H ne, H.normalized, one_dotProduct] at h
  rw [W, abs_eq (by decide : (0 : ℤ) ≤ 10)] at ten
  rw [abs_le] at tiny
  rw [abs_eq (by decide : (0 : ℤ) ≤ 2)]
  omega

/-- A missed ordinary hit gives the mixed profile and the cross bound
required on its assigned direction. -/
theorem mixed_extra_of_no_hit (H : Frame) (firstH : H.ones = 0) (F : Rows)
    (keep : ∀ r : Fin 12, H.H (Fin.castAdd 4 r) = F r) (first : F 0 = 1)
    (B : Finset Tail) {u : Tail} (hu : Signs u) (tiny : ∀ r, |F r ⬝ᵥ u| ≤ 2)
    (cross : ∀ z ∈ B, u ⬝ᵥ z ≤ if (∑ j, u j) = 0 then 4 else 2)
    (miss : ∀ i, |W H i ⬝ᵥ u| < 14) : MixedExtra H B u := by
  rcases mixed_of_no_hit H F keep u hu tiny miss with eight | ten
  · exact Or.inl ⟨eight, fun z hz => (cross z hz).trans (by split <;> decide)⟩
  refine Or.inr ⟨ten, ?_⟩
  obtain ⟨k, hk, _⟩ := ten
  have small := tiny 0
  rw [first, one_dotProduct] at small
  have bu := sum_of_ten H firstH hu small hk
  have ne : (∑ j, u j) ≠ 0 := by
    intro h
    rw [h, abs_zero] at bu
    contradiction
  exact ⟨bu, fun z hz => by simpa only [ite_eq_right ne] using cross z hz⟩

section Families

variable (F : Rows) (signs : ∀ i, Signs (F i)) (first : F 0 = 1)
    (rows : F * Fᵀ = (16 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ))
    (B : Finset Tail) (tails : ∀ z ∈ B, Signs z)
    (balanced : ∀ z ∈ B, ∑ j, z j = 0)
    (pair : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x ⬝ᵥ y ≤ 0)
    (small : ∀ z ∈ B, ∀ r : Fin 12, r ≠ 0 → |F r ⬝ᵥ z| ≤ 4)
    (A : Finset Tail) (extras : ∀ u ∈ A, Signs u)
    (tiny : ∀ u ∈ A, ∀ r, |F r ⬝ᵥ u| ≤ 2)
    (sep : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → u ⬝ᵥ v ≤ 4)

include signs first rows tails balanced pair small extras tiny sep

/-- Eleven representative rows and the constant suffice. A includes all
extras, with a stronger cross bound for those that are unbalanced. -/
theorem total_le_26_of_rows
    (cross : ∀ u ∈ A, ∀ z ∈ B, u ⬝ᵥ z ≤ if (∑ j, u j) = 0 then 4 else 2) :
    B.card + A.card ≤ 26 := by
  obtain ⟨H, firstH, keep⟩ := Cwc1889ElevenCompletion.complete F signs first rows
  let E := A.filter fun u => ∀ i, |W H i ⬝ᵥ u| < 14
  have sub : E ⊆ A := filter_subset _ _
  have out : A \ E ⊆ A := sdiff_subset
  have ordinary : B.card + 4 * (A \ E).card ≤ 32 := by
    refine ordinary_le_32 H firstH F keep B tails balanced pair small (A \ E)
      (fun u hu => extras u (out hu)) ?_
      (fun u hu v hv => sep u (out hu) v (out hv)) ?_
    · intro u hu
      by_contra none
      exact (mem_sdiff.mp hu).2 (mem_filter.mpr
        ⟨out hu, fun i => lt_of_not_ge fun h => none ⟨i, h⟩⟩)
    · exact fun u hu z hz => (cross u (out hu) z hz).trans (by split <;> decide)
  rw [← card_sdiff_add_card_eq_card sub, ← add_assoc]
  rcases E.eq_empty_or_nonempty with empty | nonempty
  · have zero := card_eq_zero.mpr empty
    have := Cwc1889ElevenParity.opposite_le_24 F signs first rows B tails balanced pair small
    omega
  refine total_le_26 H firstH F keep signs first rows B tails balanced pair small E
    nonempty (fun u hu => extras u (sub hu)) ?_
    (fun u hu v hv => sep u (sub hu) v (sub hv)) _ ordinary
  intro u hu
  exact mixed_extra_of_no_hit H firstH F keep first B (extras u (sub hu)) (tiny u (sub hu))
    (cross u (sub hu)) (mem_filter.mp hu).2

/-- A uniform cross bound of four also suffices. For an unbalanced u,
the constant dot is even, nonzero and at most two in magnitude.
The dot against a balanced z is then two modulo four. -/
theorem total_le_26_of_cross_le_four
    (cross : ∀ u ∈ A, ∀ z ∈ B, u ⬝ᵥ z ≤ 4) :
    B.card + A.card ≤ 26 := by
  refine total_le_26_of_rows F signs first rows B tails balanced pair small A extras tiny sep ?_
  intro u hu z hz
  have bound := cross u hu z hz
  split
  · exact bound
  have one : Signs (1 : Tail) := fun _ => Or.inl rfl
  have even := three_dots (extras u hu) (extras u hu) one
  rw [dotProduct_one, (extras u hu).self_dot] at even
  have h := three_dots (extras u hu) (tails z hz) one
  rw [dotProduct_one, dotProduct_one, balanced z hz] at h
  have s := tiny u hu 0
  rw [first, one_dotProduct, abs_le] at s
  omega

end Families

end AutoMath.Cwc1889ElevenExtras
