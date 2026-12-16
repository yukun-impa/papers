import AutoMath.LatinSquareMPFFourCheck
import AutoMath.LatinSquareMPFFourNorm
import AutoMath.LatinSquareMPFFive
import AutoMath.LatinSquareMPFSeven
import AutoMath.LatinAbelianMPF

/-! # Exact matrix products for Latin square graphs at every order ≥ 2

Use the degree constraints at orders two and three, the two normal forms
at order four, and the local obstructions at orders five and six. The
previous results from order seven and for abelian autotopisms then give
the two unrestricted criteria. All imports ultimately use only Init. -/

namespace AutoMath.LatinSquareMPF
open AutoMath.QuadrangleMPF

/-- At order two the factors need four distinct neighbours at each cell. -/
theorem latin_no_mpf_two {L : Fin 2 → Fin 2 → Fin 2} (hL : IsLatin L) :
    ¬ HasMPF (latinGraph L) := by
  intro h
  let S := latinNet L hL
  obtain ⟨H,K,a,b,hH,hK,hp,ha,hb,le,ab⟩ := S.ordered_factors (by decide) 0 h
  have dis (y) (hy : H 0 y = true) : K 0 y = false := by
    cases e : K 0 y
    · rfl
    exact ((hp 0 0).2.2 (S.simple.irrefl 0) y ⟨hy, (hK.symm _ _).trans e⟩).elim
  have bound : cnt (fun y => H 0 y || K 0 y) ≤ cnt (fun y : Fin (2*2) => !decide (y = 0)) := by
    apply cnt_le
    intro y hy
    by_cases e : y = 0
    · simp [e, hH.irrefl, hK.irrefl] at hy
    · simp [e]
  rw [cnt_or_eq _ _ dis, ha, hb] at bound
  have c := cnt_compl (fun y : Fin (2*2) => decide (y = 0))
  rw [cnt_eq_one_point] at c
  change a * b = 3 at ab
  have small : a < 2 := by omega
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
  · simp at ab
  · omega

/-- At order three both factors would have even degree, with product six. -/
theorem latin_no_mpf_three {L : Fin 3 → Fin 3 → Fin 3} (hL : IsLatin L) :
    ¬ HasMPF (latinGraph L) := by
  intro h
  let S := latinNet L hL
  obtain ⟨H,K,a,b,hH,hK,_,ha,hb,le,ab⟩ := S.ordered_factors (by decide) 0 h
  have ea := odd_regular_even (by decide) hH ha
  have eb := odd_regular_even (by decide) hK hb
  change a * b = 6 at ab
  have small : a < 3 := Nat.lt_of_not_ge fun ge => by
    have : 3 * 3 ≤ a * b := Nat.mul_le_mul ge (Nat.le_trans ge le)
    omega
  rcases (show a = 0 ∨ a = 2 by omega) with rfl | rfl
  · simp at ab
  · omega

/-- At order four the Klein table supplies the autotopism and the cyclic
table is excluded by a kernel check on at most three rows per branch. -/
theorem latin_mpf_iff_four {L : Fin 4 → Fin 4 → Fin 4} (hL : IsLatin L) :
    HasMPF (latinGraph L) ↔ ∃ f g e, FpfInvolAutotopism L f g e := by
  refine ⟨fun h => ?_, fun ⟨_,_,_,a⟩ => mpf_of_autotopism hL a⟩
  obtain ⟨B,r,c,e,kind,copy⟩ := Four.normalize hL
  rcases kind with rfl | rfl
  · exact Four.push copy Four.klein_aut
  · exact (Four.no_cyclic (Four.pull copy h)).elim

/-- For every Latin square of order at least two, its graph factors over
simple graphs exactly when an autotopism by three fixed-point-free
involutions exists. At order one the graph factors trivially. -/
theorem latin_mpf_iff_all {m : Nat} {L : Fin m → Fin m → Fin m} (hL : IsLatin L)
    (hm : 2 ≤ m) :
    HasMPF (latinGraph L) ↔ ∃ f g e, FpfInvolAutotopism L f g e := by
  by_cases large : 7 ≤ m
  · exact latin_mpf_iff_seven hL large
  refine ⟨fun h => ?_, fun ⟨_,_,_,a⟩ => mpf_of_autotopism hL a⟩
  rcases (show m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 by omega) with
    rfl | rfl | rfl | rfl | rfl
  · exact (latin_no_mpf_two hL h).elim
  · exact (latin_no_mpf_three hL h).elim
  · exact (latin_mpf_iff_four hL).mp h
  · exact (latin_no_mpf_five hL h).elim
  · exact (latin_no_mpf_six hL h).elim

end AutoMath.LatinSquareMPF

namespace AutoMath.LatinAbelianMPF
open AutoMath.QuadrangleMPF AutoMath.LatinSquareMPF

/-- The graph of a nontrivial finite abelian group table factors exactly
when the group contains two distinct elements of order two. -/
theorem abelian_mpf_iff_all {m : Nat} (L : Fin m → Fin m → Fin m) (z : Fin m)
    (assoc : ∀ x y t, L (L x y) t = L x (L y t)) (comm : ∀ x y, L x y = L y x)
    (zero : ∀ x, L x z = x) (inv : ∀ x, ∃ y, L x y = z) (hm : 2 ≤ m) :
    HasMPF (latinGraph L) ↔
      ∃ u v, u ≠ z ∧ v ≠ z ∧ u ≠ v ∧ L u u = z ∧ L v v = z := by
  let G : Laws L z := ⟨assoc, comm, zero, inv⟩
  exact (latin_mpf_iff_all G.isLatin hm).trans (abelian_autotopism_iff L z assoc comm zero inv)

end AutoMath.LatinAbelianMPF
