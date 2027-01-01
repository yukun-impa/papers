import AutoMath.Schur47UTwoUpper
import AutoMath.Schur47UFixedTwoM6
import AutoMath.Schur47UFixedTwoM7
import AutoMath.Schur47UFixedTwoM8
import AutoMath.Schur47UFixedTwoM9
import AutoMath.Schur47UAffineTwo

namespace AutoMath.Schur47U

/-- The fixed boards end at M=9. The affine evaluation at X=0 starts
at the next board, M=10. Both give two nonempty blocks, possibly equal. -/
theorem TwoSites.upper (M : ℕ) (hM : 6 ≤ M) (f : Coloring) : TwoSites.HasTwo M f := by
  by_cases h : 10 ≤ M
  · rw [← Nat.add_sub_of_le h]
    exact TwoSites.upper_of_unsat TwoSites.affine_unsat (M-10) f
  rcases (show M = 6 ∨ M = 7 ∨ M = 8 ∨ M = 9 by omega) with rfl | rfl | rfl | rfl
  · exact FixedTwo.M6.refute f
  · exact FixedTwo.M7.refute f
  · exact FixedTwo.M8.refute f
  · exact FixedTwo.M9.refute f

/-- Every colouring of [1,N] forces a monochromatic sum using at most two
distinct summand values exactly when N ≥ 20u−1. The respective numbers
of summands are 3, 6 and u−1. -/
theorem schur47_two_iff (u N : ℕ) (hu : 7 ≤ u) :
    ForcesTwo (u-1) N ↔ 20*u-1 ≤ N := by
  have hM : 6 ≤ u-1 := by omega
  rw [← show Board (u-1) = 20*u-1 by unfold Board; omega]
  exact forcesTwo_iff_of_upper hM (TwoSites.upper _ hM) N

end AutoMath.Schur47U
