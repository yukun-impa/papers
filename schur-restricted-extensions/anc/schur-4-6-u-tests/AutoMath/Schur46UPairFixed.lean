import AutoMath.Schur46UPairFixedM5
import AutoMath.Schur46UPairFixedM6
import AutoMath.Schur46UPairFixedM7
import AutoMath.Schur46UPairFixedM8
import AutoMath.Schur46UPairFixedM9
import AutoMath.Schur46UPairFixedM10

namespace AutoMath.Schur46U.PairFixed

/-- On each of the six boards [1,17M+16], even a cover by possibly
overlapping colours forces a two-value sum. For green, the coefficient
of b in (M-r)a + rb with a ≤ b can be required to be 1 or 4. -/
theorem fixed (M : Nat) (lo : 5 ≤ M) (hi : M ≤ 10)
    (C : FixedCaps.Sites) (cover : FixedCaps.Cover M C) :
    ∃ c a b r, FixedCaps.Triple M C c a b r ∧ (c = 2 → r = 1 ∨ r = 4) := by
  rcases (show M = 5 ∨ M = 6 ∨ M = 7 ∨ M = 8 ∨ M = 9 ∨ M = 10 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact M5.refute C cover
  · exact M6.refute C cover
  · exact M7.refute C cover
  · exact M8.refute C cover
  · exact M9.refute C cover
  · exact M10.refute C cover

end AutoMath.Schur46U.PairFixed
