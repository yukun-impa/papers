import AutoMath.Schur47UAffineTwoBlocks

/-! One refutation for all M = 10+X. No constraint orders the two green values. -/
namespace AutoMath.Schur47U.TwoSites

theorem affine_unsat : Unsat :=
  AffineTwo.refute (last := 56453) AffineTwo.allRows (by decide +kernel)

theorem two_from_ten (X : Nat) (f : Nat → Fin 3) : HasTwo (10+X) f :=
  upper_of_unsat affine_unsat X f

end AutoMath.Schur47U.TwoSites
