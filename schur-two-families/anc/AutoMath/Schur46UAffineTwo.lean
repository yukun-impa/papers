import AutoMath.Schur46UAffineTwoBlocks

/-! The third premise of `upper_of_three` for every M = 7 + X. -/

namespace AutoMath.Schur46U.TwoSites

open AffineTwo

theorem affine_unsat : Unsat affine :=
  refute (last := 39773) allRows (by decide +kernel)

end AutoMath.Schur46U.TwoSites
