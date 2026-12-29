import AutoMath.Schur44UTwoFinite
import AutoMath.Schur44UTwoFixed
import AutoMath.Schur44UTwoAffine

/-!
# Exact (4,4,u) threshold with at most two summand values

The two refutations cover M=3 and M=4+X including X=0. The unrestricted
threshold reproduces Yong's value.
-/

namespace AutoMath.Schur44U.TwoFinite

open AutoMath.Schur46U.TwoFinite (BoardSum)

/-- On a larger board the target is still at most 11u−1. -/
theorem schur44_two (u n : Nat) (hu : 4 ≤ u) (le : 11*u - 1 ≤ n)
    (f : Fin n → Fin 3) : TwoSum (u-1) f :=
  two_of_both Fixed.unsat Affine.unsat (by omega) (by unfold board; omega) f

/-- Unrestricted repeated summands, with index i representing i.val + 1.
This includes the empty board. -/
theorem schur44_finite (u n : Nat) (hu : 4 ≤ u) :
    (∀ f : Fin n → Fin 3, BoardSum f 0 3 ∨ BoardSum f 1 3 ∨ BoardSum f 2 (u-1)) ↔
      11*u - 1 ≤ n := by
  constructor
  · intro force
    exact Nat.le_of_not_lt fun small =>
      lower_bound (M := u-1) (n := n) (by omega) (by unfold board; omega) (force _)
  · exact fun le f => (schur44_two u n hu le f).solution

/-- Requiring two nonempty constant blocks preserves the exact threshold. -/
theorem schur44_two_iff (u n : Nat) (hu : 4 ≤ u) :
    (∀ f : Fin n → Fin 3, TwoSum (u-1) f) ↔ 11*u - 1 ≤ n :=
  ⟨fun h => (schur44_finite u n hu).mp fun f => (h f).solution,
   schur44_two u n hu⟩

end AutoMath.Schur44U.TwoFinite
