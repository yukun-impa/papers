import AutoMath.Schur46UTwoFinite
import AutoMath.Schur46UAffineTwo

/-!
# The (4,6,u) threshold with at most two summand values

Separate the affine replay from the reduction and the two fixed boards.
The unrestricted threshold reproduces Yong's value.
-/

namespace AutoMath.Schur46U.TwoFinite

/-- Every board at or above the threshold has a witness in the initial
segment of length 17u−1, with at most two distinct summand values. -/
theorem schur46_two (u n : Nat) (hu : 6 ≤ u) (le : 17*u - 1 ≤ n)
    (f : Fin n → Fin 3) : TwoSum (u-1) f :=
  two_of_affine TwoSites.affine_unsat u n hu le f

/-- On Fin n the integer at index i is i.val + 1. Repetitions are allowed
in each of the three unrestricted lists, and n may be zero. -/
theorem schur46_finite (u n : Nat) (hu : 6 ≤ u) :
    (∀ f : Fin n → Fin 3, BoardSum f 0 3 ∨ BoardSum f 1 5 ∨ BoardSum f 2 (u-1)) ↔
      17*u - 1 ≤ n :=
  finite_iff_of_affine TwoSites.affine_unsat u n hu

/-- Restricting the summands to two constant blocks gives the same threshold. -/
theorem schur46_two_iff (u n : Nat) (hu : 6 ≤ u) :
    (∀ f : Fin n → Fin 3, TwoSum (u-1) f) ↔ 17*u - 1 ≤ n :=
  ⟨fun h => (schur46_finite u n hu).mp fun f => (h f).solution,
   schur46_two u n hu⟩

end AutoMath.Schur46U.TwoFinite
