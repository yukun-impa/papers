import AutoMath.CyclicNestedOddAll
import AutoMath.CyclicNestedEvenSmall
import AutoMath.CyclicNestedEvenWindow

namespace CyclicRamsey
open AutoMath AutoMath.CyclicNestedSixCore
open AutoMath.CyclicNestedOdd (RedNest)

/-- The threshold for k matching edges and a path on b vertices. -/
def threshold (k b : Nat) :=
  if k % 2 = 1 then k * (b-1) + 1 else (k-1) * (b-1) + 2

/-- Every colouring forces one target at the threshold.
A single colouring avoids both one vertex below it. -/
theorem exact (k b : Nat) (hk : 3 ≤ k) (hb : 5 ≤ b) :
    (∀ R, SymmetricOn (threshold k b) R →
      RedNest k (threshold k b) R ∨ Blue (threshold k b) b R) ∧
    (∃ R, Graph (threshold k b - 1) R ∧
      ¬ RedNest k (threshold k b - 1) R ∧ ¬ Blue (threshold k b - 1) b R) := by
  unfold threshold
  by_cases odd : k % 2 = 1
  · rw [ite_eq_left odd]
    exact CyclicNestedOddAll.odd_solution k b odd hk (by omega) (by omega)
  · rw [ite_eq_right odd]
    by_cases small : b ≤ 6
    · exact CyclicNestedEvenSmall.solution k b (by omega) (by omega) ⟨hb, small⟩
    · exact CyclicNestedEvenWindow.solution k b (by omega) (by omega) (by omega)

#print axioms exact
end CyclicRamsey
