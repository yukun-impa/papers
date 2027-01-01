import AutoMath.Schur44UOrderedThirteenWords
import AutoMath.Schur44UOrderedM13G1
import AutoMath.Schur44UOrderedM13G245
import AutoMath.Schur44UOrderedM13G2410
import AutoMath.Schur44UOrderedM13G258
import AutoMath.Schur44UOrderedM13G2810

/-!
# The first board where one green copy can be omitted

For (4,4,M+1) let r count copies of the larger summand, allowing ties.
Three words require a forcing predicate at M = 13 to meet {1,2},
{1,4,8} and {1,5,10}. Each minimal way to meet them has a checked
refutation of avoidance. Earlier boards all require r = 1.
-/

namespace AutoMath.Schur44U.Ordered

-- Check both short coefficients, the final site and the ordered green rule.
-- On the diagonal the two green masks agree but only r = 2 is allowed here.
private theorem input_controls :
    valid 13 [1] (.two 0 1 1 3 0) = true ∧ valid 13 [1] (.two 0 1 2 4 0) = true ∧
    valid 13 [1] (.two 0 1 1 3 1) = true ∧ valid 13 [1] (.two 0 1 2 4 1) = true ∧
    valid 13 [1] (.two 0 140 1 152 2) = true ∧ valid 13 [1] (.two 0 141 1 153 2) = false ∧
    valid 13 [2,4,5] (.two 1 0 2 23 2) = false ∧
    AutoMath.Schur46U.AffineTwo.inputMask (.two 0 0 2 12 2) =
      AutoMath.Schur46U.AffineTwo.inputMask (.two 0 0 1 12 2) ∧
    valid 13 [2,4,5] (.two 0 0 2 12 2) = true ∧
    valid 13 [2,4,5] (.two 0 0 1 12 2) = false := by decide +kernel

/-- The full pointwise criterion on [1,153], for arbitrary G. -/
theorem board13 (G : Nat → Prop) :
    BoardForces 13 G ↔ G 1 ∨ (G 2 ∧ (G 4 ∨ G 8) ∧ (G 5 ∨ G 10)) := by
  rw [board_iff]
  refine ⟨Thirteen.necessary, ?_⟩
  rintro (one | ⟨two, four | eight, five | ten⟩)
  · exact M13G1.refute.mono (by simp [one])
  · exact M13G245.refute.mono (by simp [two,four,five])
  · exact M13G2410.refute.mono (by simp [two,four,ten])
  · exact M13G258.refute.mono (by simp [two,eight,five])
  · exact M13G2810.refute.mono (by simp [two,eight,ten])

theorem one_before_thirteen (M : Nat) (lo : 3 ≤ M) (hi : M ≤ 12) (G : Nat → Prop) :
    BoardForces M G → G 1 :=
  fun force => Thirteen.earlier lo hi ((board_iff M G).mp force)

/-- There is a forcing predicate omitting 1 at 13, and any board in
the range M ≥ 3 admitting such a predicate has M ≥ 13. -/
theorem first_without_one :
    (∃ G : Nat → Prop, BoardForces 13 G ∧ ¬ G 1) ∧
    ∀ M ≥ 3, (∃ G : Nat → Prop, BoardForces M G ∧ ¬ G 1) → 13 ≤ M := by
  constructor
  · exact ⟨(· ∈ [2,4,5]), (board13 _).mpr (by decide), by decide⟩
  · rintro M lo ⟨G,force,omitOne⟩
    by_cases hi : M ≤ 12
    · exact (omitOne (one_before_thirteen M lo hi G force)).elim
    · omega

end AutoMath.Schur44U.Ordered
