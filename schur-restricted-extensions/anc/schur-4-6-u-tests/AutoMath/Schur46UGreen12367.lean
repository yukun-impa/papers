import AutoMath.Schur46UGreen12367M5
import AutoMath.Schur46UGreen12367M7
import AutoMath.Schur46UGreen12367Blocks
import AutoMath.Schur46UGreenTests

/-!
# Board 6 cannot be replaced by any collection of other boards

The green predicate {1,2,3,6,7} misses the required pair {4,5} at 6.
Fixed refutations at 5 and 7 and one affine refutation from 8 onwards
show that this is its only failure. This removes the membership
hypothesis from `green_tests_iff`.
-/

namespace AutoMath.Schur46U.GreenSets

/-- The sole exception on the domain M ≥ 5 is board 6. -/
theorem forces_12367_iff (M : Nat) (lo : 5 ≤ M) :
    Forces M (· ∈ [1,2,3,6,7]) ↔ M ≠ 6 := by
  constructor
  · intro force eq
    subst M
    exact (by decide : ¬ (4 ∈ [1,2,3,6,7] ∨ 5 ∈ [1,2,3,6,7])) (necessary6 force).2.2
  · intro ne
    rcases (show M = 5 ∨ M = 7 ∨ 8 ≤ M by omega) with rfl | rfl | h
    · exact M5G12367.refute
    · exact M7G12367.refute
    · obtain ⟨X, rfl⟩ := Nat.exists_eq_add_of_le h
      exact Green12367.forces_of_unsat Green12367.affine_unsat X

/-- For every set of boards in [5,∞), testing on that set detects uniform
forcing for every green predicate omitting 4 iff the set contains 6 and
meets [13,∞). Neither predicate needs to be decidable. -/
theorem green_tests_complete_iff (T : Nat → Prop) (lo : ∀ M, T M → 5 ≤ M) :
    (∀ G : Nat → Prop, ¬ G 4 →
      ((∀ M, T M → Forces M G) ↔ ∀ M, 5 ≤ M → Forces M G)) ↔
    T 6 ∧ ∃ M, 13 ≤ M ∧ T M := by
  constructor
  · intro tests
    have six : T 6 := by
      apply Classical.byContradiction
      intro missing
      have onT : ∀ M, T M → Forces M (· ∈ [1,2,3,6,7]) := by
        intro M mem
        exact (forces_12367_iff M (lo M mem)).mpr (fun eq => missing (eq ▸ mem))
      have all := (tests (· ∈ [1,2,3,6,7]) (by decide)).mp onT
      exact (forces_12367_iff 6 (by decide)).mp (all 6 (by decide)) rfl
    exact ⟨six, (green_tests_iff T six lo).mp tests⟩
  · rintro ⟨six, tail⟩
    exact (green_tests_iff T six lo).mpr tail

end AutoMath.Schur46U.GreenSets
