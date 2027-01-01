import AutoMath.Schur44UOrderedOdd
import AutoMath.Schur44UOrderedTestsSound
import AutoMath.Schur44UOrderedTestsAffine

/-!
# Which boards test the uniform ordered criterion?

A single predicate on green multiplicities separates M = 4 from all
other M ≥ 3. Thus even testing every other board cannot replace it.
-/

namespace AutoMath.Schur44U.Ordered

/-- The same predicate r = 1 or r ≥ 4 works at every other board. -/
theorem separator_iff (M : Nat) (lo : 3 ≤ M) :
    BoardForces M Tests.separator ↔ M ≠ 4 := by
  by_cases hi : M ≤ 6
  · rw [ordered_iff M lo hi]
    simp [Tests.separator]
  have h : 7 ≤ M := by omega
  have tail := Tests.forces_of_unsat (g := Cap.affine) (by decide) Tests.Affine.unsat (M - 7)
  refine ⟨fun _ => by omega, fun _ => (board_iff M _).mpr ?_⟩
  simpa only [Cap.affine, Nat.one_mul, Nat.add_sub_of_le h] using tail

/-- For any collection of admissible boards, testing on it determines
uniform forcing for every green predicate exactly when it includes 4. -/
theorem green_tests_iff (T : Nat → Prop) (support : ∀ M, T M → 3 ≤ M) :
    (∀ G : Nat → Prop, (∀ M, T M → BoardForces M G) ↔ ∀ M ≥ 3, BoardForces M G) ↔ T 4 := by
  constructor
  · intro tests
    apply Classical.byContradiction
    intro miss
    have all := (tests Tests.separator).mp fun M tm =>
      (separator_iff M (support M tm)).mpr (fun eq => miss (eq ▸ tm))
    exact (separator_iff 4 (by decide)).mp (all 4 (by decide)) rfl
  · intro t4 G
    exact ⟨fun onT => (uniform_iff G).mpr ((board4 G).mp (onT 4 t4)),
      fun all M tm => all M (support M tm)⟩

end AutoMath.Schur44U.Ordered
