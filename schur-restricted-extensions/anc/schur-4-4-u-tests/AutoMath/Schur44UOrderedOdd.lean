import AutoMath.Schur44UOrderedCap
import AutoMath.Schur44UOrderedOddSound
import AutoMath.Schur44UOrderedOddAffine

/-!
# The two minimal uniform green coefficient sets

For ordered two-value sums on [1,11M+10], a set of permitted green
coefficients works for every M ≥ 3 iff it works at M = 4. Its two
minimal possibilities are {1,2} and {1,3}.
-/

namespace AutoMath.Schur44U.Ordered

theorem affine_odd (M : Nat) (lo : 7 ≤ M) : Forces M (fun r => r = 1 ∨ r = 3) := by
  have tail := Odd.forces_of_unsat Odd.Affine.unsat (M - 7)
  simpa only [Cap.affine, Nat.one_mul, Nat.add_sub_of_le lo] using tail

/-- The cap also admits zero as a predicate on naturals. The lower
bound on r in the triple rules this out without assuming G 0. -/
private theorem from_cap {M : Nat} (lo : 7 ≤ M) {G : Nat → Prop}
    (one : G 1) (two : G 2) : Forces M G := by
  intro f
  obtain ⟨c,a,b,r,hit,hg⟩ := affine_cap M lo f
  refine ⟨c,a,b,r,hit,?_⟩
  intro green
  have pos : 1 ≤ r := hit.2.2.2.1
  have le : r ≤ 2 := hg green
  rcases (show r = 1 ∨ r = 2 by omega) with rfl | rfl
  · exact one
  · exact two

/-- For arbitrary G, only the green coefficient is constrained by G.
We allow a = b and require 1 ≤ r < h in (h−r)a + rb for a ≤ b,
where h = 3 for the short colours and h = M for green. -/
theorem uniform_iff (G : Nat → Prop) :
    (∀ M ≥ 3, BoardForces M G) ↔ G 1 ∧ (G 2 ∨ G 3) := by
  constructor
  · intro force
    exact (board4 G).mp (force 4 (by decide))
  · rintro ⟨one,extra⟩ M lo
    by_cases hi : M ≤ 6
    · exact (ordered_iff M lo hi G).mpr ⟨one, Or.inr extra⟩
    apply (board_iff M G).mpr
    rcases extra with two | three
    · exact from_cap (by omega) one two
    · apply (affine_odd M (by omega)).mono
      rintro r (rfl | rfl)
      · exact one
      · exact three

end AutoMath.Schur44U.Ordered
