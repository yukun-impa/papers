import AutoMath.Schur44UOrdered
import AutoMath.Schur44UOrderedCapSound
import AutoMath.Schur44UOrderedCapAffine

/-!
# The least uniform green cap for ordered (4,4,M+1) sums

On the board [1,11M+10], at M=4 a colouring requires either two or
three copies of the larger green value. Two always suffice as a cap.
-/

namespace AutoMath.Schur44U.Ordered

theorem affine_cap (M : Nat) (lo : 7 ≤ M) : Forces M (fun r => r ≤ 2) := by
  have tail := Cap.forces_of_unsat Cap.Affine.unsat (M - 7)
  simpa only [Cap.affine, Nat.one_mul, Nat.add_sub_of_le lo] using tail

/-- The cap applies only in green. In (h−r)a + rb we permit a = b
and require 1 ≤ r < h, with h = 3 for each short colour and M for green. -/
theorem uniform_cap_iff (R : Nat) :
    (∀ M ≥ 3, BoardForces M (fun r => r ≤ R)) ↔ 2 ≤ R := by
  constructor
  · intro force
    obtain ⟨_,two | three⟩ := (board4 (fun r => r ≤ R)).mp (force 4 (by decide))
    · exact two
    · exact Nat.le_trans (by decide : 2 ≤ 3) three
  · intro cap M lo
    by_cases hi : M ≤ 6
    · exact (ordered_iff M lo hi (fun r => r ≤ R)).mpr
        ⟨Nat.le_trans (by decide : 1 ≤ 2) cap, Or.inr (Or.inl cap)⟩
    · exact (board_iff M _).mpr ((affine_cap M (by omega)).mono fun _ h => Nat.le_trans h cap)

end AutoMath.Schur44U.Ordered
