import AutoMath.Schur44UOrderedNecessary
import AutoMath.Schur44UOrderedM3
import AutoMath.Schur44UOrderedM4G12
import AutoMath.Schur44UOrderedM4G13
import AutoMath.Schur44UOrderedM5
import AutoMath.Schur44UOrderedM6

/-!
# Which green multiplicities force an ordered hit?

On the first four boards for (4,4,M+1), each forcing predicate contains
1. This suffices except at M = 4, where it must also contain 2 or 3.
-/

namespace AutoMath.Schur44U.Ordered

theorem sufficient {M : Nat} {G : Nat → Prop} (lo : 3 ≤ M) (hi : M ≤ 6)
    (h : G 1 ∧ (M ≠ 4 ∨ G 2 ∨ G 3)) : Forces M G := by
  obtain ⟨one,extra⟩ := h
  rcases (show M = 3 ∨ M = 4 ∨ M = 5 ∨ M = 6 by omega) with rfl | rfl | rfl | rfl
  · exact M3.refute.mono (by simp [one])
  · rcases extra with ne | two | three
    · exact False.elim (ne rfl)
    · exact M4G12.refute.mono (by simp [one,two])
    · exact M4G13.refute.mono (by simp [one,three])
  · exact M5.refute.mono (by simp [one])
  · exact M6.refute.mono (by simp [one])

theorem forces_iff (M : Nat) (lo : 3 ≤ M) (hi : M ≤ 6) (G : Nat → Prop) :
    Forces M G ↔ G 1 ∧ (M ≠ 4 ∨ G 2 ∨ G 3) :=
  ⟨necessary lo hi, sufficient lo hi⟩

/-- Pointwise classification on [1,11M+10]. The coefficient r belongs
to the larger summand in (h−r)a + rb. Equality a = b is permitted.
Only green is constrained by G. -/
theorem ordered_iff (M : Nat) (lo : 3 ≤ M) (hi : M ≤ 6) (G : Nat → Prop) :
    BoardForces M G ↔ G 1 ∧ (M ≠ 4 ∨ G 2 ∨ G 3) :=
  (board_iff M G).trans (forces_iff M lo hi G)

theorem board3 (G : Nat → Prop) : BoardForces 3 G ↔ G 1 := by
  simp [ordered_iff 3 (by decide) (by decide)]

theorem board4 (G : Nat → Prop) : BoardForces 4 G ↔ G 1 ∧ (G 2 ∨ G 3) := by
  simp [ordered_iff 4 (by decide) (by decide)]

theorem board5 (G : Nat → Prop) : BoardForces 5 G ↔ G 1 := by
  simp [ordered_iff 5 (by decide) (by decide)]

theorem board6 (G : Nat → Prop) : BoardForces 6 G ↔ G 1 := by
  simp [ordered_iff 6 (by decide) (by decide)]

end AutoMath.Schur44U.Ordered
