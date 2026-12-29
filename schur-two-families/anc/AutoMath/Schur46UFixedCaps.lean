import AutoMath.Schur46UFixedCapsM5
import AutoMath.Schur46UFixedCapsM6
import AutoMath.Schur46UFixedCapsLower

/-!
# Sharp fixed-board green multiplicities

The upper bounds work for covers by arbitrary colour sets, the lower
examples even for single colours. The uncapped conclusions require
no conditions on the first green site or the order of the colours.
-/

namespace AutoMath.Schur46U.FixedCaps

private theorem criterion {M k : Nat} {f : Nat → Fin 3}
    (upper : ForcesSets M (k+1)) (lower : ¬ Hit M k (ofColouring f)) (R : Nat) :
    (Forces M R ↔ k+1 ≤ R) ∧ (ForcesSets M R ↔ k+1 ≤ R) := by
  have necessary (h : Forces M R) : k+1 ≤ R := by
    apply Classical.byContradiction
    intro small
    exact lower ((h f).mono (by omega))
  exact ⟨⟨necessary, fun le => (upper.mono le).colourings⟩,
         ⟨fun h => necessary h.colourings, upper.mono⟩⟩

theorem sharp5 (R : Nat) : (Forces 5 R ↔ 2 ≤ R) ∧ (ForcesSets 5 R ↔ 2 ≤ R) :=
  criterion M5.refute lower5 R

theorem sharp6 (R : Nat) : (Forces 6 R ↔ 4 ≤ R) ∧ (ForcesSets 6 R ↔ 4 ≤ R) :=
  criterion M6.refute lower6 R

/-- Since green has M summands, at cap M−1 every legal r is allowed. -/
theorem uncapped_iff (M : Nat) : Uncapped M ↔ ForcesSets M (M-1) := by
  constructor
  · intro h C cover
    obtain ⟨c,a,b,r,t⟩ := h C cover
    refine ⟨c,a,b,r,t,?_⟩
    intro green
    subst c
    obtain ⟨_,_,_,_,_,lt,_⟩ := t
    change r < M at lt
    omega
  · exact ForcesSets.uncapped

theorem uncapped5 : Uncapped 5 :=
  (uncapped_iff 5).mpr (M5.refute.mono (by decide))

theorem uncapped6 : Uncapped 6 :=
  (uncapped_iff 6).mpr (M6.refute.mono (by decide))

end AutoMath.Schur46U.FixedCaps
