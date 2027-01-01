import AutoMath.Schur46UGreenSetsNecessary
import AutoMath.Schur46UPairFixed
import AutoMath.Schur46UGreenSetsM5G125
import AutoMath.Schur46UGreenSetsM6G125
import AutoMath.Schur46UGreenWindowM7G125
import AutoMath.Schur46UGreenWindowM8G125
import AutoMath.Schur46UGreenWindowM9G125
import AutoMath.Schur46UGreenWindowM10G125
import AutoMath.Schur46UGreenWindowM11G125
import AutoMath.Schur46UGreenWindowM12G125
import AutoMath.Schur46UGreenWindowM11G14
import AutoMath.Schur46UGreenWindowM12G14

/-!
# Ordered green coefficients on every board from M = 5 through 12

The three words at 5 and 6 leave two minimal choices. Both work through
12. The fourth word is needed only for failure of {1,2,5} at 13.
-/

namespace AutoMath.Schur46U.GreenSets

private theorem pair_window (M : Nat) (lo : 5 ≤ M) (hi : M ≤ 12) :
    Forces M (· ∈ [1,4]) := by
  by_cases small : M ≤ 10
  · intro f
    obtain ⟨c,a,b,r,hit,hg⟩ := PairFixed.fixed M lo small (FixedCaps.ofColouring f)
      (fun i _ _ => ⟨(f i).val, (f i).isLt, rfl⟩)
    exact ⟨c,a,b,r,hit,fun green => by simpa using hg green⟩
  rcases (show M = 11 ∨ M = 12 by omega) with rfl | rfl
  · exact M11G14.refute
  · exact M12G14.refute

private theorem triple_window (M : Nat) (lo : 5 ≤ M) (hi : M ≤ 12) :
    Forces M (· ∈ [1,2,5]) := by
  rcases (show M = 5 ∨ M = 6 ∨ M = 7 ∨ M = 8 ∨ M = 9 ∨ M = 10 ∨ M = 11 ∨ M = 12
    by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact M5G125.refute
  · exact M6G125.refute
  · exact M7G125.refute
  · exact M8G125.refute
  · exact M9G125.refute
  · exact M10G125.refute
  · exact M11G125.refute
  · exact M12G125.refute

/-- The same predicate G is used on every board. Only green tests G,
on the coefficient of b in (h−r)a + rb with a ≤ b. -/
theorem green_window_iff (G : Nat → Prop) :
    (∀ M, 5 ≤ M → M ≤ 12 → Forces M G) ↔ G 1 ∧ (G 4 ∨ (G 2 ∧ G 5)) := by
  constructor
  · intro all
    exact necessary56 (all 5 (by decide) (by decide)) (all 6 (by decide) (by decide))
  · rintro ⟨one,four | ⟨two,five⟩⟩ M lo hi
    · exact (pair_window M lo hi).mono (by simp [one,four])
    · exact (triple_window M lo hi).mono (by simp [one,two,five])

/-- 13 belongs to the set of failures from 5 onwards and bounds it below. -/
theorem least_failure_125 :
    (5 ≤ 13 ∧ ¬ Forces 13 (· ∈ [1,2,5])) ∧
      ∀ M, 5 ≤ M → ¬ Forces M (· ∈ [1,2,5]) → 13 ≤ M := by
  refine ⟨⟨by decide, ?_⟩, ?_⟩
  · intro force
    obtain ⟨c,a,b,r,hit,hg⟩ := force word13
    obtain ⟨green,_,cases⟩ := (hits13 c a b r).mp hit
    have mem := hg green
    rcases cases with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp at mem
  · intro M lo fails
    exact Nat.le_of_not_lt fun lt => fails (triple_window M lo (by omega))

end AutoMath.Schur46U.GreenSets
