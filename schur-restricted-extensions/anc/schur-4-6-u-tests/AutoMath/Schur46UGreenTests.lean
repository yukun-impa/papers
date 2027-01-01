import AutoMath.Schur46UGreenExtensions

/-!
# Which boards test uniform ordered forcing when 4 is forbidden?

Board 6 detects the three required coefficients 1, 2 and 5. Any board
from 13 onwards tests the remaining disjunction. The set {1,2,5}
forces at 5 through 12 and fails from 13 onwards.
-/

namespace AutoMath.Schur46U.GreenSets

/-- Without 4, board 6 alone tests the entire window 5 through 12. -/
theorem board6_without_four_iff (G : Nat → Prop) (four : ¬ G 4) :
    Forces 6 G ↔ G 1 ∧ G 2 ∧ G 5 := by
  constructor
  · intro force
    obtain ⟨one,two,five⟩ := necessary6 force
    exact ⟨one,two.resolve_right four,five.resolve_left four⟩
  · rintro ⟨one,two,five⟩
    exact (green_window_iff G).mpr ⟨one,.inr ⟨two,five⟩⟩ 6 (by decide) (by decide)

/-- The second board can be chosen arbitrarily in the tail. -/
theorem two_boards_iff {M : Nat} (hm : 13 ≤ M) (G : Nat → Prop) (four : ¬ G 4) :
    (Forces 6 G ∧ Forces M G) ↔ ∀ N, 5 ≤ N → Forces N G := by
  constructor
  · rintro ⟨small,large⟩
    obtain ⟨one,two,five⟩ := (board6_without_four_iff G four).mp small
    have extra := GreenTail.necessary hm large
    exact (uniform_without_four_iff G four).mpr
      ⟨one,two,five,extra.imp_right (fun h => h.resolve_left four)⟩
  · intro all
    exact ⟨all 6 (by decide),all M (by omega)⟩

/-- Among sets of boards M ≥ 5 containing 6, exactly those meeting
[13,∞) test uniform forcing for all green predicates excluding 4.
Neither the set of boards nor the coefficient predicate needs to be decidable. -/
theorem green_tests_iff (T : Nat → Prop) (six : T 6) (lo : ∀ M, T M → 5 ≤ M) :
    (∀ G : Nat → Prop, ¬ G 4 →
      ((∀ M, T M → Forces M G) ↔ ∀ M, 5 ≤ M → Forces M G)) ↔
    ∃ M, 13 ≤ M ∧ T M := by
  constructor
  · intro tests
    apply Classical.byContradiction
    intro short
    have onT : ∀ M, T M → Forces M (· ∈ [1,2,5]) := by
      intro M hM
      have : ¬ 13 ≤ M := fun hm => short ⟨M,hm,hM⟩
      exact (green_window_iff _).mpr (by decide) M (lo M hM) (by omega)
    have all := (tests (· ∈ [1,2,5]) (by decide)).mp onT
    exact GreenTail.not_forces125 (M := 13) (by decide) (all 13 (by decide))
  · rintro ⟨M,hm,mem⟩ G four
    exact ⟨fun onT => (two_boards_iff hm G four).mp ⟨onT 6 six,onT M mem⟩,
      fun all N hN => all N (lo N hN)⟩

end AutoMath.Schur46U.GreenSets
