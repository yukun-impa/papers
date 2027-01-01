import AutoMath.Schur46UGreenTail
import AutoMath.Schur46URigidity
import AutoMath.Schur46UGreenWindow

/-!
# Extra ordered green triples for (4,6,M+1)

Beyond the green coefficients 1, 2 and 5 we may allow individual
choices of both summands and the coefficient of the larger one.
-/

namespace AutoMath.Schur46U.GreenSets

/-- On [1,17M+16], keep a ≤ b including equality and all legal red
and blue coefficients. Only green tests the additional predicate P. -/
def ForcesExtra (M : Nat) (P : Nat → Nat → Nat → Prop) : Prop :=
  ∀ f : Nat → Fin 3, ∃ c a b r,
    FixedCaps.Triple M (FixedCaps.ofColouring f) c a b r ∧
      (c = 2 → r ∈ [1,2,5] ∨ P a b r)

/-- The four hits on the explicit tail colouring occur together in
every colouring that avoids the base hits. All target 17M+12. -/
theorem green_extensions_iff {M : Nat} (hm : 13 ≤ M) (P : Nat → Nat → Nat → Prop) :
    ForcesExtra M P ↔ P 17 21 3 ∨ P 17 20 4 ∨ P 17 19 6 ∨ P 17 18 12 := by
  constructor
  · intro force
    obtain ⟨c,a,b,r,hit,allowed⟩ := force (GreenTail.colour M)
    obtain ⟨green,rfl,pairs⟩ := (GreenTail.hits hm c a b r).mp hit
    have h := allowed green
    rcases pairs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp at h <;> simp [h]
  · intro extra f
    by_cases base : Rigidity.Hit M f
    · obtain ⟨c,a,b,r,hit,hg⟩ := base
      exact ⟨c,a,b,r,hit,fun green => .inl (by simpa using hg green)⟩
    obtain ⟨three,four,six,twelve⟩ := Rigidity.four_hits hm base
    rcases extra with p | p | p | p
    · exact ⟨2,17,21,3,three,fun _ => .inr p⟩
    · exact ⟨2,17,20,4,four,fun _ => .inr p⟩
    · exact ⟨2,17,19,6,six,fun _ => .inr p⟩
    · exact ⟨2,17,18,12,twelve,fun _ => .inr p⟩

/-- With six copies of b, moving b from 19 to 18 loses forcing. -/
theorem six_positions {M : Nat} (hm : 13 ≤ M) :
    ForcesExtra M (fun a b r => a = 17 ∧ b = 19 ∧ r = 6) ∧
    ¬ ForcesExtra M (fun a b r => a = 17 ∧ b = 18 ∧ r = 6) := by
  rw [green_extensions_iff hm, green_extensions_iff hm]
  decide

/-- For uniform forcing without 4, the small boards require 1,2,5.
From M = 13 onward any one of 3,6,12 completes that set. -/
theorem uniform_without_four_iff (G : Nat → Prop) (four : ¬ G 4) :
    (∀ M, 5 ≤ M → Forces M G) ↔ G 1 ∧ G 2 ∧ G 5 ∧ (G 3 ∨ G 6 ∨ G 12) := by
  constructor
  · intro force
    obtain ⟨one,rest⟩ := necessary56 (force 5 (by decide)) (force 6 (by decide))
    obtain ⟨two,five⟩ := rest.resolve_left four
    have extra := GreenTail.necessary (by decide) (force 13 (by decide))
    exact ⟨one,two,five,extra.imp_right (fun h => h.resolve_left four)⟩
  · rintro ⟨one,two,five,extra⟩ M lo
    by_cases hi : M ≤ 12
    · exact (green_window_iff G).mpr ⟨one,.inr ⟨two,five⟩⟩ M lo hi
    have force : Forces M (fun r => r ∈ [1,2,5] ∨ G r) :=
      (green_extensions_iff (M := M) (by omega) (fun _ _ => G)).mpr (extra.imp_right Or.inr)
    have incl : ∀ r, r ∈ [1,2,5] → G r := by simp [one,two,five]
    exact force.mono (fun r h => h.elim (incl r) id)

end AutoMath.Schur46U.GreenSets
