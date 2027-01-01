import AutoMath.Schur46URigidityBase
import AutoMath.Schur46URigidityBlocks

/-!
# Six forced green sites for ordered {1,2,5} avoidance

All four hits below occur in the same colouring and have target 17M+12.
The restriction on green applies to the avoided hits only.
-/

namespace AutoMath.Schur46U.Rigidity

open FixedCaps (Triple ofColouring)

/-- Replace the first reason of the empty clause by site 1 coverage,
leaving its pivot and all subsequent hints unchanged. -/
private noncomputable def damaged (i : Nat) : Entry :=
  if i = 59639 then
    match table i with
    | .rup m n hs => .rup m n (((hs >>> 29) <<< 29) ||| (hs % 8192))
    | e => e
  else table i

theorem rejected : check damaged 59639 1 = false := by decide +kernel

theorem affine_unsat : Unsat :=
  refute (last := 59639) allRows (by decide +kernel)

/-- On [1,17M+16], avoid every ordered red and blue hit and every
ordered green hit with r ∈ {1,2,5}. The order a ≤ b permits equality. -/
theorem rigidity {M : Nat} (hm : 13 ≤ M) {f : Nat → Fin 3} (avoid : ¬ Hit M f) :
    f 17 = 2 ∧ f 18 = 2 ∧ f 19 = 2 ∧ f 20 = 2 ∧ f 21 = 2 ∧ f (17*M+12) = 2 :=
  rigidity_of_unsat affine_unsat hm avoid

theorem four_hits {M : Nat} (hm : 13 ≤ M) {f : Nat → Fin 3} (avoid : ¬ Hit M f) :
    Triple M (ofColouring f) 2 17 21 3 ∧ Triple M (ofColouring f) 2 17 20 4 ∧
    Triple M (ofColouring f) 2 17 19 6 ∧ Triple M (ofColouring f) 2 17 18 12 :=
  hits_of_greens hm (rigidity hm avoid)

/-- Both large-M branches follow from the same obstruction. -/
theorem forces_both {M : Nat} (hm : 13 ≤ M) :
    GreenSets.Forces M (· ∈ [1,2,5,6]) ∧ GreenSets.Forces M (· ∈ [1,2,5,12]) := by
  have force (f : Nat → Fin 3) (k : Nat) (hk : k = 6 ∨ k = 12) :
      ∃ c a b r, Triple M (ofColouring f) c a b r ∧ (c = 2 → r ∈ [1,2,5,k]) := by
    by_cases found : Hit M f
    · obtain ⟨c,a,b,r,h,g⟩ := found
      refine ⟨c,a,b,r,h,fun hc => ?_⟩
      rcases g hc with rfl | rfl | rfl <;> simp
    obtain ⟨_,_,six,twelve⟩ := four_hits hm found
    rcases hk with rfl | rfl
    · exact ⟨2,17,19,6,six,by simp⟩
    · exact ⟨2,17,18,12,twelve,by simp⟩
  exact ⟨fun f => force f 6 (.inl rfl), fun f => force f 12 (.inr rfl)⟩

end AutoMath.Schur46U.Rigidity
