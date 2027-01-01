import AutoMath.Schur44UOrderedBase

/-!
# Five obstructions for ordered green multiplicities

Scan every legal r without using a membership test for G. On each
word every hit is green, so a forcing G must meet the indicated list.
-/

namespace AutoMath.Schur44U.Ordered

open TwoFinite (board arity)

/-- Include b = a and the last site. The colour at a fixes the arity. -/
private def checkHits (M : Nat) (f : Nat → Fin 3) (rs : List Nat) : Bool :=
  (List.range' 1 (board M)).all fun a =>
    let c := (f a).val
    (List.range' a (board M + 1 - a)).all fun b =>
      if (f b).val = c then
        (List.range' 1 (arity M c - 1)).all fun r =>
          let t := target M c a b r
          decide (1 ≤ t → t ≤ board M → (f t).val = c → c = 2 ∧ r ∈ rs)
      else true

private theorem checkHits_sound {M c a b r : Nat} {f : Nat → Fin 3} {rs : List Nat}
    (ok : checkHits M f rs = true) (hit : Triple M f c a b r) : c = 2 ∧ r ∈ rs := by
  obtain ⟨pa,ab,bn,pr,rh,pt,tn,fa,fb,ft⟩ := hit
  subst c
  simp only [checkHits, List.all_eq_true, List.mem_range'_1, ite_eq_right_iff,
    decide_eq_true_eq] at ok
  exact ok a ⟨pa,by omega⟩ b ⟨ab,by omega⟩ fb r ⟨pr,by omega⟩ pt tn ft

private theorem meets {M : Nat} {G : Nat → Prop} {f : Nat → Fin 3} {rs : List Nat}
    (force : Forces M G) (ok : checkHits M f rs = true) : ∃ r ∈ rs, G r := by
  obtain ⟨c,a,b,r,hit,hg⟩ := force f
  obtain ⟨green,mem⟩ := checkHits_sound ok hit
  exact ⟨r,mem,hg green⟩

-- From "Ordered green hits and shortcut probabilities" in research/journal.md.
-- Digit 1 of the word gives the colour of site 1.
private def colour (w : List (Fin 3)) (i : Nat) : Fin 3 := w[i-1]?.getD 0

private def word3 : List (Fin 3) :=
  [2,2,1,2,1,1,2,2,0,1,0,0,0,1,0,0,0,0,1,0,1,2,0,0,2,2,2,2,2,2,2,2,2,2,2,2,
   2,2,2,2,2,2,2]

private def word4 : List (Fin 3) :=
  [2,2,2,1,2,1,1,1,2,1,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,2,2,0,0,0,2,0,2,2,2,1,
   2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1]

private def word4Alt : List (Fin 3) :=
  [0,0,2,2,2,2,2,2,2,2,2,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,0,1,1,1,1,
   1,1,1,1,1,2,0,0,2,2,2,2,2,2,0,2,2,0]

private def word5 : List (Fin 3) :=
  [2,2,2,2,1,2,1,1,1,1,1,1,1,1,0,1,0,0,0,0,0,0,2,0,0,0,0,0,2,0,0,2,2,2,2,2,
   2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2,2,1,2]

private def word6 : List (Fin 3) :=
  [2,2,2,2,2,1,2,1,1,1,1,1,1,1,1,1,1,0,1,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,2,0,
   0,0,0,0,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,2,2,1,2,2,
   2,1,2,2]

private theorem lengths :
    word3.length = board 3 ∧ word4.length = board 4 ∧ word4Alt.length = board 4 ∧
    word5.length = board 5 ∧ word6.length = board 6 := by decide +kernel

private theorem scan3 : checkHits 3 (colour word3) [1] = true := by decide +kernel
private theorem scan4 : checkHits 4 (colour word4) [1] = true := by decide +kernel
private theorem scan4Alt : checkHits 4 (colour word4Alt) [2,3] = true := by decide +kernel
private theorem scan5 : checkHits 5 (colour word5) [1] = true := by decide +kernel
private theorem scan6 : checkHits 6 (colour word6) [1] = true := by decide +kernel

/-- Every listed coefficient really occurs. Both hits of the second
M = 4 word have target 42. Three other words hit the right endpoint. -/
private theorem examples :
    Triple 3 (colour word3) 2 8 27 1 ∧
    Triple 4 (colour word4) 2 1 2 1 ∧
    Triple 4 (colour word4Alt) 2 10 11 2 ∧
    Triple 4 (colour word4Alt) 2 9 11 3 ∧
    Triple 5 (colour word5) 2 6 41 1 ∧
    Triple 6 (colour word6) 2 7 41 1 := by
  unfold Triple
  decide +kernel

theorem necessary {M : Nat} {G : Nat → Prop} (lo : 3 ≤ M) (hi : M ≤ 6)
    (force : Forces M G) : G 1 ∧ (M ≠ 4 ∨ G 2 ∨ G 3) := by
  constructor
  · have meet : ∃ r ∈ [1], G r := by
      rcases (show M = 3 ∨ M = 4 ∨ M = 5 ∨ M = 6 by omega) with rfl | rfl | rfl | rfl
      · exact meets force scan3
      · exact meets force scan4
      · exact meets force scan5
      · exact meets force scan6
    simpa using meet
  · by_cases h : M = 4
    · subst M
      obtain ⟨r,mem,gr⟩ := meets force scan4Alt
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact .inr (.inl gr)
      · exact .inr (.inr gr)
    · exact .inl h

end AutoMath.Schur44U.Ordered
