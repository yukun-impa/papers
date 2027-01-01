import AutoMath.Schur44UOrderedBase

/-!
# Necessary ordered green multiplicities up to M = 13

Before M = 13 one interval colouring per board suffices. At M = 13
three words give different constraints, each allowing multiplicity one.
-/

namespace AutoMath.Schur44U.Ordered.Thirteen

open TwoFinite (arity board)

private def bands (d x : Nat) : Fin 3 :=
  if x < d then 2 else if x < 3*d then 0 else if x < 9*d then 1
  else if x < 11*d then 0 else 2

private theorem band_cases {d x c : Nat} (h : (bands d x).val = c) :
    (c = 0 ∧ (d ≤ x ∧ x < 3*d ∨ 9*d ≤ x ∧ x < 11*d)) ∨
    (c = 1 ∧ 3*d ≤ x ∧ x < 9*d) ∨ (c = 2 ∧ (x < d ∨ 11*d ≤ x)) := by
  unfold bands at h
  split at h
  · omega
  split at h
  · omega
  split at h
  · omega
  split at h <;> omega

-- Any sum of M low greens lies in the non-green middle.
private theorem low_bound {M d : Nat} (lo : 3 ≤ M) (hi : M ≤ 12) (hd : d = min M 11) :
    M * (d-1) < 11*d := by
  by_cases h : M ≤ 11
  · have := Nat.mul_le_mul_right (d-1) h
    omega
  · rw [show M = 12 by omega, show d = 11 by omega]
    decide

theorem earlier {M : Nat} {G : Nat → Prop} (lo : 3 ≤ M) (hi : M ≤ 12)
    (force : Forces M G) : G 1 := by
  let d := min M 11
  obtain ⟨c,a,b,r,⟨pa,ab,_,pr,rh,_,tn,fa,fb,ft⟩,green⟩ := force (bands d)
  have ca := band_cases fa
  have cb := band_cases fb
  have ct := band_cases ft
  by_cases hc : c = 2
  · subst hc
    simp only [target, arity, board, ite_true] at rh tn ct
    have high : 11*d ≤ b := by
      by_cases hb : b < d
      · have lower := Nat.add_le_add (Nat.mul_le_mul_left (M-r) pa)
          (Nat.mul_le_mul_left r (Nat.le_trans pa ab))
        have upper := Nat.add_le_add (Nat.mul_le_mul_left (M-r) (show a ≤ d-1 by omega))
          (Nat.mul_le_mul_left r (show b ≤ d-1 by omega))
        rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt rh)] at upper
        have := low_bound lo hi (d := d) rfl
        omega
      · omega
    -- Two copies of this high green already exceed the board.
    have one : r = 1 := by
      by_cases h : 2 ≤ r
      · have := Nat.mul_le_mul_right b h
        omega
      · omega
    exact one ▸ green rfl
  · -- Both short coefficients are possible, including on the diagonal.
    simp only [target, arity, ite_eq_right hc] at rh ct
    rcases (show r = 1 ∨ r = 2 by omega) with rfl | rfl <;> omega

-- The word has one digit per site, starting at site 1.
private def colour (w : List (Fin 3)) (i : Nat) : Fin 3 := w[i-1]?.getD 0

/-- Scan all sites as anchors. An anchor with h*a > 153 cannot hit the
board even on the diagonal. For each remaining pair, test every r. -/
private def scan (f : Nat → Fin 3) (rs : List Nat) : Bool :=
  (List.range' 1 (board 13)).all fun a =>
    let c := (f a).val
    let h := arity 13 c
    if h*a ≤ board 13 then
      (List.range' a (board 13 + 1 - a)).all fun b =>
        if (f b).val = c then
          (List.range' 1 (h-1)).all fun r =>
            let t := target 13 c a b r
            decide (t ≤ board 13 → (f t).val = c → c = 2 ∧ r ∈ rs)
        else true
    else true

private theorem meets {G : Nat → Prop} {f : Nat → Fin 3} {rs : List Nat}
    (force : Forces 13 G) (ok : scan f rs = true) : ∃ r ∈ rs, G r := by
  obtain ⟨c,a,b,r,⟨pa,ab,bn,pr,rh,_,tn,fa,fb,ft⟩,hg⟩ := force f
  have bound : arity 13 c * a ≤ board 13 := by
    apply Nat.le_trans _ tn
    unfold target
    have h := Nat.add_le_add_left (Nat.mul_le_mul_left r ab) ((arity 13 c-r)*a)
    rwa [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt rh)] at h
  subst c
  simp only [scan, List.all_eq_true, List.mem_range'_1, ite_eq_right_iff,
    decide_eq_true_eq] at ok
  obtain ⟨green,mem⟩ := ok a ⟨pa,by omega⟩ bound b ⟨ab,by omega⟩ fb r ⟨pr,by omega⟩ tn ft
  exact ⟨r,mem,hg green⟩

private def word12 : List (Fin 3) :=
  [2,2,2,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,
   1,1,1,2,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,
   2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,1,2,1,1,2,2,2,2,
   2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,0,0,2,0,0,0,0,0,0,0,0,2,
   0,0,2,1,2,0,0,0,1]

private def word1510 : List (Fin 3) :=
  [0,0,1,1,1,1,1,1,0,0,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,2,1,
   1,1,0,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,0,2,2,2,2,1,2,1,2,1,1,0,2,2,2,
   2,0,2,2,0,2,2,2,2,2,2,0,1,2,1,2,1,2,2,2,0,1,2,1,2,0,0,2,2,2,2,2,2,2,2,2,
   2,2,2,2,2,2,2,2,1,2,1,2,1,2,2,1,2,2,2,2,0,2,2,2,2,0,2,2,0,2,2,2,2,2,0,2,
   1,0,1,2,1,1,0,1,2]

private def word148 : List (Fin 3) :=
  [1,1,0,0,0,0,0,0,1,1,2,2,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,
   2,2,0,2,2,2,2,2,2,2,2,0,1,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,
   2,2,2,2,2,2,2,1,2,2,2,2,1,2,2,0,2,1,1,0,2,2,2,2,2,2,2,2,2,2,2,1,0,2,0,2,
   2,2,2,0,2,0,2,0,2,2,2,2,2,2,2,2,0,2,2,2,1,1,2,2,2,2,2,2,1,1,2,2,2,2,1,1,
   0,0,0,0,0,0,2,1,1]

private theorem lengths :
    word12.length = board 13 ∧ word1510.length = board 13 ∧ word148.length = board 13 :=
  by decide +kernel

-- Each member of each list actually occurs. All three hits of the
-- last word land at 151. The second word reaches the last site.
private theorem examples :
    Triple 13 (colour word12) 2 1 40 1 ∧ Triple 13 (colour word12) 2 1 40 2 ∧
    Triple 13 (colour word1510) 2 11 21 1 ∧ Triple 13 (colour word1510) 2 11 13 5 ∧
    Triple 13 (colour word1510) 2 11 12 10 ∧
    Triple 13 (colour word148) 2 11 19 1 ∧ Triple 13 (colour word148) 2 11 13 4 ∧
    Triple 13 (colour word148) 2 11 12 8 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> unfold Triple <;> decide +kernel

private theorem scan12 : scan (colour word12) [1,2] = true := by decide +kernel
private theorem scan1510 : scan (colour word1510) [1,5,10] = true := by decide +kernel
private theorem scan148 : scan (colour word148) [1,4,8] = true := by decide +kernel

theorem necessary {G : Nat → Prop} (force : Forces 13 G) :
    G 1 ∨ (G 2 ∧ (G 4 ∨ G 8) ∧ (G 5 ∨ G 10)) := by
  by_cases one : G 1
  · exact .inl one
  right
  have two := meets force scan12
  have four := meets force scan148
  have five := meets force scan1510
  simp [one, or_and_right, exists_or] at two four five
  exact ⟨two,four,five⟩

end AutoMath.Schur44U.Ordered.Thirteen
