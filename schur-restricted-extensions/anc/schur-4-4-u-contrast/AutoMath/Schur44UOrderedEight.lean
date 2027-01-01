import AutoMath.Schur44UOrderedResidues
import AutoMath.Schur44UOrderedThirteen

/-!
# Ordered green coefficients modulo eight for (4,4,M+1)

For M = 8s+2, s ≥ 2, this colouring has the same green coefficients
on every board from 11M+10 through 12M−3. It excludes exactly the
classes 0 and 2 modulo 8 among 1 ≤ r < M. Equal summands are legal.
-/

namespace AutoMath.Schur44U.Ordered.Eight

open TwoFinite (arity board)
open Residues (TripleOn)

private def band (M x : Nat) : Fin 3 :=
  if x ≤ 8 then 0 else if x < 4*M then 1 else 2

private def digit (p : Fin 3) (j : Nat) : Fin 3 :=
  let word : List (Fin 3) :=
    if p = 0 then [0,1,1,2,2,2,0,2]
    else if p = 1 then [2,2,0,2,2,2,1,2]
    else [2,1,2,0,2,2,2,0]
  word[j]?.getD 2

/-- Keep the same phase at both changes of word, after 8 and at 4M. -/
def colour (M x : Nat) : Fin 3 := digit (band M x) ((x-1) % 8)

-- Write the short sum as 2x+y. Its band k is at least both input bands.
-- Two first-band inputs determine k exactly, and two last-band inputs
-- would reach 12M. These restrictions suffice for a residue check.
private theorem short_table : ∀ p q k : Fin 3, ∀ i j : Fin 8,
    p ≤ k → q ≤ k → (p = 2 → q ≠ 2) →
    (p = 0 → q = 0 → k = if 2*i.val + j.val + 3 ≤ 8 then 0 else 1) →
    digit p i.val ≠ 2 → digit q j.val = digit p i.val →
    digit k ((2*i.val + j.val + 2) % 8) ≠ digit p i.val := by
  decide +kernel

private theorem band_mono {M x y : Nat} (h : x ≤ y) : band M x ≤ band M y := by
  unfold band
  (repeat' split) <;> omega

private theorem no_short {M x y : Nat} (hm : 18 ≤ M) (px : 1 ≤ x) (py : 1 ≤ y)
    (bound : 2*x + y < 12*M) (hx : colour M x ≠ 2) (hy : colour M y = colour M x) :
    colour M (2*x + y) ≠ colour M x := by
  have last : band M x = 2 → band M y ≠ 2 := by
    unfold band
    intro h g
    (repeat' split at h) <;> (repeat' split at g) <;> omega
  have first : band M x = 0 → band M y = 0 →
      band M (2*x+y) = if 2*((x-1)%8) + (y-1)%8 + 3 ≤ 8 then 0 else 1 := by
    intro h g
    have small {z : Nat} (hz : band M z = 0) : z ≤ 8 := by
      unfold band at hz
      (repeat' split at hz) <;> omega
    have lx := small h
    have ly := small g
    rw [Nat.mod_eq_of_lt (show x-1 < 8 by omega), Nat.mod_eq_of_lt (show y-1 < 8 by omega),
        show 2*(x-1) + (y-1) + 3 = 2*x+y by omega, band, ite_eq_left (show 2*x+y < 4*M by omega)]
  have rem : (2*x+y-1) % 8 = (2*((x-1)%8) + (y-1)%8 + 2) % 8 := by
    rw [show 2*x+y-1 = 2*(x-1) + (y-1) + 2 by omega,
        Nat.add_mod _ 2, Nat.add_mod (2*(x-1)), Nat.mul_mod, Nat.mod_add_mod (2 % 8 * _),
        Nat.mod_add_mod]
  unfold colour
  rw [rem]
  exact short_table (band M x) (band M y) (band M (2*x+y))
    ⟨(x-1)%8, by omega⟩ ⟨(y-1)%8, by omega⟩
    (band_mono (by omega)) (band_mono (by omega)) last first hx hy

/-- Every hit up to (but excluding) 12M is green. This covers r = 1
and r = 2 in each short colour, also when a = b. -/
theorem only_green {N M c a b r : Nat} (hm : 18 ≤ M) (hn : N < 12*M)
    (hit : TripleOn N M (colour M) c a b r) : c = 2 := by
  obtain ⟨pa,ab,_,pr,rh,_,tn,fa,fb,ft⟩ := hit
  by_cases hc : c = 2
  · exact hc
  have hd : colour M a ≠ 2 := fun h => hc (fa.symm.trans (congrArg Fin.val h))
  have hy := Fin.ext (fb.trans fa.symm)
  have ht := Fin.ext (ft.trans fa.symm)
  unfold target at ht tn
  rw [show arity M c = 3 by simp [arity, hc]] at rh ht tn
  exfalso
  rcases (show r = 1 ∨ r = 2 by omega) with rfl | rfl
  · rw [show (3-1)*a + 1*b = 2*a + b by omega] at ht tn
    exact no_short hm pa (by omega) (by omega) hd hy ht
  · rw [show (3-2)*a + 2*b = 2*b + a by omega] at ht tn
    rw [← hy] at hd ht
    exact no_short hm (by omega) pa (by omega) hd hy.symm ht

-- In the first two words a green site cannot be 3 or 7 modulo 8.
-- In the last word the only even green residue is 6.
private theorem green_table : ∀ j : Fin 8,
    ((digit 0 j.val).val = 2 → 3 ≤ j.val) ∧
    (∀ p : Fin 3, (digit p j.val).val = 2 →
      (2*((j.val+1)%8))%8 = 6 → p = 2) ∧
    ((digit 2 j.val).val = 2 ↔ (j.val+1)%8 ≠ 0 ∧ (j.val+1)%8 ≠ 2 ∧ (j.val+1)%8 ≠ 4) := by
  decide +kernel

private theorem high_green {M x : Nat} (hm : 18 ≤ M) (hx : 4*M ≤ x) :
    (colour M x).val = 2 ↔ x%8 ≠ 0 ∧ x%8 ≠ 2 ∧ x%8 ≠ 4 := by
  rw [colour, band, ite_eq_right (by omega), ite_eq_right (by omega)]
  have tab := (green_table ⟨(x-1)%8, by omega⟩).2.2
  simp only [Nat.mod_add_mod, Nat.sub_add_cancel (show 1 ≤ x by omega)] at tab
  exact tab

private theorem first_green {M x : Nat} (px : 1 ≤ x) (gx : (colour M x).val = 2) :
    4 ≤ x := by
  by_cases h : x ≤ 8
  · rw [colour, band, ite_eq_left h] at gx
    have := (green_table ⟨(x-1)%8, by omega⟩).1 gx
    change 3 ≤ (x-1)%8 at this
    omega
  · omega

-- If a green target has twice the residue of a green input x, then
-- x must be in the last word. Its first three sites 4M,4M+1,4M+2
-- still cannot have the required residue.
private theorem late_input {M x t : Nat} (hm : 18 ≤ M) (phase : M%8 = 2)
    (px : 1 ≤ x) (gx : (colour M x).val = 2)
    (ht : 4*M ≤ t) (gt : (colour M t).val = 2)
    (rem : t%8 = (2*(x%8))%8) : 4*M+3 ≤ x := by
  have high := (high_green hm ht).mp gt
  have six : (2*(x%8))%8 = 6 := by omega
  have tab := (green_table ⟨(x-1)%8, by omega⟩).2.1 (band M x) gx
  simp only [Nat.mod_add_mod, Nat.sub_add_cancel px] at tab
  have last := tab six
  unfold band at last
  (repeat' split at last) <;> omega

private theorem green_target {M a b r : Nat} (ab : a ≤ b) (hr : r < M) :
    target M 2 a b r = M*a + r*(b-a) := by
  change (M-r)*a + r*b = _
  have eq : M*a = (M-r)*a + r*a := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hr)]
  rw [eq, Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_of_le ab]

/-- The green coefficients excluded by the construction. -/
def restricted (r : Nat) : Prop := r%8 = 0 ∨ r%8 = 2

private theorem green_rem {M a b r : Nat} (phase : M%8 = 2)
    (hr : r < M) (res : restricted r) :
    target M 2 a b r % 8 = (2*(a%8))%8 ∨ target M 2 a b r % 8 = (2*(b%8))%8 := by
  unfold target
  rw [show arity M 2 = M from rfl, Nat.add_mod, Nat.mul_mod, Nat.mul_mod r b]
  rcases res with h | h
  · left
    simp [h, show (M-r)%8 = 2 by omega]
  · right
    simp [h, show (M-r)%8 = 0 by omega]

-- A green hit with r ≥ 2 satisfies t ≥ (M−2)a + 2b ≥ 4M−8 + 2b.
-- At b ≥ 4M+3 the upper bound 12M−2 forces equality throughout.
private theorem tight {M a b r t : Nat} (hm : 18 ≤ M) (a4 : 4 ≤ a) (ab : a ≤ b)
    (r2 : 2 ≤ r) (eq : t = M*a + r*(b-a)) (bound : t ≤ 12*M-2)
    (late : 4*M+3 ≤ b) :
    a = 4 ∧ b = 4*M+3 ∧ r = 2 ∧ t = 12*M-2 := by
  have step := Nat.mul_le_mul_right (b-a) r2
  have base := Nat.mul_le_mul_left (M-2) a4
  rw [Nat.sub_mul M 2 a] at base
  have aeq : a = 4 := by
    by_cases h : 5 ≤ a
    · have more := Nat.mul_le_mul_left (M-2) h
      rw [Nat.sub_mul M 2 a] at more
      omega
    · omega
  have req : r = 2 := by
    by_cases h : 3 ≤ r
    · have more := Nat.mul_le_mul_right (b-a) h
      omega
    · omega
  omega

/-- Through the extra site, the only green hit in either restricted
class is the one with two copies of 4M+3, landing at the extra site. -/
theorem boundary {s M a b r : Nat} (hs : 2 ≤ s) (hM : M = 8*s+2)
    (res : restricted r) (hit : TripleOn (12*M-2) M (colour M) 2 a b r) :
    a = 4 ∧ b = 4*M+3 ∧ r = 2 ∧ target M 2 a b r = 12*M-2 := by
  obtain ⟨pa,ab,_,pr,hr,_,tn,fa,fb,ft⟩ := hit
  change r < M at hr
  have hm : 18 ≤ M := by omega
  have phase : M%8 = 2 := by omega
  have a4 := first_green pa fa
  have eq := green_target ab hr
  have ma := Nat.mul_le_mul_left M a4
  have ht : 4*M ≤ target M 2 a b r := by omega
  have r2 : 2 ≤ r := by unfold restricted at res; omega
  apply tight hm a4 ab r2 eq tn
  rcases green_rem (a := a) (b := b) phase hr res with ra | rb
  · exact Nat.le_trans (late_input hm phase pa fa ht ft ra) ab
  · exact late_input hm phase (by omega) fb ht ft rb

/-- The next site really does give the boundary hit. -/
theorem one_more {s M : Nat} (hs : 2 ≤ s) (hM : M = 8*s+2) :
    TripleOn (12*M-2) M (colour M) 2 4 (4*M+3) 2 ∧
    target M 2 4 (4*M+3) 2 = 12*M-2 := by
  have eq : target M 2 4 (4*M+3) 2 = 12*M-2 := by
    change (M-2)*4 + 2*(4*M+3) = _
    omega
  have four : (colour M 4).val = 2 := rfl
  refine ⟨?_, eq⟩
  rw [TripleOn, eq, show arity M 2 = M from rfl, four,
      high_green (by omega) (by omega), high_green (by omega) (by omega)]
  omega

/-- No ordered hit through 12M−3 if green r must be 0 or 2 modulo 8. -/
theorem obstruction {s M c a b r : Nat} (hs : 2 ≤ s) (hM : M = 8*s+2)
    (allowed : c = 2 → restricted r) :
    ¬ TripleOn (12*M-3) M (colour M) c a b r := by
  intro hit
  have hc := only_green (by omega) (by omega) hit
  subst hc
  obtain ⟨_,_,_,last⟩ := boundary hs hM (allowed rfl) (hit.mono (by omega))
  obtain ⟨_,_,_,_,_,_,tn,_⟩ := hit
  omega

/-- 4M+r works for all the remaining classes except 4. For that class
use 5M+r, which has residue 6. -/
theorem adjacent {s M r : Nat} (hs : 2 ≤ s) (hM : M = 8*s+2)
    (pr : 1 ≤ r) (hr : r < M) (outside : ¬ restricted r) :
    Triple M (colour M) 2 4 5 r ∨ Triple M (colour M) 2 5 6 r := by
  have four : (colour M 4).val = 2 := rfl
  have five : (colour M 5).val = 2 := rfl
  have six : (colour M 6).val = 2 := rfl
  by_cases h : r%8 = 4
  · right
    have eq : target M 2 5 6 r = 5*M+r := by
      change (M-r)*5 + r*6 = _
      omega
    rw [Triple, board, eq, show arity M 2 = M from rfl, five, six, high_green (by omega) (by omega)]
    omega
  · left
    have eq : target M 2 4 5 r = 4*M+r := by
      change (M-r)*4 + r*5 = _
      omega
    rw [Triple, board, eq, show arity M 2 = M from rfl, four, five, high_green (by omega) (by omega)]
    unfold restricted at outside
    omega

/-- The exact colour and coefficient set, unchanged throughout the
closed interval of board lengths from 11M+10 to 12M−3. -/
theorem hits_iff {s M N : Nat} (hs : 2 ≤ s) (hM : M = 8*s+2)
    (lo : 11*M+10 ≤ N) (hi : N ≤ 12*M-3) (c r : Nat) :
    (∃ a b, TripleOn N M (colour M) c a b r) ↔
      c = 2 ∧ 1 ≤ r ∧ r < M ∧ ¬ restricted r := by
  constructor
  · rintro ⟨a,b,hit⟩
    have hc := only_green (by omega) (by omega) hit
    subst hc
    have absent : ¬ restricted r := fun res =>
      obstruction hs hM (fun _ => res) (hit.mono hi)
    obtain ⟨_,_,_,pr,hr,_⟩ := hit
    exact ⟨rfl,pr,hr,absent⟩
  · rintro ⟨rfl,pr,hr,outside⟩
    rcases adjacent hs hM pr hr outside with h | h
    · exact ⟨4,5,TripleOn.mono (N := board M) h lo⟩
    · exact ⟨5,6,TripleOn.mono (N := board M) h lo⟩

/-- Even allowing every coefficient in both residue classes fails on
the finite board. -/
theorem not_board_forces {s M : Nat} (hs : 2 ≤ s) (hM : M = 8*s+2) :
    ¬ BoardForces M restricted := by
  intro force
  obtain ⟨c,a,b,r,hit,allowed⟩ := (board_iff M _).mp force (colour M)
  change TripleOn (board M) M (colour M) c a b r at hit
  exact obstruction hs hM allowed (hit.mono (by unfold board; omega))

theorem not_2810 {s M : Nat} (hs : 2 ≤ s) (hM : M = 8*s+2) :
    ¬ BoardForces M (· ∈ [2,8,10]) := by
  intro force
  apply not_board_forces hs hM
  rw [board_iff] at force ⊢
  exact force.mono (by intro r h; simp at h; unfold restricted; omega)

/-- The minimal choice {2,8,10} at M = 13 fails for arbitrarily large M. -/
theorem contrast :
    BoardForces 13 (· ∈ [2,8,10]) ∧
    ∀ n : Nat, ∃ M, n < M ∧ ¬ BoardForces M (· ∈ [2,8,10]) := by
  constructor
  · exact (board13 (· ∈ [2,8,10])).mpr (by decide)
  · intro n
    exact ⟨8*(n+2)+2, by omega, not_2810 (s := n+2) (by omega) rfl⟩

end AutoMath.Schur44U.Ordered.Eight
