import AutoMath.Schur44UOrderedBase

/-!
# An ordered obstruction modulo 18 for (4,4,M+1)

For M = 18s+1 with s positive, the colouring below avoids ordered hits
through 12M−9 when the green multiplicity r is 0 or 1 modulo 18.
The argument allows a = b and keeps both short multiplicities.
-/

namespace AutoMath.Schur44U.Ordered.Residues

open TwoFinite (arity board)

/-- Ordered.Triple with an independent upper bound on the sites. -/
def TripleOn (N M : Nat) (f : Nat → Fin 3) (c a b r : Nat) : Prop :=
  1 ≤ a ∧ a ≤ b ∧ b ≤ N ∧ 1 ≤ r ∧ r < arity M c ∧
  1 ≤ target M c a b r ∧ target M c a b r ≤ N ∧
  (f a).val = c ∧ (f b).val = c ∧ (f (target M c a b r)).val = c

theorem TripleOn.mono {N N' M c a b r : Nat} {f : Nat → Fin 3}
    (hit : TripleOn N M f c a b r) (le : N ≤ N') : TripleOn N' M f c a b r := by
  obtain ⟨pa,ab,bn,pr,rh,pt,tn,fa,fb,ft⟩ := hit
  exact ⟨pa,ab,Nat.le_trans bn le,pr,rh,pt,Nat.le_trans tn le,fa,fb,ft⟩

-- The last digit in each word is at residue 0.
private def low (i : Nat) : Fin 3 :=
  if i = 0 ∨ 9 ≤ i then 2 else if 3 ≤ i ∧ i ≤ 6 then 0 else 1

private def high (i : Nat) : Fin 3 :=
  if 1 ≤ i ∧ i ≤ 8 then 2 else if 11 ≤ i ∧ i ≤ 16 then 0 else 1

/-- Read 110000112222222222 through 3M and 222222221100000011 from
9M, both indexed from site 1. Fill the open middle interval with green. -/
def colour (M x : Nat) : Fin 3 :=
  if x ≤ 3*M then low (x % 18) else if 9*M ≤ x then high (x % 18) else 2

private theorem short_band {M x : Nat} {d : Fin 3} (hd : d ≠ 2) (h : colour M x = d) :
    (x ≤ 3*M ∧ low (x % 18) = d) ∨ (9*M ≤ x ∧ high (x % 18) = d) := by
  unfold colour at h
  split at h
  · exact .inl ⟨by assumption, h⟩
  · split at h
    · exact .inr ⟨by assumption, h⟩
    · exact (hd h.symm).elim

-- The repeated input i must be low. The singleton j and the target
-- use the same word except for the endpoint case below.
private theorem short_table : ∀ i j : Fin 18, low i.val ≠ 2 →
    (low j.val = low i.val → low ((2*i.val + j.val) % 18) ≠ low i.val) ∧
    (high j.val = low i.val → high ((2*i.val + j.val) % 18) ≠ low i.val) := by
  decide +kernel

private theorem no_short {M x y : Nat} {d : Fin 3} (hm : 19 ≤ M) (phase : M % 18 = 1)
    (hd : d ≠ 2) (hx : colour M x = d) (hy : colour M y = d)
    (ht : colour M (2*x + y) = d) (bound : 2*x + y ≤ 12*M - 9) : False := by
  obtain ⟨xl,xc⟩ := (short_band hd hx).resolve_right (by intro h; omega)
  rw [← xc] at hd hy ht
  have tab := short_table ⟨x % 18, by omega⟩ ⟨y % 18, by omega⟩ hd
  have rem : (2*x + y) % 18 = (2*(x % 18) + y % 18) % 18 := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_add_mod]
  rcases short_band hd hy with ⟨yl,yc⟩ | ⟨yh,yc⟩ <;>
    rcases short_band hd ht with ⟨tl,tc⟩ | ⟨th,tc⟩
  · rw [rem] at tc
    exact tab.1 yc tc
  · -- Three low inputs can reach the high word only at its first site.
    have xe : x = 3*M := by omega
    have ye : y = 3*M := by omega
    rw [show (2*x + y) % 18 = 9 by omega, show x % 18 = 3 by omega] at tc
    have : (1 : Fin 3) = 0 := tc
    omega
  · omega
  · rw [rem] at tc
    exact tab.2 yc tc

private theorem low_green {M x : Nat} (hx : x ≤ 3*M) :
    (colour M x).val = 2 ↔ x % 18 = 0 ∨ 9 ≤ x % 18 := by
  rw [colour, ite_eq_left hx, low]
  split
  · exact ⟨fun _ => by assumption, fun _ => rfl⟩
  · split <;> omega

private theorem high_green {M x : Nat} (hm : 19 ≤ M) (hx : 9*M ≤ x) :
    (colour M x).val = 2 ↔ 1 ≤ x % 18 ∧ x % 18 ≤ 8 := by
  rw [colour, ite_eq_right (by omega), ite_eq_left hx, high]
  split
  · exact ⟨fun _ => by assumption, fun _ => rfl⟩
  · split <;> omega

private theorem green_target {M a b r : Nat} (ab : a ≤ b) (hr : r < M) :
    target M 2 a b r = M*a + r*(b-a) := by
  change (M-r)*a + r*b = _
  have eq : M*a = (M-r)*a + r*a := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hr)]
  rw [eq, Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_of_le ab]

-- With r positive, t is at least both Ma and (M−1)a+b.
private theorem green_bounds {M a b r t : Nat} (hm : 19 ≤ M) (pa : 1 ≤ a) (ab : a ≤ b)
    (pr : 1 ≤ r) (ga : (colour M a).val = 2)
    (eq : t = M*a + r*(b-a)) (bound : t ≤ 12*M - 9) :
    9 ≤ a ∧ a ≤ 11 ∧ b ≤ 3*M ∧ 9*M ≤ t := by
  have a9 : 9 ≤ a := by
    by_cases h : a ≤ 8
    · have := (low_green (M := M) (x := a) (by omega)).mp ga
      omega
    · omega
  have a11 : a ≤ 11 := by
    by_cases h : 12 ≤ a
    · have := Nat.mul_le_mul_left M h
      omega
    · omega
  have ma := Nat.mul_le_mul_left M a9
  have step := Nat.mul_le_mul_right (b-a) pr
  rw [Nat.one_mul] at step
  have rest := Nat.mul_le_mul_left (M-1) a9
  rw [Nat.sub_mul M 1 a, Nat.one_mul] at rest
  omega

private theorem green_rem {M a b r : Nat} (phase : M % 18 = 1) (hr : r < M)
    (allowed : r % 18 ≤ 1) :
    target M 2 a b r % 18 = a % 18 ∨ target M 2 a b r % 18 = b % 18 := by
  unfold target
  rw [show arity M 2 = M from rfl, Nat.add_mod, Nat.mul_mod, Nat.mul_mod r b]
  rcases (show r % 18 = 0 ∨ r % 18 = 1 by omega) with h | h
  · simp [h, show (M-r) % 18 = 1 by omega]
  · simp [h, show (M-r) % 18 = 0 by omega]

/-- No ordered triple on the extended board. Only green is restricted. -/
theorem obstruction {s M c a b r : Nat} (hs : 1 ≤ s) (hM : M = 18*s + 1)
    (allowed : c = 2 → r % 18 ≤ 1) :
    ¬ TripleOn (12*M - 9) M (colour M) c a b r := by
  rintro ⟨pa,ab,_,pr,rh,_,tn,fa,fb,ft⟩
  have hm : 19 ≤ M := by omega
  have phase : M % 18 = 1 := by omega
  by_cases hc : c = 2
  · subst hc
    change r < M at rh
    obtain ⟨_,a11,bl,th⟩ := green_bounds hm pa ab pr fa (green_target ab rh) tn
    have ra := (low_green (M := M) (x := a) (by omega)).mp fa
    have rb := (low_green bl).mp fb
    have rt := (high_green hm th).mp ft
    have rem := green_rem (a := a) (b := b) phase rh (allowed rfl)
    omega
  have hd : colour M a ≠ 2 := fun h => hc (fa.symm.trans (congrArg Fin.val h))
  have hy := Fin.ext (fb.trans fa.symm)
  have ht := Fin.ext (ft.trans fa.symm)
  unfold target at ht tn
  rw [show arity M c = 3 by simp [arity, hc]] at rh ht tn
  rcases (show r = 1 ∨ r = 2 by omega) with rfl | rfl
  · rw [show (3-1)*a + 1*b = 2*a + b by omega] at ht tn
    exact no_short hm phase hd rfl hy ht tn
  · rw [show (3-2)*a + 2*b = 2*b + a by omega] at ht tn
    exact no_short hm phase hd hy rfl ht tn

/-- Restrict the same colouring to the original finite board [1,11M+10]. -/
theorem not_board_forces {s M : Nat} (hs : 1 ≤ s) (hM : M = 18*s + 1) :
    ¬ BoardForces M (fun r => r % 18 ≤ 1) := by
  intro force
  obtain ⟨c,a,b,r,hit,allowed⟩ := (board_iff M _).mp force (colour M)
  -- At this bound TripleOn is definitionally Ordered.Triple.
  change TripleOn (board M) M (colour M) c a b r at hit
  exact obstruction hs hM allowed (hit.mono (by unfold board; omega))

/-- In particular, one copy of the larger green summand fails for
arbitrarily large M, even through 12M−9. -/
theorem one_copy_unbounded (n : Nat) :
    ∃ M, n < M ∧ ¬ BoardForces M (fun r => r = 1) ∧
      ∀ c a b r, (c = 2 → r = 1) → ¬ TripleOn (12*M - 9) M (colour M) c a b r := by
  let M := 18*(n+1) + 1
  have hs : 1 ≤ n+1 := by omega
  refine ⟨M, by unfold M; omega, ?_, ?_⟩
  · intro force
    apply not_board_forces hs (M := M) rfl
    apply (board_iff M _).mpr
    exact ((board_iff M _).mp force).mono (by intro r h; omega)
  · intro c a b r allowed
    apply obstruction hs rfl
    intro hc
    rw [allowed hc]
    omega

/-- Allowing r = 2 gives a hit already on the original board. -/
theorem two_hit {s M : Nat} (hs : 1 ≤ s) (hM : M = 18*s + 1) :
    Triple M (colour M) 2 9 14 2 ∧ target M 2 9 14 2 = 9*M + 10 := by
  have eq : target M 2 9 14 2 = 9*M + 10 := by
    change (M-2)*9 + 2*14 = _
    omega
  refine ⟨?_, eq⟩
  rw [Triple, board, eq, show arity M 2 = M from rfl,
      low_green (by omega), low_green (by omega), high_green (by omega) (by omega)]
  omega

/-- Extending the rule by one site puts a green r = 1 hit at that site. -/
theorem one_more {s M : Nat} (hs : 1 ≤ s) (hM : M = 18*s + 1) :
    TripleOn (12*M - 8) M (colour M) 2 9 (3*M+1) 1 ∧
      target M 2 9 (3*M+1) 1 = 12*M - 8 := by
  have eq : target M 2 9 (3*M+1) 1 = 12*M - 8 := by
    change (M-1)*9 + 1*(3*M+1) = _
    omega
  have mid : (colour M (3*M+1)).val = 2 := by
    rw [colour, ite_eq_right (by omega), ite_eq_right (by omega)]
    rfl
  refine ⟨?_, eq⟩
  rw [TripleOn, eq, show arity M 2 = M from rfl,
      low_green (by omega), mid, high_green (by omega) (by omega)]
  omega

end AutoMath.Schur44U.Ordered.Residues
