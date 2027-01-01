import AutoMath.Schur46UGreenSetsBase

/-!
# Four ordered hits on every (4,6,M+1) board from M = 13

Retain the first 29 and last 17 letters of the M = 13 obstruction.
With the whole intervening interval green, the short equations reduce
to two fixed tables. Green targets must lie in the suffix, where the
only green offset is 12.
-/

namespace AutoMath.Schur46U.GreenTail

open FixedCaps (arity bound target Triple ofColouring)

private def prefixWord : List (Fin 3) :=
  [0,0,1,1,1,1,1,1,0,1,1,1,1,1,0,0,2,2,2,2,2,0,0,2,2,2,2,2,0]

private def suffixWord : List (Fin 3) :=
  [1,0,0,1,1,1,1,1,1,0,1,1,2,1,1,0,0]

private def low (x : Nat) : Fin 3 := prefixWord[x-1]?.getD 2
private def high (d : Nat) : Fin 3 := suffixWord[d]?.getD 2

/-- On [1,17M+16], use 00111111011111002222200222220 from site 1,
green through 17M−1 and 10011111101121100 from site 17M. -/
def colour (M x : Nat) : Fin 3 :=
  if x < 17*M then low x else high (x - 17*M)

private theorem low_short {a : Nat} (h : (low a).val < 2) : a ≤ 29 := by
  by_cases ha : a ≤ 29
  · exact ha
  have out : prefixWord.length ≤ a - 1 := by change 29 ≤ a - 1; omega
  rw [low, List.getElem?_eq_none out] at h
  exact absurd h (by decide)

-- For c < 2 the arity is independent of M. Use M = 0 in both tables.
private theorem prefix_pairs : ∀ i j : Fin 30, 1 ≤ i.val → i.val ≤ j.val →
    let c := (low i.val).val
    c < 2 → (low j.val).val = c →
    ∀ r : Fin 5, 1 ≤ r.val → r.val < arity 0 c →
      (low (target 0 c i.val j.val r.val)).val ≠ c := by decide +kernel

private theorem suffix_pairs : ∀ i : Fin 30, 1 ≤ i.val →
    let c := (low i.val).val
    c < 2 → ∀ j : Fin 17, (high j.val).val = c →
      (high ((arity 0 c - 1)*i.val + j.val)).val ≠ c := by decide +kernel

variable {M c a b r : Nat}

private theorem no_short (hm : 13 ≤ M) (hc : c < 2)
    (hit : Triple M (ofColouring (colour M)) c a b r) : False := by
  obtain ⟨_,pa,ab,bn,pr,rh,_,tn,fa,fb,ft⟩ := hit
  unfold bound at bn tn
  unfold ofColouring at fa fb ft
  have same : arity M c = arity 0 c ∧ arity M c ≤ 5 := by
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;> simp [arity]
  -- At least one copy of each input occurs, even on the diagonal.
  have sum : a + b ≤ target M c a b r := by
    have ha := Nat.mul_le_mul_right a (show 1 ≤ arity M c - r by omega)
    have hb := Nat.mul_le_mul_right b pr
    unfold target
    omega
  rw [colour, ite_eq_left (show a < 17*M by omega)] at fa
  subst c
  have al := low_short hc
  by_cases bl : b < 17*M
  · rw [colour, ite_eq_left bl] at fb
    have small := low_short (show (low b).val < 2 by rw [fb]; exact hc)
    have top : target M (low a).val a b r ≤ 5*b := calc
      _ ≤ (arity M (low a).val - r)*b + r*b :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ ab) _
      _ = arity M (low a).val * b := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt rh)]
      _ ≤ _ := Nat.mul_le_mul_right b same.2
    rw [colour, ite_eq_left (by omega)] at ft
    rw [target, same.1] at ft
    exact prefix_pairs ⟨a,by omega⟩ ⟨b,by omega⟩ pa ab hc fb ⟨r,by omega⟩ pr
      (by rw [← same.1]; exact rh) ft
  · -- Two suffix summands already exceed the board.
    have one : r = 1 := by
      by_cases h : 2 ≤ r
      · have := Nat.mul_le_mul_right b h
        unfold target at tn
        omega
      · omega
    subst r
    have t : target M (low a).val a b 1 =
        17*M + ((arity 0 (low a).val - 1)*a + (b - 17*M)) := by
      rw [target, same.1, Nat.one_mul]
      omega
    rw [colour, ite_eq_right bl] at fb
    rw [t, colour, ite_eq_right (by omega), Nat.add_sub_cancel_left] at ft
    exact suffix_pairs ⟨a,by omega⟩ pa hc ⟨b - 17*M,by omega⟩ fb ft

private theorem first_green : ∀ x : Fin 17, 1 ≤ x.val → (low x.val).val ≠ 2 := by
  decide +kernel

private theorem suffix_green : ∀ d : Fin 17, (high d.val).val = 2 ↔ d.val = 12 := by
  decide +kernel

private theorem green_target (ab : a ≤ b) (hr : r < M) :
    target M 2 a b r = M*a + r*(b-a) := by
  change (M-r)*a + r*b = _
  have splitM : M*a = (M-r)*a + r*a := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hr)]
  rw [splitM, Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_of_le ab]

private theorem location (hm : 13 ≤ M)
    (hit : Triple M (ofColouring (colour M)) c a b r) :
    c = 2 ∧ a = 17 ∧ target M c a b r = 17*M + 12 := by
  have green : c = 2 := by
    by_cases h : c < 2
    · exact (no_short hm h hit).elim
    · have := hit.1
      omega
  subst c
  refine ⟨rfl,?_⟩
  obtain ⟨_,pa,ab,_,_,rh,_,tn,fa,_,ft⟩ := hit
  unfold ofColouring at fa ft
  unfold bound at tn
  have amin : 17 ≤ a := by
    by_cases h : a < 17
    · rw [colour, ite_eq_left (by omega)] at fa
      exact (first_green ⟨a,h⟩ pa fa).elim
    · omega
  have eq := green_target ab (show r < M from rh)
  have lower := Nat.mul_le_mul_left M amin
  rw [colour, ite_eq_right (by omega)] at ft
  have off : target M 2 a b r - 17*M = 12 :=
    (suffix_green ⟨_,by omega⟩).mp ft
  -- A larger first summand would force 18M ≤ 17M+12.
  by_cases h : 18 ≤ a
  · have := Nat.mul_le_mul_left M h
    omega
  · omega

/-- Every unrestricted hit on this colouring ends at the same site. -/
theorem hit_target (hm : 13 ≤ M)
    (hit : Triple M (ofColouring (colour M)) c a b r) :
    target M c a b r = 17*M + 12 :=
  (location hm hit).2.2

-- The other factor pairs of 12 give b = 23 or 29, both red.
private theorem factors : ∀ i : Fin 13, ∀ j : Fin 30,
    (i.val * (j.val - 17) = 12 ∧ (low j.val).val = 2) ↔
      ((i.val = 3 ∧ j.val = 21) ∨ (i.val = 4 ∧ j.val = 20) ∨
       (i.val = 6 ∧ j.val = 19) ∨ (i.val = 12 ∧ j.val = 18)) := by decide +kernel

/-- Exact classification with a ≤ b and every legal coefficient in every colour. -/
theorem hits (hm : 13 ≤ M) (c a b r : Nat) :
    Triple M (ofColouring (colour M)) c a b r ↔
      c = 2 ∧ a = 17 ∧
      ((r = 3 ∧ b = 21) ∨ (r = 4 ∧ b = 20) ∨ (r = 6 ∧ b = 19) ∨ (r = 12 ∧ b = 18)) := by
  constructor
  · intro hit
    obtain ⟨rfl,rfl,t⟩ := location hm hit
    obtain ⟨_,_,ab,_,pr,rh,_,_,_,fb,_⟩ := hit
    rw [green_target ab (show r < M from rh), Nat.mul_comm M] at t
    have prod : r * (b - 17) = 12 := Nat.add_left_cancel t
    have pos : 1 ≤ b - 17 := by
      by_cases h : b = 17
      · simp [h] at prod
      · omega
    -- Each positive factor is at most 12, so b is still in the prefix.
    have rle := Nat.mul_le_mul_left r pos
    have ble := Nat.mul_le_mul_right (b - 17) pr
    rw [ofColouring, colour, ite_eq_left (by omega)] at fb
    exact ⟨rfl,rfl,(factors ⟨r,by omega⟩ ⟨b,by omega⟩).mp ⟨prod,fb⟩⟩
  · rintro ⟨rfl,rfl,pairs⟩
    obtain ⟨prod,gb⟩ := (factors ⟨r,by omega⟩ ⟨b,by omega⟩).mpr pairs
    have t : target M 2 17 b r = 17*M + 12 := by
      rw [green_target (by omega) (by omega), Nat.mul_comm M, prod]
    rw [Triple, t, bound, show arity M 2 = M from rfl]
    refine ⟨by decide, by decide, by omega, by omega, by omega, by omega,
      by omega, by omega, ?_, ?_, ?_⟩
    · rw [ofColouring, colour, ite_eq_left (by omega)]
      rfl
    · rw [ofColouring, colour, ite_eq_left (by omega)]
      exact gb
    · rw [ofColouring, colour, ite_eq_right (by omega), Nat.add_sub_cancel_left]
      rfl

/-- The forcing predicate must meet this set on each board separately. -/
theorem necessary (hm : 13 ≤ M) {G : Nat → Prop} (force : GreenSets.Forces M G) :
    G 3 ∨ G 4 ∨ G 6 ∨ G 12 := by
  obtain ⟨c,a,b,r,hit,hg⟩ := force (colour M)
  obtain ⟨green,_,pairs⟩ := (hits hm c a b r).mp hit
  have gr := hg green
  rcases pairs with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
  · exact .inl gr
  · exact .inr (.inl gr)
  · exact .inr (.inr (.inl gr))
  · exact .inr (.inr (.inr gr))

theorem not_forces125 (hm : 13 ≤ M) : ¬ GreenSets.Forces M (· ∈ [1,2,5]) := by
  intro force
  have := necessary hm force
  simp at this

/-- At M = 12 the diagonal hits the green suffix for every legal r,
in particular for each of 1, 2 and 5. -/
theorem diagonal12 (pr : 1 ≤ r) (hr : r < 12) :
    Triple 12 (ofColouring (colour 12)) 2 18 18 r ∧ target 12 2 18 18 r = 216 := by
  have t : target 12 2 18 18 r = 216 := by
    rw [green_target (Nat.le_refl _) hr]
    simp
  refine ⟨?_,t⟩
  rw [Triple, t]
  exact ⟨by decide, by decide, by decide, by decide, pr, hr, by decide, by decide, rfl, rfl, rfl⟩

end AutoMath.Schur46U.GreenTail
