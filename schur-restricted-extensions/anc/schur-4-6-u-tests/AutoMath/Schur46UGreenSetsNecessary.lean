import AutoMath.Schur46UGreenSetsBase

/-!
# Obstructions for ordered green coefficients on boards 5, 6 and 13

Generalize the PairNecessary scan to check an arbitrary decidable
condition on every hit. For M = 13 we also pin down both summands and
the target. The forcing predicate G itself need not be decidable.
-/

namespace AutoMath.Schur46U.GreenSets

open FixedCaps (arity bound target Triple ofColouring)

/-- The colour of a fixes h. Skip a only if even h copies of a exceed
the board. Otherwise include b = a and every r from 1 through h−1. -/
private def scan (M : Nat) (f : Nat → Fin 3) (P : Nat → Nat → Nat → Nat → Nat → Prop)
    [∀ c a b r t, Decidable (P c a b r t)] : Bool :=
  (List.range' 1 (bound M)).all fun a =>
    let c := (f a).val
    if arity M c * a ≤ bound M then
      (List.range' a (bound M + 1 - a)).all fun b =>
        if (f b).val = c then
          (List.range' 1 (arity M c - 1)).all fun r =>
            let t := target M c a b r
            decide (t ≤ bound M → (f t).val = c → P c a b r t)
        else true
    else true

private theorem scan_sound {M c a b r : Nat} {f : Nat → Fin 3}
    {P : Nat → Nat → Nat → Nat → Nat → Prop} {dec : ∀ c a b r t, Decidable (P c a b r t)}
    (ok : @scan M f P dec = true) (hit : Triple M (ofColouring f) c a b r) :
    P c a b r (target M c a b r) := by
  obtain ⟨_,pa,ab,bn,pr,rh,_,tn,fa,fb,ft⟩ := hit
  have fit : arity M c * a ≤ bound M := calc
    _ = (arity M c - r) * a + r * a := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt rh)]
    _ ≤ target M c a b r := Nat.add_le_add_left (Nat.mul_le_mul_left r ab) _
    _ ≤ _ := tn
  change (f a).val = c at fa
  subst fa
  simp only [scan, List.all_eq_true, List.mem_range'_1, ite_eq_right_iff,
    decide_eq_true_eq] at ok
  exact ok a ⟨pa,by omega⟩ fit b ⟨ab,by omega⟩ fb r ⟨pr,by omega⟩ tn ft

-- The four fixed words of research/search/schur-multiplicities/pair.py.
-- The first digit is the colour of site 1.
private def colour (w : List (Fin 3)) (i : Nat) : Fin 3 := w[i-1]?.getD 0

private def one : List (Fin 3) :=
  [2,2,2,2,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,1,0,0,0,0,0,0,0,0,
   0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,
   2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]

private def twoFour : List (Fin 3) :=
  [0,0,1,1,1,1,1,1,0,1,1,1,1,1,0,0,2,2,2,2,0,2,2,2,2,2,2,2,0,2,2,2,2,2,
   2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,0,2,2,2,
   2,2,2,2,2,2,0,0,2,2,2,2,2,2,2,2,0,1,1,0,2,1,0,1,1,1,1,1,1,0,0,1,1]

private def fourFive : List (Fin 3) :=
  [0,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,0,1,1,1,1,0,1,1,1,1,1,1,0,1,1,1,
   1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,
   1,1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,0,0,1,1,1,2,0,0,
   2,2,2,2,2,0,0,2,2,2,2,2,0,2,2,0]

private def lastWord : List (Fin 3) :=
  [0,0,1,1,1,1,1,1,0,1,1,1,1,1,0,0,2,2,2,2,2,0,0,2,2,2,2,2,0,2,2,2,2,2,
   2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,
   2,2,2,2,2,2,2,2,1,2,1,2,1,1,2,2,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,
   2,2,2,2,2,2,2,2,2,1,2,2,2,1,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,0,2,2,2,
   2,2,2,2,2,0,1,2,1,2,0,2,2,2,1,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,0,2,2,
   0,2,2,2,2,2,2,2,2,0,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,
   2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,0,0,1,1,1,1,1,1,0,1,1,2,1,1,0,0]

/-- The M = 13 colouring avoiding green multiplicities 1,2,5. -/
def word13 : Nat → Fin 3 := colour lastWord

private theorem lengths :
    one.length = bound 5 ∧ twoFour.length = bound 5 ∧ fourFive.length = bound 6 ∧
    lastWord.length = bound 13 := by decide +kernel

private def onlyGreen (M : Nat) (f : Nat → Fin 3) (rs : List Nat) : Bool :=
  scan M f (fun c _ _ r _ => c = 2 ∧ r ∈ rs)

private theorem first : onlyGreen 5 (colour one) [1] = true := by decide +kernel
private theorem second : onlyGreen 5 (colour twoFour) [2,4] = true := by decide +kernel
private theorem third : onlyGreen 6 (colour fourFive) [4,5] = true := by decide +kernel

private theorem meets {M : Nat} {G : Nat → Prop} {f : Nat → Fin 3} {rs : List Nat}
    (force : Forces M G) (ok : onlyGreen M f rs = true) : ∃ r ∈ rs, G r := by
  obtain ⟨c,a,b,r,hit,hg⟩ := force f
  unfold onlyGreen at ok
  obtain ⟨green,mem⟩ := scan_sound ok hit
  exact ⟨r,mem,hg green⟩

/-- On boards 5 and 6 alone, G must meet {1}, {2,4} and {4,5}. -/
theorem necessary56 {G : Nat → Prop} (h5 : Forces 5 G) (h6 : Forces 6 G) :
    G 1 ∧ (G 4 ∨ (G 2 ∧ G 5)) := by
  refine ⟨by simpa using meets h5 first, ?_⟩
  have two : G 2 ∨ G 4 := by simpa using meets h5 second
  have five : G 4 ∨ G 5 := by simpa using meets h6 third
  exact two.elim (fun h => five.imp_right (fun k => ⟨h,k⟩)) Or.inl

-- On board 6 we can replace the two board-5 words and keep fourFive.
-- CaDiCaL 3.0.1, --plain --seed=4611, least true colour at each site.
private def one6 : List (Fin 3) :=
  [2,2,2,2,2,1,2,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,
   1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,
   2,0,2,2,2,0,0,0,0,0,2,0,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,
   2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]

private def twoFour6 : List (Fin 3) :=
  [0,0,1,1,1,1,1,1,1,1,1,1,1,1,0,0,2,2,2,2,0,2,2,0,2,2,2,2,0,2,
   2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,
   2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,0,2,2,2,2,2,2,2,2,2,
   2,2,2,2,0,0,2,2,2,2,2,0,0,1,1,2,1,1,1,1,1,1,1,1,1,0,0,1]

private theorem lengths6 :
    one6.length = bound 6 ∧ twoFour6.length = bound 6 := by decide +kernel

private theorem first6 : onlyGreen 6 (colour one6) [1] = true := by decide +kernel
private theorem second6 : onlyGreen 6 (colour twoFour6) [2,4] = true := by decide +kernel

-- Each listed coefficient actually occurs, including a target at the right endpoint.
private theorem hits6 :
    Triple 6 (ofColouring (colour one6)) 2 7 83 1 ∧
    Triple 6 (ofColouring (colour twoFour6)) 2 17 19 2 ∧
    Triple 6 (ofColouring (colour twoFour6)) 2 17 18 4 ∧
    Triple 6 (ofColouring (colour fourFive)) 2 16 17 4 ∧
    Triple 6 (ofColouring (colour fourFive)) 2 15 17 5 := by
  unfold Triple ofColouring
  decide +kernel

/-- Board 6 alone requires all three intersections, even for arbitrary G. -/
theorem necessary6 {G : Nat → Prop} (h6 : Forces 6 G) :
    G 1 ∧ (G 2 ∨ G 4) ∧ (G 4 ∨ G 5) :=
  ⟨by simpa using meets h6 first6, by simpa using meets h6 second6,
   by simpa using meets h6 third⟩

private theorem fourth :
    scan 13 word13 (fun c a b r t => c = 2 ∧ a = 17 ∧ t = 233 ∧
      (r,b) ∈ [(3,21),(4,20),(6,19),(12,18)]) = true := by decide +kernel

theorem target13 {c a b r : Nat} (hit : Triple 13 (ofColouring word13) c a b r) :
    target 13 c a b r = 233 :=
  (scan_sound fourth hit).2.2.1

/-- Exactly four hits on the 237-site board. -/
theorem hits13 (c a b r : Nat) :
    Triple 13 (ofColouring word13) c a b r ↔
      c = 2 ∧ a = 17 ∧
      ((r = 3 ∧ b = 21) ∨ (r = 4 ∧ b = 20) ∨ (r = 6 ∧ b = 19) ∨ (r = 12 ∧ b = 18)) := by
  constructor
  · intro hit
    obtain ⟨green,ha,_,mem⟩ := scan_sound fourth hit
    exact ⟨green,ha,by simpa using mem⟩
  · rintro ⟨rfl,rfl,h⟩
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      unfold Triple ofColouring <;> decide +kernel

theorem necessary {G : Nat → Prop} (h5 : Forces 5 G) (h6 : Forces 6 G) (h13 : Forces 13 G) :
    G 1 ∧ (G 4 ∨ (G 2 ∧ G 5 ∧ (G 3 ∨ G 6 ∨ G 12))) := by
  obtain ⟨one, four | ⟨two,five⟩⟩ := necessary56 h5 h6
  · exact ⟨one,.inl four⟩
  obtain ⟨c,a,b,r,hit,hg⟩ := h13 word13
  obtain ⟨green,_,cases⟩ := (hits13 c a b r).mp hit
  have gr := hg green
  refine ⟨one,?_⟩
  rcases cases with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
  · exact .inr ⟨two,five,.inl gr⟩
  · exact .inl gr
  · exact .inr ⟨two,five,.inr (.inl gr)⟩
  · exact .inr ⟨two,five,.inr (.inr gr)⟩

end AutoMath.Schur46U.GreenSets
