import Init

/-!
The two-value system for (4,7,M+1) on [1,20M+19], M = 10+X.
As in Schur46UTwoSites, distinct affine forms are distinct sites even
when they take the same value at some X. Only coverage is required.
-/

namespace AutoMath.Schur47U.TwoSites

def arity (M c : Nat) : Nat := if c = 2 then M else if c = 1 then 6 else 3

/-- Both summand blocks are nonempty. Their values may coincide. -/
def HasTwo (M : Nat) (f : Nat → Fin 3) : Prop :=
  ∃ (c : Fin 3) (a b r t : Nat),
    0 < a ∧ 0 < b ∧ 0 < t ∧ t ≤ 20 * M + 19 ∧
    f a = c ∧ f b = c ∧ f t = c ∧
    0 < r ∧ r < arity M c.val ∧ (arity M c.val - r) * a + r * b = t

structure Site where
  p : Nat
  q : Nat
  deriving DecidableEq

def Site.eval (s : Site) (X : Nat) := s.p + s.q * X

/-- Constants first. Slope 1 starts at p=1. Slopes 2..18 use all
51 offsets, slope 19 uses 48 and slope 20 uses 38. -/
def site (i : Nat) : Site :=
  bif Nat.blt i 48 then ⟨i + 1, 0⟩
  else bif Nat.blt i 90 then ⟨i - 47, 1⟩
  else bif Nat.blt i 1005 then
    let k := 2 + (i - 90) / 51
    ⟨10 * k - 18 + (i - 90) % 51, k⟩
  else ⟨182 + (i - 1005), 20⟩

/-- j encodes d=j-18. The filter drops all nonpositive intercepts. -/
theorem site_order :
    (List.range 1043).map site =
      (List.range' 1 48).map (fun p => Site.mk p 0) ++
      (List.range' 1 20).flatMap (fun k =>
        (List.range 51).filterMap fun j =>
          let p := 10*k+j-18
          if 1 ≤ p ∧ p ≤ 219 then some (Site.mk p k) else none) := by
  decide +kernel

theorem on_board {i : Nat} (hi : i < 1043) (X : Nat) :
    0 < (site i).eval X ∧ (site i).eval X ≤ 20 * (10+X) + 19 := by
  have ok : 0 < (site i).p ∧ (site i).p ≤ 219 ∧ (site i).q ≤ 20 := by
    unfold site
    simp only [Bool.cond_eq_ite, Nat.blt_eq]
    repeat' first | split | (simp only; omega)
  have hq := Nat.mul_le_mul_right X ok.2.2
  unfold Site.eval
  omega

def slope (c : Nat) : Nat := if c = 2 then 1 else 0

/-- In green, the extra X copies of a give a.p to the slope.
Requiring a.q=0 removes the quadratic coefficient. -/
def sumOK (c r : Nat) (a b t : Site) : Bool :=
  let h := arity 10 c
  Nat.blt c 3 && Nat.blt 0 r && Nat.blt r h &&
    (if c = 2 then Nat.beq a.q 0 else true) &&
    Nat.beq ((h - r) * a.p + r * b.p) t.p &&
    Nat.beq ((h - r) * a.q + r * b.q + slope c * a.p) t.q

theorem sumOK_eval {c r : Nat} {a b t : Site} (ok : sumOK c r a b t = true) (X : Nat) :
    c < 3 ∧ 0 < r ∧ r < arity (10+X) c ∧
    (arity (10+X) c - r) * a.eval X + r * b.eval X = t.eval X := by
  simp only [sumOK, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at ok
  obtain ⟨⟨⟨⟨⟨hc, pos⟩, lt⟩, const⟩, hp⟩, hq⟩ := ok
  have ar : arity (10+X) c = arity 10 c + slope c * X := by
    by_cases green : c = 2 <;> simp [arity, slope, green]
  have extra : slope c * X * a.eval X = slope c * a.p * X := by
    by_cases green : c = 2
    · have zero : a.q = 0 := by simpa [green] using const
      rw [Site.eval, zero, Nat.zero_mul, Nat.add_zero, Nat.mul_right_comm]
    · simp [slope, green]
  refine ⟨hc, pos, by omega, ?_⟩
  rw [show arity (10+X) c - r = arity 10 c - r + slope c * X by omega, Nat.add_mul, extra]
  simp only [Site.eval, ← hp, ← hq, Nat.mul_add, Nat.add_mul, ← Nat.mul_assoc]
  omega

inductive Input
  | one (i : Nat)
  | two (a b r t c : Nat)

def Input.valid : Input → Bool
  | .one i => Nat.blt i 1043
  | .two a b r t c =>
    Nat.blt a 1043 && Nat.blt b 1043 && Nat.blt t 1043 &&
    (bif Nat.beq c 2 then Nat.blt a 20 else Nat.ble a b) &&
    sumOK c r (site a) (site b) (site t)

/-- Bit 2x is positive and bit 2x+1 negative for variable x=3i+c.
OR removes duplicate literals, preserving multiplicities in Input.valid. -/
def P (i c : Nat) := 2 * (3*i+c)
def N (i c : Nat) := 2 * (3*i+c) + 1

def Input.mask : Input → Nat
  | .one i => (1 <<< P i 0) ||| (1 <<< P i 1) ||| (1 <<< P i 2)
  | .two a b _ t c => (1 <<< N a c) ||| (1 <<< N b c) ||| (1 <<< N t c)

def lit (v : Nat → Prop) (L : Nat) : Prop :=
  if L % 2 = 0 then v (L / 2) else ¬ v (L / 2)

def Holds (v : Nat → Prop) (mask : Nat) : Prop :=
  ∃ L, mask.testBit L = true ∧ lit v L

def Model (v : Nat → Prop) : Prop := ∀ e : Input, e.valid = true → Holds v e.mask

def Unsat : Prop := ∀ v : Nat → Prop, Model v → False

def pullback (X : Nat) (f : Nat → Fin 3) (x : Nat) : Prop :=
  (f ((site (x / 3)).eval X)).val = x % 3

theorem pullback_bit {i c : Nat} (hc : c < 3) (X : Nat) (f : Nat → Fin 3) :
    pullback X f (3*i+c) ↔ (f ((site i).eval X)).val = c := by
  simp [pullback, show (3*i+c)/3 = i by omega, show (3*i+c)%3 = c by omega]

theorem pullback_collision {i j c X : Nat} (hc : c < 3)
    (eq : (site i).eval X = (site j).eval X) (f : Nat → Fin 3) :
    pullback X f (3*i+c) ↔ pullback X f (3*j+c) := by
  rw [pullback_bit hc, pullback_bit hc, eq]

private theorem bit {L A B C : Nat} (h : L = A ∨ L = B ∨ L = C) :
    ((1 <<< A) ||| (1 <<< B) ||| (1 <<< C) : Nat).testBit L = true := by
  simp only [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
    Bool.or_eq_true, decide_eq_true_eq, or_assoc]
  exact h.imp Eq.symm (Or.imp Eq.symm Eq.symm)

theorem pullback_model {X : Nat} {f : Nat → Fin 3} (avoid : ¬ HasTwo (10+X) f) :
    Model (pullback X f) := by
  intro e ok
  cases e with
  | one i =>
    let c := f ((site i).eval X)
    refine ⟨P i c.val, bit ?_, ?_⟩
    · have colors : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 := by omega
      rcases colors with h | h | h <;> simp [h]
    · rw [lit, ite_eq_left (show P i c.val % 2 = 0 by unfold P; omega),
        show P i c.val / 2 = 3*i+c.val by unfold P; omega, pullback_bit c.isLt]
  | two a b r t c =>
    simp only [Input.valid, Bool.and_eq_true, Nat.blt_eq] at ok
    obtain ⟨⟨⟨⟨ha, hb⟩, ht⟩, _⟩, sum⟩ := ok
    obtain ⟨hc, pos, lt, total⟩ := sumOK_eval sum X
    apply Classical.byContradiction
    intro no
    have mono (i : Nat) (mem : i = a ∨ i = b ∨ i = t) : f ((site i).eval X) = ⟨c,hc⟩ := by
      apply Fin.ext
      apply Classical.byContradiction
      intro bad
      refine no ⟨N i c, bit ?_, ?_⟩
      · rcases mem with rfl | rfl | rfl <;> simp
      · rw [lit, ite_eq_right (show N i c % 2 ≠ 0 by unfold N; omega),
          show N i c / 2 = 3*i+c by unfold N; omega, pullback_bit hc]
        exact bad
    exact avoid ⟨⟨c,hc⟩, _, _, r, _, (on_board ha X).1, (on_board hb X).1,
      (on_board ht X).1, (on_board ht X).2, mono a (by simp), mono b (by simp),
      mono t (by simp), pos, lt, total⟩

theorem upper_of_unsat (refute : Unsat) (X : Nat) (f : Nat → Fin 3) : HasTwo (10+X) f :=
  Classical.byContradiction fun avoid => refute (pullback X f) (pullback_model avoid)

-- Green with b<a, an equal pair and a collision at M=10.
-- The collision requires target 10+2X, although 10+X agrees at X=0.
example :
    (Input.two 1 0 1 107 2).valid = true ∧
    (Input.two 0 0 9 57 2).valid = true ∧
    (Input.two 0 0 10 57 2).valid = false ∧
    (site 0).eval 0 = (site 48).eval 0 ∧
    (Input.two 0 48 1 98 2).valid = true ∧
    (Input.two 0 48 1 57 2).valid = false ∧
    (Input.two 48 0 1 98 2).valid = false ∧
    (site 1042).eval 0 = 219 ∧ (Input.one 1043).valid = false := by decide +kernel

end AutoMath.Schur47U.TwoSites
