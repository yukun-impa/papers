import AutoMath.Schur46URigidityCheck
import AutoMath.Schur46UGreenSetsNecessary

/-!
# Pulling back an ordered avoider and the failure of rigidity

Adapt the sorting argument of Schur46UPairAffineBase. The single extra
clause is justified only under the assumption that the conclusion fails.
-/

namespace AutoMath.Schur46U.Rigidity

open TwoSites
open FixedCaps (Triple ofColouring)

def Greens (M : Nat) (f : Nat → Fin 3) : Prop :=
  f 17 = 2 ∧ f 18 = 2 ∧ f 19 = 2 ∧ f 20 = 2 ∧ f 21 = 2 ∧ f (17*M+12) = 2

/-- Sort the evaluated values, keeping the coefficient on each value.
At equality keep the original r, which matters for green. -/
def order (h u v r : Nat) : Nat × Nat × Nat :=
  if u ≤ v then (u, v, r) else (v, u, h - r)

private theorem arity_eq (M c : Nat) (hc : c < 3) : arity M c = FixedCaps.arity M c := by
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl <;> rfl

private theorem bounds {i : Nat} (hi : template.listed i = true) (X : Nat) :
    1 ≤ (site i).eval X ∧ (site i).eval X ≤ FixedCaps.bound (13 + X) := by
  have h := Site.on_board (Bool.and_eq_true_iff.mp hi).2 X
  exact ⟨h.1, by simpa only [template, Nat.one_mul, board, FixedCaps.bound] using h.2⟩

def Hit (M : Nat) (f : Nat → Fin 3) : Prop :=
  ∃ c a b r, FixedCaps.Triple M (FixedCaps.ofColouring f) c a b r ∧
    (c = 2 → r = 1 ∨ r = 2 ∨ r = 5)

private theorem hit_of_sum {a b r t c X : Nat} {f : Nat → Fin 3}
    (ok : valid (.two a b r t c) = true)
    (ca : (f ((site a).eval X)).val = c) (cb : (f ((site b).eval X)).val = c)
    (ct : (f ((site t).eval X)).val = c) : Hit (13 + X) f := by
  obtain ⟨base, extra⟩ := Bool.and_eq_true_iff.mp ok
  simp only [Input.valid, Bool.and_eq_true] at base
  obtain ⟨⟨⟨⟨ha, hb⟩, ht⟩, _⟩, sum⟩ := base
  change sumOK 13 1 c r (site a) (site b) (site t) = true at sum
  have green : c = 2 → (site a).eval X ≤ (site b).eval X ∧ (r = 1 ∨ r = 2 ∨ r = 5) := by
    intro eq
    rw [eq] at extra sum
    change (Nat.ble (site a).p (site b).p && (Nat.beq r 1 || Nat.beq r 2 || Nat.beq r 5)) = true at extra
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at extra
    simp only [sumOK, Bool.and_eq_true, ite_true, Nat.beq_eq] at sum
    have zero : (site a).q = 0 := sum.1.1.2
    refine ⟨?_, by omega⟩
    simpa only [Site.eval, zero, Nat.zero_mul, Nat.add_zero] using
      Nat.le_trans extra.1 (Nat.le_add_right _ ((site b).q * X))
  obtain ⟨hc, pos, lt, total⟩ := sumOK_eval sum X
  rw [Nat.one_mul, arity_eq _ _ hc] at lt total
  let w := order (FixedCaps.arity (13 + X) c) ((site a).eval X) ((site b).eval X) r
  refine ⟨c, w.1, w.2.1, w.2.2, ?_⟩
  dsimp only [w, order]
  split <;> dsimp only
  next le =>
    refine ⟨?_, fun eq => (green eq).2⟩
    unfold FixedCaps.Triple FixedCaps.target
    rw [total]
    exact ⟨hc, (bounds ha X).1, le, (bounds hb X).2, pos, lt,
      (bounds ht X).1, (bounds ht X).2, ca, cb, ct⟩
  next rev =>
    refine ⟨?_, fun eq => False.elim (rev (green eq).1)⟩
    unfold FixedCaps.Triple FixedCaps.target
    rw [Nat.sub_sub_self (Nat.le_of_lt lt), Nat.add_comm (r * (site b).eval X), total]
    exact ⟨hc, (bounds hb X).1, Nat.le_of_not_le rev, (bounds ha X).2,
      by omega, by omega, (bounds ht X).1, (bounds ht X).2, cb, ca, ct⟩

/-- An avoiding colouring pulls back along evaluation. Multiple formal
sites can read the same colour, and literal membership suffices even
when the same formal site occurs twice. -/
private theorem ordinary {X : Nat} {f : Nat → Fin 3} (avoid : ¬ Hit (13 + X) f) :
    ∀ e : Input, valid e = true → ∃ L ∈ e.lits, lit (atom (pullback template X f)) L := by
  intro e ok
  cases e with
  | one i =>
    have hi : template.listed i = true := (Bool.and_eq_true_iff.mp ok).1
    let c := f ((site i).eval X)
    refine ⟨P i c.val, ?_, ?_⟩
    · rcases (show c.val = 0 ∨ c.val = 1 ∨ c.val = 2 by omega) with h | h | h <;>
        simp [Input.lits, h]
    · rw [lit, ite_eq_left (show P i c.val % 2 = 0 by unfold P; omega),
        show P i c.val / 2 = 3 * i + c.val by unfold P; omega, pullback_bit hi c.isLt]
      rfl
  | two a b r t c =>
    have base := (Bool.and_eq_true_iff.mp ok).1
    simp only [Input.valid, Bool.and_eq_true] at base
    obtain ⟨⟨⟨⟨ha, hb⟩, ht⟩, _⟩, sum⟩ := base
    have hc := (sumOK_eval sum X).1
    apply Classical.byContradiction
    intro no
    have mono (i : Nat) (hi : template.listed i = true)
        (mem : N i c ∈ (Input.two a b r t c).lits) : (f ((site i).eval X)).val = c := by
      apply Classical.byContradiction
      intro ne
      apply no
      refine ⟨_, mem, ?_⟩
      rw [lit, ite_eq_right (show N i c % 2 ≠ 0 by unfold N; omega),
        show N i c / 2 = 3 * i + c by unfold N; omega, pullback_bit hi hc]
      exact ne
    exact avoid (hit_of_sum ok (mono a ha (by simp [Input.lits]))
      (mono b hb (by simp [Input.lits])) (mono t ht (by simp [Input.lits])))

/-- If none of the six negative literals holds, all six green atoms
hold. The last index represents 233 + 17X = 17M + 12. -/
private theorem missing {X : Nat} {f : Nat → Fin 3} (failed : ¬ Greens (13 + X) f) :
    AffineTwo.Holds (atom (pullback template X f)) missingMask := by
  apply Classical.byContradiction
  intro no
  apply failed
  have green (i : Nat) (hi : template.listed i = true)
      (bit : missingMask.testBit (N i 2) = true) : f ((site i).eval X) = 2 := by
    apply Fin.ext
    apply Classical.byContradiction
    intro ne
    apply no
    refine ⟨N i 2, bit, ?_⟩
    rw [lit, ite_eq_right (show N i 2 % 2 ≠ 0 by unfold N; omega),
      show N i 2 / 2 = 3 * i + 2 by unfold N; omega, pullback_bit hi (by decide)]
    exact ne
  have low (i : Nat) (small : i < 36) (hi : template.listed i = true)
      (bit : missingMask.testBit (N i 2) = true) : f (i+1) = 2 := by
    have eq : site i = ⟨i+1, 0⟩ := by
      unfold site
      rw [Nat.blt_eq.mpr small, Bool.cond_true]
    simpa only [eq, Site.eval, Nat.zero_mul, Nat.add_zero] using green i hi bit
  have high : (site 873).eval X = 17*(13+X)+12 := by
    change 233 + 17*X = 17*(13+X)+12
    omega
  unfold Greens
  rw [← high]
  exact ⟨low 16 (by decide) (by decide) (by decide +kernel),
    low 17 (by decide) (by decide) (by decide +kernel),
    low 18 (by decide) (by decide) (by decide +kernel),
    low 19 (by decide) (by decide) (by decide +kernel),
    low 20 (by decide) (by decide) (by decide +kernel), green 873 (by decide) (by decide +kernel)⟩

theorem rigidity_of_unsat (unsat : Unsat) {M : Nat} (hm : 13 ≤ M)
    {f : Nat → Fin 3} (avoid : ¬ Hit M f) : Greens M f := by
  obtain ⟨X, rfl⟩ := Nat.exists_eq_add_of_le hm
  apply Classical.byContradiction
  intro failed
  apply unsat (atom (pullback template X f))
  refine ⟨?_, missing failed⟩
  intro e ok
  obtain ⟨L, mem, yes⟩ := ordinary avoid e ok
  exact ⟨L, (AffineTwo.input_bit e L).mpr mem, yes⟩

/-- The four equations have the common target 17M + 12. -/
theorem hits_of_greens {M : Nat} (hm : 13 ≤ M) {f : Nat → Fin 3} (g : Greens M f) :
    Triple M (ofColouring f) 2 17 21 3 ∧ Triple M (ofColouring f) 2 17 20 4 ∧
    Triple M (ofColouring f) 2 17 19 6 ∧ Triple M (ofColouring f) 2 17 18 12 := by
  obtain ⟨a, b, c, d, e, t⟩ := g
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Triple, ofColouring, FixedCaps.target, FixedCaps.arity, FixedCaps.bound,
      show (M-3)*17+3*21 = 17*M+12 by omega, show (M-4)*17+4*20 = 17*M+12 by omega,
      show (M-6)*17+6*19 = 17*M+12 by omega, show (M-12)*17+12*18 = 17*M+12 by omega,
      a,b,c,d,e,t] <;> omega

/-- This hypothesis is realized on the full board at the cutoff. -/
theorem word13_control : ¬ Hit 13 GreenSets.word13 ∧ Greens 13 GreenSets.word13 := by
  constructor
  · rintro ⟨c,a,b,r,hit,allowed⟩
    obtain ⟨hc,_,pairs⟩ := (GreenSets.hits13 c a b r).mp hit
    have := allowed hc
    omega
  · unfold Greens
    decide +kernel

end AutoMath.Schur46U.Rigidity
