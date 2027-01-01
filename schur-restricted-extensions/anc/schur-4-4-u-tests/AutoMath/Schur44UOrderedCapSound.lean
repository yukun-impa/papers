import AutoMath.Schur44UOrderedCapCheck

/-!
# Evaluating ordered affine inputs

Pull colours back from the board. A reversal of the evaluated summands
can happen only for a short colour, where exchanging the two blocks
changes the second coefficient to 3−r. A tie keeps r unchanged.
-/

namespace AutoMath.Schur44U.Ordered.Cap

open TwoFinite (arity on_board)
open AutoMath.Schur46U.TwoSites (Input Site Template P N lit sumOK sumOK_eval)
open AutoMath.Schur46U.AffineTwo (input_bit)

variable {g : Template}

/-- Before evaluation the variables are independent. Use coverage and
the membership of each summand and target in the negative input mask. -/
private theorem forced_row (unsat : Unsat g) (color : Nat → Fin 3) :
    ∃ a b r t c, valid g (.two a b r t c) = true ∧
      (color a).val = c ∧ (color b).val = c ∧ (color t).val = c := by
  let bits := fun x : Nat => (color (x / 3)).val = x % 3
  have bit (i c : Nat) (hc : c < 3) : bits (3*i+c) ↔ (color i).val = c := by
    simp only [bits, show (3*i+c)/3 = i by omega, show (3*i+c)%3 = c by omega]
  apply Classical.byContradiction
  intro avoid
  apply unsat bits
  intro e ok
  cases e with
  | one i =>
    let c := (color i).val
    refine ⟨P i c, (input_bit _ _).mpr ?_, ?_⟩
    · rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with h | h | h <;> simp [Input.lits, h]
    · rw [lit, ite_eq_left (show P i c % 2 = 0 by unfold P; omega),
        show P i c / 2 = 3*i+c by unfold P; omega, bit i c (color i).isLt]
  | two a b r t c =>
    have base := (Bool.and_eq_true_iff.mp ok).1
    simp only [TwoFinite.valid, Bool.and_eq_true, Nat.blt_eq] at base
    have hc : c < 3 := base.1.1.2
    apply Classical.byContradiction
    intro no
    have mono (i : Nat) (mem : N i c ∈ (Input.two a b r t c).lits) : (color i).val = c := by
      apply Classical.byContradiction
      intro ne
      apply no
      refine ⟨_, (input_bit _ _).mpr mem, ?_⟩
      rw [lit, ite_eq_right (show N i c % 2 ≠ 0 by unfold N; omega),
        show N i c / 2 = 3*i+c by unfold N; omega, bit i c hc]
      exact ne
    exact avoid ⟨a,b,r,t,c,ok,mono a (by simp [Input.lits]),
      mono b (by simp [Input.lits]), mono t (by simp [Input.lits])⟩

/-- The sum test enforces zero slope of the first green summand.
The second slope is nonnegative, even if the intercepts are equal. -/
private theorem green_order {a b r t : Nat}
    (ok : valid g (.two a b r t 2) = true) (X : Nat) :
    (g.site a).eval X ≤ (g.site b).eval X ∧ r ≤ 2 := by
  obtain ⟨base, extra⟩ := Bool.and_eq_true_iff.mp ok
  have sum : sumOK g.m g.s 2 r (g.site a) (g.site b) (g.site t) = true :=
    (Bool.and_eq_true_iff.mp base).2
  simp only [sumOK, Bool.and_eq_true, ite_true, Nat.beq_eq] at sum
  have zero : (g.site a).q = 0 := sum.1.1.2
  change (Nat.ble (g.site a).p (g.site b).p && (Nat.beq r 1 || Nat.beq r 2)) = true at extra
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at extra
  rw [Site.eval, zero, Nat.zero_mul, Nat.add_zero, Site.eval]
  exact ⟨Nat.le_trans extra.1 (Nat.le_add_right _ _), by omega⟩

/-- Every evaluated site is on the board. Evaluations need not be
injective. E.g. sites 1 and 32 of the affine system read the same
colour at X=1, and in short rows they switch order there. -/
theorem forces_of_unsat (unsat : Unsat g) (X : Nat) :
    Forces (g.m + g.s * X) (fun r => r ≤ 2) := by
  intro f
  obtain ⟨a,b,r,t,c,ok,ca,cb,ct⟩ := forced_row unsat (fun i => f ((g.site i).eval X))
  have base := (Bool.and_eq_true_iff.mp ok).1
  simp only [TwoFinite.valid, Bool.and_eq_true] at base
  obtain ⟨⟨⟨⟨⟨ha,hb⟩,ht⟩,_⟩,_⟩,sum⟩ := base
  obtain ⟨_,pos,lt,total⟩ := sumOK_eval sum X
  rw [TwoFinite.arity_test] at lt total
  by_cases le : (g.site a).eval X ≤ (g.site b).eval X
  · refine ⟨c,(g.site a).eval X,(g.site b).eval X,r,?_,?_⟩
    · unfold Triple target
      rw [total]
      exact ⟨(on_board ha X).1, le, (on_board hb X).2, pos, lt,
        (on_board ht X).1, (on_board ht X).2, ca, cb, ct⟩
    · intro green
      rw [green] at ok
      exact (green_order ok X).2
  · have short : c ≠ 2 := by
      intro green
      rw [green] at ok
      exact le (green_order ok X).1
    have h3 : arity (g.m + g.s * X) c = 3 := by simp [arity, short]
    rw [h3] at lt total
    refine ⟨c,(g.site b).eval X,(g.site a).eval X,3-r,?_,fun green => False.elim (short green)⟩
    unfold Triple target
    rw [h3, Nat.sub_sub_self (Nat.le_of_lt lt), Nat.add_comm (r * (g.site b).eval X), total]
    exact ⟨(on_board hb X).1, Nat.le_of_not_le le, (on_board ha X).2, by omega, by omega,
      (on_board ht X).1, (on_board ht X).2, cb, ca, ct⟩

end AutoMath.Schur44U.Ordered.Cap
