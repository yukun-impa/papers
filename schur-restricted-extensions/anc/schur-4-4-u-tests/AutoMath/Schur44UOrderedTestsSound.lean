import AutoMath.Schur44UOrderedTestsCheck
import AutoMath.Schur44UOrderedOddSound

/-!
# Sorting the affine rows for the board-4 separator

Use the same global permutation of short colours as in Odd. Sort each
evaluated sum independently, exchanging both values and block sizes.
-/

namespace AutoMath.Schur44U.Ordered.Tests

open TwoFinite (arity on_board)
open AutoMath.Schur46U.TwoSites (Input Site Template P N lit sumOK sumOK_eval)
open AutoMath.Schur46U.AffineTwo (Holds input_bit)
open Odd (greens firstMask Normal Hit normalize swap swap_avoids)

def separator (r : Nat) : Prop := r = 1 ∨ 4 ≤ r

private theorem green_bit {j i : Nat} (lt : j < i) : (greens i).testBit (N j 2) = true := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [greens, Nat.testBit_or, Bool.or_eq_true]
    by_cases eq : j = i
    · right
      simp [eq, Nat.one_shiftLeft]
    · exact Or.inl (ih (by omega))

variable {g : Template}

/-- Pull a normalized colouring into a model unless a permitted sum
is monochromatic. Membership in a mask also handles repeated indices. -/
private theorem forced_row (unsat : Unsat g) (color : Nat → Fin 3) (normal : Normal color) :
    ∃ a b r t c, valid g (.two a b r t c) = true ∧
      (color a).val = c ∧ (color b).val = c ∧ (color t).val = c := by
  let bits := fun x : Nat => (color (x / 3)).val = x % 3
  have bit (i c : Nat) (hc : c < 3) : bits (3*i+c) ↔ (color i).val = c := by
    simp only [bits, show (3*i+c)/3 = i by omega, show (3*i+c)%3 = c by omega]
  have mono {mask : Nat} (no : ¬ Holds bits mask) (i c : Nat) (hc : c < 3)
      (mem : mask.testBit (N i c) = true) : (color i).val = c := by
    apply Classical.byContradiction
    intro ne
    apply no
    refine ⟨_, mem, ?_⟩
    rw [lit, ite_eq_right (show N i c % 2 ≠ 0 by unfold N; omega),
      show N i c / 2 = 3*i+c by unfold N; omega, bit i c hc]
    exact ne
  apply Classical.byContradiction
  intro avoid
  apply unsat bits
  constructor
  · intro e ok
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
      refine avoid ⟨a,b,r,t,c,ok,mono no a c hc ?_,mono no b c hc ?_,mono no t c hc ?_⟩ <;>
        simp [input_bit, Input.lits]
  · intro i hi
    apply Classical.byContradiction
    intro no
    apply normal i hi
    · intro j lt
      apply mono no j 2 (by decide)
      rw [firstMask, Nat.testBit_or, green_bit lt, Bool.true_or]
    · apply mono no i 1 (by decide)
      simp [firstMask, Nat.testBit_or, Nat.one_shiftLeft]

/-- Forward rows include ties. A reversed green row has two constant
values, and the larger one receives exactly M-1 copies after sorting. -/
theorem green_sort {a b r t : Nat} (lo : 7 ≤ g.m)
    (ok : valid g (.two a b r t 2) = true) (X : Nat) :
    ((g.site a).eval X ≤ (g.site b).eval X ∧ separator r) ∨
    ((g.site b).eval X < (g.site a).eval X ∧ r = 1 ∧
      separator (g.m + g.s * X - r)) := by
  obtain ⟨base, extra⟩ := Bool.and_eq_true_iff.mp ok
  have sum : sumOK g.m g.s 2 r (g.site a) (g.site b) (g.site t) = true :=
    (Bool.and_eq_true_iff.mp base).2
  simp only [sumOK, Bool.and_eq_true, ite_true, Nat.beq_eq] at sum
  have zero : (g.site a).q = 0 := sum.1.1.2
  change greenOK (g.site a) (g.site b) r = true at extra
  unfold greenOK at extra
  simp only [Site.eval, zero, Nat.zero_mul, Nat.add_zero]
  split at extra
  · simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at extra
    exact Or.inl ⟨by omega, extra.imp_right And.left⟩
  · simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at extra
    rw [extra.1.1, Nat.zero_mul, Nat.add_zero]
    exact Or.inr ⟨by omega, extra.2, Or.inr (by omega)⟩

private theorem normalized_hit (lo : 7 ≤ g.m) (unsat : Unsat g) (X : Nat) (f : Nat → Fin 3)
    (normal : Normal (fun i => f ((g.site i).eval X))) :
    Hit (g.m + g.s * X) separator f := by
  obtain ⟨a,b,r,t,c,ok,ca,cb,ct⟩ := forced_row unsat _ normal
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
      rcases green_sort lo ok X with forward | reverse
      · exact forward.2
      · exact False.elim (Nat.not_lt_of_ge le reverse.1)
  · refine ⟨c,(g.site b).eval X,(g.site a).eval X,arity (g.m + g.s * X) c - r,?_,?_⟩
    · unfold Triple target
      rw [Nat.sub_sub_self (Nat.le_of_lt lt), Nat.add_comm (r * (g.site b).eval X), total]
      exact ⟨(on_board hb X).1, Nat.le_of_not_le le, (on_board ha X).2, by omega, by omega,
        (on_board ht X).1, (on_board ht X).2, cb, ca, ct⟩
    · intro green
      rw [green] at ok ⊢
      rcases green_sort lo ok X with forward | reverse
      · exact False.elim (le forward.1)
      · exact reverse.2.2

theorem forces_of_unsat (lo : 7 ≤ g.m) (unsat : Unsat g) (X : Nat) :
    Forces (g.m + g.s * X) separator := by
  intro f
  rcases normalize (fun i => f ((g.site i).eval X)) with direct | flipped
  · exact normalized_hit lo unsat X f direct
  · apply Classical.byContradiction
    intro avoid
    exact swap_avoids avoid (normalized_hit lo unsat X (swap ∘ f) flipped)

end AutoMath.Schur44U.Ordered.Tests
