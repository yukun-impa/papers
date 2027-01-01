import AutoMath.Schur44UOrderedOddCheck

/-!
# From a normalized affine refutation to ordered sums

The permutation is global on the board. It leaves green fixed and
does not change any arity, ordering of summands or coefficient.
-/

namespace AutoMath.Schur44U.Ordered.Odd

open TwoFinite (arity on_board)
open AutoMath.Schur46U.TwoSites (Input Site Template P N lit sumOK sumOK_eval)
open AutoMath.Schur46U.AffineTwo (Holds input_bit)

def swap (c : Fin 3) : Fin 3 := if c = 0 then 1 else if c = 1 then 0 else 2

theorem swap_laws : ∀ c : Fin 3, swap (swap c) = c ∧
    ((swap c).val = 2 ↔ c.val = 2) ∧ ((swap c).val = 1 ↔ c.val = 0) := by
  decide +kernel

def Hit (M : Nat) (G : Nat → Prop) (f : Nat → Fin 3) : Prop :=
  ∃ c a b r, Triple M f c a b r ∧ (c = 2 → G r)

theorem swap_hit {M : Nat} {G : Nat → Prop} {f : Nat → Fin 3}
    (hit : Hit M G f) : Hit M G (swap ∘ f) := by
  obtain ⟨c,a,b,r,⟨pa,ab,bn,pr,rh,pt,tn,fa,fb,ft⟩,hg⟩ := hit
  subst c
  have green := (swap_laws (f a)).2.1
  have same : arity M (swap (f a)).val = arity M (f a).val := by simp [arity, green]
  refine ⟨(swap (f a)).val,a,b,r,?_,fun h => hg (green.mp h)⟩
  unfold Triple target
  rw [same]
  exact ⟨pa,ab,bn,pr,rh,pt,tn,rfl,congrArg (fun x => (swap x).val) (Fin.ext fb),
    congrArg (fun x => (swap x).val) (Fin.ext ft)⟩

theorem swap_avoids {M : Nat} {G : Nat → Prop} {f : Nat → Fin 3}
    (avoid : ¬ Hit M G f) : ¬ Hit M G (swap ∘ f) := by
  intro hit
  have back := swap_hit hit
  rw [show swap ∘ (swap ∘ f) = f from funext fun i => (swap_laws (f i)).1] at back
  exact avoid back

/-- Zero-based formal sites. In particular the all-green prefix
satisfies this condition without any change of colours. -/
def Normal (color : Nat → Fin 3) : Prop :=
  ∀ i, i < 5 → (∀ j, j < i → (color j).val = 2) → (color i).val ≠ 1

theorem normalize (color : Nat → Fin 3) : Normal color ∨ Normal (swap ∘ color) := by
  by_cases blue : ∃ i, i < 5 ∧ (∀ j, j < i → (color j).val = 2) ∧ (color i).val = 1
  · obtain ⟨i,_,before,hi⟩ := blue
    right
    intro j _ earlier hj
    have red := (swap_laws (color j)).2.2.mp hj
    rcases Nat.lt_trichotomy j i with lt | eq | gt
    · have := before j lt
      omega
    · subst j
      omega
    · have := (swap_laws (color i)).2.1.mp (earlier i gt)
      omega
  · exact Or.inl fun i hi earlier h => blue ⟨i,hi,earlier,h⟩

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

/-- The sum test enforces zero slope of the first green summand.
The second slope is nonnegative, even if the intercepts are equal. -/
private theorem green_order {a b r t : Nat}
    (ok : valid g (.two a b r t 2) = true) (X : Nat) :
    (g.site a).eval X ≤ (g.site b).eval X ∧ (r = 1 ∨ r = 3) := by
  obtain ⟨base, extra⟩ := Bool.and_eq_true_iff.mp ok
  have sum : sumOK g.m g.s 2 r (g.site a) (g.site b) (g.site t) = true :=
    (Bool.and_eq_true_iff.mp base).2
  simp only [sumOK, Bool.and_eq_true, ite_true, Nat.beq_eq] at sum
  have zero : (g.site a).q = 0 := sum.1.1.2
  change (Nat.ble (g.site a).p (g.site b).p && (Nat.beq r 1 || Nat.beq r 3)) = true at extra
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at extra
  rw [Site.eval, zero, Nat.zero_mul, Nat.add_zero, Site.eval]
  exact ⟨Nat.le_trans extra.1 (Nat.le_add_right _ _), extra.2⟩

/-- Every evaluated site is on the board. Evaluations need not be
injective. E.g. sites 1 and 32 of the affine system read the same
colour at X=1, and in short rows they switch order there. -/
private theorem normalized_hit (unsat : Unsat g) (X : Nat) (f : Nat → Fin 3)
    (normal : Normal (fun i => f ((g.site i).eval X))) :
    Hit (g.m + g.s * X) (fun r => r = 1 ∨ r = 3) f := by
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

theorem forces_of_unsat (unsat : Unsat g) (X : Nat) :
    Forces (g.m + g.s * X) (fun r => r = 1 ∨ r = 3) := by
  intro f
  rcases normalize (fun i => f ((g.site i).eval X)) with direct | flipped
  · exact normalized_hit unsat X f direct
  · apply Classical.byContradiction
    intro avoid
    exact swap_avoids avoid (normalized_hit unsat X (swap ∘ f) flipped)

end AutoMath.Schur44U.Ordered.Odd
