import AutoMath.Schur46UGreenSetsBase
import AutoMath.Schur46UTwoSites

/-!
# An ordered affine board for (4,6,M+1) at M = 8 + X

Use the ordered pullback from Schur46UGreen1235Base with green 5
omitted and 6,7 allowed. Evaluation may reverse the short summands,
but the green coefficient stays on the larger summand, including ties.
-/

namespace AutoMath.Schur46U.Green12367

open TwoSites

/-- The 36 constants precede 40 and 48 sites at slopes 1 and 2.
Slopes 3..15 have all 51 offsets. Slopes 16 and 17 stop at p = 152. -/
def site (i : Nat) : Site :=
  bif Nat.blt i 36 then ⟨i + 1, 0⟩
  else bif Nat.blt i 76 then ⟨i - 35, 1⟩
  else bif Nat.blt i 124 then ⟨i - 75, 2⟩
  else bif Nat.blt i 830 then
    let k := 3 + (i - 124) / 51
    ⟨8 * k - 18 + (i - 124) % 51, k⟩
  else ⟨118 + (i - 830), 17⟩

def template : Template := ⟨8, 1, 865, site⟩

/-- j represents the offset j−18. The filter also discards any
nonpositive intercept truncated to zero by natural subtraction. -/
theorem site_order :
    (List.range template.size).map template.site =
      (List.range' 1 36).map (fun p => Site.mk p 0) ++
      (List.range' 1 17).flatMap (fun k =>
        (List.range 51).filterMap fun j =>
          let p := 8 * k + j - 18
          if 1 ≤ p ∧ p ≤ 152 then some (Site.mk p k) else none) := by
  decide +kernel

/-- `Input.valid` checks site bounds, a ≤ b in list order for short
colours, the first 17 constants as green anchors and both coefficients
via `sumOK`. Check the remaining green conditions on the original row,
including r when a = b. -/
def valid (e : Input) : Bool :=
  e.valid template && match e with
    | .two a b r _ 2 => Nat.ble (site a).p (site b).p && (decide (r ∈ [1,2,3,6,7]))
    | _ => true

/-- The 2595 variables are independent. Coverage is the only positive
clause at each site. Equal literals are merged by `Input.lits`. -/
def Satisfies (v : Assignment template) : Prop :=
  ∀ e : Input, valid e = true → ∃ L ∈ e.lits, lit (atom v) L

def Unsatisfiable : Prop := ∀ v : Assignment template, Satisfies v → False

/-- Sort the evaluated values, keeping the coefficient on each value.
At equality keep the original r, which matters for green. -/
def order (h u v r : Nat) : Nat × Nat × Nat :=
  if u ≤ v then (u, v, r) else (v, u, h - r)

private theorem arity_eq (M c : Nat) (hc : c < 3) : arity M c = FixedCaps.arity M c := by
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl <;> rfl

private theorem bounds {i : Nat} (hi : template.listed i = true) (X : Nat) :
    1 ≤ (site i).eval X ∧ (site i).eval X ≤ FixedCaps.bound (8 + X) := by
  have h := Site.on_board (Bool.and_eq_true_iff.mp hi).2 X
  exact ⟨h.1, by simpa only [template, Nat.one_mul, board, FixedCaps.bound] using h.2⟩

private def Hit (X : Nat) (f : Nat → Fin 3) : Prop :=
  ∃ c a b r, FixedCaps.Triple (8 + X) (FixedCaps.ofColouring f) c a b r ∧
    (c = 2 → r ∈ [1,2,3,6,7])

private theorem hit_of_sum {a b r t c X : Nat} {f : Nat → Fin 3}
    (ok : valid (.two a b r t c) = true)
    (ca : (f ((site a).eval X)).val = c) (cb : (f ((site b).eval X)).val = c)
    (ct : (f ((site t).eval X)).val = c) : Hit X f := by
  obtain ⟨base, extra⟩ := Bool.and_eq_true_iff.mp ok
  simp only [Input.valid, Bool.and_eq_true] at base
  obtain ⟨⟨⟨⟨ha, hb⟩, ht⟩, _⟩, sum⟩ := base
  change sumOK 8 1 c r (site a) (site b) (site t) = true at sum
  have green : c = 2 → (site a).eval X ≤ (site b).eval X ∧ (r ∈ [1,2,3,6,7]) := by
    intro eq
    rw [eq] at extra sum
    change (Nat.ble (site a).p (site b).p && (decide (r ∈ [1,2,3,6,7]))) = true at extra
    simp only [Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq] at extra
    simp only [sumOK, Bool.and_eq_true, ite_true, Nat.beq_eq] at sum
    have zero : (site a).q = 0 := sum.1.1.2
    refine ⟨?_, extra.2⟩
    simpa only [Site.eval, zero, Nat.zero_mul, Nat.add_zero] using
      Nat.le_trans extra.1 (Nat.le_add_right _ ((site b).q * X))
  obtain ⟨hc, pos, lt, total⟩ := sumOK_eval sum X
  rw [Nat.one_mul, arity_eq _ _ hc] at lt total
  let w := order (FixedCaps.arity (8 + X) c) ((site a).eval X) ((site b).eval X) r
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
private theorem pullback_model {X : Nat} {f : Nat → Fin 3} (avoid : ¬ Hit X f) :
    Satisfies (pullback template X f) := by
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

/-- A single refutation on 865 sites suffices for the whole tail. -/
theorem forces_of_unsat (refute : Unsatisfiable) (X : Nat) :
    GreenSets.Forces (8 + X) (· ∈ [1,2,3,6,7]) :=
  fun f => Classical.byContradiction fun avoid =>
    refute (pullback template X f) (pullback_model avoid)

-- In green (2,1+X) starts reversed despite increasing site indices.
-- On the diagonal changing r preserves both arithmetic and literals.
theorem green_checks :
    (Input.two 1 36 1 133 2).valid template = true ∧ valid (.two 1 36 1 133 2) = false ∧
    valid (.two 0 0 7 43 2) = true ∧ valid (.two 0 0 5 43 2) = false ∧
    (Input.two 0 0 7 43 2).lits = (Input.two 0 0 5 43 2).lits ∧
    valid (.two 0 36 1 83 2) = true ∧ valid (.two 0 36 1 43 2) = false ∧
    valid (.two 16 32 1 864 2) = true ∧ valid (.one 865) = false := by decide +kernel

-- Red (8,7+X,1) crosses at X=1. Swapping when X=0 changes r to 2.
theorem red_crossing :
    valid (.two 7 42 1 58 0) = true ∧ site 58 = ⟨23, 1⟩ ∧
    order 3 ((site 7).eval 0) ((site 42).eval 0) 1 = (7, 8, 2) ∧
    order 3 ((site 7).eval 1) ((site 42).eval 1) 1 = (8, 8, 1) ∧
    order 3 ((site 7).eval 2) ((site 42).eval 2) 1 = (8, 9, 1) := by decide +kernel

end AutoMath.Schur46U.Green12367
