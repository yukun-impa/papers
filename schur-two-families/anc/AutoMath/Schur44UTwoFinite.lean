import AutoMath.Schur44UTwoCheck
import AutoMath.Schur46UTwoFinite

/-!
# From two refutations to the exact (4,4,u) threshold

We work directly on Fin n, using the same unrestricted list predicate as
the (4,6,u) proof. The lower colouring reflects the two-colour word on
1 through 10 across the green interval, as in Schur44U.lower_bound.
-/

namespace AutoMath.Schur44U.TwoFinite

open AutoMath.Schur46U
open AutoMath.Schur46U.TwoFinite (BoardSum)
open AutoMath.Schur46U.TwoSites (Input Template P N lit)

variable {M n : Nat}

def Solution (M : Nat) (f : Fin n → Fin 3) : Prop :=
  BoardSum f 0 3 ∨ BoardSum f 1 3 ∨ BoardSum f 2 M

/-- Two nonempty constant blocks, possibly of the same value. The target
is in the first 11M+10 positions even when the board is longer. -/
def TwoSum (M : Nat) (f : Fin n → Fin 3) : Prop :=
  ∃ (c : Fin 3) (t a b : Fin n) (r : Nat) (xs : List (Fin n)),
    t.val + 1 ≤ board M ∧ f t = c ∧ 0 < r ∧ r < arity M c.val ∧
    xs = List.replicate (arity M c.val - r) a ++ List.replicate r b ∧
    xs.length = arity M c.val ∧ (xs.map (fun i => i.val + 1)).sum = t.val + 1 ∧
    ∀ i ∈ xs, f i = c ∧ (i = a ∨ i = b)

theorem TwoSum.solution {f : Fin n → Fin 3} (h : TwoSum M f) : Solution M f := by
  obtain ⟨c, t, _, _, _, xs, _, ct, _, _, _, len, total, mono⟩ := h
  have s : BoardSum f c (arity M c.val) :=
    ⟨t, xs, ct, len, total, fun i hi => (mono i hi).1⟩
  have cases3 : ∀ d : Fin 3, d = 0 ∨ d = 1 ∨ d = 2 := by decide
  rcases cases3 c with rfl | rfl | rfl
  · exact Or.inl s
  · exact Or.inr (Or.inl s)
  · exact Or.inr (Or.inr s)

/-! ### Evaluating a finite system -/

private def bits (color : Nat → Fin 3) (x : Nat) : Prop :=
  (color (x / 3)).val = x % 3

private theorem bit (color : Nat → Fin 3) (i c : Nat) (hc : c < 3) :
    bits color (3*i+c) ↔ (color i).val = c := by
  rw [bits, show (3*i+c)/3 = i by omega, show (3*i+c)%3 = c by omega]

private theorem positive (color : Nat → Fin 3) (i : Nat) :
    lit (bits color) (P i (color i).val) := by
  generalize h : color i = c
  rw [lit, ite_eq_left (show P i c.val % 2 = 0 by unfold P; omega),
    show P i c.val / 2 = 3*i+c.val by unfold P; omega, bit color i _ c.isLt, h]

private theorem negative (color : Nat → Fin 3) (i c : Nat) (hc : c < 3) :
    lit (bits color) (N i c) ↔ (color i).val ≠ c := by
  rw [lit, ite_eq_right (show N i c % 2 ≠ 0 by unfold N; omega),
    show N i c / 2 = 3*i+c by unfold N; omega, bit color i _ hc]

/-- A refutation gives a monochromatic row for any colouring of the
formal sites. We use only coverage and the negative input masks. -/
theorem forced_row {g : Template} (unsat : Unsat g) (color : Nat → Fin 3) :
    ∃ a b r t c, valid g (.two a b r t c) = true ∧
      (color a).val = c ∧ (color b).val = c ∧ (color t).val = c := by
  apply Classical.byContradiction
  intro avoid
  apply unsat (bits color)
  intro e ok
  cases e with
  | one i =>
    refine ⟨_, (AffineTwo.input_bit _ _).mpr ?_, positive color i⟩
    have colors : (color i).val = 0 ∨ (color i).val = 1 ∨ (color i).val = 2 := by omega
    rcases colors with h | h | h <;> simp [Input.lits, h]
  | two a b r t c =>
    have hc : c < 3 := by
      simp only [valid, Bool.and_eq_true, Nat.blt_eq] at ok
      exact ok.1.1.2
    apply Classical.byContradiction
    intro no
    have mono (i : Nat) (mem : N i c ∈ (Input.two a b r t c).lits) : (color i).val = c :=
      Classical.byContradiction fun h =>
        no ⟨_, (AffineTwo.input_bit _ _).mpr mem, (negative color i c hc).mpr h⟩
    exact avoid ⟨a,b,r,t,c,ok,mono a (by simp [Input.lits]),
      mono b (by simp [Input.lits]), mono t (by simp [Input.lits])⟩

/-- Pull back the colouring along evaluation. Equal values give the same
index, and both blocks still contribute their full multiplicities. -/
theorem two_of_unsat {g : Template} (unsat : Unsat g) (X : Nat)
    (le : board (g.m + g.s * X) ≤ n) (f : Fin n → Fin 3) :
    TwoSum (g.m + g.s * X) f := by
  have hn : 0 < n := by unfold board at le; omega
  let idx (i : Nat) : Fin n := ⟨((g.site i).eval X - 1) % n, Nat.mod_lt _ hn⟩
  have inv (i : Nat) (ok : listed g i = true) : (idx i).val + 1 = (g.site i).eval X := by
    have bounds := on_board ok X
    dsimp only [idx]
    rw [Nat.mod_eq_of_lt (show (g.site i).eval X - 1 < n by omega), Nat.sub_add_cancel bounds.1]
  obtain ⟨a,b,r,t,c,ok,ca,cb,ct⟩ := forced_row unsat (fun i => f (idx i))
  simp only [valid, Bool.and_eq_true, Nat.blt_eq] at ok
  obtain ⟨⟨⟨⟨⟨ha,hb⟩,ht⟩,hc⟩,_⟩,sum⟩ := ok
  have eval := TwoSites.sumOK_eval sum X
  rw [arity_test] at eval
  obtain ⟨_,pos,lt,total⟩ := eval
  let h := arity (g.m + g.s * X) c
  let xs := List.replicate (h-r) (idx a) ++ List.replicate r (idx b)
  refine ⟨⟨c,hc⟩,idx t,idx a,idx b,r,xs,?_,Fin.ext ct,pos,lt,rfl,?_,?_,?_⟩
  · rw [inv t ht]
    exact (on_board ht X).2
  · simp only [xs, h, List.length_append, List.length_replicate, Nat.sub_add_cancel (Nat.le_of_lt lt)]
  · simpa only [xs, h, List.map_append, List.map_replicate, List.sum_append_nat,
      List.sum_replicate_nat, inv a ha, inv b hb, inv t ht] using total
  · intro i hi
    simp only [xs, List.mem_append, List.mem_replicate] at hi
    rcases hi.imp And.right And.right with rfl | rfl
    · exact ⟨Fin.ext ca, Or.inl rfl⟩
    · exact ⟨Fin.ext cb, Or.inr rfl⟩

/-- Only one fixed board and one affine board are needed. -/
theorem two_of_both (small : Unsat fixed) (tail : Unsat affine)
    (hM : 3 ≤ M) (le : board M ≤ n) (f : Fin n → Fin 3) : TwoSum M f := by
  by_cases h3 : M = 3
  · subst M
    exact two_of_unsat small 0 le f
  have eq : affine.m + affine.s * (M - 4) = M := by simp [affine]; omega
  exact eq ▸ two_of_unsat tail (M - 4) (by rwa [eq]) f

/-! ### Unrestricted lower bound -/

private def base (x : Nat) : Fin 3 := if 3 ≤ x ∧ x ≤ 8 then 1 else 0

def lowerColor (M x : Nat) : Fin 3 :=
  if x ≤ 10 then base x
  else if 11*M ≤ x then base (board M - x)
  else 2

private theorem red {x : Nat} (h : lowerColor M x = 0) :
    x ≤ 2 ∨ (9 ≤ x ∧ x ≤ 10) ∨ (11*M ≤ x ∧ x ≤ 11*M+1) ∨ 11*M+8 ≤ x := by
  unfold lowerColor base board at h
  repeat' split at h
  all_goals first | exact absurd h (by decide) | omega

private theorem blue {x : Nat} (h : lowerColor M x = 1) :
    (3 ≤ x ∧ x ≤ 8) ∨ (11*M+2 ≤ x ∧ x ≤ 11*M+7) := by
  unfold lowerColor base board at h
  repeat' split at h
  all_goals first | exact absurd h (by decide) | omega

private theorem green {x : Nat} (h : lowerColor M x = 2) : 11 ≤ x ∧ x < 11*M := by
  unfold lowerColor base at h
  repeat' split at h
  all_goals first | exact absurd h (by decide) | omega

private theorem green_sum (xs : List (Fin n))
    (mono : ∀ i ∈ xs, lowerColor M (i.val + 1) = 2) :
    11 * xs.length ≤ (xs.map (fun i => i.val + 1)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head := (green (mono x (by simp))).1
    have tail := ih (fun i hi => mono i (List.mem_cons_of_mem _ hi))
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- No restriction on summand support, including for the empty board. -/
theorem lower_bound (hM : 3 ≤ M) (small : n < board M) :
    ¬ Solution M (fun i : Fin n => lowerColor M (i.val + 1)) := by
  unfold board at small
  rintro (⟨t, xs, ct, len, total, mono⟩ | ⟨t, xs, ct, len, total, mono⟩ |
    ⟨t, xs, ct, len, total, mono⟩)
  · obtain ⟨x, y, z, rfl⟩ : ∃ x y z, xs = [x,y,z] :=
      match xs, len with | [x,y,z], _ => ⟨x,y,z,rfl⟩
    have hx := red (mono x (by simp))
    have hy := red (mono y (by simp))
    have hz := red (mono z (by simp))
    have ht := red ct
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at total
    omega
  · obtain ⟨x, y, z, rfl⟩ : ∃ x y z, xs = [x,y,z] :=
      match xs, len with | [x,y,z], _ => ⟨x,y,z,rfl⟩
    have hx := blue (mono x (by simp))
    have hy := blue (mono y (by simp))
    have hz := blue (mono z (by simp))
    have ht := blue ct
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at total
    omega
  · have ht := green ct
    have bound := green_sum xs mono
    rw [len, total] at bound
    omega

end AutoMath.Schur44U.TwoFinite
