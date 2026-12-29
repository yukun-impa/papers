import AutoMath.Schur44UTwoLine
import AutoMath.Schur46UTwoLine

/-!
# The (4,b,u) families with b = 4 or 6

Use a support condition on arbitrary lists. It does not prescribe their
order or constrain the target beyond membership in the board. The two
line proofs supply the stronger witnesses with two constant blocks.
-/

namespace AutoMath.SchurTwoFamilies

open Schur46U.TwoFinite (BoardSum)

variable {n : Nat}

/-- The target shares the colour of the summands but need not belong to
their two-element support. The allowed values a and b can be equal. -/
def BoardTwo (f : Fin n → Fin 3) (c : Fin 3) (k : Nat) : Prop :=
  ∃ (t : Fin n) (xs : List (Fin n)) (a b : Fin n), f t = c ∧ xs.length = k ∧
    (xs.map (fun i => i.val + 1)).sum = t.val + 1 ∧
    ∀ i ∈ xs, f i = c ∧ (i = a ∨ i = b)

theorem BoardTwo.forget {f : Fin n → Fin 3} {c : Fin 3} {k : Nat}
    (h : BoardTwo f c k) : BoardSum f c k := by
  obtain ⟨t, xs, _, _, ct, len, total, mono⟩ := h
  exact ⟨t, xs, ct, len, total, fun i hi => (mono i hi).1⟩

def ForcesTwo (b u n : Nat) : Prop :=
  ∀ f : Fin n → Fin 3, BoardTwo f 0 3 ∨ BoardTwo f 1 (b-1) ∨ BoardTwo f 2 (u-1)

def Forces (b u n : Nat) : Prop :=
  ∀ f : Fin n → Fin 3, BoardSum f 0 3 ∨ BoardSum f 1 (b-1) ∨ BoardSum f 2 (u-1)

theorem forget (b u n : Nat) (h : ForcesTwo b u n) : Forces b u n :=
  fun f => (h f).imp BoardTwo.forget (Or.imp BoardTwo.forget BoardTwo.forget)

/-- Both unrestricted thresholds reproduce Yong's values. -/
theorem schur_finite (b u n : Nat) (hb : b = 4 ∨ b = 6) (hu : b ≤ u) :
    Forces b u n ↔ (3*b-1)*u - 1 ≤ n := by
  rcases hb with rfl | rfl
  · exact Schur44U.TwoFinite.schur44_finite u n hu
  · exact Schur46U.TwoFinite.schur46_finite u n hu

/-- For every board size, including zero, the exact threshold is unchanged
when every summand must come from a set of at most two values. -/
theorem schur_two_iff (b u n : Nat) (hb : b = 4 ∨ b = 6) (hu : b ≤ u) :
    ForcesTwo b u n ↔ (3*b-1)*u - 1 ≤ n := by
  refine ⟨fun h => (schur_finite b u n hb hu).mp (forget b u n h), ?_⟩
  intro le f
  have colors : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide
  rcases hb with rfl | rfl
  · obtain ⟨c,t,x,y,_,xs,_,ct,_,_,_,len,total,mono⟩ :=
      (Schur44U.TwoFinite.schur44_two_iff u n hu).mpr le f
    have s : BoardTwo f c (Schur44U.TwoFinite.arity (u-1) c.val) :=
      ⟨t,xs,x,y,ct,len,total,mono⟩
    rcases colors c with rfl | rfl | rfl
    · exact Or.inl s
    · exact Or.inr (Or.inl s)
    · exact Or.inr (Or.inr s)
  · obtain ⟨c,t,x,y,_,xs,_,ct,_,_,_,len,total,mono⟩ :=
      (Schur46U.TwoFinite.schur46_two_iff u n hu).mpr le f
    have s : BoardTwo f c (Schur46U.TwoSites.arity (u-1) c.val) :=
      ⟨t,xs,x,y,ct,len,total,mono⟩
    rcases colors c with rfl | rfl | rfl
    · exact Or.inl s
    · exact Or.inr (Or.inl s)
    · exact Or.inr (Or.inr s)

theorem same_threshold (b u n : Nat) (hb : b = 4 ∨ b = 6) (hu : b ≤ u) :
    ForcesTwo b u n ↔ Forces b u n :=
  (schur_two_iff b u n hb hu).trans (schur_finite b u n hb hu).symm

end AutoMath.SchurTwoFamilies
