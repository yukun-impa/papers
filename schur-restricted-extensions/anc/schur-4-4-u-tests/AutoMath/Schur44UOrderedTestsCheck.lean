import AutoMath.Schur44UOrderedOddCheck

/-!
# Separating board 4, affine input rules

Keep the table representation and the five normalization clauses of Odd.
For a green sum, the stored anchor receives M-r copies. It may be the
larger value only in a reversed constant pair with raw coefficient one.
-/

namespace AutoMath.Schur44U.Ordered.Tests

open AutoMath.Schur46U.TwoSites (Input Site Template)
open AutoMath.Schur46U.AffineTwo (Holds inputMask propagate rup)
open Odd (Table firstMask)
open Cap (affine)

/-- The anchor u is constant by the base sum test. On a tie we use
the forward rule, including its restriction on the original r. -/
def greenOK (u v : Site) (r : Nat) : Bool :=
  if u.p ≤ v.p then Nat.beq r 1 || (Nat.ble 4 r && Nat.ble r 6)
  else Nat.beq v.q 0 && Nat.ble u.p 11 && Nat.beq r 1

def valid (g : Template) (e : Input) : Bool :=
  TwoFinite.valid g e && match e with
    | .two a b r _ 2 => greenOK (g.site a) (g.site b) r
    | _ => true

/-- Coalescing literals loses the distinction between r=1 and r=2.
The base sum is correct in both cases. Also test both ends of the
reversed range, a forbidden reverse split, and a crossing at X=1. -/
theorem green_checks :
    TwoFinite.valid affine (.two 0 0 2 38 2) = true ∧
    inputMask (.two 0 0 2 38 2) = inputMask (.two 0 0 1 38 2) ∧
    valid affine (.two 0 0 2 38 2) = false ∧ valid affine (.two 0 0 1 38 2) = true ∧
    valid affine (.two 0 0 3 38 2) = false ∧ valid affine (.two 0 0 4 38 2) = true ∧
    valid affine (.two 1 0 1 66 2) = true ∧ valid affine (.two 10 0 1 317 2) = true ∧
    TwoFinite.valid affine (.two 1 0 4 63 2) = true ∧ valid affine (.two 1 0 4 63 2) = false ∧
    TwoFinite.valid affine (.two 1 32 1 88 2) = true ∧ valid affine (.two 1 32 1 88 2) = false ∧
    valid affine (.two 0 32 1 60 2) = true ∧ valid affine (.two 0 32 1 38 2) = false ∧
    valid affine (.two 1 32 1 36 0) = true ∧ valid affine (.two 1 32 1 36 1) = true := by
  decide +kernel

def Model (g : Template) (v : Nat → Prop) : Prop :=
  (∀ e, valid g e = true → Holds v (inputMask e)) ∧
  (∀ i, i < 5 → Holds v (firstMask i))

def Unsat (g : Template) : Prop := ∀ v, Model g v → False

noncomputable def row (g : Template) (get : Table) (i : Nat) : Bool :=
  match get i with
  | .input e => valid g e
  | .first j => Nat.blt j 5
  | .rup m n hs => propagate (fun j => (get j).mask) i n hs m

noncomputable def check (g : Template) (get : Table) (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => row g get (start+n) && check g get start n

def Range (g : Template) (get : Table) (a b : Nat) : Prop :=
  ∀ i, a ≤ i → i < b → row g get i = true

variable {g : Template} {get : Table} {a b c n : Nat}

theorem checked (ok : check g get a n = true) : Range g get a (a+n) := by
  intro i lo hi
  induction n with
  | zero => omega
  | succ n ih =>
    have pair := Bool.and_eq_true_iff.mp ok
    by_cases e : i = a+n
    · exact e ▸ pair.1
    exact ih pair.2 (by omega)

theorem combine (x : Range g get a b) (y : Range g get b c) : Range g get a c :=
  fun i lo hi => if h : i < b then x i lo h else y i (Nat.le_of_not_lt h) hi

theorem refute {last : Nat} (rows : Range g get 0 (last+1)) (empty : (get last).mask = 0) :
    Unsat g := by
  intro v model
  have holds (i : Nat) (hi : i ≤ last) : Holds v (get i).mask := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      have ok := rows i (Nat.zero_le _) (by omega)
      unfold row at ok
      cases eq : get i with
      | input e =>
        rw [eq] at ok
        exact model.1 e ok
      | first j =>
        rw [eq] at ok
        exact model.2 j (Nat.blt_eq.mp ok)
      | rup m n hs =>
        rw [eq] at ok
        exact rup v (fun j => (get j).mask) i (fun j ji => ih j ji (by omega)) n hs m ok
  obtain ⟨L, bit, _⟩ := holds last (Nat.le_refl _)
  rw [empty] at bit
  simp at bit

end AutoMath.Schur44U.Ordered.Tests
