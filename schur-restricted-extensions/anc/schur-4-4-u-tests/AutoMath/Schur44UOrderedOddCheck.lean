import AutoMath.Schur44UOrderedCapCheck

/-!
# Ordered green coefficients 1 and 3 at M = 7 + X

Reuse the Cap sites, the two-value sum test and the 28-bit RUP format.
There is one new input type. If sites 0 through i−1 are green, then
site i cannot be blue, for i < 5. The interpretation uses a single
choice of names for the two short colours.
-/

namespace AutoMath.Schur44U.Ordered.Odd

open AutoMath.Schur46U.TwoSites (Input Template N)
open AutoMath.Schur46U.AffineTwo (Holds inputMask propagate rup)
open Cap (affine)

/-- Test the original green row before forgetting r and merging repeated
literals. The first green site is constant by TwoFinite.valid. -/
def valid (g : Template) (e : Input) : Bool :=
  TwoFinite.valid g e && match e with
    | .two a b r _ 2 =>
      Nat.ble (g.site a).p (g.site b).p && (Nat.beq r 1 || Nat.beq r 3)
    | _ => true

-- The diagonal gives the same clause and sum at r=2 and r=3.
-- Sites 1 and 32 read 2 and 1+X. At X=0 they occur in reverse order.
theorem green_checks :
    TwoFinite.valid affine (.two 0 0 2 38 2) = true ∧
    inputMask (.two 0 0 2 38 2) = inputMask (.two 0 0 3 38 2) ∧
    valid affine (.two 0 0 2 38 2) = false ∧ valid affine (.two 0 0 3 38 2) = true ∧
    valid affine (.two 0 1 3 41 2) = true ∧
    TwoFinite.valid affine (.two 1 32 1 88 2) = true ∧
    valid affine (.two 1 32 1 88 2) = false ∧ valid affine (.two 1 0 1 66 2) = false ∧
    valid affine (.two 0 32 1 60 2) = true ∧ valid affine (.two 0 32 1 38 2) = false ∧
    valid affine (.two 1 32 1 36 0) = true ∧ valid affine (.two 1 32 1 36 1) = true := by
  decide +kernel

def greens : Nat → Nat
  | 0 => 0
  | i+1 => greens i ||| (1 <<< N i 2)

def firstMask (i : Nat) : Nat := greens i ||| (1 <<< N i 1)

def Model (g : Template) (v : Nat → Prop) : Prop :=
  (∀ e, valid g e = true → Holds v (inputMask e)) ∧
  (∀ i, i < 5 → Holds v (firstMask i))

def Unsat (g : Template) : Prop := ∀ v, Model g v → False

inductive Entry
  | input (e : Input)
  | first (i : Nat)
  | rup (mask count hints : Nat)

def Entry.mask : Entry → Nat
  | .input e => inputMask e
  | .first i => firstMask i
  | .rup m _ _ => m

abbrev Table := Nat → Entry

def branch (mid : Nat) (left right : Table) (i : Nat) : Entry :=
  bif Nat.blt i mid then left i else right i

def leaf (e : Entry) : Table := fun _ => e

noncomputable def row (g : Template) (get : Table) (i : Nat) : Bool :=
  match get i with
  | .input e => valid g e
  | .first j => Nat.blt j 5
  | .rup m n hs => propagate (fun j => (get j).mask) i n hs m

theorem first_checks :
    firstMask 0 = 8 ∧ firstMask 4 = 0x8820820 ∧
    row affine (leaf (.first 4)) 0 = true ∧ row affine (leaf (.first 5)) 0 = false := by
  decide +kernel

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

/-- Replace the low 28-bit hint by zero, leaving the mask and count alone. -/
def damage (table : Table) (last : Nat) : Table := fun i =>
  if i = last then
    match table i with
    | .rup m n hs => .rup m n ((hs >>> 28) <<< 28)
    | e => e
  else table i

end AutoMath.Schur44U.Ordered.Odd
