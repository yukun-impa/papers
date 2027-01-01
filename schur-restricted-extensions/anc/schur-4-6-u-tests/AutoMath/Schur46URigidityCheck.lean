import AutoMath.Schur46UAffineTwoCheck
import AutoMath.Schur47UAffineTwoCheck

/-!
# One additional clause on the ordered M = 13 + X system

Use the 46U masks and the generic 29-bit positive-hint propagation theorem
from 47U. The latter takes arbitrary masks, with no arity or site premise.
The extra input has a fixed mask for the failure of the six-site conclusion.
-/

namespace AutoMath.Schur46U.Rigidity

open TwoSites (Site Template Input N)
open AffineTwo (Holds inputMask)
open Schur47U.AffineTwo (propagate rup)

/-- Zero-based. After 36 constants come 45 forms of slope 1, then
51 each at slopes 2..15, 48 at slope 16 and 35 at slope 17. -/
def site (i : Nat) : Site :=
  bif Nat.blt i 36 then ⟨i + 1, 0⟩
  else bif Nat.blt i 81 then ⟨i - 35, 1⟩
  else bif Nat.blt i 843 then
    let k := 2 + (i - 81) / 51
    ⟨13 * k - 18 + (i - 81) % 51, k⟩
  else ⟨203 + (i - 843), 17⟩

def template : Template := ⟨13, 1, 878, site⟩

theorem site_order :
    (List.range template.size).map template.site =
      (List.range' 1 36).map (fun p => Site.mk p 0) ++
      (List.range' 1 17).flatMap (fun k =>
        (List.range 51).filterMap fun j =>
          let p := 13 * k + j - 18
          if 1 ≤ p ∧ p ≤ 237 then some (Site.mk p k) else none) := by
  decide +kernel

/-- Check the original witnesses, including green order at X = 0
and membership of r even on a diagonal, before merging literals. -/
def valid (e : Input) : Bool :=
  e.valid template && match e with
    | .two a b r _ 2 => Nat.ble (site a).p (site b).p &&
        (Nat.beq r 1 || Nat.beq r 2 || Nat.beq r 5)
    | _ => true

-- Reversed green (2,1+X,1) has the right target 25+3X, but fails order.
-- For (1,1) the same mask would also encode the forbidden r = 3.
theorem green_checks :
    (Input.two 1 36 1 136 2).valid template = true ∧
    valid (.two 1 36 1 136 2) = false ∧
    valid (.two 0 0 5 48 2) = true ∧ valid (.two 0 0 3 48 2) = false ∧
    inputMask (.two 0 0 5 48 2) = inputMask (.two 0 0 3 48 2) ∧
    valid (.two 0 36 1 86 2) = true ∧ valid (.two 0 36 1 48 2) = false ∧
    valid (.one 877) = true ∧ valid (.one 878) = false := by decide +kernel

def missingMask : Nat :=
  (1 <<< N 16 2) ||| (1 <<< N 17 2) ||| (1 <<< N 18 2) |||
  (1 <<< N 19 2) ||| (1 <<< N 20 2) ||| (1 <<< N 873 2)

def Model (v : Nat → Prop) : Prop :=
  (∀ e : Input, valid e = true → Holds v (inputMask e)) ∧ Holds v missingMask

def Unsat : Prop := ∀ v, Model v → False

inductive Entry
  | input (e : Input)
  | missing
  | rup (mask count hints : Nat)

def Entry.mask : Entry → Nat
  | .input e => inputMask e
  | .missing => missingMask
  | .rup m _ _ => m

abbrev Table := Nat → Entry

def branch (mid : Nat) (left right : Table) (i : Nat) : Entry :=
  bif Nat.blt i mid then left i else right i

def leaf (e : Entry) : Table := fun _ => e

noncomputable def row (get : Table) (i : Nat) : Bool :=
  match get i with
  | .input e => valid e
  | .missing => true
  | .rup m n hs => propagate (fun j => (get j).mask) i n hs m

theorem row_sound {v : Nat → Prop} (model : Model v)
    {get : Table} {i : Nat} (ok : row get i = true)
    (prev : ∀ j, j < i → Holds v (get j).mask) :
    Holds v (get i).mask := by
  unfold row at ok
  cases eq : get i with
  | input e =>
    rw [eq] at ok
    exact model.1 e ok
  | missing => exact model.2
  | rup m n hs =>
    rw [eq] at ok
    exact rup v (fun j => (get j).mask) i prev n hs m ok

noncomputable def check (get : Table) (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => row get (start+n) && check get start n

def Range (get : Table) (a b : Nat) : Prop :=
  ∀ i, a ≤ i → i < b → row get i = true

variable {get : Table} {a b c n : Nat}

theorem checked (ok : check get a n = true) : Range get a (a+n) := by
  intro i lo hi
  induction n with
  | zero => omega
  | succ n ih =>
    have pair := Bool.and_eq_true_iff.mp ok
    by_cases e : i = a+n
    · exact e ▸ pair.1
    exact ih pair.2 (by omega)

theorem combine (x : Range get a b) (y : Range get b c) : Range get a c :=
  fun i lo hi => if h : i < b then x i lo h else y i (Nat.le_of_not_lt h) hi

theorem refute {last : Nat} (rows : Range get 0 (last+1)) (empty : (get last).mask = 0) :
    Unsat := by
  intro v model
  have holds (i : Nat) (hi : i ≤ last) : Holds v (get i).mask := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      exact row_sound model (rows i (Nat.zero_le _) (by omega)) (fun j ji => ih j ji (by omega))
  obtain ⟨L, bit, _⟩ := holds last (Nat.le_refl _)
  rw [empty] at bit
  simp at bit

end AutoMath.Schur46U.Rigidity
