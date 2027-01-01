import AutoMath.Schur46UGreen12367Base
import AutoMath.Schur46UAffineTwoCheck
import AutoMath.Schur47UAffineTwoCheck

/-!
# Replay on 865 sites

Use the local input masks and the 29-bit propagation theorem of
Schur47UAffineTwoCheck. The latter is independent of the colouring
problem. Its literal semantics agree definitionally with TwoSites.lit.
Each hint packs a 16-bit earlier row number above a 13-bit pivot.
-/

namespace AutoMath.Schur46U.Green12367

open AffineTwo (Table Holds input_bit)
open AutoMath.Schur47U.AffineTwo (propagate rup)

noncomputable def row (get : Table) (i : Nat) : Bool :=
  match get i with
  | .input e => valid e
  | .rup m n hs => propagate (fun j => (get j).mask) i n hs m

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

theorem certified {last : Nat} (rows : Range get 0 (last+1)) (empty : (get last).mask = 0) :
    Unsatisfiable := by
  intro v model
  have holds (i : Nat) (hi : i ≤ last) : Holds (TwoSites.atom v) (get i).mask := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      have ok := rows i (Nat.zero_le _) (by omega)
      unfold row at ok
      cases eq : get i with
      | input e =>
        rw [eq] at ok
        obtain ⟨L, mem, yes⟩ := model e ok
        exact ⟨L, (input_bit e L).mpr mem, yes⟩
      | rup mask n hs =>
        rw [eq] at ok
        exact rup (TwoSites.atom v) (fun j => (get j).mask) i
          (fun j ji => ih j ji (by omega)) n hs mask ok
  obtain ⟨L, bit, _⟩ := holds last (Nat.le_refl _)
  rw [empty] at bit
  simp at bit

/-- Replace just the first reason on the last line by row zero.
Keep its pivot, its clause and all other hints unchanged. -/
def damage (get : Table) (last : Nat) : Table := fun i =>
  if i = last then
    match get i with
    | .rup m n hs => .rup m n (((hs >>> 29) <<< 29) + hs % 8192)
    | e => e
  else get i

end AutoMath.Schur46U.Green12367
