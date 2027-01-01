import AutoMath.Schur47UTwoSites

/-!
A positive RUP checker for the 1043-site system. Adapted from
Schur46UAffineTwoCheck. Here no restriction map is needed, and the
6258 literal numbers need 13 bits each.
-/

namespace AutoMath.Schur47U.AffineTwo

open TwoSites

/-! ### Positive RUP

Each 29-bit hint is 8192*id + pivot, least significant hint first.
Only strictly earlier rows are available. Start with the proposed mask
false. A unit reason adds the opposite literal to the false set. Require
a conflict on the last hint. -/

def opp (L : Nat) := if L % 2 = 0 then L+1 else L-1

private theorem opposite (v : Nat → Prop) (L : Nat) (h : lit v L) : ¬ lit v (opp L) := by
  unfold lit opp at *
  by_cases e : L % 2 = 0
  · simp only [e, ite_true, show (L+1)%2 ≠ 0 by omega, show (L+1)/2 = L/2 by omega, ite_false]
    simp only [e, ite_true] at h
    exact fun f => f h
  · simp only [e, ite_false] at h ⊢
    simp only [show (L-1)%2 = 0 by omega, show (L-1)/2 = L/2 by omega, ite_true]
    exact h

def reason (hs : Nat) := (hs >>> 13) % 65536

def step (get : Nat → Nat) (bound n : Nat) (next : Nat → Nat → Bool) (hs fs : Nat) : Bool :=
  let c := get (reason hs)
  let rem := c ^^^ (c &&& fs)
  Nat.blt (reason hs) bound &&
    (bif Nat.beq n 0 then Nat.beq rem 0 && Nat.beq (hs >>> 29) 0
     else Nat.beq rem (1 <<< (hs % 8192)) &&
       next (hs >>> 29) (fs ||| (1 <<< opp (hs % 8192))))

noncomputable def propagate (get : Nat → Nat) (bound fuel : Nat) : Nat → Nat → Bool :=
  Nat.rec (fun _ _ => false) (step get bound) fuel

theorem rup (v : Nat → Prop) (get : Nat → Nat) (bound : Nat)
    (prev : ∀ id, id < bound → Holds v (get id)) (n hs fs : Nat)
    (run : propagate get bound n hs fs = true) : Holds v fs := by
  induction n generalizing hs fs with
  | zero => cases run
  | succ n ih =>
    change step get bound n (propagate get bound n) hs fs = true at run
    simp only [step, Bool.and_eq_true] at run
    obtain ⟨lt, run⟩ := run
    obtain ⟨L, bit, yes⟩ := prev _ (Nat.blt_eq.mp lt)
    cases e : fs.testBit L with
    | true => exact ⟨L, e, yes⟩
    | false =>
      have remBit : (get (reason hs) ^^^ (get (reason hs) &&& fs)).testBit L = true := by
        simp only [Nat.testBit_xor, Nat.testBit_and, bit, e]; rfl
      cases last : Nat.beq n 0 with
      | true =>
        rw [last, Bool.cond_true] at run
        rw [Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp run).1] at remBit
        simp at remBit
      | false =>
        rw [last, Bool.cond_false] at run
        obtain ⟨unit, rest⟩ := Bool.and_eq_true_iff.mp run
        rw [Nat.eq_of_beq_eq_true unit, Nat.one_shiftLeft, Nat.testBit_two_pow] at remBit
        have eq : L = hs % 8192 := (of_decide_eq_true remBit).symm
        obtain ⟨K, kbit, kyes⟩ := ih _ _ rest
        simp only [Nat.testBit_or, Bool.or_eq_true] at kbit
        rcases kbit with old | new
        · exact ⟨K, old, kyes⟩
        rw [Nat.one_shiftLeft, Nat.testBit_two_pow, ← eq] at new
        have : K = opp L := (of_decide_eq_true new).symm
        exact False.elim (opposite v L yes (by rwa [← this]))

/-! ### Table composition

Lookup needs no correctness hypothesis. A cited mask must come from
the very same function as the row checked at its index. -/

inductive Entry
  | input (e : Input)
  | rup (mask count hints : Nat)

def Entry.mask : Entry → Nat
  | .input e => e.mask
  | .rup m _ _ => m

/-- A compact way of writing a proposed mask with k 13-bit literals.
No property of the decoder is needed to apply the propagation rule. -/
noncomputable def unpack (k : Nat) : Nat → Nat :=
  Nat.rec (fun _ => 0) (fun _ next x => (1 <<< (x % 8192)) ||| next (x >>> 13)) k

abbrev Table := Nat → Entry

def branch (mid : Nat) (left right : Table) (i : Nat) : Entry :=
  bif Nat.blt i mid then left i else right i

def leaf (e : Entry) : Table := fun _ => e

noncomputable def row (get : Table) (i : Nat) : Bool :=
  match get i with
  | .input e => e.valid
  | .rup m n hs => propagate (fun j => (get j).mask) i n hs m

theorem row_sound {v : Nat → Prop} (model : Model v)
    {get : Table} {i : Nat} (ok : row get i = true)
    (prev : ∀ j, j < i → Holds v (get j).mask) :
    Holds v (get i).mask := by
  unfold row at ok
  cases eq : get i with
  | input e =>
    rw [eq] at ok
    exact model e ok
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

end AutoMath.Schur47U.AffineTwo
