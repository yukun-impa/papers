import AutoMath.Schur46UTwoSites

/-!
# A dense restriction of the two-value affine system

The only semantic assumption in the replay is a model of the original
722 sites. Check each used input there, but propagate on 537 sites so
that a literal fits in 12 bits. The bit-mask argument follows
CyclicNestedOddRup, with packed streams of positive hints.
-/

namespace AutoMath.Schur46U.AffineTwo

open TwoSites

/-- Zero-based indices. The q=1 row starts at p=1, the q=2 row
at p=5. Each subsequent row skips the first 11 of the 41 offsets. -/
def embed (i : Nat) : Nat :=
  bif Nat.blt i 34 then i
  else bif Nat.blt i 61 then i + 16
  else bif Nat.blt i 91 then i + 20
  else 122 + 41 * ((i - 91) / 30) + (i - 91) % 30

/-- j represents offset j-9. In particular at X=0 a moving form
can evaluate to a constant without sharing its site number. -/
theorem site_order :
    (List.range 537).map (fun i => affine.site (embed i)) =
      (List.range' 1 34).map (fun p => Site.mk p 0) ++
      (List.range' 1 17).flatMap (fun k =>
        (List.range 30).filterMap fun j =>
          let p := 7 * k + j - 9
          if 1 ≤ p ∧ p ≤ 135 then some (Site.mk p k) else none) := by
  decide +kernel

def original : Input → Input
  | .one i => .one (embed i)
  | .two a b r t c => .two (embed a) (embed b) r (embed t) c

def upVar (x : Nat) := 3 * embed (x / 3) + x % 3

def upLit (L : Nat) := 2 * upVar (L / 2) + L % 2

def restrict (v : Assignment affine) (x : Nat) : Prop := atom v (upVar x)

theorem restrict_lit (v : Assignment affine) (L : Nat) :
    lit (atom v) (upLit L) ↔ lit (restrict v) L := by
  simp only [lit, restrict, upLit, show (2 * upVar (L/2) + L%2)%2 = L%2 by omega,
    show (2 * upVar (L/2) + L%2)/2 = upVar (L/2) by omega]

private theorem pos (i c : Nat) (hc : c < 3) : upLit (P i c) = P (embed i) c := by
  simp only [P, upLit, upVar, show 2*(3*i+c)/2/3 = i by omega]
  omega

private theorem neg (i c : Nat) (hc : c < 3) : upLit (N i c) = N (embed i) c := by
  simp only [N, upLit, upVar, show (2*(3*i+c)+1)/2/3 = i by omega]
  omega

/-- Literal translation as membership in either direction, including
when several occurrences coalesce. No ordering of evaluated forms. -/
theorem translate (e : Input) (ok : (original e).valid affine = true) (K : Nat) :
    K ∈ (original e).lits ↔ ∃ L ∈ e.lits, upLit L = K := by
  cases e with
  | one i =>
    simp [original, Input.lits, pos i 0 (by decide), pos i 1 (by decide),
      pos i 2 (by decide), eq_comm]
  | two a b r t c =>
    have hc := (sumOK_eval (Bool.and_eq_true_iff.mp ok).2 0).1
    simp [original, Input.lits, neg a c hc, neg b c hc, neg t c hc, eq_comm]

def Holds (v : Nat → Prop) (mask : Nat) : Prop :=
  ∃ L, mask.testBit L = true ∧ lit v L

/-- The OR keeps one bit per literal, even for a=b. -/
def inputMask : Input → Nat
  | .one i => (1 <<< P i 0) ||| (1 <<< P i 1) ||| (1 <<< P i 2)
  | .two a b _ t c => (1 <<< N a c) ||| (1 <<< N b c) ||| (1 <<< N t c)

theorem input_bit (e : Input) (L : Nat) :
    (inputMask e).testBit L = true ↔ L ∈ e.lits := by
  cases e <;> simp only [inputMask, Input.lits, Nat.testBit_or, Nat.one_shiftLeft,
    Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, or_assoc] <;> simp [eq_comm]

theorem input_sound {v : Assignment affine} (model : Model affine v) (e : Input)
    (ok : (original e).valid affine = true) : Holds (restrict v) (inputMask e) := by
  obtain ⟨K, mem, yes⟩ := model _ ok
  obtain ⟨L, inList, rfl⟩ := (translate e ok K).mp mem
  exact ⟨L, (input_bit e L).mpr inList, (restrict_lit v L).mp yes⟩

-- The moving summand is 1+X. The target 7+X has the right intercept
-- but the wrong slope. Both orders of distinct green constants are legal.
example :
    (original (.two 0 34 1 63 2)).valid affine = true ∧
    (original (.two 0 34 1 40 2)).valid affine = false ∧
    (original (.two 0 1 1 41 2)).valid affine = true ∧
    (original (.two 1 0 1 69 2)).valid affine = true ∧
    (original (.two 0 0 6 40 2)).valid affine = true ∧
    (original (.two 16 32 1 536 2)).valid affine = true ∧
    (original (.one 537)).valid affine = false := by decide +kernel

/-! ### Positive RUP

Each 28-bit hint is 4096*id + pivot, least significant hint first.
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

def reason (hs : Nat) := (hs >>> 12) % 65536

def step (get : Nat → Nat) (bound n : Nat) (next : Nat → Nat → Bool) (hs fs : Nat) : Bool :=
  let c := get (reason hs)
  let rem := c ^^^ (c &&& fs)
  Nat.blt (reason hs) bound &&
    (bif Nat.beq n 0 then Nat.beq rem 0 && Nat.beq (hs >>> 28) 0
     else Nat.beq rem (1 <<< (hs % 4096)) &&
       next (hs >>> 28) (fs ||| (1 <<< opp (hs % 4096))))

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
        have eq : L = hs % 4096 := (of_decide_eq_true remBit).symm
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
  | .input e => inputMask e
  | .rup m _ _ => m

/-- A compact way of writing a proposed mask with k 12-bit literals.
No property of the decoder is needed to apply the propagation rule. -/
noncomputable def unpack (k : Nat) : Nat → Nat :=
  Nat.rec (fun _ => 0) (fun _ next x => (1 <<< (x % 4096)) ||| next (x >>> 12)) k

abbrev Table := Nat → Entry

def branch (mid : Nat) (left right : Table) (i : Nat) : Entry :=
  bif Nat.blt i mid then left i else right i

def leaf (e : Entry) : Table := fun _ => e

noncomputable def row (get : Table) (i : Nat) : Bool :=
  match get i with
  | .input e => (original e).valid affine
  | .rup m n hs => propagate (fun j => (get j).mask) i n hs m

theorem row_sound {v : Assignment affine} (model : Model affine v)
    {get : Table} {i : Nat} (ok : row get i = true)
    (prev : ∀ j, j < i → Holds (restrict v) (get j).mask) :
    Holds (restrict v) (get i).mask := by
  unfold row at ok
  cases eq : get i with
  | input e =>
    rw [eq] at ok
    exact input_sound model e ok
  | rup m n hs =>
    rw [eq] at ok
    exact rup (restrict v) (fun j => (get j).mask) i prev n hs m ok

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
    Unsat affine := by
  intro v model
  have holds (i : Nat) (hi : i ≤ last) : Holds (restrict v) (get i).mask := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      exact row_sound model (rows i (Nat.zero_le _) (by omega)) (fun j ji => ih j ji (by omega))
  obtain ⟨L, bit, _⟩ := holds last (Nat.le_refl _)
  rw [empty] at bit
  simp at bit

end AutoMath.Schur46U.AffineTwo
