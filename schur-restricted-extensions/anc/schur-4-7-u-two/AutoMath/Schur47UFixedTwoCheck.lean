import AutoMath.Schur47UAffineTwoCheck

/-!
# Two summand values on a fixed (4,7,M+1) board

Reuse the 47U mask and RUP semantics. Site i here means i+1, without
affine evaluation. The row carries the original r even when a = b.
-/

namespace AutoMath.Schur47U.FixedTwo

open TwoSites
open AffineTwo (Table)

/-- Check (h-r) copies of a+1 and r copies of b+1, in increasing order. -/
def valid (M : Nat) : Input → Bool
  | .one i => Nat.blt i (20*M+19)
  | .two a b r t c =>
    let h := arity M c
    Nat.blt c 3 && Nat.ble a b && Nat.blt b (20*M+19) &&
    Nat.blt 0 r && Nat.blt r h && Nat.blt t (20*M+19) &&
    Nat.beq ((h-r)*(a+1) + r*(b+1)) (t+1)

-- At M=6 the last two colours have the same arity. Coincident values
-- still require a legal multiplicity. The last red target is 139.
theorem input_checks :
    valid 6 (.two 0 0 5 5 1) = true ∧ valid 6 (.two 0 0 5 5 2) = true ∧
    valid 6 (.two 0 0 6 5 2) = false ∧ valid 6 (.two 0 0 0 5 2) = false ∧
    valid 6 (.two 0 136 1 138 0) = true ∧ valid 6 (.two 0 137 1 139 0) = false ∧
    valid 6 (.two 136 0 2 138 0) = false ∧ valid 9 (.two 0 1 8 16 2) = true :=
  by decide +kernel

def atom (f : Nat → Fin 3) (x : Nat) : Prop := (f (x / 3 + 1)).val = x % 3

private theorem bit {L A B C : Nat} (h : L = A ∨ L = B ∨ L = C) :
    ((1 <<< A) ||| (1 <<< B) ||| (1 <<< C) : Nat).testBit L = true := by
  simp only [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
    Bool.or_eq_true, decide_eq_true_eq, or_assoc]
  exact h.imp Eq.symm (Or.imp Eq.symm Eq.symm)

theorem input_sound {M : Nat} {f : Nat → Fin 3} (avoid : ¬ HasTwo M f)
    (e : Input) (ok : valid M e = true) : Holds (atom f) e.mask := by
  cases e with
  | one i =>
    let c := f (i+1)
    refine ⟨P i c.val, bit ?_, ?_⟩
    · rcases (show c.val = 0 ∨ c.val = 1 ∨ c.val = 2 by omega) with h | h | h <;> simp [h]
    · simp only [lit, atom, P, show 2*(3*i+c.val)%2 = 0 by omega, ite_true,
        show 2*(3*i+c.val)/2/3 = i by omega, show 2*(3*i+c.val)/2%3 = c.val by omega]
      rfl
  | two a b r t c =>
    simp only [valid, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨hc, _⟩, _⟩, pos⟩, lt⟩, ht⟩, total⟩ := ok
    apply Classical.byContradiction
    intro no
    have mono (i : Nat) (mem : i = a ∨ i = b ∨ i = t) : f (i+1) = ⟨c,hc⟩ := by
      apply Fin.ext
      apply Classical.byContradiction
      intro bad
      refine no ⟨N i c, bit ?_, ?_⟩
      · rcases mem with rfl | rfl | rfl <;> simp
      · simp only [lit, atom, N, show (2*(3*i+c)+1)%2 ≠ 0 by omega, ite_false,
          show (2*(3*i+c)+1)/2/3 = i by omega, show (2*(3*i+c)+1)/2%3 = c by omega]
        exact bad
    exact avoid ⟨⟨c,hc⟩, a+1, b+1, r, t+1, Nat.succ_pos _, Nat.succ_pos _, Nat.succ_pos _,
      ht, mono a (by simp), mono b (by simp), mono t (by simp), pos, lt, total⟩

/-- Only earlier rows can be cited. Their masks come from the same lookup
function used for the checks of those rows. -/
noncomputable def row (M : Nat) (get : Table) (i : Nat) : Bool :=
  match get i with
  | .input e => valid M e
  | .rup mask n hs => AffineTwo.propagate (fun j => (get j).mask) i n hs mask

noncomputable def check (M : Nat) (get : Table) (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => row M get (start+n) && check M get start n

def Range (M : Nat) (get : Table) (a b : Nat) : Prop :=
  ∀ i, a ≤ i → i < b → row M get i = true

variable {M : Nat} {get : Table} {a b c n : Nat}

theorem checked (ok : check M get a n = true) : Range M get a (a+n) := by
  intro i lo hi
  induction n with
  | zero => omega
  | succ n ih =>
    have pair := Bool.and_eq_true_iff.mp ok
    by_cases e : i = a+n
    · exact e ▸ pair.1
    exact ih pair.2 (by omega)

theorem combine (x : Range M get a b) (y : Range M get b c) : Range M get a c :=
  fun i lo hi => if h : i < b then x i lo h else y i (Nat.le_of_not_lt h) hi

theorem certified {last : Nat} (rows : Range M get 0 (last+1)) (empty : (get last).mask = 0) :
    ∀ f, HasTwo M f := by
  intro f
  apply Classical.byContradiction
  intro avoid
  have holds (i : Nat) (hi : i ≤ last) : Holds (atom f) (get i).mask := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      have ok := rows i (Nat.zero_le _) (by omega)
      unfold row at ok
      cases eq : get i with
      | input e =>
        rw [eq] at ok
        exact input_sound avoid e ok
      | rup mask n hs =>
        rw [eq] at ok
        exact AffineTwo.rup (atom f) (fun j => (get j).mask) i
          (fun j ji => ih j ji (by omega)) n hs mask ok
  obtain ⟨L, bit, _⟩ := holds last (Nat.le_refl _)
  rw [empty] at bit
  simp at bit

end AutoMath.Schur47U.FixedTwo
