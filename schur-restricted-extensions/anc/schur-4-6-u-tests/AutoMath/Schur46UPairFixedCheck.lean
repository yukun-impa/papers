import AutoMath.Schur46UFixedCapsBase
import AutoMath.Schur46UAffineTwoCheck

/-!
# Ordered green multiplicities on fixed Schur boards

Use the positive-hint propagation rule and mask representation from
AffineTwo. Our inputs are checked directly on the fixed board, without
any affine embedding, disjointness or least-green premise.
-/

namespace AutoMath.Schur46U.PairFixed

open FixedCaps
open TwoSites (Input P N lit)
open AffineTwo (Table Holds inputMask input_bit)

def HitPair (M : Nat) (C : Sites) : Prop :=
  ∃ c a b r, Triple M C c a b r ∧ (c = 2 → r = 1 ∨ r = 4)

def ForcesPair (M : Nat) : Prop := ∀ C, Cover M C → HitPair M C

/-- A row records zero-based site indices and the original multiplicity of
the larger site. Check r even if a = b makes it invisible in the mask. -/
def valid (M : Nat) : Input → Bool
  | .one i => Nat.blt i (bound M)
  | .two a b r t c =>
    Nat.blt c 3 && Nat.ble a b && Nat.blt b (bound M) &&
    Nat.blt 0 r && Nat.blt r (arity M c) &&
    (Nat.blt c 2 || Nat.beq r 1 || Nat.beq r 4) &&
    Nat.blt t (bound M) && Nat.beq (target M c (a+1) (b+1) r) (t+1)

-- At M = 5 blue and green have equal arity but different rules.
-- In the second green test even the mask agrees with a legal row.
theorem multiplicity_checks :
    target 5 2 1 2 2 = 7 ∧ valid 5 (.two 0 1 2 6 2) = false ∧
    valid 5 (.two 0 1 2 6 1) = true ∧ valid 5 (.two 0 1 3 7 1) = true ∧
    inputMask (.two 0 0 2 4 2) = inputMask (.two 0 0 4 4 2) ∧
    valid 5 (.two 0 0 2 4 2) = false ∧ valid 5 (.two 0 0 4 4 2) = true ∧
    valid 5 (.two 0 0 1 4 2) = true ∧ valid 5 (.two 0 0 2 2 0) = true ∧
    valid 5 (.two 1 0 1 8 2) = false := by decide +kernel

def atom (C : Sites) (x : Nat) : Prop := C (x / 3 + 1) (x % 3)

private theorem positive {C : Sites} {i c : Nat} (hc : c < 3) :
    lit (atom C) (P i c) ↔ C (i+1) c := by
  simp only [lit, atom, P, show 2*(3*i+c)%2 = 0 by omega, ite_true,
    show 2*(3*i+c)/2/3 = i by omega, show 2*(3*i+c)/2%3 = c by omega]

private theorem negative {C : Sites} {i c : Nat} (hc : c < 3) :
    lit (atom C) (N i c) ↔ ¬ C (i+1) c := by
  simp only [lit, atom, N, show (2*(3*i+c)+1)%2 ≠ 0 by omega, ite_false,
    show (2*(3*i+c)+1)/2/3 = i by omega, show (2*(3*i+c)+1)/2%3 = c by omega]

theorem input_sound {M : Nat} {C : Sites} (cover : Cover M C) (avoid : ¬ HitPair M C)
    (e : Input) (ok : valid M e = true) : Holds (atom C) (inputMask e) := by
  cases e with
  | one i =>
    obtain ⟨c,hc,yes⟩ := cover (i+1) (Nat.succ_pos _) (Nat.blt_eq.mp ok)
    refine ⟨P i c, (input_bit _ _).mpr ?_, (positive hc).mpr yes⟩
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl <;> simp [Input.lits]
  | two a b r t c =>
    simp only [valid, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq,
      Nat.beq_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨hc,ab⟩,bn⟩,rp⟩,rh⟩,allowed⟩,tn⟩,eq⟩ := ok
    apply Classical.byContradiction
    intro no
    have yes (i : Nat) (mem : N i c ∈ (Input.two a b r t c).lits) : C (i+1) c :=
      Classical.byContradiction fun bad => no ⟨_, (input_bit _ _).mpr mem, (negative hc).mpr bad⟩
    apply avoid
    refine ⟨c,a+1,b+1,r,?_,by omega⟩
    unfold Triple
    rw [eq]
    exact ⟨hc, Nat.succ_pos _, Nat.succ_le_succ ab, bn, rp, rh, Nat.succ_pos _, tn,
      yes a (by simp [Input.lits]), yes b (by simp [Input.lits]), yes t (by simp [Input.lits])⟩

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
    ForcesPair M := by
  intro C cover
  apply Classical.byContradiction
  intro avoid
  have holds (i : Nat) (hi : i ≤ last) : Holds (atom C) (get i).mask := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      have ok := rows i (Nat.zero_le _) (by omega)
      unfold row at ok
      cases eq : get i with
      | input e =>
        rw [eq] at ok
        exact input_sound cover avoid e ok
      | rup mask n hs =>
        rw [eq] at ok
        exact AffineTwo.rup (atom C) (fun j => (get j).mask) i
          (fun j ji => ih j ji (by omega)) n hs mask ok
  obtain ⟨L, bit, _⟩ := holds last (Nat.le_refl _)
  rw [empty] at bit
  simp at bit

end AutoMath.Schur46U.PairFixed
