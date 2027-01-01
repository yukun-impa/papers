import AutoMath.Schur44UOrderedBase

/-!
# Ordered input rules for the five fixed refutations

The SAT variables encode colour membership at a site. Coverage and
forbidden triples suffice. Use the existing mask and RUP semantics,
checking each original input before interpreting its literal mask.
-/

namespace AutoMath.Schur44U.Ordered

open TwoFinite (board arity)
open AutoMath.Schur46U.TwoSites (Input P N lit)
open AutoMath.Schur46U.AffineTwo (Table Holds inputMask input_bit propagate rup)

/-- Input sites are zero based. Check the given order and the coefficient
of b on the original row, including when a and b have the same index. -/
def valid (M : Nat) (rs : List Nat) : Input → Bool
  | .one i => Nat.blt i (board M)
  | .two a b r t c =>
    Nat.blt c 3 && Nat.ble a b && Nat.blt b (board M) &&
    Nat.blt 0 r && Nat.blt r (arity M c) &&
    (Nat.blt c 2 || decide (r ∈ rs)) &&
    Nat.blt t (board M) && Nat.beq (target M c (a+1) (b+1) r) (t+1)

-- With M=4 the reversed pair (2,1) at r=1 would give the same
-- target as (1,2) at r=3. Neither row is allowed for [1,2].
theorem order_checks :
    target 4 2 2 1 1 = 7 ∧ valid 4 [1,2] (.two 1 0 1 6 2) = false ∧
    valid 4 [1,2] (.two 0 1 3 6 2) = false ∧ valid 4 [1,3] (.two 0 1 3 6 2) = true ∧
    inputMask (.two 0 0 1 3 2) = inputMask (.two 0 0 3 3 2) ∧
    valid 4 [1,2] (.two 0 0 1 3 2) = true ∧ valid 4 [1,2] (.two 0 0 3 3 2) = false ∧
    valid 3 [1] (.two 0 1 2 4 0) = true ∧ valid 3 [1] (.two 0 1 2 4 1) = true ∧
    valid 3 [1] (.two 0 1 2 4 2) = false := by decide +kernel

private def atom (f : Nat → Fin 3) (x : Nat) : Prop := (f (x / 3 + 1)).val = x % 3

private theorem positive {f : Nat → Fin 3} {i c : Nat} (hc : c < 3) :
    lit (atom f) (P i c) ↔ (f (i+1)).val = c := by
  simp only [lit, atom, P, show 2*(3*i+c)%2 = 0 by omega, ite_true,
    show 2*(3*i+c)/2/3 = i by omega, show 2*(3*i+c)/2%3 = c by omega]

private theorem negative {f : Nat → Fin 3} {i c : Nat} (hc : c < 3) :
    lit (atom f) (N i c) ↔ (f (i+1)).val ≠ c := by
  simp only [lit, atom, N, show (2*(3*i+c)+1)%2 ≠ 0 by omega, ite_false,
    show (2*(3*i+c)+1)/2/3 = i by omega, show (2*(3*i+c)+1)/2%3 = c by omega]

variable {M : Nat} {rs : List Nat}

private theorem input_sound {f : Nat → Fin 3}
    (avoid : ¬ ∃ c a b r, Triple M f c a b r ∧ (c = 2 → r ∈ rs))
    (e : Input) (ok : valid M rs e = true) : Holds (atom f) (inputMask e) := by
  cases e with
  | one i =>
    let c := (f (i+1)).val
    have hc : c < 3 := (f (i+1)).isLt
    refine ⟨P i c, (input_bit _ _).mpr ?_, (positive hc).mpr rfl⟩
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with h | h | h <;> simp [Input.lits, h]
  | two a b r t c =>
    simp only [valid, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq,
      Nat.beq_eq, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨hc,ab⟩,bn⟩,pr⟩,rh⟩,allowed⟩,tn⟩,eq⟩ := ok
    apply Classical.byContradiction
    intro no
    have yes (i : Nat) (mem : N i c ∈ (Input.two a b r t c).lits) : (f (i+1)).val = c :=
      Classical.byContradiction fun bad => no ⟨_, (input_bit _ _).mpr mem, (negative hc).mpr bad⟩
    apply avoid
    refine ⟨c,a+1,b+1,r,?_,fun green => allowed.resolve_left (by omega)⟩
    unfold Triple
    rw [eq]
    exact ⟨Nat.succ_pos _, Nat.succ_le_succ ab, bn, pr, rh, Nat.succ_pos _, tn,
      yes a (by simp [Input.lits]), yes b (by simp [Input.lits]), yes t (by simp [Input.lits])⟩

/-- The same table is used to check each row and look up its reasons. -/
noncomputable def row (M : Nat) (rs : List Nat) (get : Table) (i : Nat) : Bool :=
  match get i with
  | .input e => valid M rs e
  | .rup mask n hs => propagate (fun j => (get j).mask) i n hs mask

noncomputable def check (M : Nat) (rs : List Nat) (get : Table) (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => row M rs get (start+n) && check M rs get start n

def Range (M : Nat) (rs : List Nat) (get : Table) (a b : Nat) : Prop :=
  ∀ i, a ≤ i → i < b → row M rs get i = true

variable {get : Table} {a b c n : Nat}

theorem checked (ok : check M rs get a n = true) : Range M rs get a (a+n) := by
  intro i lo hi
  induction n with
  | zero => omega
  | succ n ih =>
    have pair := Bool.and_eq_true_iff.mp ok
    by_cases e : i = a+n
    · exact e ▸ pair.1
    exact ih pair.2 (by omega)

theorem combine (x : Range M rs get a b) (y : Range M rs get b c) : Range M rs get a c :=
  fun i lo hi => if h : i < b then x i lo h else y i (Nat.le_of_not_lt h) hi

theorem certified {last : Nat} (rows : Range M rs get 0 (last+1)) (empty : (get last).mask = 0) :
    Forces M (· ∈ rs) := by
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
        exact rup (atom f) (fun j => (get j).mask) i
          (fun j ji => ih j ji (by omega)) n hs mask ok
  obtain ⟨L, bit, _⟩ := holds last (Nat.le_refl _)
  rw [empty] at bit
  simp at bit

end AutoMath.Schur44U.Ordered
