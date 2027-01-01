import AutoMath.Schur44UOrderedBase

/-!
# An ordered affine refutation for (4,4,M+1)

Use the bounds, arities and coefficient test of Schur44UTwoCheck.
The additional test is on the original green row. Its literal mask
alone cannot distinguish different coefficients on the diagonal.
-/

namespace AutoMath.Schur44U.Ordered.Cap

open AutoMath.Schur46U.TwoSites (Input Site Template)
open AutoMath.Schur46U.AffineTwo (Table Holds inputMask propagate rup)

/-- Zero-based. After 32 constants, slopes 1, 2..9, 10 and 11
have respectively 25, 29 each, 28 and 21 intercepts. -/
def site (i : Nat) : Site :=
  bif Nat.blt i 32 then ⟨i + 1, 0⟩
  else bif Nat.blt i 57 then ⟨i - 31, 1⟩
  else bif Nat.blt i 317 then
    let k := 2 + (i - 57) / 29
    ⟨7 * k - 10 + (i - 57) % 29, k⟩
  else ⟨67 + (i - 317), 11⟩

def affine : Template := ⟨7, 1, 338, site⟩

/-- At M=7+X the offset is j−10. The lower filter discards even
the nonpositive intercepts truncated to zero. -/
theorem site_order :
    (List.range affine.size).map affine.site =
      (List.range' 1 32).map (fun p => Site.mk p 0) ++
      (List.range' 1 11).flatMap (fun k =>
        (List.range 29).filterMap fun j =>
          let p := 7 * k + j - 10
          if 1 ≤ p ∧ p ≤ 87 then some (Site.mk p k) else none) := by
  decide +kernel

/-- In green the first site must already be constant by the sum test.
Ordering the intercepts therefore orders the values for every X ≥ 0. -/
def valid (g : Template) (e : Input) : Bool :=
  TwoFinite.valid g e && match e with
    | .two a b r _ 2 =>
      Nat.ble (g.site a).p (g.site b).p && (Nat.beq r 1 || Nat.beq r 2)
    | _ => true

-- The old predicate accepts r=3 on (1,1) and r=1 on (2,1+X).
-- At X=0 the latter is reversed despite increasing site indices.
theorem green_checks :
    TwoFinite.valid affine (.two 0 0 3 38 2) = true ∧
    inputMask (.two 0 0 2 38 2) = inputMask (.two 0 0 3 38 2) ∧
    valid affine (.two 0 0 2 38 2) = true ∧ valid affine (.two 0 0 3 38 2) = false ∧
    valid affine (.two 0 1 3 41 2) = false ∧
    TwoFinite.valid affine (.two 1 32 1 88 2) = true ∧
    valid affine (.two 1 32 1 88 2) = false ∧ valid affine (.two 1 0 1 66 2) = false := by
  decide +kernel

-- 1 and 1+X coincide at X=0. Their green r=1 target is 7+2X,
-- not 7+X. The final site 87+11X is reached from (11,21).
theorem site_checks :
    valid affine (.two 0 32 1 60 2) = true ∧ valid affine (.two 0 32 1 38 2) = false ∧
    valid affine (.two 10 20 1 337 2) = true ∧ valid affine (.one 338) = false ∧
    valid affine (.two 1 32 1 36 0) = true ∧ valid affine (.two 1 32 1 36 1) = true ∧
    site 36 = ⟨5, 1⟩ := by decide +kernel

/-- No constraint between distinct variables, even at coincident sites. -/
def Model (g : Template) (v : Nat → Prop) : Prop :=
  ∀ e, valid g e = true → Holds v (inputMask e)

def Unsat (g : Template) : Prop := ∀ v, Model g v → False

/-! The only change to the TwoFinite replay is the stronger input
predicate. Reasons still refer to earlier masks of the same table. -/
noncomputable def row (g : Template) (get : Table) (i : Nat) : Bool :=
  match get i with
  | .input e => valid g e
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
        exact model e ok
      | rup m n hs =>
        rw [eq] at ok
        exact rup v (fun j => (get j).mask) i (fun j ji => ih j ji (by omega)) n hs m ok
  obtain ⟨L, bit, _⟩ := holds last (Nat.le_refl _)
  rw [empty] at bit
  simp at bit

end AutoMath.Schur44U.Ordered.Cap
