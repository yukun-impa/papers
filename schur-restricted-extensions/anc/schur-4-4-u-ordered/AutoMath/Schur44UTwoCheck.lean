import AutoMath.Schur46UAffineTwoCheck

/-!
# Two-value inputs and RUP replay for (4,4,M+1)

Reuse the coefficient test and the mask propagation theorem for (4,6,M+1).
The site bounds, the blue arity and the allowed first green sites change.
No symmetry breaking, least-green condition or exclusion of multiple colours.
-/

namespace AutoMath.Schur44U.TwoFinite

open AutoMath.Schur46U
open TwoSites (Input Site Template)
open AffineTwo (Table Holds inputMask propagate rup)

def board (M : Nat) := 11 * M + 10
def arity (M c : Nat) := if c = 2 then M else 3

def fixed : Template := ⟨3, 0, 43, fun i => ⟨i+1, 0⟩⟩

/-- At M=4+X the first 22 sites are constant. For slope 1 the intercepts
start at 1. Slopes 2 to 10 have all 21 offsets and slope 11 stops at 54. -/
def affineSite (i : Nat) : Site :=
  bif Nat.blt i 22 then ⟨i + 1, 0⟩
  else bif Nat.blt i 39 then ⟨i - 21, 1⟩
  else
    let k := 2 + (i - 39) / 21
    ⟨4*k - 7 + (i - 39) % 21, k⟩

def affine : Template := ⟨4, 1, 246, affineSite⟩

/-- Check the decoder in order, with j encoding the signed offset j−7. -/
theorem affine_order :
    (List.range affine.size).map affine.site =
      (List.range' 1 22).map (fun p => Site.mk p 0) ++
      (List.range' 1 11).flatMap (fun k =>
        (List.range 21).filterMap fun j =>
          let p := 4*k + j - 7
          if 1 ≤ p ∧ p ≤ 54 then some (Site.mk p k) else none) := by
  decide +kernel

def listed (g : Template) (i : Nat) : Bool :=
  let a := g.site i
  Nat.blt i g.size && Nat.blt 0 a.p && Nat.ble a.p (board g.m) && Nat.ble a.q (11*g.s)

theorem on_board {g : Template} {i : Nat} (ok : listed g i = true) (X : Nat) :
    0 < (g.site i).eval X ∧ (g.site i).eval X ≤ board (g.m + g.s * X) := by
  simp only [listed, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, board] at ok
  have hq := Nat.mul_le_mul_right X ok.2
  unfold Site.eval board
  rw [Nat.mul_add, ← Nat.mul_assoc]
  omega

/-- Both short colours use the three-term test. Only the arity selector
changes. Literal numbers always use the actual colour c. -/
def testColor (c : Nat) := if c = 2 then 2 else 0

theorem arity_test (M c : Nat) : TwoSites.arity M (testColor c) = arity M c := by
  by_cases h : c = 2 <;> simp [TwoSites.arity, arity, testColor, h]

def valid (g : Template) : Input → Bool
  | .one i => listed g i
  | .two a b r t c =>
    listed g a && listed g b && listed g t && Nat.blt c 3 &&
    (bif Nat.beq c 2 && Nat.blt 0 g.s then Nat.blt a 11 else Nat.ble a b) &&
    TwoSites.sumOK g.m g.s (testColor c) r (g.site a) (g.site b) (g.site t)

-- Sites 0 and 22 collide at X=0. With r=1 their green target is 4+2X
-- (site 42), whereas 4+X (site 25) has the wrong slope. Equal sites
-- are legal in both systems. The final affine site represents 11M+10.
example :
    valid fixed (.two 0 0 2 2 1) = true ∧ valid fixed (.two 0 0 3 2 1) = false ∧
    valid fixed (.one 43) = false ∧ valid affine (.two 0 22 1 42 2) = true ∧
    valid affine (.two 0 22 1 25 2) = false ∧ valid affine (.two 0 0 3 25 2) = true ∧
    valid affine (.two 0 0 0 25 2) = false ∧ valid affine (.two 0 0 4 25 2) = false ∧
    valid affine (.two 10 20 1 245 2) = true ∧ valid affine (.one 246) = false := by
  decide +kernel

/-- An assignment is allowed to give different values to coincident sites. -/
def Model (g : Template) (v : Nat → Prop) : Prop :=
  ∀ e, valid g e = true → Holds v (inputMask e)

def Unsat (g : Template) : Prop := ∀ v, Model g v → False

/-! ### RUP replay

The table shape, literal numbering, 28-bit hint format and propagation
proof are shared with Schur46UAffineTwoCheck. Only the input test varies. -/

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

/-- Negative control for the actual trace. Replace just its first hint
at the selected row by a reference to the first coverage clause. -/
def damage (table : Table) (last : Nat) : Table := fun i =>
  if i = last then
    match table i with
    | .rup m n hs => .rup m n ((hs >>> 28) <<< 28)
    | e => e
  else table i

end AutoMath.Schur44U.TwoFinite
