import Init

/-!
# Width-10 free strips for the triangular maximal hard-core model: definitions

Rows are 10-bit masks along the first coordinate `x`; successive rows increase
the second coordinate `y`.  With edge differences `±(1,0), ±(0,1), ±(1,1)`, a row
`c` placed directly above row `r` is independent of it exactly when
`c &&& (r ||| r <<< 1) = 0`.

A transfer state `(r, S)` records the last row `r` and the set `S` of its sites
not yet dominated by the rows up to `r`.  The data tree stores, for each state,
a trial-vector entry `v`, a list `cs` of admissible next rows, and one row `comp`
that completes the strip (after it every site is dominated).

See research/notes/c41d75e96b7e.md.  Init only.
-/

namespace AutoMath.TriangularWidthTen

def full : Nat := 1023

/-- Sites of the new row `c` that are not dominated by `c` itself or by the row `r` below. -/
def nextS (r c : Nat) : Nat :=
  full ^^^ ((c ||| (c <<< 1) ||| (c >>> 1) ||| r ||| (r <<< 1)) &&& full)

/-- Row `c` may follow state `(r, S)`. -/
def okRow (r S c : Nat) : Bool :=
  decide (c < 1024) && (c &&& (c <<< 1) == 0) && (c &&& (r ||| (r <<< 1)) == 0) &&
    (S &&& (c ||| (c >>> 1)) == S)

inductive Tree where
  | leaf
  | node (l : Tree) (r S v comp : Nat) (cs : List Nat) (rt : Tree)

def key (r S : Nat) : Nat := r * 1024 + S

def Tree.find : Tree → Nat → Nat → Option (Nat × Nat × List Nat)
  | .leaf, _, _ => none
  | .node l r S v comp cs rt, a, b =>
    if a = r ∧ b = S then some (v, comp, cs)
    else if key a b < key r S then l.find a b else rt.find a b

def vOf (t : Tree) (r S : Nat) : Nat :=
  match t.find r S with
  | some (v, _, _) => v
  | none => 0

def inTree (t : Tree) (r S : Nat) : Bool := (t.find r S).isSome

def sumV (t : Tree) (r : Nat) : List Nat → Nat
  | [] => 0
  | c :: cs => vOf t c (nextS r c) + sumV t r cs

def sortedLt : List Nat → Bool
  | a :: b :: l => decide (a < b) && sortedLt (b :: l)
  | _ => true

/-- Trial ratio `p / q = 119 / 10` and the bound on entries. -/
def pp : Nat := 119
def qq : Nat := 10
def vmax : Nat := 1000000

def nodeOk (t : Tree) (r S v comp : Nat) (cs : List Nat) : Bool :=
  sortedLt cs && cs.all (fun c => okRow r S c && inTree t c (nextS r c)) &&
    okRow r S comp && nextS r comp == 0 &&
    decide (pp * v ≤ qq * sumV t r cs) && decide (v ≤ vmax) && decide (1 ≤ v)

def allOk (t0 : Tree) : Tree → Bool
  | .leaf => true
  | .node l r S v comp cs rt => nodeOk t0 r S v comp cs && allOk t0 l && allOk t0 rt

end AutoMath.TriangularWidthTen
