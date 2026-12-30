import Init

/-!
# Width-9 (d = 8) weighted row transfer for one strip: definitions

Rows are 9-bit masks, bit `i` = column `i` of `TriangularStripChain` cell
coordinates; ends are bits `0` and `8`.  A state `(r, m, f, h)` records the last
row `r`, its cells `m` not yet dominated, the end cells `f` of row `r` with a
pending redundancy test, and the same `h` for the row before.  `stepOk` says a
row `s` may follow, `nM/nF/nH` give the new state and `edgeW` the edge weight
(column weight `2`/`1` per end, and one end factor `15`/`8`/`17` per end).

The data tree stores for each state a trial-vector entry `v`, a sorted list `cs`
of admissible next rows, and a row `comp` after which no interior cell is
missing.  `allOk` checks `8708 * v ≤ Σ edgeW * v(next)` at each state.

Generated data: projects/triangular-maximal-hard-core-lower/search/strip_row_transfer/.
See research/notes/a8c2f920f6ee.md.  Init only.
-/

namespace AutoMath.TriangularStripNine

def full : Nat := 511
def evenM : Nat := 341
def oddM : Nat := 170
def endsM : Nat := 257
def interiorM : Nat := 254

/-- Cells of the next row adjacent to an occupied cell of row `r`. -/
def down (r : Nat) : Nat := (r ||| ((r &&& evenM) <<< 1) ||| ((r &&& evenM) >>> 1)) &&& full

/-- Cells of the previous row adjacent to an occupied cell of row `s`. -/
def cov (s : Nat) : Nat := (s ||| ((s &&& oddM) <<< 1) ||| ((s &&& oddM) >>> 1)) &&& full

/-- End mask: left end if bit `k` of `s`, right end if bit `8 - k`. -/
def endAt (s k : Nat) : Nat := ((s >>> k) &&& 1) ||| (((s >>> (8 - k)) &&& 1) <<< 8)

def stepOk (r m s : Nat) : Bool :=
  decide (s < 512) && (s &&& (s <<< 1) == 0) && (s &&& down r == 0) &&
    ((m &&& interiorM) &&& cov s == (m &&& interiorM))

def nM (r s : Nat) : Nat := full ^^^ ((down r ||| s ||| (s <<< 1) ||| (s >>> 1)) &&& full)
def nF (r s : Nat) : Nat := (s &&& endsM &&& (endAt r 1 ||| endAt r 2)) &&& (full ^^^ endAt s 2)
def nH (f s : Nat) : Nat := f &&& (full ^^^ endAt s 2)

/-- Factor charged at end `e ∈ {1, 256}`. -/
def endFac (m f h s e : Nat) : Nat :=
  if m &&& e != 0 && (s ||| endAt s 1) &&& e == 0 then 15
  else if (s &&& endAt s 2 &&& e != 0) || (f &&& endAt s 2 &&& e != 0) ||
      (h &&& endAt s 1 &&& e != 0) then 8
  else 17

def colW (s e : Nat) : Nat := if s &&& e == 0 then 2 else 1

def edgeW (m f h s : Nat) : Nat :=
  colW s 1 * endFac m f h s 1 * (colW s 256 * endFac m f h s 256)

inductive Tree where
  | leaf
  | node (l : Tree) (r m f h v comp : Nat) (cs : List Nat) (rt : Tree)

def key (r m f h : Nat) : Nat := ((r * 512 + m) * 512 + f) * 512 + h

def Tree.find : Tree → Nat → Nat → Nat → Nat → Option (Nat × Nat × List Nat)
  | .leaf, _, _, _, _ => none
  | .node l r m f h v comp cs rt, a, b, c, e =>
    if a = r ∧ b = m ∧ c = f ∧ e = h then some (v, comp, cs)
    else if key a b c e < key r m f h then l.find a b c e else rt.find a b c e

def vOf (t : Tree) (r m f h : Nat) : Nat :=
  match t.find r m f h with
  | some (v, _, _) => v
  | none => 0

def inTree (t : Tree) (r m f h : Nat) : Bool := (t.find r m f h).isSome

def sumV (t : Tree) (r m f h : Nat) : List Nat → Nat
  | [] => 0
  | s :: cs => edgeW m f h s * vOf t s (nM r s) (nF r s) (nH f s) + sumV t r m f h cs

def sortedLt : List Nat → Bool
  | a :: b :: l => decide (a < b) && sortedLt (b :: l)
  | _ => true

def lam : Nat := 8708
def vmax : Nat := 16384

def nodeOk (t : Tree) (r m f h v comp : Nat) (cs : List Nat) : Bool :=
  sortedLt cs &&
    cs.all (fun s => stepOk r m s && inTree t s (nM r s) (nF r s) (nH f s)) &&
    stepOk r m comp && (nM r comp &&& interiorM == 0) &&
    decide (lam * v ≤ sumV t r m f h cs) && decide (v ≤ vmax) && decide (1 ≤ v)

def allOk (t0 : Tree) : Tree → Bool
  | .leaf => true
  | .node l r m f h v comp cs rt => nodeOk t0 r m f h v comp cs && allOk t0 l && allOk t0 rt

end AutoMath.TriangularStripNine
