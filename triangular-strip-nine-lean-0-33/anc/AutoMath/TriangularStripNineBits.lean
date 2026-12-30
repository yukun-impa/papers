import AutoMath.TriangularStripNineDefs
import AutoMath.TriangularStripNineLocal

/-!
# Width-9 row masks versus cell adjacency

Step (i) of the decoder route (research/notes/a8c2f920f6ee.md): the bit
operations `down`, `cov` and the in-row shifts of `TriangularStripNineDefs`
describe adjacency of `TriangularStripChain` cells between consecutive rows.

* `adj_same`, `adj_down`, `adj_far`: adjacency of `(x,k)` with row `k`, `k+1`,
  and rows `≥ k+2`, as arithmetic in the columns.
* `down_bit`, `cov_bit`, `row_bit` (kernel `decide` over all 9-bit rows):
  bit `i` of `down r` is set iff some occupied cell of row `r` is adjacent to
  cell `i` of the next row; bit `i` of `cov s` iff some occupied cell of the next
  row `s` is adjacent to cell `i` of the current row; the in-row mask
  `s ||| s <<< 1 ||| s >>> 1` iff cell `i` is occupied or has an occupied
  in-row neighbour.

Init only.  See research/notes/f0e65164b56e.md.
-/

namespace AutoMath.TriangularStripNine

open AutoMath.TriangularStripChain

theorem adj_same (x y k : Nat) : adj (x, k) (y, k) ↔ (y = x + 1 ∨ x = y + 1) := by
  rw [adj_cell]; omega

theorem adj_down (x y k : Nat) :
    adj (x, k) (y, k + 1) ↔ (y = x ∨ ((y = x + 1 ∨ x = y + 1) ∧ x % 2 = 0)) := by
  rw [adj_cell]; omega

theorem adj_up (x y k : Nat) :
    adj (x, k + 1) (y, k) ↔ (y = x ∨ ((y = x + 1 ∨ x = y + 1) ∧ x % 2 = 1)) := by
  rw [adj_cell]; omega

theorem adj_far (x y k l : Nat) (h : k + 2 ≤ l) : ¬ adj (x, k) (y, l) := by
  rw [adj_cell]; omega

/-- Arithmetic adjacency from row `k` (column `x`) to row `k+1` (column `y`). -/
def dn (x y : Nat) : Bool := decide (y = x ∨ ((y = x + 1 ∨ x = y + 1) ∧ x % 2 = 0))

/-- Arithmetic adjacency from row `k+1` (column `y`) to row `k` (column `x`). -/
def upA (y x : Nat) : Bool := decide (x = y ∨ ((x = y + 1 ∨ y = x + 1) ∧ y % 2 = 1))

def sh (s : Nat) : Nat := (s ||| (s <<< 1) ||| (s >>> 1)) &&& full

theorem down_bit_all : ∀ r, r < 512 → ∀ i, i < 9 →
    (down r).testBit i = (List.range 9).any (fun x => r.testBit x && dn x i) := by
  decide +kernel

theorem cov_bit_all : ∀ s, s < 512 → ∀ i, i < 9 →
    (cov s).testBit i = (List.range 9).any (fun y => s.testBit y && upA y i) := by
  decide +kernel

theorem sh_bit_all : ∀ s, s < 512 → ∀ i, i < 9 →
    (sh s).testBit i = (s.testBit i || (List.range 9).any
      (fun y => s.testBit y && decide (i = y + 1 ∨ y = i + 1))) := by
  decide +kernel

end AutoMath.TriangularStripNine
