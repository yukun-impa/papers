import Init
import AutoMath.QuadrangleMPF

/-! # Latin squares, autotopisms and Latin square graphs (definitions, Init only)

* `IsLatin L`: every symbol occurs exactly once in each row and in each column of
  `L : Fin m → Fin m → Fin m` (row `r`, column `c`, symbol `L r c`).
* `FpfInvol f`: `f` is an involution without fixed points.
* `FpfInvolAutotopism L f g e`: `f`, `g`, `e` are fixed-point-free involutions (of rows, columns,
  symbols) and `L (f r) (g c) = e (L r c)` for all `r`, `c`.
* `latinGraph L`: the Latin square graph Γ(L) on the `m * m` cells, cell `(r, c)` encoded as
  `r * m + c`; distinct cells are adjacent iff they share a row, a column or a symbol.
  `HasMPF` is `AutoMath.QuadrangleMPF.HasMPF`: simple graphs `H`, `K` on the same vertices with
  `A_G = A_H A_K` over the integers. -/

namespace AutoMath.LatinSquareMPF

def IsLatin {m : Nat} (L : Fin m → Fin m → Fin m) : Prop :=
  (∀ r s, ∃ c, L r c = s) ∧ (∀ r c c', L r c = L r c' → c = c') ∧
  (∀ c s, ∃ r, L r c = s) ∧ (∀ c r r', L r c = L r' c → r = r')

def FpfInvol {m : Nat} (f : Fin m → Fin m) : Prop :=
  (∀ x, f (f x) = x) ∧ ∀ x, f x ≠ x

def FpfInvolAutotopism {m : Nat} (L : Fin m → Fin m → Fin m) (f g e : Fin m → Fin m) : Prop :=
  FpfInvol f ∧ FpfInvol g ∧ FpfInvol e ∧ ∀ r c, L (f r) (g c) = e (L r c)

theorem pos_of_fin_sq {m : Nat} (x : Fin (m * m)) : 0 < m := by
  have := x.isLt
  cases m with
  | zero => simp at this
  | succ n => exact Nat.succ_pos n

/-- Row of the cell `x = r * m + c`. -/
def row {m : Nat} (x : Fin (m * m)) : Fin m := ⟨x.val / m, Nat.div_lt_of_lt_mul x.isLt⟩

/-- Column of the cell `x = r * m + c`. -/
def col {m : Nat} (x : Fin (m * m)) : Fin m := ⟨x.val % m, Nat.mod_lt _ (pos_of_fin_sq x)⟩

/-- The Latin square graph Γ(L). -/
def latinGraph {m : Nat} (L : Fin m → Fin m → Fin m) (x y : Fin (m * m)) : Bool :=
  decide (x ≠ y) && (decide (row x = row y) || decide (col x = col y) ||
    decide (L (row x) (col x) = L (row y) (col y)))

end AutoMath.LatinSquareMPF
