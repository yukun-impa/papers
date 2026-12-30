import AutoMath.TriangularStripPatch
import AutoMath.TriangularWidthTenPack

/-!
Placing patch maximal independent sets into the plane.

Coordinates. A patch cell `(x, k)` of `AutoMath.TriangularStripChain` is the
doubled-row site `toSite (x, k) = (x, 2k - (x mod 2))`. The lattice
`ℤ²` of `AutoMath.TriangularWidthTen.Adj` (steps `±(1,0), ±(0,1), ±(1,1)`)
sees the same cell at `(x, k + ⌊x/2⌋)`; `adj_iff_Adj` states this map as a
lemma, and `Adj_iff_gAdj` is its version on all of `ℤ²` with inverse
`(x, y) ↦ (x, y - ⌊x/2⌋)` (row index `k = y - ⌊x/2⌋`).

Placement. Put `L = m*d` (patch columns `0..L`) and `R = ⌊(L+3)/2⌋`, so the
column period `2R` is even and at least `L + 2`, and the row period is `n + 1`.
Copy `(a, b) ∈ ℤ²` occupies the global cells `(2R a + u, (n+1) b + k)` with
`u ≤ L`, `k < n`. An even column shift keeps every column parity, so a global
translation of cells is a lattice translation; an odd column shift would change
the row index `y - ⌊x/2⌋` by a parity-dependent amount and is never used.
Between neighbouring copies stay at least one empty column and one empty row.

Main theorem `plane_mis`: for every family `F a b` of patch maximal independent
sets there is a maximal independent set `f` of the triangular lattice whose
restriction to copy `(a, b)` is exactly `F a b`. The union of the copies is
independent (`plane_indep`), every copy cell is dominated from inside its own
copy (`plane_dom`), and `TriangularWidthTen.greedy_mis` (three colour rounds)
extends the union without changing any copy cell (`greedy_eq`).

Init-only. No count, limit or entropy value.
-/

namespace AutoMath.TriangularStripPlane

open AutoMath.TriangularWeightedCompletion
open AutoMath.TriangularStripChain
open AutoMath.TriangularStripPatch

/-! ### Coordinates -/

/-- `ℤ²` coordinates of a patch cell: `(x, k + ⌊x/2⌋)`. -/
def xyOf (p : Cell) : Int × Int := ((p.1 : Int), (p.2 : Int) + (p.1 : Int) / 2)

/-- **Coordinate map.** Patch adjacency (`toSite` doubled rows) is the
`TriangularWidthTen.Adj` adjacency of the images under `xyOf`. -/
theorem adj_iff_Adj (p q : Cell) :
    adj p q ↔ TriangularWidthTen.Adj (xyOf p).1 (xyOf p).2 (xyOf q).1 (xyOf q).2 := by
  unfold adj toSite adjacent TriangularWidthTen.Adj xyOf
  constructor <;> intro h <;> omega

/-- Doubled-row adjacency of global cells `(X, K) ∈ ℤ²`. -/
def gAdj (X K X' K' : Int) : Prop := adjacent (X, 2 * K - X % 2) (X', 2 * K' - X' % 2)

/-- Global version of the coordinate map, with inverse `(x, y) ↦ (x, y - ⌊x/2⌋)`. -/
theorem Adj_iff_gAdj (x y x' y' : Int) :
    TriangularWidthTen.Adj x y x' y' ↔ gAdj x (y - x / 2) x' (y' - x' / 2) := by
  unfold gAdj adjacent TriangularWidthTen.Adj
  constructor <;> intro h <;> omega

/-- Translating cells by an even column shift and any row shift. -/
theorem adj_iff_gAdj_shift (p q : Cell) (s t : Int) :
    adj p q ↔ gAdj ((p.1 : Int) + 2 * s) ((p.2 : Int) + t) ((q.1 : Int) + 2 * s)
      ((q.2 : Int) + t) := by
  unfold adj toSite gAdj adjacent
  constructor <;> intro h <;> omega

/-- The parity matters: an odd column shift does not preserve adjacency.
Cells `(0,0)` and `(1,1)` are adjacent; shifted by one column (no row change)
they become `(1,0)` and `(2,1)`, which are not. -/
theorem odd_shift_breaks : adj (0, 0) (1, 1) ∧ ¬ gAdj (0 + 1) (0 + 0) (1 + 1) (1 + 0) := by
  refine ⟨by decide, ?_⟩
  unfold gAdj adjacent
  decide

theorem gAdj_near {X K X' K' : Int} (h : gAdj X K X' K') :
    X' - X ≤ 1 ∧ X - X' ≤ 1 ∧ K' - K ≤ 1 ∧ K - K' ≤ 1 := by
  unfold gAdj adjacent at h
  omega

/-! ### Euclidean blocks -/

theorem block_eq {P A A' : Int} (hP : 0 < P) (h1 : P * A - P * A' < P)
    (h2 : P * A' - P * A < P) : A = A' := by
  rw [← Int.mul_sub] at h1 h2
  have e1 : A - A' < 1 := Int.lt_of_mul_lt_mul_left (by rw [Int.mul_one]; exact h1) (by omega)
  have e2 : A' - A < 1 := Int.lt_of_mul_lt_mul_left (by rw [Int.mul_one]; exact h2) (by omega)
  omega

theorem decomp (X P : Int) (hP : 0 < P) :
    X = P * (X / P) + X % P ∧ 0 ≤ X % P ∧ X % P < P :=
  ⟨by rw [Int.emod_def]; omega, Int.emod_nonneg X (by omega), Int.emod_lt_of_pos X hP⟩

theorem decode_eq {X P A u : Int} (hP : 0 < P) (hX : X = P * A + u) (hu0 : 0 ≤ u)
    (hu : u < P) : X / P = A ∧ X % P = u := by
  have hd := decomp X P hP
  have hA : X / P = A := by
    apply block_eq hP <;> omega
  refine ⟨hA, ?_⟩
  rw [hA] at hd
  omega

/-! ### Placement of copies -/

section Place

variable (d n m : Nat)

/-- Half column period `R = ⌊(m d + 3)/2⌋`; the period `2R ≥ m d + 2` is even. -/
def halfPeriod : Nat := (m * d + 3) / 2

theorem period_ge : m * d + 2 ≤ 2 * halfPeriod d m := by
  unfold halfPeriod; omega

/-- Global cell `(X, K)` lies in a copy region: local column `≤ L`, local row `< n`. -/
def inRegion (X K : Int) : Prop :=
  X % (2 * (halfPeriod d m : Int)) ≤ ((m * d : Nat) : Int) ∧ K % ((n : Int) + 1) < n

/-- Copy indices of a global cell. -/
def copyA (X : Int) : Int := X / (2 * (halfPeriod d m : Int))
def copyB (K : Int) : Int := K / ((n : Int) + 1)

/-- Local patch cell of a global cell. -/
def localCell (X K : Int) : Cell :=
  ((X % (2 * (halfPeriod d m : Int))).toNat, (K % ((n : Int) + 1)).toNat)

/-- Union of the copies, in global cell coordinates. -/
def placedC (F : Int → Int → Cell → Prop) (X K : Int) : Prop :=
  inRegion d n m X K ∧ F (copyA d m X) (copyB n K) (localCell d n m X K)

/-- Global column of local column `u` in copy column `a`. -/
def globX (a : Int) (u : Nat) : Int := 2 * ((halfPeriod d m : Int) * a) + u

/-- Global row of local row `k` in copy row `b`. -/
def globK (b : Int) (k : Nat) : Int := ((n : Int) + 1) * b + k

/-- Union of the copies, and the copy regions, in `TriangularWidthTen` coordinates. -/
def placed (F : Int → Int → Cell → Prop) (x y : Int) : Prop := placedC d n m F x (y - x / 2)
def region (x y : Int) : Prop := inRegion d n m x (y - x / 2)

end Place

section Facts

variable {d n m : Nat}

theorem period_pos : 0 < 2 * (halfPeriod d m : Int) := by
  have := period_ge d m; omega

theorem decode_glob (a b : Int) (p : Cell) (hp : inPatch d n m p) :
    copyA d m (globX d m a p.1) = a ∧ copyB n (globK n b p.2) = b ∧
      localCell d n m (globX d m a p.1) (globK n b p.2) = p ∧
      inRegion d n m (globX d m a p.1) (globK n b p.2) := by
  have hP := period_ge d m
  have hx := decode_eq (X := globX d m a p.1) (P := 2 * (halfPeriod d m : Int)) (A := a) (u := (p.1 : Int))
    period_pos (by unfold globX; rw [Int.mul_assoc]) (by omega) (by have := hp.1; omega)
  have hk := decode_eq (X := globK n b p.2) (P := (n : Int) + 1) (A := b) (u := (p.2 : Int))
    (by omega) (by unfold globK; rfl) (by omega) (by have := hp.2; omega)
  refine ⟨hx.1, hk.1, ?_, ?_⟩
  · unfold localCell
    rw [hx.2, hk.2, Int.toNat_natCast, Int.toNat_natCast]
  · unfold inRegion
    rw [hx.2, hk.2]
    have := hp.1; have := hp.2
    omega

/-- Every global cell in a region is the placed image of its local cell. -/
theorem glob_decode {X K : Int} (h : inRegion d n m X K) :
    inPatch d n m (localCell d n m X K) ∧
      X = globX d m (copyA d m X) (localCell d n m X K).1 ∧
      K = globK n (copyB n K) (localCell d n m X K).2 := by
  have hx := decomp X _ (period_pos (d := d) (m := m))
  have hk := decomp K ((n : Int) + 1) (by omega)
  unfold inRegion at h
  unfold localCell globX globK copyA copyB inPatch
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · omega
  · omega
  · rw [← Int.mul_assoc]; omega
  · omega

/-- Two adjacent cells in copy regions lie in the same copy. -/
theorem same_copy {X K X' K' : Int} (h : gAdj X K X' K') (hr : inRegion d n m X K)
    (hr' : inRegion d n m X' K') : copyA d m X = copyA d m X' ∧ copyB n K = copyB n K' := by
  have hn := gAdj_near h
  have hP := period_ge d m
  have hx := decomp X _ (period_pos (d := d) (m := m))
  have hx' := decomp X' _ (period_pos (d := d) (m := m))
  have hk := decomp K ((n : Int) + 1) (by omega)
  have hk' := decomp K' ((n : Int) + 1) (by omega)
  unfold inRegion at hr hr'
  unfold copyA copyB
  constructor
  · apply block_eq (period_pos (d := d) (m := m)) <;> omega
  · apply block_eq (P := (n : Int) + 1) (by omega) <;> omega

/-- Adjacent region cells: their local cells are adjacent in the patch. -/
theorem local_adj {X K X' K' : Int} (h : gAdj X K X' K') (hr : inRegion d n m X K)
    (hr' : inRegion d n m X' K') : adj (localCell d n m X K) (localCell d n m X' K') := by
  have hs := same_copy h hr hr'
  have g := glob_decode hr
  have g' := glob_decode hr'
  rw [← hs.1, ← hs.2] at g'
  apply (adj_iff_gAdj_shift _ _ ((halfPeriod d m : Int) * copyA d m X)
    (((n : Int) + 1) * copyB n K)).mpr
  have e1 : ∀ u : Nat, ((u : Int) + 2 * ((halfPeriod d m : Int) * copyA d m X)) =
      globX d m (copyA d m X) u := fun u => by unfold globX; omega
  have e2 : ∀ k : Nat, ((k : Int) + ((n : Int) + 1) * copyB n K) =
      globK n (copyB n K) k := fun k => by unfold globK; omega
  rw [e1, e2, e1, e2, ← g.2.1, ← g.2.2, ← g'.2.1, ← g'.2.2]
  exact h

end Facts

/-! ### Independence, domination, extension -/

section Plane

variable {d n m : Nat} {F : Int → Int → Cell → Prop}

/-- The union of the copies is independent. -/
theorem plane_indep (hF : ∀ a b, PatchMIS d n m (F a b)) :
    ∀ x y x' y', TriangularWidthTen.Adj x y x' y' → placed d n m F x y → ¬ placed d n m F x' y' := by
  intro x y x' y' ha h h'
  have hg := (Adj_iff_gAdj x y x' y').mp ha
  have hs := same_copy hg h.1 h'.1
  have hl := local_adj hg h.1 h'.1
  have h2 := h'.2
  rw [← hs.1, ← hs.2] at h2
  exact (hF (copyA d m x) (copyB n (y - x / 2))).indep _ _ h.2 h2 hl

/-- Every cell of a copy region is occupied or has an occupied neighbour in its own copy. -/
theorem plane_dom (hF : ∀ a b, PatchMIS d n m (F a b)) :
    ∀ x y, region d n m x y → ¬ placed d n m F x y →
      ∃ x' y', TriangularWidthTen.Adj x y x' y' ∧ placed d n m F x' y' ∧
        copyA d m x' = copyA d m x ∧ copyB n (y' - x' / 2) = copyB n (y - x / 2) := by
  intro x y hr hnot
  let a := copyA d m x
  let b := copyB n (y - x / 2)
  let p := localCell d n m x (y - x / 2)
  have g := glob_decode hr
  have hFp : ¬ F a b p := fun h => hnot ⟨hr, h⟩
  rcases (hF a b).dom p g.1 with h | ⟨v, hv, hva⟩
  · exact (hFp h).elim
  have hvp := (hF a b).supp v hv
  have dv := decode_glob (n := n) a b v hvp
  let X' := globX d m a v.1
  let K' := globK n b v.2
  refine ⟨X', K' + X' / 2, ?_, ?_, ?_, ?_⟩
  · apply (Adj_iff_gAdj _ _ _ _).mpr
    have e : K' + X' / 2 - X' / 2 = K' := by omega
    rw [e]
    have hpv := (adj_iff_gAdj_shift p v ((halfPeriod d m : Int) * a) (((n : Int) + 1) * b)).mp
      (adj_symm _ _ hva)
    have e1 : ∀ u : Nat, ((u : Int) + 2 * ((halfPeriod d m : Int) * a)) = globX d m a u :=
      fun u => by unfold globX; omega
    have e2 : ∀ k : Nat, ((k : Int) + ((n : Int) + 1) * b) = globK n b k :=
      fun k => by unfold globK; omega
    rw [e1, e2, e1, e2, ← g.2.1, ← g.2.2] at hpv
    exact hpv
  · have e : K' + X' / 2 - X' / 2 = K' := by omega
    show placedC d n m F X' (K' + X' / 2 - X' / 2)
    rw [e]
    refine ⟨dv.2.2.2, ?_⟩
    rw [dv.1, dv.2.1, dv.2.2.1]
    exact hv
  · exact dv.1
  · have e : K' + X' / 2 - X' / 2 = K' := by omega
    rw [e]; exact dv.2.1

/-- **Plane embedding.** Any family of patch maximal independent sets, one per
copy `(a, b) ∈ ℤ²`, extends to a maximal independent set of the triangular
lattice `ℤ²` (`TriangularWidthTen.IsMIS`) that agrees with `F a b` on every
cell of copy `(a, b)`. -/
theorem plane_mis (hF : ∀ a b, PatchMIS d n m (F a b)) :
    ∃ f : Int → Int → Prop, TriangularWidthTen.IsMIS f ∧
      ∀ a b (p : Cell), inPatch d n m p →
        (f (globX d m a p.1) (globK n b p.2 + globX d m a p.1 / 2) ↔ F a b p) := by
  refine ⟨TriangularWidthTen.O2 (placed d n m F) (region d n m),
    TriangularWidthTen.greedy_mis (plane_indep hF) ?_, ?_⟩
  · intro x y hr hn
    rcases plane_dom hF x y hr hn with ⟨x', y', ha, hp, _⟩
    exact ⟨x', y', ha, hp⟩
  · intro a b p hp
    have dv := decode_glob (n := n) a b p hp
    have e : globK n b p.2 + globX d m a p.1 / 2 - globX d m a p.1 / 2 = globK n b p.2 := by
      omega
    have hreg : region d n m (globX d m a p.1) (globK n b p.2 + globX d m a p.1 / 2) := by
      unfold region; rw [e]; exact dv.2.2.2
    rw [TriangularWidthTen.greedy_eq hreg]
    unfold placed placedC
    rw [e, dv.1, dv.2.1, dv.2.2.1]
    exact ⟨fun h => h.2, fun h => ⟨dv.2.2.2, h⟩⟩

end Plane

end AutoMath.TriangularStripPlane
