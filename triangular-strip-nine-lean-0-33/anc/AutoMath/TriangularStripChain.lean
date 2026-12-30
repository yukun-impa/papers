import AutoMath.TriangularCompletionFibre

/-!
Weighted count of strip chains on a plain finite patch (no cylinder).

Cells are `(x, k)` with column `x` and row `k`; cell `(x, k)` is the site
`(x, 2k - (x mod 2))` of `TriangularWeightedCompletion.adjacent`. The patch is
columns `0..m*d`, rows `0 ≤ k < n`. Sets are boolean functions supported in the
patch, so plain adjacency is the same as keeping only edges inside the patch.

Strip `j` spans columns `j*d..j*d+d`. A valid strip is an independent set on
those columns (rows `< n`) whose interior columns `j*d+1..j*d+d-1` are
dominated. Each of its `2n` end cells has factor `15` if vacant with no
occupied neighbour in the strip, `8` if occupied and redundant for that strip's
interior, and `17` otherwise. A chain is `m` valid strips agreeing on shared
columns, with `c j` empty for `j ≥ m`; its weight is the product of all end
factors.

Main theorem `chain_mass_le`: for `d ≥ 3`, `m ≥ 1`, any duplicate-free list of
chains and any list of outputs containing the greedy completion (over the
internal seam cells, column by column) of every chain's union,

  sum of chain weights ≤ 17^(2n) · 289^((m-1)n) · (number of outputs).

The proof shows that the union of a chain determines it, is independent and
dominates every interior; that the seam neighbours of every interior cell form
a clique; that at each internal seam cell the product of the two strip factors
is at most the numerator `225 | 64 | 289` of `TriangularCompletionFibre`; and
then applies `fibre_mass_le` to each output.

Init-only. No cylinder, no transfer matrix, no entropy bound.
-/

namespace AutoMath.TriangularStripChain

open AutoMath.TriangularWeightedCompletion
open AutoMath.TriangularCompletionFibre

/-! ### Cells and adjacency -/

abbrev Cell := Nat × Nat

/-- Cell `(x, k)` is the doubled-row site `(x, 2k - (x mod 2))`. -/
def toSite (p : Cell) : Site := ((p.1 : Int), 2 * (p.2 : Int) - ((p.1 % 2 : Nat) : Int))

def adj (p q : Cell) : Prop := adjacent (toSite p) (toSite q)

instance (p q : Cell) : Decidable (adj p q) := by
  unfold adj adjacent; infer_instance

theorem adj_symm : ∀ a b : Cell, adj a b → adj b a := fun _ _ h => adjacent_comm h

theorem adj_irrefl : ∀ a : Cell, ¬ adj a a := fun a => adjacent_irrefl (toSite a)

theorem adj_col {p q : Cell} (h : adj p q) :
    q.1 = p.1 ∨ q.1 = p.1 + 1 ∨ p.1 = q.1 + 1 := by
  have := col_shift h
  simp only [toSite] at this
  omega

theorem toSite_inj {p q : Cell} (h : toSite p = toSite q) : p = q := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [toSite] at h1 h2
  have hx : p.1 = q.1 := by omega
  rcases p with ⟨x, k⟩
  rcases q with ⟨y, l⟩
  simp only at hx h2
  subst hx
  have : k = l := by omega
  subst this
  rfl

/-! ### Finite lists of cells -/

def colCells (n x : Nat) : List Cell := (List.range n).map fun k => (x, k)

def stripCells (d n j : Nat) : List Cell :=
  (List.range (d + 1)).flatMap fun i => colCells n (j * d + i)

def interiorCells (d n j : Nat) : List Cell :=
  (List.range (d - 1)).flatMap fun i => colCells n (j * d + 1 + i)

theorem mem_colCells {n x : Nat} {p : Cell} : p ∈ colCells n x ↔ p.1 = x ∧ p.2 < n := by
  constructor
  · intro h
    rcases List.mem_map.mp h with ⟨k, hk, rfl⟩
    exact ⟨rfl, List.mem_range.mp hk⟩
  · rintro ⟨h1, h2⟩
    exact List.mem_map.mpr ⟨p.2, List.mem_range.mpr h2, by rw [← h1]⟩

theorem length_colCells (n x : Nat) : (colCells n x).length = n := by
  simp [colCells]

theorem nodup_colCells (n x : Nat) : (colCells n x).Nodup :=
  map_nodup_of_injOn _ _ List.nodup_range fun a _ b _ h => by
    simp only [Prod.mk.injEq] at h; exact h.2

theorem mem_stripCells {d n j : Nat} {p : Cell} :
    p ∈ stripCells d n j ↔ j * d ≤ p.1 ∧ p.1 ≤ j * d + d ∧ p.2 < n := by
  unfold stripCells
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨i, hi, hp⟩
    have hi := List.mem_range.mp hi
    have hp := mem_colCells.mp hp
    omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨p.1 - j * d, List.mem_range.mpr (by omega), mem_colCells.mpr ⟨by omega, h3⟩⟩

theorem mem_interiorCells {d n j : Nat} {p : Cell} (h : p ∈ interiorCells d n j) :
    j * d < p.1 ∧ p.1 < j * d + d ∧ p.2 < n := by
  unfold interiorCells at h
  rcases List.mem_flatMap.mp h with ⟨i, hi, hp⟩
  have hi := List.mem_range.mp hi
  have hp := mem_colCells.mp hp
  omega

/-! ### Strips, factors and chains -/

section Defs

variable (d n : Nat)

/-- Vacant with no occupied neighbour in strip `j`. -/
def uncovB (j : Nat) (S : Cell → Bool) (s : Cell) : Bool :=
  !S s && (stripCells d n j).all fun u => !(S u && decide (adj u s))

/-- Removing `s` still dominates the interior of strip `j`. -/
def redB (j : Nat) (S : Cell → Bool) (s : Cell) : Bool :=
  (interiorCells d n j).all fun v =>
    (S v && decide (v ≠ s)) ||
      (stripCells d n j).any fun u => S u && decide (u ≠ s) && decide (adj u v)

/-- End factor: `15` uncovered, `8` occupied and redundant, `17` otherwise. -/
def factor (j : Nat) (S : Cell → Bool) (s : Cell) : Nat :=
  if uncovB d n j S s = true then 15 else if (S s && redB d n j S s) = true then 8 else 17

def leftW (j : Nat) (S : Cell → Bool) : Nat := prodOver (factor d n j S) (colCells n (j * d))

def rightW (j : Nat) (S : Cell → Bool) : Nat :=
  prodOver (factor d n j S) (colCells n (j * d + d))

/-- Product of the `2n` end factors of strip `j`. -/
def stripWeight (j : Nat) (S : Cell → Bool) : Nat := leftW d n j S * rightW d n j S

/-- Product over strips `0..k-1`. -/
def chainWeightUpTo (c : Nat → Cell → Bool) : Nat → Nat
  | 0 => 1
  | k + 1 => chainWeightUpTo c k * stripWeight d n k (c k)

def chainWeight (m : Nat) (c : Nat → Cell → Bool) : Nat := chainWeightUpTo d n c m

structure StripValid (j : Nat) (S : Cell → Bool) : Prop where
  supp : ∀ p, S p = true → j * d ≤ p.1 ∧ p.1 ≤ j * d + d ∧ p.2 < n
  indep : ∀ p q, S p = true → S q = true → ¬ adj p q
  dom : ∀ v, j * d < v.1 → v.1 < j * d + d → v.2 < n →
    S v = true ∨ ∃ u, S u = true ∧ adj u v

/-- `m` valid strips agreeing on shared columns; empty beyond `m`. -/
structure ChainValid (m : Nat) (c : Nat → Cell → Bool) : Prop where
  strip : ∀ j, j < m → StripValid d n j (c j)
  agree : ∀ j, j + 1 < m → ∀ p : Cell, p.1 = j * d + d → c j p = c (j + 1) p
  vanish : ∀ j, m ≤ j → ∀ p, c j p = false

/-- Union of the strips of a chain. -/
def union (m : Nat) (c : Nat → Cell → Bool) : Cell → Prop := fun p => ∃ j, j < m ∧ c j p = true

/-- Interior cells of all strips: patch columns not divisible by `d`. -/
def interiorAll (m : Nat) : Cell → Prop := fun v => v.1 % d ≠ 0 ∧ v.1 < m * d ∧ v.2 < n

def seamAll : Cell → Prop := fun a => a.1 % d = 0

/-- Internal seam cells, column `d, 2d, …, k d`, rows ascending. -/
def seamSites : Nat → List Cell
  | 0 => []
  | k + 1 => seamSites k ++ colCells n (k * d + d)

end Defs

/-! ### Arithmetic helpers -/

theorem mul_step {a b d : Nat} (h : a < b) : a * d + d ≤ b * d := by
  have := Nat.mul_le_mul_right d (Nat.succ_le_of_lt h)
  rwa [Nat.succ_mul] at this

theorem mod_ne_zero_of_between {d j x : Nat} (h1 : j * d < x) (h2 : x < j * d + d) :
    x % d ≠ 0 := by
  have hx : x = (x - j * d) + j * d := by omega
  rw [hx, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  omega

theorem block_of_interior {d x : Nat} (hd : 0 < d) (h : x % d ≠ 0) :
    (x / d) * d < x ∧ x < (x / d) * d + d := by
  have h1 := Nat.div_add_mod x d
  have h2 := Nat.mod_lt x hd
  rw [Nat.mul_comm] at h1
  omega

theorem seam_col_mod (d k : Nat) : (k * d + d) % d = 0 := by
  rw [← Nat.succ_mul]; exact Nat.mul_mod_left _ _

/-! ### Geometry of a chain -/

section Chain

variable {d n m : Nat} {c : Nat → Cell → Bool}

/-- A cell of strip `j` that lies in the union is occupied in strip `j`. -/
theorem agree_strip (hd : 0 < d) (hc : ChainValid d n m c) {j : Nat} (hj : j < m) {p : Cell}
    (hp1 : j * d ≤ p.1) (hp2 : p.1 ≤ j * d + d) (hU : union m c p) : c j p = true := by
  rcases hU with ⟨i, hi, hcp⟩
  have hs := (hc.strip i hi).supp p hcp
  rcases Nat.lt_trichotomy i j with h | rfl | h
  · have hstep := mul_step (d := d) h
    have hij : i + 1 = j := by
      apply Classical.byContradiction
      intro hne
      have h2 := mul_step (d := d) (show i + 1 < j by omega)
      rw [Nat.succ_mul] at h2
      omega
    subst hij
    rw [← hc.agree i hj p (by omega)]; exact hcp
  · exact hcp
  · have hstep := mul_step (d := d) h
    have hij : j + 1 = i := by
      apply Classical.byContradiction
      intro hne
      have h2 := mul_step (d := d) (show j + 1 < i by omega)
      rw [Nat.succ_mul] at h2
      omega
    subst hij
    rw [hc.agree j hi p (by omega)]; exact hcp

theorem union_supp (hc : ChainValid d n m c) {p : Cell} (hU : union m c p) :
    p.2 < n ∧ p.1 ≤ m * d := by
  rcases hU with ⟨i, hi, hcp⟩
  have hs := (hc.strip i hi).supp p hcp
  have := mul_step (d := d) hi
  omega

/-- Step 2a: a chain is determined by its union. -/
theorem chain_eq_of_union (hd : 0 < d) {c c' : Nat → Cell → Bool}
    (hc : ChainValid d n m c) (hc' : ChainValid d n m c') (h : union m c = union m c') :
    c = c' := by
  funext j p
  by_cases hj : j < m
  · apply Bool.eq_iff_iff.mpr
    constructor
    · intro hp
      have hs := (hc.strip j hj).supp p hp
      have hU : union m c' p := h ▸ ⟨j, hj, hp⟩
      exact agree_strip hd hc' hj hs.1 hs.2.1 hU
    · intro hp
      have hs := (hc'.strip j hj).supp p hp
      have hU : union m c p := h ▸ ⟨j, hj, hp⟩
      exact agree_strip hd hc hj hs.1 hs.2.1 hU
  · rw [hc.vanish j (by omega), hc'.vanish j (by omega)]

/-- Step 2b: the union is independent. -/
theorem union_independent (hd : 0 < d) (hc : ChainValid d n m c) :
    independent adj (union m c) := by
  intro a b ha hb hab
  have ha' := ha
  rcases ha' with ⟨i, hi, hca⟩
  have hsa := (hc.strip i hi).supp a hca
  have hb' := hb
  rcases hb' with ⟨i', hi', hcb⟩
  have hsb := (hc.strip i' hi').supp b hcb
  have hcol := adj_col hab
  -- find a strip containing both columns
  by_cases hin : i * d ≤ b.1 ∧ b.1 ≤ i * d + d
  · exact (hc.strip i hi).indep a b hca (agree_strip hd hc hi hin.1 hin.2 hb) hab
  · by_cases hlow : b.1 < i * d
    · -- b in column i*d - 1, so i ≥ 1 and strip i-1 holds both
      have hi0 : i ≠ 0 := by
        intro h0; subst h0; simp at hlow
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      rw [Nat.succ_mul] at hsa hlow hin
      have hk : k < m := by omega
      exact (hc.strip k hk).indep a b
        (agree_strip hd hc hk (by omega) (by omega) ha)
        (agree_strip hd hc hk (by omega) (by omega) hb) hab
    · -- b in column i*d + d + 1, strip i+1 holds both
      have hlt : i * d < i' * d := by omega
      have hii : i < i' := Nat.lt_of_mul_lt_mul_right hlt
      have hk : i + 1 < m := by omega
      have e : (i + 1) * d = i * d + d := Nat.succ_mul i d
      exact (hc.strip (i + 1) hk).indep a b
        (agree_strip hd hc hk (by omega) (by omega) ha)
        (agree_strip hd hc hk (by omega) (by omega) hb) hab

/-- Step 2c: the union dominates every interior. -/
theorem union_dominates (hd : 0 < d) (hc : ChainValid d n m c) :
    dominates adj (interiorAll d n m) (union m c) := by
  intro v hv
  rcases hv with ⟨hmod, hlt, hrow⟩
  have hb := block_of_interior hd hmod
  have hj : v.1 / d < m := by
    apply Classical.byContradiction
    intro hge
    have := Nat.mul_le_mul_right d (show m ≤ v.1 / d by omega)
    omega
  rcases (hc.strip (v.1 / d) hj).dom v hb.1 hb.2 hrow with h | ⟨u, hu, hadj⟩
  · exact Or.inl ⟨_, hj, h⟩
  · exact Or.inr ⟨u, ⟨_, hj, hu⟩, hadj⟩

end Chain

/-! ### Step 1: the global clique -/

theorem global_seamClique {d n m : Nat} (hd : 3 ≤ d) :
    seamClique adj (interiorAll d n m) (seamAll d) := by
  intro v a b hv ha hb hav hbv hne
  have hva : a.1 ≠ v.1 := fun h => hv.1 (h ▸ ha)
  have hvb : b.1 ≠ v.1 := fun h => hv.1 (h ▸ hb)
  have ca := adj_col (adj_symm _ _ hav)
  have cb := adj_col (adj_symm _ _ hbv)
  have hsame : a.1 = b.1 := by
    apply Classical.byContradiction
    intro hab
    have key : ∀ x : Nat, x % d = 0 → (x + 2) % d = 0 → False := by
      intro x hx hx2
      rw [Nat.add_mod, hx, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)] at hx2
      omega
    have ha' : a.1 % d = 0 := ha
    have hb' : b.1 % d = 0 := hb
    rcases ca with h1 | h1 | h1 <;> rcases cb with h2 | h2 | h2
    all_goals first
      | omega
      | exact key a.1 ha' (by rw [show a.1 + 2 = b.1 by omega]; exact hb')
      | exact key b.1 hb' (by rw [show b.1 + 2 = a.1 by omega]; exact ha')
  have hfar : ∀ x y : Int, x = (a.1 : Int) → y = (a.1 : Int) → x ≠ y → 3 ≤ x - y ∨ 3 ≤ y - x :=
    fun x y hx hy hxy => (hxy (hx.trans hy.symm)).elim
  have hvcol : ¬ (toSite v).1 = (a.1 : Int) := by
    simp only [toSite]; omega
  have hacol : (toSite a).1 = (a.1 : Int) := rfl
  have hbcol : (toSite b).1 = (a.1 : Int) := by simp only [toSite]; omega
  have hne' : toSite a ≠ toSite b := fun h => hne (toSite_inj h)
  exact far_seam_neighbors_adjacent (cols := fun x => x = (a.1 : Int)) hfar hvcol
    (adjacent_comm hav) hacol (adjacent_comm hbv) hbcol hne'

/-! ### Seam sites -/

theorem mem_seamSites {d n k : Nat} {p : Cell} (h : p ∈ seamSites d n k) :
    ∃ i, i < k ∧ p.1 = i * d + d ∧ p.2 < n := by
  induction k with
  | zero => cases h
  | succ k ih =>
      rcases List.mem_append.mp h with h | h
      · rcases ih h with ⟨i, hi, h1, h2⟩
        exact ⟨i, by omega, h1, h2⟩
      · have := mem_colCells.mp h
        exact ⟨k, by omega, this.1, this.2⟩

theorem seamSites_seam {d n k : Nat} : ∀ s, s ∈ seamSites d n k → seamAll d s := by
  intro s hs
  rcases mem_seamSites hs with ⟨i, _, h1, _⟩
  show s.1 % d = 0
  rw [h1]; exact seam_col_mod d i

theorem seamSites_length (d n k : Nat) : (seamSites d n k).length = k * n := by
  induction k with
  | zero => simp [seamSites]
  | succ k ih => simp [seamSites, ih, length_colCells, Nat.succ_mul]

theorem seamSites_nodup {d n : Nat} (hd : 0 < d) (k : Nat) : (seamSites d n k).Nodup := by
  induction k with
  | zero => exact List.nodup_nil
  | succ k ih =>
      refine List.nodup_append.mpr ⟨ih, nodup_colCells n _, ?_⟩
      intro a ha b hb hab
      subst hab
      rcases mem_seamSites ha with ⟨i, hi, h1, _⟩
      have h2 := (mem_colCells.mp hb).1
      have := mul_step (d := d) hi
      omega

/-! ### Step 3: per-seam factor comparison -/

section Factor

variable {d n m : Nat} {c : Nat → Cell → Bool}

theorem factor_le_17 (j : Nat) (S : Cell → Bool) (s : Cell) : factor d n j S s ≤ 17 := by
  unfold factor
  split
  · decide
  · split <;> decide

theorem factor_of_uncovered (_hc : ChainValid d n m c) {j : Nat} {s : Cell}
    (hu : uncovered adj (union m c) s) (hj : j < m) : factor d n j (c j) s = 15 := by
  have hb : uncovB d n j (c j) s = true := by
    unfold uncovB
    have h1 : c j s = false := by
      cases h : c j s
      · rfl
      · exact (hu.1 ⟨j, hj, h⟩).elim
    rw [h1, Bool.not_false, Bool.true_and]
    apply List.all_eq_true.mpr
    intro u _
    cases h : c j u
    · rfl
    · have := hu.2 u ⟨j, hj, h⟩
      simp [this]
  rw [factor, ifPos hb]

theorem factor_of_redundant (hd : 0 < d) (hc : ChainValid d n m c) {j : Nat} (hj : j < m)
    {s : Cell} (hs1 : j * d ≤ s.1) (hs2 : s.1 ≤ j * d + d)
    (hU : union m c s) (hr : redundant adj (interiorAll d n m) (union m c) s) :
    factor d n j (c j) s = 8 := by
  have hcs : c j s = true := agree_strip hd hc hj hs1 hs2 hU
  have hnu : ¬ uncovB d n j (c j) s = true := by
    simp [uncovB, hcs]
  have hred : redB d n j (c j) s = true := by
    unfold redB
    apply List.all_eq_true.mpr
    intro v hv
    have hvi := mem_interiorCells hv
    have hint : interiorAll d n m v := by
      refine ⟨mod_ne_zero_of_between hvi.1 hvi.2.1, ?_, hvi.2.2⟩
      have := mul_step (d := d) hj
      omega
    rcases hr v hint with ⟨hUv, hvs⟩ | ⟨u, ⟨hUu, hus⟩, hadj⟩
    · have := agree_strip hd hc hj (by omega) (by omega) hUv
      simp [this, hvs]
    · have hcol := adj_col (adj_symm _ _ hadj)
      have hsu := union_supp hc hUu
      have hu1 : j * d ≤ u.1 := by omega
      have hu2 : u.1 ≤ j * d + d := by omega
      have hcu := agree_strip hd hc hj hu1 hu2 hUu
      have hmem : u ∈ stripCells d n j := mem_stripCells.mpr ⟨hu1, hu2, hsu.1⟩
      have hany : ((stripCells d n j).any fun u' =>
          c j u' && decide (u' ≠ s) && decide (adj u' v)) = true :=
        List.any_eq_true.mpr ⟨u, hmem, by simp [hcu, hus, hadj]⟩
      rw [hany, Bool.or_true]
  rw [factor, ifNeg hnu, ifPos (by rw [hcs, hred]; rfl)]

open Classical in
/-- At an internal seam cell the two strip factors multiply to at most `numer`. -/
theorem seam_factor_le (hd : 0 < d) (hc : ChainValid d n m c) {i : Nat} (hi : i + 1 < m)
    {s : Cell} (hs : s.1 = i * d + d) :
    factor d n i (c i) s * factor d n (i + 1) (c (i + 1)) s ≤
      numer adj (interiorAll d n m) (union m c) s := by
  have e : (i + 1) * d = i * d + d := Nat.succ_mul i d
  unfold numer
  by_cases hu : uncovered adj (union m c) s
  · rw [ifPos hu, factor_of_uncovered hc hu (by omega), factor_of_uncovered hc hu hi]
    decide
  · rw [ifNeg hu]
    by_cases hr : union m c s ∧ redundant adj (interiorAll d n m) (union m c) s
    · rw [ifPos hr, factor_of_redundant hd hc (by omega) (by omega) (by omega) hr.1 hr.2,
        factor_of_redundant hd hc hi (by omega) (by omega) hr.1 hr.2]
      decide
    · rw [ifNeg hr]
      exact Nat.le_trans (Nat.mul_le_mul (factor_le_17 _ _ _) (factor_le_17 _ _ _)) (by decide)

end Factor

/-! ### Products -/

theorem prodOver_append {α : Type} (f : α → Nat) :
    ∀ (l l' : List α), prodOver f (l ++ l') = prodOver f l * prodOver f l'
  | [], l' => by simp [prodOver]
  | x :: l, l' => by
      simp only [List.cons_append, prodOver, prodOver_append f l l', Nat.mul_assoc]

theorem prodOver_mul {α : Type} (f g : α → Nat) :
    ∀ (l : List α), prodOver f l * prodOver g l = prodOver (fun x => f x * g x) l
  | [] => rfl
  | x :: l => by
      simp only [prodOver, ← prodOver_mul f g l]
      simp only [Nat.mul_assoc, Nat.mul_left_comm]

theorem prodOver_le_pow {α : Type} (f : α → Nat) (b : Nat) (hf : ∀ x, f x ≤ b) :
    ∀ (l : List α), prodOver f l ≤ b ^ l.length
  | [] => Nat.le_refl _
  | x :: l => by
      simp only [prodOver, List.length_cons, Nat.pow_succ]
      rw [Nat.mul_comm (b ^ _) b]
      exact Nat.mul_le_mul (hf x) (prodOver_le_pow f b hf l)

section Weight

variable {d n m : Nat} {c : Nat → Cell → Bool}

theorem leftW_le (j : Nat) (S : Cell → Bool) : leftW d n j S ≤ 17 ^ n := by
  have := prodOver_le_pow (factor d n j S) 17 (factor_le_17 j S) (colCells n (j * d))
  rwa [length_colCells] at this

theorem rightW_le (j : Nat) (S : Cell → Bool) : rightW d n j S ≤ 17 ^ n := by
  have := prodOver_le_pow (factor d n j S) 17 (factor_le_17 j S) (colCells n (j * d + d))
  rwa [length_colCells] at this

/-- Strips `0..k`: weight ≤ `17^n · ∏_{seams < k} numer · rightW k`. -/
theorem chainWeightUpTo_le (hd : 0 < d) (hc : ChainValid d n m c) :
    ∀ k, k + 1 ≤ m →
      chainWeightUpTo d n c (k + 1) ≤
        17 ^ n * weight adj (interiorAll d n m) (seamSites d n k) (union m c) *
          rightW d n k (c k)
  | 0, _ => by
      simp only [chainWeightUpTo, stripWeight, weight, seamSites, prodOver, Nat.one_mul,
        Nat.mul_one]
      exact Nat.mul_le_mul_right _ (leftW_le 0 _)
  | k + 1, hk => by
      have ih := chainWeightUpTo_le hd hc k (by omega)
      have hseam : rightW d n k (c k) * leftW d n (k + 1) (c (k + 1)) ≤
          prodOver (numer adj (interiorAll d n m) (union m c)) (colCells n (k * d + d)) := by
        unfold rightW leftW
        rw [Nat.succ_mul, prodOver_mul]
        apply prodOver_le
        intro s hs
        exact seam_factor_le hd hc (by omega) (mem_colCells.mp hs).1
      have hw : weight adj (interiorAll d n m) (seamSites d n (k + 1)) (union m c) =
          weight adj (interiorAll d n m) (seamSites d n k) (union m c) *
            prodOver (numer adj (interiorAll d n m) (union m c)) (colCells n (k * d + d)) := by
        simp only [weight, seamSites, prodOver_append]
      rw [chainWeightUpTo, stripWeight, hw]
      calc
        chainWeightUpTo d n c (k + 1) *
              (leftW d n (k + 1) (c (k + 1)) * rightW d n (k + 1) (c (k + 1)))
            ≤ 17 ^ n * weight adj (interiorAll d n m) (seamSites d n k) (union m c) *
                rightW d n k (c k) *
              (leftW d n (k + 1) (c (k + 1)) * rightW d n (k + 1) (c (k + 1))) :=
              Nat.mul_le_mul_right _ ih
        _ = 17 ^ n * weight adj (interiorAll d n m) (seamSites d n k) (union m c) *
              (rightW d n k (c k) * leftW d n (k + 1) (c (k + 1))) *
                rightW d n (k + 1) (c (k + 1)) := by
              simp only [Nat.mul_assoc]
        _ ≤ 17 ^ n * weight adj (interiorAll d n m) (seamSites d n k) (union m c) *
              prodOver (numer adj (interiorAll d n m) (union m c)) (colCells n (k * d + d)) *
                rightW d n (k + 1) (c (k + 1)) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hseam)
        _ = 17 ^ n * (weight adj (interiorAll d n m) (seamSites d n k) (union m c) *
              prodOver (numer adj (interiorAll d n m) (union m c)) (colCells n (k * d + d))) *
                rightW d n (k + 1) (c (k + 1)) := by
              simp only [Nat.mul_assoc]

/-- Each chain weighs at most `17^(2n)` times the fibre weight of its union. -/
theorem chainWeight_le (hd : 0 < d) (hm : 1 ≤ m) (hc : ChainValid d n m c) :
    chainWeight d n m c ≤
      17 ^ (2 * n) * weight adj (interiorAll d n m) (seamSites d n (m - 1)) (union m c) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h := chainWeightUpTo_le hd hc k (Nat.le_refl _)
  have hr := rightW_le (d := d) (n := n) k (c k)
  simp only [Nat.add_sub_cancel]
  unfold chainWeight
  calc
    chainWeightUpTo d n c (k + 1)
        ≤ 17 ^ n * weight adj (interiorAll d n (k + 1)) (seamSites d n k) (union (k + 1) c) *
            rightW d n k (c k) := h
    _ ≤ 17 ^ n * weight adj (interiorAll d n (k + 1)) (seamSites d n k) (union (k + 1) c) *
            17 ^ n := Nat.mul_le_mul_left _ hr
    _ = 17 ^ (2 * n) *
          weight adj (interiorAll d n (k + 1)) (seamSites d n k) (union (k + 1) c) := by
        rw [Nat.two_mul, Nat.pow_add, Nat.mul_comm _ (17 ^ n), ← Nat.mul_assoc,
          Nat.mul_comm (17 ^ n) (17 ^ n)]

end Weight

/-! ### Step 4: grouping by output -/

open Classical in
theorem sumOver_filter_eq {α β : Type} (g : α → Nat) (out : α → β) (a : α) :
    ∀ (outs : List β), out a ∈ outs →
      g a ≤ sumOver (fun b => if out a = b then g a else 0) outs
  | [], h => by cases h
  | b :: outs, h => by
      simp only [sumOver]
      by_cases hb : out a = b
      · rw [ifPos hb]; exact Nat.le_add_right _ _
      · rw [ifNeg hb, Nat.zero_add]
        rcases List.mem_cons.mp h with h | h
        · exact (hb h).elim
        · exact sumOver_filter_eq g out a outs h

theorem sumOver_add {β : Type} (f g : β → Nat) :
    ∀ (l : List β), sumOver (fun b => f b + g b) l = sumOver f l + sumOver g l
  | [] => rfl
  | b :: l => by
      simp only [sumOver, sumOver_add f g l]
      omega

open Classical in
theorem sum_le_grouped {α β : Type} (g : α → Nat) (out : α → β) (outs : List β) :
    ∀ (L : List α), (∀ a, a ∈ L → out a ∈ outs) →
      sumOver g L ≤ sumOver (fun b => sumOver g (L.filter fun a => decide (out a = b))) outs
  | [], _ => Nat.zero_le _
  | a :: L, h => by
      have ih := sum_le_grouped g out outs L fun x hx => h x (List.mem_cons_of_mem _ hx)
      have hsplit : (fun b => sumOver g ((a :: L).filter fun x => decide (out x = b))) =
          fun b => (if out a = b then g a else 0) +
            sumOver g (L.filter fun x => decide (out x = b)) := by
        funext b
        by_cases hb : out a = b
        · simp [hb, sumOver]
        · simp [hb]
      rw [hsplit, sumOver_add]
      simp only [sumOver]
      exact Nat.add_le_add (sumOver_filter_eq g out a outs (h a List.mem_cons_self)) ih

theorem sumOver_le_const {β : Type} (f : β → Nat) (b : Nat) :
    ∀ (l : List β), (∀ x, x ∈ l → f x ≤ b) → sumOver f l ≤ l.length * b
  | [], _ => Nat.zero_le _
  | x :: l, h => by
      simp only [sumOver, List.length_cons, Nat.succ_mul]
      have := sumOver_le_const f b l fun y hy => h y (List.mem_cons_of_mem _ hy)
      have := h x List.mem_cons_self
      omega

/-! ### Main theorem -/

open Classical in
/-- **Weighted count of strip chains on a finite patch.** For `d ≥ 3` and
`m ≥ 1`, any duplicate-free list of chains and any list containing the greedy
completion of every chain's union satisfy
`Σ chain weights ≤ 17^(2n) · 289^((m-1)n) · #outputs`. -/
theorem chain_mass_le {d n m : Nat} (hd : 3 ≤ d) (hm : 1 ≤ m)
    (chains : List (Nat → Cell → Bool)) (hnd : chains.Nodup)
    (hval : ∀ c, c ∈ chains → ChainValid d n m c)
    (outputs : List (Cell → Prop))
    (hout : ∀ c, c ∈ chains → greedy adj (seamSites d n (m - 1)) (union m c) ∈ outputs) :
    sumOver (chainWeight d n m) chains ≤
      17 ^ (2 * n) * 289 ^ ((m - 1) * n) * outputs.length := by
  have hd0 : 0 < d := by omega
  let sites := seamSites d n (m - 1)
  let out : (Nat → Cell → Bool) → (Cell → Prop) := fun c => greedy adj sites (union m c)
  have hgroup := sum_le_grouped (chainWeight d n m) out outputs chains hout
  have hfib : ∀ F, F ∈ outputs →
      sumOver (chainWeight d n m) (chains.filter fun c => decide (out c = F)) ≤
        17 ^ (2 * n) * 289 ^ ((m - 1) * n) := by
    intro F _
    let Lf := chains.filter fun c => decide (out c = F)
    have hmemLf : ∀ c, c ∈ Lf → c ∈ chains ∧ out c = F := by
      intro c hc
      have := List.mem_filter.mp hc
      exact ⟨this.1, of_decide_eq_true this.2⟩
    have h1 : sumOver (chainWeight d n m) Lf ≤
        sumOver (fun c => 17 ^ (2 * n) *
          weight adj (interiorAll d n m) sites (union m c)) Lf :=
      sumOver_le Lf fun c hc => chainWeight_le hd0 hm (hval c (hmemLf c hc).1)
    rw [sumOver_const_mul, ← sumOver_map (weight adj (interiorAll d n m) sites) (union m)]
      at h1
    have hLfnd : Lf.Nodup := List.Nodup.sublist List.filter_sublist hnd
    have hmapnd : (Lf.map (union m)).Nodup :=
      map_nodup_of_injOn _ Lf hLfnd fun a ha b hb h =>
        chain_eq_of_union hd0 (hval a (hmemLf a ha).1) (hval b (hmemLf b hb).1) h
    have hF : ∀ P, P ∈ Lf.map (union m) → InFibre adj (interiorAll d n m) sites F P := by
      intro P hP
      rcases List.mem_map.mp hP with ⟨c, hc, rfl⟩
      have hcv := hval c (hmemLf c hc).1
      exact ⟨union_independent hd0 hcv, union_dominates hd0 hcv, (hmemLf c hc).2⟩
    have hmass := fibre_mass_le adj_symm adj_irrefl (global_seamClique hd) seamSites_seam
      (seamSites_nodup hd0 (m - 1)) F (Lf.map (union m)) hmapnd hF
    rw [seamSites_length] at hmass
    exact Nat.le_trans h1 (Nat.mul_le_mul_left _ hmass)
  have hsum := sumOver_le_const _ _ outputs hfib
  calc
    sumOver (chainWeight d n m) chains ≤ _ := hgroup
    _ ≤ outputs.length * (17 ^ (2 * n) * 289 ^ ((m - 1) * n)) := hsum
    _ = 17 ^ (2 * n) * 289 ^ ((m - 1) * n) * outputs.length := Nat.mul_comm _ _

end AutoMath.TriangularStripChain
