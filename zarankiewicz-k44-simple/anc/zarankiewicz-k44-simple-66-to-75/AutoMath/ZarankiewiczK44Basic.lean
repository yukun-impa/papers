import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
# Zarankiewicz numbers z(8,n;4,4): light definitions

Moved verbatim (task 35e699994b05) from `ZarankiewiczK44Eight.lean`, which now imports this
file and keeps only the twelve kernel-checked witnesses `lower23` … `lower34` and
`exact_of_core`. Names, namespace and statements are unchanged. Reason: rebuilding
`ZarankiewiczK44Eight.lean` peaks at about 5.6 GB, close to the 6 GB leancheck cap, and
`leancheck` recompiles every local dependency, so files that only need the definitions
(e.g. `ZarankiewiczK44N19.lean`) were failing with exit 137. This file imports only the
Mathlib modules it needs.

Plain definitions: an `m × n` zero-one matrix is `Fin m → Fin n → Bool`; it is
`K44Free` when no 4 rows and 4 distinct columns are all ones; `ones` counts its ones.

Proved here (task fa89cd38f448):
* `k44Free_iff`: K_{4,4}-freeness is the statement that every 4-set of rows lies
  in at most 3 columns.
* `control_4_4`: z(4,4;4,4) = 15 (sanity control of the definitions).
* `upper_of_core`: the upper bound floor(9n/2) + 19 + (n mod 2) for every n,
  *conditional* on the named finite hypothesis `CoreBound`.
-/

namespace AutoMath.ZarankiewiczK44Eight

open Finset

/-- An `m × n` zero-one matrix. -/
abbrev BMat (m n : ℕ) := Fin m → Fin n → Bool

/-- Number of ones. -/
def ones {m n : ℕ} (M : BMat m n) : ℕ :=
  (univ.filter fun p : Fin m × Fin n => M p.1 p.2 = true).card

/-- No all-ones 4 × 4 submatrix (4 distinct rows, 4 distinct columns). -/
def K44Free {m n : ℕ} (M : BMat m n) : Prop :=
  ¬ ∃ R : Finset (Fin m), ∃ C : Finset (Fin n),
    R.card = 4 ∧ C.card = 4 ∧ ∀ i ∈ R, ∀ j ∈ C, M i j = true

/-- Number of columns that are one on every row of `R`. -/
def common {m n : ℕ} (M : BMat m n) (R : Finset (Fin m)) : ℕ :=
  (univ.filter fun j => ∀ i ∈ R, M i j = true).card

theorem k44Free_iff {m n : ℕ} (M : BMat m n) :
    K44Free M ↔ ∀ R ∈ (univ : Finset (Fin m)).powersetCard 4, common M R ≤ 3 := by
  constructor
  · intro h R hR
    by_contra hc
    push Not at hc
    obtain ⟨C, hCsub, hC⟩ := exists_subset_card_eq (s := univ.filter fun j => ∀ i ∈ R, M i j = true)
      (n := 4) (by unfold common at hc; omega)
    refine h ⟨R, C, (mem_powersetCard.mp hR).2, hC, fun i hi j hj => ?_⟩
    exact (mem_filter.mp (hCsub hj)).2 i hi
  · rintro h ⟨R, C, hR, hC, hall⟩
    have hsub : C ⊆ univ.filter fun j => ∀ i ∈ R, M i j = true :=
      fun j hj => mem_filter.mpr ⟨mem_univ _, fun i hi => hall i hi j hj⟩
    have h1 := card_le_card hsub
    have h2 := h R (mem_powersetCard.mpr ⟨subset_univ _, hR⟩)
    unfold common at h2
    omega

/-- Number of ones in column `j`. -/
def colSize {m n : ℕ} (M : BMat m n) (j : Fin n) : ℕ :=
  (univ.filter fun i => M i j = true).card

theorem ones_eq_sum {m n : ℕ} (M : BMat m n) : ones M = ∑ j, colSize M j := by
  unfold ones colSize
  rw [card_filter, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun j _ => ?_
  rw [card_filter]

/-- The finite core of Theorem 1 (f855972443d9): in a K_{4,4}-free 8-row matrix, any
set `H` of columns each of size at least 5 satisfies `Σ_{j ∈ H} (2|col j| - 9) ≤ 39`,
i.e. `b + 3c + 5s + 7g ≤ 39` for the numbers b, c, s, g of columns of sizes 5, 6, 7, 8.
Equivalently Δ ≥ 15 in the note's notation. NOT proved in this file. -/
def CoreBound : Prop :=
  ∀ (n : ℕ) (M : BMat 8 n) (H : Finset (Fin n)), K44Free M →
    (∀ j ∈ H, 5 ≤ colSize M j) → ∑ j ∈ H, 2 * colSize M j ≤ 9 * H.card + 39

theorem two_ones_le_of_core (hcore : CoreBound) {n : ℕ} (M : BMat 8 n) (hM : K44Free M) :
    2 * ones M ≤ 9 * n + 39 := by
  set H := univ.filter fun j => 5 ≤ colSize M j
  have hH := hcore n M H hM (fun j hj => (mem_filter.mp hj).2)
  have hL : ∑ j ∈ univ.filter (fun j => ¬ 5 ≤ colSize M j), 2 * colSize M j ≤
      ∑ j ∈ univ.filter (fun j => ¬ 5 ≤ colSize M j), 9 :=
    sum_le_sum fun j hj => by have := (mem_filter.mp hj).2; omega
  have hsplit := sum_filter_add_sum_filter_not (univ : Finset (Fin n))
    (fun j => 5 ≤ colSize M j) (fun j => 2 * colSize M j)
  have hnine := sum_filter_add_sum_filter_not (univ : Finset (Fin n))
    (fun j => 5 ≤ colSize M j) (fun _ => (9 : ℕ))
  simp only [sum_const, smul_eq_mul, card_univ, Fintype.card_fin] at hnine hL
  rw [ones_eq_sum, mul_sum]
  change ∑ j ∈ H, 2 * colSize M j + _ = _ at hsplit
  change H.card * 9 + _ = _ at hnine
  omega

theorem upper_of_core (hcore : CoreBound) {n : ℕ} (M : BMat 8 n) (hM : K44Free M) :
    ones M ≤ 9 * n / 2 + 19 + n % 2 := by
  have h := two_ones_le_of_core hcore M hM
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n <;> omega

/-- Read a matrix from row bit masks (most significant bit = column 0). -/
def ofRows {n : ℕ} (rows : Array ℕ) : BMat 8 n :=
  fun i j => (rows[i.val]!).testBit (n - 1 - j.val)

/-- Control: z(4,4;4,4) = 15. -/
theorem control_4_4 :
    (∃ M : BMat 4 4, K44Free M ∧ ones M = 15) ∧
      ∀ M : BMat 4 4, K44Free M → ones M ≤ 15 := by
  refine ⟨⟨fun i j => !(i = 0 ∧ j = 0), (k44Free_iff _).mpr (by decide), by decide⟩, ?_⟩
  intro M hM
  by_contra hlt
  push Not at hlt
  have hle : ones M ≤ 16 := by
    unfold ones
    exact (card_filter_le _ _).trans (by simp)
  have hfull : (univ.filter fun p : Fin 4 × Fin 4 => M p.1 p.2 = true) = univ := by
    apply eq_univ_of_card
    unfold ones at hlt hle
    simp only [Fintype.card_prod, Fintype.card_fin]
    omega
  apply hM
  refine ⟨univ, univ, by simp, by simp, fun i _ j _ => ?_⟩
  have := (Finset.ext_iff.mp hfull (i, j)).mpr (mem_univ _)
  simpa using this

end AutoMath.ZarankiewiczK44Eight
