import AutoMath.ZarankiewiczK44SimpleSeventy
import Batteries.Tactic.OpenPrivate

/-!
# Two inequivalent maximizers with 71 distinct columns

Each omission word leaves 33 triples. Their complements leave room
for 38 distinct four-columns. The resulting matrices have the same
quartet histogram but differ on the existence of a row of weight 38.
-/

namespace AutoMath.ZarankiewiczK44Eight

open Finset

namespace SimpleSeventyOne

private def layer (k : ℕ) : List ℕ :=
  (List.range 256).filter fun m => (List.range 8).countP m.testBit == k

/-- Bit zero indexes the least three-mask. Complement the retained
triples, then append each quartet of load below three exactly once. -/
def masks (omitted : ℕ) : Array ℕ :=
  let core := ((layer 3).zipIdx 0).filterMap fun (t, i) =>
    if omitted.testBit i then none else some (255 - t)
  let fours := (layer 4).filter fun q => (core.countP fun m => m &&& q == q) < 3
  (core ++ fours).toArray

private def witness (w : ℕ) (size : (masks w).size = 71) : BMat 8 71 :=
  fun i j => ((masks w)[j.val]'(by rw [size]; exact j.isLt)).testBit i.val

def witnessA := witness 16028701255369039 (by decide +kernel)
def witnessB := witness 24036431765438719 (by decide +kernel)

theorem profile (M : BMat 8 71) (h : M = witnessA ∨ M = witnessB) :
    (∀ j, colSize M j = if j.val < 33 then 5 else 4) ∧
    ∀ k : Fin 4, (quads.filter fun Q => common M Q = k.val).card =
      ![0, 2, 3, 65] k := by
  rcases h with rfl | rfl <;> decide +kernel

open private certify from AutoMath.ZarankiewiczK44SimpleSeventy

theorem checkedA :
    K44Free witnessA ∧ Function.Injective (col witnessA) ∧ ones witnessA = 317 := by
  apply certify
  decide +kernel

theorem checkedB :
    K44Free witnessB ∧ Function.Injective (col witnessB) ∧ ones witnessB = 317 := by
  apply certify
  decide +kernel

/-- Replacing the final quartet 240 with 15 overloads rows 0 through 3. -/
theorem overload (M : BMat 8 71) (h : M = witnessA ∨ M = witnessB) :
    (∀ i, M i 70 = (240 : ℕ).testBit i.val) ∧
    common (fun i j => if j = 70 then (15 : ℕ).testBit i.val else M i j) {0, 1, 2, 3} = 4 := by
  rcases h with rfl | rfl <;> decide +kernel

def rowWeight {n : ℕ} (M : BMat 8 n) (i : Fin 8) : ℕ :=
  (univ.filter fun j => M i j = true).card

/-- The column permutation reindexes a row sum. The row permutation
then transports the existence of a row of any specified weight. -/
theorem has_row_iff {n : ℕ} {M N : BMat 8 n}
    (σ : Equiv.Perm (Fin 8)) (τ : Equiv.Perm (Fin n))
    (h : ∀ i j, M i j = N (σ i) (τ j)) (k : ℕ) :
    (∃ i, rowWeight M i = k) ↔ ∃ i, rowWeight N i = k := by
  have weight (i : Fin 8) : rowWeight M i = rowWeight N (σ i) := by
    simp only [rowWeight, card_filter, h]
    exact Equiv.sum_comp τ (fun j => if N (σ i) j = true then (1 : ℕ) else 0)
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨σ i, (weight i).symm.trans hi⟩
  · rintro ⟨j, hj⟩
    obtain ⟨i, rfl⟩ := σ.surjective j
    exact ⟨i, (weight i).trans hj⟩

theorem separates :
    (∃ i, rowWeight witnessA i = 38) ∧ ¬ (∃ i, rowWeight witnessB i = 38) := by
  decide +kernel

theorem inequivalent :
    ¬ ∃ (σ : Equiv.Perm (Fin 8)) (τ : Equiv.Perm (Fin 71)),
      ∀ i j, witnessA i j = witnessB (σ i) (τ j) := by
  rintro ⟨σ, τ, h⟩
  exact separates.2 ((has_row_iff σ τ h 38).mp separates.1)

end SimpleSeventyOne

/-- The sharp bound for 71 pairwise distinct columns. -/
theorem simple_exact_71 :
    (∃ M : BMat 8 71, K44Free M ∧ Function.Injective (col M) ∧ ones M = 317) ∧
      ∀ M : BMat 8 71, K44Free M → Function.Injective (col M) → ones M ≤ 317 :=
  ⟨⟨_, SimpleSeventyOne.checkedA⟩, fun M => simple_upper_ge_69 M (by decide)⟩

/-- At least two orbits attain the simple maximum under row and column permutations. -/
theorem simple_inequivalent_71 :
    ∃ M N : BMat 8 71,
      (K44Free M ∧ Function.Injective (col M) ∧ ones M = 317) ∧
      (K44Free N ∧ Function.Injective (col N) ∧ ones N = 317) ∧
      ¬ ∃ (σ : Equiv.Perm (Fin 8)) (τ : Equiv.Perm (Fin 71)),
        ∀ i j, M i j = N (σ i) (τ j) :=
  ⟨_, _, SimpleSeventyOne.checkedA, SimpleSeventyOne.checkedB, SimpleSeventyOne.inequivalent⟩

end AutoMath.ZarankiewiczK44Eight
