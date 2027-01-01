import AutoMath.ZarankiewiczK44Leave

/-!
# Deleting and inserting one column in a simple eight-row matrix

Deleting a labelled column subtracts its size. If that size is at most
three, the deletion changes no quartet load, so the only obstruction to
reinsertion in a simple matrix is equality with a retained column.
-/

namespace AutoMath.ZarankiewiczK44Eight.SimpleRange

open Finset

variable {n : ℕ}

/-- Retain the other labels in order. -/
def eraseCol (M : BMat 8 (n + 1)) (k : Fin (n + 1)) : BMat 8 n :=
  fun i j => M i (k.succAbove j)

theorem ones_erase (M : BMat 8 (n + 1)) (k : Fin (n + 1)) :
    ones M = colSize M k + ones (eraseCol M k) := by
  rw [ones_eq_sum, Fin.sum_univ_succAbove _ k, ones_eq_sum]
  rfl

theorem erase_spec (M : BMat 8 (n + 1)) (k : Fin (n + 1))
    (hf : K44Free M) (hs : Function.Injective (col M)) :
    K44Free (eraseCol M k) ∧ Function.Injective (col (eraseCol M k)) := by
  refine ⟨(k44Free_iff _).mpr ?_, hs.comp Fin.succAbove_right_injective⟩
  intro Q hQ
  refine le_trans ?_ ((k44Free_iff _).mp hf Q hQ)
  refine card_le_card_of_injOn k.succAbove ?_ Fin.succAbove_right_injective.injOn
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩

theorem common_erase_small (M : BMat 8 (n + 1)) (k : Fin (n + 1))
    (small : colSize M k ≤ 3) (Q : Finset (Fin 8)) (hQ : Q ∈ quads) :
    common M Q = common (eraseCol M k) Q := by
  have miss : ¬ ∀ i ∈ Q, M i k = true := by
    intro h
    have sub : Q ⊆ col M k := fun i hi => mem_filter.mpr ⟨mem_univ _, h i hi⟩
    have le : Q.card ≤ colSize M k := card_le_card sub
    rw [(mem_powersetCard.mp hQ).2] at le
    omega
  rw [common, card_filter, Fin.sum_univ_succAbove _ k, ite_eq_right miss, zero_add,
    common, card_filter]
  rfl

/-- At any label, a small support can be inserted exactly when it is new. -/
theorem small_insert_iff (M : BMat 8 (n + 1)) (k : Fin (n + 1))
    (small : colSize M k ≤ 3) :
    (K44Free M ∧ Function.Injective (col M)) ↔
      K44Free (eraseCol M k) ∧ Function.Injective (col (eraseCol M k)) ∧
        ∀ j, col (eraseCol M k) j ≠ col M k := by
  constructor
  · rintro ⟨hf,hs⟩
    obtain ⟨ef,es⟩ := erase_spec M k hf hs
    exact ⟨ef,es,fun j h => k.succAbove_ne j (hs h)⟩
  rintro ⟨ef,es,fresh⟩
  refine ⟨(k44Free_iff _).mpr ?_, ?_⟩
  · intro Q hQ
    rw [common_erase_small M k small Q hQ]
    exact (k44Free_iff _).mp ef Q hQ
  · intro a b e
    by_cases ha : a = k
    · subst a
      by_contra h
      obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq (Ne.symm h)
      exact fresh j e.symm
    obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq ha
    by_cases hb : b = k
    · subst b
      exact (fresh i e).elim
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hb
    apply congrArg k.succAbove
    exact es e

/-- Keep all entries of M and use T for the last support. -/
def appendCol (M : BMat 8 n) (T : Finset (Fin 8)) : BMat 8 (n + 1) :=
  fun i => Fin.snoc (α := fun _ => Bool) (M i) (decide (i ∈ T))

theorem erase_append (M : BMat 8 n) (T : Finset (Fin 8)) :
    eraseCol (appendCol M T) (Fin.last n) = M := by
  funext i j
  simp [eraseCol, appendCol]

theorem col_append (M : BMat 8 n) (T : Finset (Fin 8)) :
    col (appendCol M T) (Fin.last n) = T := by
  ext i
  simp [col, appendCol]

theorem append_duplicate (M : BMat 8 n) (j : Fin n) :
    ¬ Function.Injective (col (appendCol M (col M j))) := by
  intro hs
  apply Fin.castSucc_ne_last j
  apply hs
  rw [col_append]
  simp [col, appendCol]

end AutoMath.ZarankiewiczK44Eight.SimpleRange
