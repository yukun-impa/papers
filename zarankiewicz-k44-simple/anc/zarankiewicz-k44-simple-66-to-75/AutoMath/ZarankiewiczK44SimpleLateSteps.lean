import AutoMath.ZarankiewiczK44SimpleStep
import AutoMath.ZarankiewiczK44TwoHoleBridge
import AutoMath.ZarankiewiczK44SimpleSeventyFive

/-!
# Small columns in eight-row simple maxima at widths 68 through 75

Only three steps gain three ones. Each immediately follows a gain of four,
so the preceding optimum has no small columns. Every triple can be inserted
there, whereas every quartet absent as a column already has load three.
-/

namespace AutoMath.ZarankiewiczK44Eight

open Finset

variable {n : ℕ}

/-- The distinct-column maximum on 66..75, including the step into 67. -/
def simpleLateValue (n : ℕ) : ℕ :=
  4 * n + if n ≤ 67 then 34 else if n ≤ 71 then 33 else if n ≤ 74 then 32 else 31

/-- Attainment and a universal upper bound with the same value. -/
theorem simple_exact_66_75 (n : ℕ) (lo : 66 ≤ n) (hi : n ≤ 75) :
    (∃ M : BMat 8 n, K44Free M ∧ Function.Injective (col M) ∧ ones M = simpleLateValue n) ∧
      ∀ M : BMat 8 n, K44Free M → Function.Injective (col M) → ones M ≤ simpleLateValue n := by
  by_cases h : n ≤ 67
  · rw [simpleLateValue, ite_eq_left h]
    exact simple_exact_66_67 n lo h
  have hn : 68 ≤ n := by omega
  interval_cases n
  · exact simple_exact_68
  · exact simple_exact_69
  · exact simple_exact_70
  · exact simple_exact_71
  · exact simple_exact_72
  · exact simple_exact_73
  · exact simple_exact_74
  · exact simple_exact_75

namespace SimpleLateSteps

open SimpleRange

/-- Definitionally the same as IsSimpleMaximum in SimpleRange, keeping
the earlier interval's proof out of this module's dependencies. -/
def Optimal (M : BMat 8 n) : Prop :=
  K44Free M ∧ Function.Injective (col M) ∧
    ∀ N : BMat 8 n, K44Free N → Function.Injective (col N) → ones N ≤ ones M

theorem optimal_iff (M : BMat 8 n) (lo : 66 ≤ n) (hi : n ≤ 75) :
    Optimal M ↔ K44Free M ∧ Function.Injective (col M) ∧ ones M = simpleLateValue n := by
  obtain ⟨⟨A,ha,sa,wa⟩,ub⟩ := simple_exact_66_75 n lo hi
  constructor
  · rintro ⟨hf,hs,best⟩
    exact ⟨hf,hs,le_antisymm (ub M hf hs) (wa ▸ best A ha sa)⟩
  · rintro ⟨hf,hs,hw⟩
    exact ⟨hf,hs,fun N f s => (ub N f s).trans_eq hw.symm⟩

private theorem step (n : ℕ) :
    simpleLateValue (n + 1) = simpleLateValue n +
      if n + 1 = 68 ∨ n + 1 = 72 ∨ n + 1 = 75 then 3 else 4 := by
  unfold simpleLateValue
  split_ifs <;> omega

/-- Include 67 so the first predecessor is covered by the same argument. -/
theorem delete_small (M : BMat 8 (n + 1)) (lo : 66 ≤ n) (hi : n + 1 ≤ 75)
    (best : Optimal M) (k : Fin (n + 1)) (small : colSize M k ≤ 3) :
    (n + 1 = 68 ∨ n + 1 = 72 ∨ n + 1 = 75) ∧
      colSize M k = 3 ∧ Optimal (eraseCol M k) := by
  obtain ⟨hf,hs,hw⟩ := (optimal_iff M (by omega) hi).mp best
  obtain ⟨ef,es⟩ := erase_spec M k hf hs
  have ub := (simple_exact_66_75 n lo (by omega)).2 _ ef es
  rw [ones_erase M k, step] at hw
  split_ifs at hw with h
  · exact ⟨h,by omega,(optimal_iff _ lo (by omega)).mpr ⟨ef,es,by omega⟩⟩
  · omega

theorem predecessor_min (M : BMat 8 n) (h : n + 1 = 68 ∨ n + 1 = 72 ∨ n + 1 = 75)
    (best : Optimal M) (j : Fin n) : 4 ≤ colSize M j := by
  cases n with
  | zero => omega
  | succ n =>
    by_contra! small
    have := (delete_small M (by omega) (by omega) best j (by omega)).1
    omega

/-- A criterion at a specified label. The reverse direction needs no
freeness, injectivity or freshness premise on the full matrix. -/
theorem small_maximum_iff (M : BMat 8 (n + 1)) (lo : 67 ≤ n) (hi : n + 1 ≤ 75)
    (k : Fin (n + 1)) :
    Optimal M ∧ colSize M k ≤ 3 ↔
      (n + 1 = 68 ∨ n + 1 = 72 ∨ n + 1 = 75) ∧
        colSize M k = 3 ∧ Optimal (eraseCol M k) := by
  refine ⟨fun h => delete_small M (by omega) hi h.1 k h.2, ?_⟩
  rintro ⟨h,hk,best⟩
  have fresh (j : Fin n) : col (eraseCol M k) j ≠ col M k := by
    intro e
    have ge := predecessor_min _ h best j
    have eq : colSize (eraseCol M k) j = colSize M k := congrArg card e
    omega
  obtain ⟨hf,hs⟩ := (small_insert_iff M k hk.le).mpr ⟨best.1,best.2.1,fresh⟩
  have w := ((optimal_iff _ (by omega) (by omega)).mp best).2.2
  refine ⟨(optimal_iff M (by omega) hi).mpr ⟨hf,hs,?_⟩,hk.le⟩
  rw [ones_erase M k, hk, w, step, ite_eq_left h, Nat.add_comm]

theorem small_unique (M : BMat 8 (n + 1)) (lo : 67 ≤ n) (hi : n + 1 ≤ 75)
    (best : Optimal M) {k j : Fin (n + 1)} (hk : colSize M k ≤ 3)
    (hj : colSize M j ≤ 3) : j = k := by
  obtain ⟨h,_,prev⟩ := (small_maximum_iff M lo hi k).mp ⟨best,hk⟩
  by_contra ne
  obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq ne
  exact (by decide : ¬ (4 : ℕ) ≤ 3) ((predecessor_min _ h prev i).trans hj)

/-- Any prescribed triple at any position, retaining the old labels in order. -/
theorem insert_triple (M : BMat 8 n) (h : n + 1 = 68 ∨ n + 1 = 72 ∨ n + 1 = 75)
    (best : Optimal M) (T : Finset (Fin 8)) (ht : T.card = 3) (k : Fin (n + 1)) :
    ∃ N : BMat 8 (n + 1), Optimal N ∧ col N k = T ∧ eraseCol N k = M := by
  let N : BMat 8 (n + 1) := fun i =>
    Fin.insertNth (α := fun _ => Bool) k (decide (i ∈ T)) (M i)
  have hc : col N k = T := by ext i; simp [col, N]
  have he : eraseCol N k = M := by funext i j; simp [eraseCol, N]
  have hk : colSize N k = 3 := (congrArg card hc).trans ht
  refine ⟨N, ?_, hc, he⟩
  exact ((small_maximum_iff N (by omega) (by omega) k).mpr ⟨h,hk,he.symm ▸ best⟩).1

/-- A repeated small column leaves all quartet loads legal but destroys simplicity. -/
theorem duplicate_small (M : BMat 8 n) (hf : K44Free M) (j : Fin n) (hj : colSize M j ≤ 3) :
    K44Free (appendCol M (col M j)) ∧
      ¬ Function.Injective (col (appendCol M (col M j))) := by
  have small : colSize (appendCol M (col M j)) (Fin.last n) ≤ 3 := by
    change (col _ _).card ≤ 3
    rw [col_append]
    exact hj
  refine ⟨(k44Free_iff _).mpr ?_, append_duplicate M j⟩
  intro Q hQ
  rw [common_erase_small _ _ small Q hQ, erase_append]
  exact (k44Free_iff _).mp hf Q hQ

private theorem append_quartet (M : BMat 8 n) (hf : K44Free M)
    (hs : Function.Injective (col M)) (Q : Finset (Fin 8)) (hq : Q.card = 4)
    (absent : Q ∉ Set.range (col M)) (spare : common M Q < 3) :
    K44Free (appendCol M Q) ∧ Function.Injective (col (appendCol M Q)) ∧
      ones (appendCol M Q) = 4 + ones M := by
  have cols : col (appendCol M Q) = Fin.snoc (α := fun _ => Finset (Fin 8)) (col M) Q := by
    funext j
    cases j using Fin.lastCases with
    | last => rw [col_append, Fin.snoc_last]
    | cast j => simp [col, appendCol]
  refine ⟨(k44Free_iff _).mpr ?_, cols.symm ▸ Fin.snoc_injective_of_injective hs absent, ?_⟩
  · intro R hR
    rw [common, card_filter, Fin.sum_univ_castSucc]
    simp only [appendCol, Fin.snoc_castSucc, Fin.snoc_last, decide_eq_true_eq, ← card_filter]
    change common M R + (if ∀ i ∈ R, i ∈ Q then 1 else 0) ≤ 3
    split_ifs with sub
    · have eq : R = Q := eq_of_subset_of_card_le (fun _ hi => sub _ hi)
        (by rw [hq, (mem_powersetCard.mp hR).2])
      subst R
      omega
    · simpa using (k44Free_iff _).mp hf R hR
  · rw [ones_erase _ (Fin.last n), erase_append]
    change (col _ _).card + ones M = _
    rw [col_append, hq]

/-- An absent quartet with spare capacity would gain four at a step
where the maximum increases by only three. -/
theorem absent_quartet_saturated (M : BMat 8 n) (h : n + 1 = 68 ∨ n + 1 = 72 ∨ n + 1 = 75)
    (best : Optimal M) (Q : Finset (Fin 8)) (hq : Q.card = 4)
    (absent : Q ∉ Set.range (col M)) : common M Q = 3 := by
  have cap := (k44Free_iff _).mp best.1 Q (mem_powersetCard.mpr ⟨subset_univ _,hq⟩)
  by_contra ne
  obtain ⟨hf,hs,hw⟩ := append_quartet M best.1 best.2.1 Q hq absent (by omega)
  have ub := (simple_exact_66_75 (n + 1) (by omega) (by omega)).2 _ hf hs
  have w := ((optimal_iff M (by omega) (by omega)).mp best).2.2
  rw [hw, w, step, ite_eq_left h] at ub
  omega

end SimpleLateSteps

open SimpleLateSteps in
/-- Exactly three widths in 68..75 admit a simple optimum with a small column. -/
theorem simple_late_small_iff (n : ℕ) (lo : 68 ≤ n) (hi : n ≤ 75) :
    (∃ M : BMat 8 n, Optimal M ∧ ∃ k, colSize M k ≤ 3) ↔ n = 68 ∨ n = 72 ∨ n = 75 := by
  cases n with
  | zero => omega
  | succ n =>
    constructor
    · rintro ⟨M,best,k,small⟩
      exact ((small_maximum_iff M (by omega) hi k).mp ⟨best,small⟩).1
    · intro h
      obtain ⟨⟨A,ha⟩,_⟩ := simple_exact_66_75 n (by omega) (by omega)
      have best := (optimal_iff A (by omega) (by omega)).mpr ha
      obtain ⟨M,hm,hc,_⟩ := insert_triple A h best {0,1,2} (by decide) (Fin.last n)
      refine ⟨M,hm,Fin.last n,?_⟩
      change (col M (Fin.last n)).card ≤ 3
      rw [hc]
      decide

end AutoMath.ZarankiewiczK44Eight
