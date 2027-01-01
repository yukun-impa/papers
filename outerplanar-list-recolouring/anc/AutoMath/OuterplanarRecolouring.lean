import AutoMath.Statements.OuterplanarRecolouring
import AutoMath.OuterplanarBoundary
import AutoMath.OuterplanarSwapColours
import AutoMath.OuterplanarSwapDistance

/-!
# The recolouring diameter of an outerplanar graph

Choose the matching once, independently of all palettes and lists.
The list result is an upper bound. For ordinary colours the matching
swap argument of Cambie, Cames van Batenburg and Cranston (Observation 5
and Proposition 3(3)) supplies the reverse inequality.
-/

namespace AutoMath.OuterplanarRecolouring

open Finset

variable {n : ℕ}

/-- Fixed vertices occur in neither half. Each transposition has one
lower endpoint and one upper endpoint, exchanged by the involution. -/
theorem support_card_twice {M : Fin n → Fin n} (inv : Function.Involutive M) :
    (support M).card = 2 * (univ.filter fun v => v < M v).card := by
  let lo := univ.filter fun v => v < M v
  let hi := univ.filter fun v => M v < v
  have cover : support M = hi ∪ lo := by
    ext v
    simp only [support, hi, lo, mem_union, mem_filter, mem_univ, true_and]
    exact ne_iff_lt_or_gt
  have disj : Disjoint hi lo :=
    disjoint_left.mpr fun _ h l => (mem_filter.mp h).2.not_gt (mem_filter.mp l).2
  have same : hi.card = lo.card := by
    apply card_bij' (fun v _ => M v) (fun v _ => M v)
    · intro v hv
      exact mem_filter.mpr ⟨mem_univ _, by rw [inv v]; exact (mem_filter.mp hv).2⟩
    · intro v hv
      exact mem_filter.mpr ⟨mem_univ _, by rw [inv v]; exact (mem_filter.mp hv).2⟩
    · exact fun v _ => inv v
    · exact fun v _ => inv v
  rw [cover, card_union_of_disjoint disj, same, two_mul]

def IsMatchingMap (G : SimpleGraph (Fin n)) (M : Fin n → Fin n) : Prop :=
  Function.Involutive M ∧ ∀ v, M v ≠ v → G.Adj v (M v)

/-- The two matching clauses of the frozen statement. -/
def IsMaximumMatchingSize (G : SimpleGraph (Fin n)) (μ : ℕ) : Prop :=
  (∃ M, IsMatchingMap G M ∧ (support M).card = 2 * μ) ∧
    ∀ M, IsMatchingMap G M → (support M).card ≤ 2 * μ

theorem existsMaximumMatchingSize (G : SimpleGraph (Fin n)) :
    ∃ μ, IsMaximumMatchingSize G μ := by
  classical
  let pool := univ.filter (IsMatchingMap G)
  have nonempty : pool.Nonempty :=
    ⟨id, mem_filter.mpr ⟨mem_univ _, fun _ => rfl, fun _ h => (h rfl).elim⟩⟩
  obtain ⟨M, hit, best⟩ := exists_max_image pool (fun N => (support N).card) nonempty
  have hm : IsMatchingMap G M := (mem_filter.mp hit).2
  have size := support_card_twice hm.1
  refine ⟨_, ⟨M, hm, size⟩, fun N hn => ?_⟩
  exact (best N (mem_filter.mpr ⟨mem_univ _, hn⟩)).trans_eq size

/-- One maximum matching size works for every finite palette and every
list assignment with at least two more colours than neighbours. -/
theorem listBoundAtMaximum (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hc : Circular G) :
    ∃ μ, IsMaximumMatchingSize G μ ∧
      ∀ (k : ℕ) (L : Fin n → Finset (Fin k)), (∀ v, G.degree v + 2 ≤ (L v).card) →
      ∀ a b, Legal G L univ a → Legal G L univ b →
        ∃ m, m ≤ n + μ ∧ Route G L univ a b m := by
  obtain ⟨μ, hμ⟩ := existsMaximumMatchingSize G
  exact ⟨μ, hμ, outerplanarListBound n G hc μ (fun M inv adj => hμ.2 M ⟨inv, adj⟩)⟩

theorem solution : AutoMath.Statements.OuterplanarRecolouring := by
  intro n G inst order matching moved
  obtain ⟨μ, ⟨M, hm, size⟩, bound⟩ := existsMaximumMatchingSize G
  refine ⟨μ, ⟨M, hm, size⟩, bound, ?_⟩
  intro k hk proper walk
  refine ⟨ordinaryUpper n G order μ bound k hk, ?_⟩
  obtain ⟨a, b, ha, hb, diff, swap⟩ := swapColours order hm hk
  exact ordinaryLowerOfSwap hm size ha hb diff (fun v hv => (swap v hv).1)

end AutoMath.OuterplanarRecolouring
