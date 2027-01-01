import Mathlib

/-- Outerplanar case of Cames van Batenburg, arXiv:2611.17022v1, §8, fifth bullet.
A circular order with no alternating edge endpoints witnesses outerplanarity.
A matching swaps its paired vertices and fixes the others. The two distance
bounds together require connectivity and diameter exactly n + μ. -/
def AutoMath.Statements.OuterplanarRecolouring : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∃ p : Equiv.Perm (Fin n), ∀ a b c d : Fin n, a < b → b < c → c < d →
      G.Adj (p a) (p c) → ¬ G.Adj (p b) (p d)) →
    let matching := fun M : Fin n → Fin n =>
      Function.Involutive M ∧ ∀ v, M v ≠ v → G.Adj v (M v)
    let moved := fun M : Fin n → Fin n => (Finset.univ.filter fun v => M v ≠ v).card
    ∃ μ : ℕ, (∃ M, matching M ∧ moved M = 2 * μ) ∧
      (∀ M, matching M → moved M ≤ 2 * μ) ∧
      ∀ k : ℕ, G.maxDegree + 2 ≤ k →
        let proper := fun f : Fin n → Fin k => ∀ u v, G.Adj u v → f u ≠ f v
        let walk := fun (a b : Fin n → Fin k) (m : ℕ) =>
          ∃ f : Fin (m + 1) → Fin n → Fin k,
            f 0 = a ∧ f (Fin.last m) = b ∧ (∀ i, proper (f i)) ∧
            ∀ i : Fin m, ∃! v, f i.castSucc v ≠ f i.succ v
        (∀ a b, proper a → proper b → ∃ m, m ≤ n + μ ∧ walk a b m) ∧
        (∃ a b, proper a ∧ proper b ∧ ∀ m, walk a b m → n + μ ≤ m)
