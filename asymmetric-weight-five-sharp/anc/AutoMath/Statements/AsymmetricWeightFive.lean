import Mathlib

/-- Minimum systematic redundancy for Hamming weight at total asymmetric error budget five. -/
def AutoMath.Statements.AsymmetricWeightFive : Prop :=
  ∀ k r : ℕ, 4 ≤ k →
    ((∃ p : Finset (Fin k) → Finset (Fin r),
       ∀ x y : Finset (Fin k), x.card ≠ y.card →
         6 ≤ max ((x \ y).card + (p x \ p y).card)
                 ((y \ x).card + (p y \ p x).card)) ↔
      (if k ≤ 5 then 11 else 12) ≤ r)
