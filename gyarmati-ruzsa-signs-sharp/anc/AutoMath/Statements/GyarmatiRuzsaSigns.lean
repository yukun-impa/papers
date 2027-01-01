import Mathlib

/-- Sharp largest-root cutoff for progressions of three squares with equal
completely multiplicative signs on their positive roots. False represents +1. -/
def AutoMath.Statements.GyarmatiRuzsaSigns : Prop :=
  let sign : (ℕ → Bool) → Prop := fun f =>
    f 1 = false ∧
    ∀ a b : ℕ, 0 < a → 0 < b → f (a * b) = Bool.xor (f a) (f b)
  let hit : (ℕ → Bool) → ℕ → Prop := fun f N =>
    ∃ x z y : ℕ, 1 ≤ x ∧ x < z ∧ z < y ∧ y ≤ N ∧
      x ^ 2 + y ^ 2 = 2 * z ^ 2 ∧ f x = f z ∧ f z = f y
  (∀ f : ℕ → Bool, sign f → hit f 2369) ∧
    (∃ f : ℕ → Bool, sign f ∧ ¬ hit f 2368)
