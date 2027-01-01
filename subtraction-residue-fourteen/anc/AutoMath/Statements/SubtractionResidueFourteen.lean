import Mathlib

/-- A proposed residue family for Zhao, Zhang and Shi, arXiv:2611.28065v2, §5.
Each sequence must attain both minima together. Every positive period from
any starting heap bounds the two respective minima, even on a later tail. -/
def AutoMath.Statements.SubtractionResidueFourteen : Prop :=
  ∀ t : ℕ, 1 ≤ t →
    let c := 15 * t + 14
    let p := c + 19
    let option := fun (g : ℕ → ℕ) (n x : ℕ) =>
      (4 ≤ n ∧ g (n - 4) = x) ∨ (5 ≤ n ∧ g (n - 5) = x) ∨
      (10 ≤ n ∧ g (n - 10) = x) ∨ (c ≤ n ∧ g (n - c) = x)
    let grundy := fun (g : ℕ → ℕ) =>
      ∀ n : ℕ, ¬ option g n (g n) ∧ ∀ x : ℕ, x < g n → option g n x
    let repeats := fun (f : ℕ → ℕ) (m q : ℕ) =>
      0 < q ∧ ∀ n : ℕ, m ≤ n → f (n + q) = f n
    let minima := fun (f : ℕ → ℕ) (a : ℕ) =>
      repeats f a p ∧ ∀ m q : ℕ, repeats f m q → p ≤ q ∧ a ≤ m
    (∃ g, grundy g) ∧
      ∀ g, grundy g →
        minima g ((t + 1) * p - 4) ∧
        minima (fun n => if g n = 0 then 1 else 0) (2 * c + 3)
