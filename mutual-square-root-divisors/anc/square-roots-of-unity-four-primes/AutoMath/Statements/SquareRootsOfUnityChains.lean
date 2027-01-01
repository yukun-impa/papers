/-!
Square roots of unity and mutual divisibility chains (S. Cherukupally, arXiv:2603.17434v1,
Conjecture 3.4, 18 March 2026).

For an integer `n > 1`, let `A(n) = {a ∈ ℕ | 1 ≤ a < n, n ∣ a^2 - 1, a ∣ n^2 - 1}`.
Conjecture 3.4 asserts that `|A(n)| ≤ 3` for every `n > 1`, equivalently that no two distinct
Chebyshev-like chains `C_{k₁}` and `C_{k₂}` (`k₁ > k₂ ≥ 3`) share an integer.
Init-only (no Mathlib imports).
-/
def AutoMath.Statements.SquareRootsOfUnityChains : Prop :=
  ∀ n : Nat, 1 < n →
    ((List.range n).filter
      (fun a => 1 ≤ a && (a * a - 1) % n == 0 && (n * n - 1) % a == 0)).length ≤ 3
