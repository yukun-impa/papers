import AutoMath.SquareRootsOfUnityJacobi
import AutoMath.SquareRootsOfUnityEvenResidual
import AutoMath.SquareRootsOfUnityDescent

/-!
Index two in the chain formulation of Cherukupally, arXiv:2603.17434v1.
In the remaining class k = 4a-2 a collision gives a positive nontrivial solution
of a x² - (a-1) y⁴ = 1. We isolate a special case of a published result
about W, then discharge it by a separate integer descent.
-/
namespace AutoMath.SquareRootsOfUnityQuartic

open AutoMath.SquareRootsOfUnityEvenSquare AutoMath.SquareRootsOfUnityOddSquare
open AutoMath.SquareRootsOfUnityOddResidual AutoMath.SquareRootsOfUnityJacobi

/-- Multiplication by (√a + √(a-1))² in the basis √a, √(a-1).
Thus (X r k, W r k), starting at (1,1), corresponds to exponent 2r+1. -/
theorem odd_power_step (a k : Int) (hk : k = 4*a-2) (r : Nat) :
    X (r+1) k = (2*a-1)*X r k + 2*(a-1)*W r k ∧
    W (r+1) k = 2*a*X r k + (2*a-1)*W r k := by
  cases r with
  | zero => simp only [W, X]; grind
  | succ r =>
    rw [(X_eq r k).2, (W_eq r k).2, (X_eq r k).1, (W_eq r k).1, G_step, hk]
    constructor <;> grind

theorem odd_power_norm (a k : Int) (hk : k = 4*a-2) (r : Nat) :
    a * (X r k * X r k) - (a-1) * (W r k * W r k) = 1 := by
  induction r with
  | zero => simp [X, W]; omega
  | succ r ih =>
    obtain ⟨h, g⟩ := odd_power_step a k hk r
    rw [h, g]
    grind

/-- The square product forces a square on its W factor. The quartic alone
is only a necessary condition, since the other factor is X n k. -/
theorem collision_quartic (n : Nat) (k l a : Int) (hk : 3 ≤ k) (ha : k = 4*a-2)
    (hs : G (2*n+1) k + 1 = l*l) :
    ∃ y : Int, 1 < y ∧ W (n+1) k = y*y ∧ 1 < X (n+1) k ∧
      a * (X (n+1) k * X (n+1) k) - (a-1) * y^4 = 1 := by
  have sq : ∃ d : Int, W (n+1) k = d*d := by
    apply Classical.byContradiction
    intro h
    exact add_one_not_square_of_W n k hk (fun d hd => h ⟨d,hd⟩) l hs
  obtain ⟨d, hd⟩ := sq
  obtain ⟨y, hy, he⟩ : ∃ y : Int, 0 ≤ y ∧ W (n+1) k = y*y := by
    by_cases h : 0 ≤ d
    · exact ⟨d,h,hd⟩
    · exact ⟨-d,by omega,by rw [Int.neg_mul_neg, hd]⟩
  have hw : 1 < W (n+1) k := by
    rw [(W_eq n k).1]
    have := (pos k hk n).1
    omega
  have hx : 1 < X (n+1) k := by
    rw [(X_eq n k).1]
    cases n with
    | zero => change 1 < k - 1; omega
    | succ n =>
      rw [G_step]
      have h := (pos k hk n).1
      have := Int.mul_le_mul_of_nonneg_right hk (show 0 ≤ G (n+1) k by omega)
      have : 2 ≤ G (n+1) k := by
        cases n with
        | zero => exact Int.le_trans (by decide) hk
        | succ n =>
          rw [G_step]
          have := (pos k hk n).1
          have := Int.mul_le_mul_of_nonneg_right hk (show 0 ≤ G (n+1) k by omega)
          omega
      omega
  refine ⟨y, ?_, he, hx, ?_⟩
  · by_cases h : y ≤ 1
    · have := Int.mul_self_le_mul_self hy h
      omega
    · omega
  · have h := odd_power_norm a k ha (n+1)
    rw [he] at h
    grind

/-- Even-parameter, even-subscript specialization of N. Tzanakis and P. Voutier, "Near-squares in binary
recurrence sequences", arXiv:2106.04523v4, §6.2, Lemma 6.7, pp. 18–19.
Their parameter a is k here, b₁ = 1, and their w_r(a) is W r k by (1.2)
and the preceding definitions. We need only k ≥ 6 and even r > 1. -/
def TzanakisVoutierEven : Prop :=
  ∀ k : Int, 6 ≤ k → k % 2 = 0 → ∀ r : Nat, 1 < r → r % 2 = 0 → ∀ y : Int, W r k ≠ y*y

/-- Conditional exclusion for every chain index i > 2 against index two. -/
theorem chain_index_two_of_tv (tv : TzanakisVoutierEven) (i : Nat) (hi : 2 < i)
    (k l : Int) (hk : 3 ≤ k) : G i k ≠ G 2 l := by
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · rw [show i = 2 * (i/2) by omega]
    exact AutoMath.SquareRootsOfUnityEvenResidual.chain_index_ne_index_two _ (by omega) k l hk
  obtain ⟨n, hn, rfl⟩ : ∃ n : Nat, 1 ≤ n ∧ i = 2*n+1 := ⟨i/2, by omega, by omega⟩
  intro e
  obtain ⟨h2, h46, h3, _⟩ := chain_remaining n hn k l hk e
  have hs : G (2*n+1) k + 1 = l*l := by rw [e]; simp only [G]; omega
  obtain ⟨y, _, hy, _⟩ := collision_quartic n k l ((k+2)/4) hk (by omega) hs
  exact tv k (by omega) (by omega) (n+1) (by omega) (by omega) y hy

/-- The particular instance of Lemma 6.7 used above, proved independently. -/
theorem tv_even : TzanakisVoutierEven := by
  intro k hk he r hr h y
  have hw := AutoMath.SquareRootsOfUnityDescent.W_even_nonsquare k hk he (r/2) (by omega) y
  rwa [show 2*(r/2) = r by omega] at hw

/-- No term at index i > 2 meets the second term of another chain.
This settles the j = 2 case, leaving collisions with both indices ≥ 3. -/
theorem chain_index_two (i : Nat) (hi : 2 < i) (k l : Int) (hk : 3 ≤ k) :
    G i k ≠ G 2 l :=
  chain_index_two_of_tv tv_even i hi k l hk

end AutoMath.SquareRootsOfUnityQuartic
