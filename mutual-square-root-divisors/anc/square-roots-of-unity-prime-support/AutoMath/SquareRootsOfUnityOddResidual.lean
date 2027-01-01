import AutoMath.SquareRootsOfUnityOddSquare

/-!
Residual classes of the odd index pairs `(2n+1, 2)` for the chains
`G_0 = 1, G_1 = x, G_{i+1} = x G_i - G_{i-1}` (S. Cherukupally, arXiv:2603.17434).

`AutoMath.SquareRootsOfUnityOddSquare` reduces `G_{2n+1}(k) + 1 = l^2` to `W_{n+1}(k)` being a
square (`W` = Chebyshev polynomials of the fourth kind) and rules this out on the class `Cls`.
Here the two remaining odd classes are reduced (Cohn's method) to two explicit
Jacobi-symbol facts, stated as the hypotheses `JacC` and `JacB`:

* `x ≡ 3 mod 4`, `r ≡ 1 mod 4`, `r ≥ 5`: writing `r = 1 + 2N(2t+1)` with `N = 2^(i+1)`,
  `V_N ∣ W_r + (x+1)`, `V_N ≡ 7 mod 8` and `x + 1 ∣ V_N + 1`.  `JacC` says that then
  `V_N ∤ d^2 + (x+1)` (true since `J(-c | M) = -1` when `M ≡ 7 mod 8`, `c ∣ M + 1`).
* `x ≡ 1 mod 4`, `r ≡ 2 mod 4`: `r = 2` directly (`x^2 < x^2+x-1 < (x+1)^2`); for `r ≥ 6`,
  `r = 2 + 2N(2t+1)`, `V_N ∣ W_r + (x^2+x-1)` and `V_N ≡ x` or `-(x+1)` modulo `x^2+x-1`.
  `JacB` says that then `V_N ∤ d^2 + (x^2+x-1)`.

Both hypotheses follow from quadratic reciprocity for the Jacobi symbol (not available
Init-only); everything else here is proved.  Unconditionally, `G_3(k) + 1` is never a square,
and for even `k` (`odd_index_add_one_not_square_even`) `G_{2n+1}(k) + 1` is not a square when
`k ≡ 0 mod 4` with `n ≡ 1, 2 mod 4` or `n ≡ 3 mod 8`, and when `k ≡ 2 mod 4` with `n ≢ 3 mod 4`.
Init-only (no Mathlib).
-/
namespace AutoMath.SquareRootsOfUnityOddResidual
open AutoMath.SquareRootsOfUnityEvenSquare AutoMath.SquareRootsOfUnityOddSquare

/-- Jacobi input for class (c): if `M ≡ 7 mod 8` and `c ∣ M + 1` then `-c` is not a square
mod `M` (`J(-c | M) = -1` by reciprocity). -/
def JacC : Prop :=
  ∀ M c d : Int, 0 < M → M % 8 = 7 → 0 < c → c ∣ M + 1 → ¬ M ∣ d * d + c

/-- Jacobi input for class (b): `m = x^2+x-1`, `x ≡ 1 mod 4`, `M ≡ 7 mod 8`, `M ≡ x` or
`M ≡ -(x+1)` mod `m`; then `-m` is not a square mod `M` (`J(-m | M) = -1`). -/
def JacB : Prop :=
  ∀ M x d : Int, 0 < M → M % 8 = 7 → 3 ≤ x → x % 4 = 1 →
    (x * x + x - 1 ∣ M - x ∨ x * x + x - 1 ∣ M + (x + 1)) → ¬ M ∣ d * d + (x * x + x - 1)

/-! ### Residues of `V_{2^(i+1)}` -/

theorem V_pow_succ (x : Int) (i : Nat) :
    V (2 * 2 ^ (i + 1)) x = V (2 * 2 ^ i) x * V (2 * 2 ^ i) x - 2 := by
  rw [show 2 * 2 ^ (i + 1) = 2 * (2 * 2 ^ i) by rw [Nat.pow_succ]; omega]
  exact (V_double _ x).1

theorem V_pow_mod_x1 (x : Int) (i : Nat) : (x + 1) ∣ V (2 * 2 ^ i) x + 1 := by
  induction i with
  | zero => exact ⟨x - 1, by show x * x - 2 + 1 = (x + 1) * (x - 1); grind⟩
  | succ i ih =>
    obtain ⟨q, hq⟩ := ih
    rw [V_pow_succ]
    generalize V (2 * 2 ^ i) x = v at *
    have hv : v = (x + 1) * q - 1 := by omega
    subst hv
    exact ⟨q * ((x + 1) * q - 2), by grind⟩

theorem V_pow_mod_m (x : Int) (i : Nat) :
    (x * x + x - 1) ∣ V (2 * 2 ^ i) x + (x + 1) ∨ (x * x + x - 1) ∣ V (2 * 2 ^ i) x - x := by
  induction i with
  | zero => exact Or.inl ⟨1, by show x * x - 2 + (x + 1) = (x * x + x - 1) * 1; grind⟩
  | succ i ih =>
    rw [V_pow_succ]
    generalize V (2 * 2 ^ i) x = v at *
    rcases ih with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hv : v = (x * x + x - 1) * q - (x + 1) := by omega
      subst hv
      exact Or.inr ⟨(x * x + x - 1) * q * q - 2 * (x + 1) * q + 1, by grind⟩
    · have hv : v = (x * x + x - 1) * q + x := by omega
      subst hv
      exact Or.inl ⟨(x * x + x - 1) * q * q + 2 * x * q + 1, by grind⟩

/-! ### `W_r` is not a square in the residual odd classes (given the Jacobi inputs) -/

theorem W_ne_sq_c (hJ : JacC) (x : Int) (hx : 3 ≤ x) (h3 : x % 4 = 3) (i t : Nat) (d : Int) :
    W (1 + 2 * (2 * 2 ^ i) + 4 * (2 * 2 ^ i) * t) x ≠ d * d := by
  intro hd
  have hp := (pos x hx (2 * 2 ^ i)).2.1
  have h7 := (V_two_pow x (by omega) i).1
  have hq := V_pow_mod_x1 x i
  generalize hN : 2 * 2 ^ i = N at *
  obtain ⟨c1, hc1⟩ := W_period N x (1 + 2 * N) t
  have hs := (W_shift N x 1).1
  have hW1 : W 1 x = x + 1 := rfl
  refine hJ (V N x) (x + 1) d (by omega) h7 (by omega) hq ⟨c1 + W (1 + N) x, ?_⟩
  rw [← hd]; grind

theorem W_ne_sq_b (hJ : JacB) (x : Int) (hx : 3 ≤ x) (h1 : x % 4 = 1) (i t : Nat) (d : Int) :
    W (2 + 2 * (2 * 2 ^ i) + 4 * (2 * 2 ^ i) * t) x ≠ d * d := by
  intro hd
  have hp := (pos x hx (2 * 2 ^ i)).2.1
  have h7 := (V_two_pow x (by omega) i).1
  have hV := V_pow_mod_m x i
  generalize hN : 2 * 2 ^ i = N at *
  obtain ⟨c1, hc1⟩ := W_period N x (2 + 2 * N) t
  have hs := (W_shift N x 2).1
  have hW2 : W 2 x = x * (x + 1) - 1 := rfl
  refine hJ (V N x) x d (by omega) h7 hx h1 hV.symm ⟨c1 + W (2 + N) x, ?_⟩
  rw [← hd]; grind

theorem W_two_ne_sq (x : Int) (hx : 3 ≤ x) (d : Int) : W 2 x ≠ d * d := by
  intro hd
  have e : d * d = x * x + x - 1 := by
    rw [← hd]; show x * (x + 1) - 1 = x * x + x - 1; grind
  have f : (x + 1) * (x + 1) = x * x + 2 * x + 1 := by grind
  exact no_square_between x d (by omega) (by omega) (by omega)

theorem two_pow_split (i t : Nat) :
    2 ^ (i + 2) * (2 * t + 1) = 2 * (2 * 2 ^ i) + 4 * (2 * 2 ^ i) * t := by
  rw [Nat.pow_succ, Nat.pow_succ]
  generalize 2 ^ i = P
  induction t with
  | zero => omega
  | succ t ih =>
    rw [show 2 * (t + 1) + 1 = 2 * t + 1 + 2 by omega]
    simp only [Nat.mul_add, Nat.mul_one] at ih ⊢
    omega

/-- Given the two Jacobi inputs: for odd `x ≥ 3` and `r ≥ 2`, `W_r(x)` is not a square. -/
theorem W_not_square_odd (hC : JacC) (hB : JacB) (r : Nat) (hr : 2 ≤ r) (x : Int) (hx : 3 ≤ x)
    (ho : x % 2 = 1) (d : Int) : W r x ≠ d * d := by
  by_cases hc : Cls r x
  · exact W_not_square r (by omega) x hx hc d
  unfold Cls at hc
  rcases (by omega : (x % 4 = 1 ∧ r % 4 = 2) ∨ (x % 4 = 3 ∧ r % 4 = 1)) with ⟨h1, h2⟩ | ⟨h3, h2⟩
  · rcases (by omega : r = 2 ∨ 6 ≤ r) with e | e
    · subst e; exact W_two_ne_sq x hx d
    obtain ⟨j, t, hj⟩ := two_adic (r - 2) (by omega)
    match j, hj with
    | 0, hj => rw [Nat.pow_zero, Nat.one_mul] at hj; omega
    | 1, hj => rw [Nat.pow_one] at hj; omega
    | i + 2, hj =>
      have e2 := two_pow_split i t
      have : r = 2 + 2 * (2 * 2 ^ i) + 4 * (2 * 2 ^ i) * t := by omega
      rw [this]; exact W_ne_sq_b hB x hx h1 i t d
  · obtain ⟨j, t, hj⟩ := two_adic (r - 1) (by omega)
    match j, hj with
    | 0, hj => rw [Nat.pow_zero, Nat.one_mul] at hj; omega
    | 1, hj => rw [Nat.pow_one] at hj; omega
    | i + 2, hj =>
      have e2 := two_pow_split i t
      have : r = 1 + 2 * (2 * 2 ^ i) + 4 * (2 * 2 ^ i) * t := by omega
      rw [this]; exact W_ne_sq_c hC x hx h3 i t d

/-! ### Main statements -/

/-- If `W_{n+1}(k)` is not a square then neither is `G_{2n+1}(k) + 1` (coprime factors). -/
theorem add_one_not_square_of_W (n : Nat) (k : Int) (hk : 3 ≤ k)
    (hW : ∀ d : Int, W (n + 1) k ≠ d * d) (l : Int) : G (2 * n + 1) k + 1 ≠ l * l := by
  intro hl
  rw [odd_factor n k] at hl
  have hWp := W_pos k hk n
  obtain ⟨_, ⟨t, ht⟩⟩ := W_mod_x k n
  have i := WX_invariant n k
  have hl' : X n k * W (n + 1) k = l * l := by rw [← hl]; grind
  have sq : ∃ d : Int, W (n + 1) k = d * d := by
    rcases ht with ht | ht
    · exact bezout_factor_sq (X n k) (W (n + 1) k) l (-(t * W (n + 2) k))
        (1 + t * X (n + 1) k) hWp (by grind) hl'
    · exact bezout_factor_sq (X n k) (W (n + 1) k) l (t * W (n + 2) k)
        (-(1 + t * X (n + 1) k)) hWp (by grind) hl'
  obtain ⟨d, hd⟩ := sq
  exact hW d hd

/-- Given `JacC` and `JacB`: for every odd `k ≥ 3` and `n ≥ 1`, `G_{2n+1}(k) + 1` is not a
perfect square. -/
theorem odd_index_add_one_not_square_odd (hC : JacC) (hB : JacB) (n : Nat) (hn : 1 ≤ n)
    (k : Int) (hk : 3 ≤ k) (ho : k % 2 = 1) (l : Int) : G (2 * n + 1) k + 1 ≠ l * l :=
  add_one_not_square_of_W n k hk (W_not_square_odd hC hB (n + 1) (by omega) k hk ho) l

/-- Given `JacC` and `JacB`: the index pairs `(2n+1, 2)` for odd `k`, `G_{2n+1}(k) ≠ G_2(l)`. -/
theorem chain_odd_index_ne_index_two_odd (hC : JacC) (hB : JacB) (n : Nat) (hn : 1 ≤ n)
    (k l : Int) (hk : 3 ≤ k) (ho : k % 2 = 1) : G (2 * n + 1) k ≠ G 2 l := by
  intro e
  refine odd_index_add_one_not_square_odd hC hB n hn k hk ho l ?_
  rw [e]; simp only [G]; omega

/-- Unconditional: `G_3(k) + 1 = W_2(k) X_1(k)` is never a square (`r = 2`, every `k ≥ 3`). -/
theorem G_three_add_one_not_square (k : Int) (hk : 3 ≤ k) (l : Int) : G 3 k + 1 ≠ l * l :=
  add_one_not_square_of_W 1 k hk (W_two_ne_sq k hk) l

theorem chain_three_ne_index_two (k l : Int) (hk : 3 ≤ k) : G 3 k ≠ G 2 l := by
  intro e
  refine G_three_add_one_not_square k hk l ?_
  rw [e]; simp only [G]; omega

/-! ### Partial results for even `x` (case (a)), by `-1` and mod-4 obstructions -/

theorem W_period4_x0 (x : Int) (h : x % 4 = 0) (a t : Nat) : 4 ∣ W (a + 4 * t) x - W a x := by
  obtain ⟨y, hy⟩ : ∃ y, x = 4 * y := ⟨x / 4, by omega⟩
  have two : ∀ n, 4 ∣ W (n + 2) x + W n x := fun n =>
    ⟨y * W (n + 1) x, by rw [W_step, hy]; grind⟩
  induction t with
  | zero => exact ⟨0, by simp⟩
  | succ t ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨c1, h1⟩ := two (a + 4 * t)
    obtain ⟨c2, h2⟩ := two (a + 4 * t + 2)
    rw [show a + 4 * t + 2 + 2 = a + 4 * (t + 1) by omega] at h2
    exact ⟨c + c2 - c1, by grind⟩

theorem W_mod4_x2 (x : Int) (h : x % 4 = 2) (t : Nat) :
    W (2 * t) x % 4 = 1 ∧ W (2 * t + 1) x % 4 = 3 := by
  obtain ⟨y, hy⟩ : ∃ y, x = 4 * y + 2 := ⟨x / 4, by omega⟩
  induction t with
  | zero => refine ⟨rfl, ?_⟩; show (x + 1) % 4 = 3; omega
  | succ t ih =>
    obtain ⟨h0, h1⟩ := ih
    have e2 : W (2 * (t + 1)) x = x * W (2 * t + 1) x - W (2 * t) x := by
      rw [show 2 * (t + 1) = 2 * t + 2 by omega]; rfl
    have e3 : W (2 * (t + 1) + 1) x = x * W (2 * (t + 1)) x - W (2 * t + 1) x := by
      rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 2 by omega,
        show 2 * (t + 1) = 2 * t + 1 + 1 by omega]; rfl
    have m1 : x * W (2 * t + 1) x = 4 * (y * W (2 * t + 1) x) + 2 * W (2 * t + 1) x := by
      rw [hy]; grind
    have m2 : x * W (2 * (t + 1)) x = 4 * (y * W (2 * (t + 1)) x) + 2 * W (2 * (t + 1)) x := by
      rw [hy]; grind
    have k2 : W (2 * (t + 1)) x % 4 = 1 := by rw [e2]; omega
    exact ⟨k2, by rw [e3]; omega⟩

theorem W_not_square_even (r : Nat) (hr : 1 ≤ r) (x : Int) (hx : 3 ≤ x)
    (hc : (x % 4 = 0 ∧ (r % 4 = 2 ∨ r % 4 = 3 ∨ r % 8 = 4)) ∨ (x % 4 = 2 ∧ r % 4 ≠ 0)) (d : Int) :
    W r x ≠ d * d := by
  intro hd
  have sq := sq_mod d
  rcases hc with ⟨h0, h2 | h3 | h4⟩ | ⟨h2, hr4⟩
  · obtain ⟨c, hc⟩ := W_period4_x0 x h0 2 (r / 4)
    rw [show 2 + 4 * (r / 4) = r by omega] at hc
    have e : W 2 x = x * (x + 1) - 1 := rfl
    have m : x * (x + 1) = 4 * ((x / 4) * (x + 1)) := by
      rw [show x * (x + 1) = (4 * (x / 4)) * (x + 1) by rw [show 4 * (x / 4) = x by omega]]
      grind
    omega
  · obtain ⟨c, hc⟩ := W_period4_x0 x h0 3 (r / 4)
    rw [show 3 + 4 * (r / 4) = r by omega] at hc
    have e : W 3 x = x * W 2 x - W 1 x := rfl
    have m : x * W 2 x = 4 * ((x / 4) * W 2 x) := by
      rw [show x * W 2 x = (4 * (x / 4)) * W 2 x by rw [show 4 * (x / 4) = x by omega]]
      grind
    have e1 : W 1 x = x + 1 := rfl
    omega
  · -- `r = 4 + 8t`: `h = x^2/2 - 1 ≡ 3 mod 4` divides `V_2 ∣ W_r + 1`
    obtain ⟨y, hy⟩ : ∃ y, x = 4 * y := ⟨x / 4, by omega⟩
    obtain ⟨c, hc⟩ := W_period 2 x 4 (r / 8)
    rw [show 4 + 4 * 2 * (r / 8) = r by omega] at hc
    have hdb := (W_double 2 x).1
    have hV : V 2 x = 2 * (8 * (y * y) - 1) := by
      show x * x - 2 = _; rw [hy]; grind
    have hy2 : 1 ≤ y * y := by
      have : 1 ≤ y := by omega
      have := Int.mul_le_mul this this (by omega) (by omega)
      omega
    refine no_div_sq_add_one _ (8 * (y * y) - 1) (by omega) rfl (by omega) d
      ⟨2 * (c + W 2 x), ?_⟩
    rw [← hd]
    rw [show 2 * 2 = 4 from rfl] at hdb
    rw [hV] at hc hdb
    grind
  · rcases (by omega : r % 2 = 1 ∨ r % 4 = 2) with ho | ho
    · have := (W_mod4_x2 x h2 (r / 2)).2
      rw [show 2 * (r / 2) + 1 = r by omega] at this
      omega
    · -- `r = 2m`, `m` odd: `W_m ≡ 3 mod 4` divides `W_{2m} + 1 = W_m V_m`
      have hm := (W_mod4_x2 x h2 (r / 4)).2
      have hdb := (W_double (2 * (r / 4) + 1) x).1
      rw [show 2 * (2 * (r / 4) + 1) = r by omega] at hdb
      have hp := W_pos x hx (2 * (r / 4))
      refine no_div_sq_add_one _ (W (2 * (r / 4) + 1) x) hp rfl hm d
        ⟨V (2 * (r / 4) + 1) x, ?_⟩
      rw [← hd, hdb]

/-- Unconditional, even `k`: `G_{2n+1}(k) + 1` is not a square for `k ≡ 0 mod 4` with
`n ≡ 1, 2 mod 4` or `n ≡ 3 mod 8`, and for `k ≡ 2 mod 4` with `n ≢ 3 mod 4`. -/
theorem odd_index_add_one_not_square_even (n : Nat) (hn : 1 ≤ n) (k : Int) (hk : 3 ≤ k)
    (hc : (k % 4 = 0 ∧ (n % 4 = 1 ∨ n % 4 = 2 ∨ n % 8 = 3)) ∨ (k % 4 = 2 ∧ n % 4 ≠ 3))
    (l : Int) : G (2 * n + 1) k + 1 ≠ l * l :=
  add_one_not_square_of_W n k hk (W_not_square_even (n + 1) (by omega) k hk (by omega)) l

end AutoMath.SquareRootsOfUnityOddResidual
