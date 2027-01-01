import AutoMath.SquareRootsOfUnityEvenSquare

/-!
Odd-index terms of the chains `G_0 = 1, G_1 = x, G_{i+1} = x G_i - G_{i-1}`
(S. Cherukupally, arXiv:2603.17434), index pairs `(2n+1, 2)`.

Factorization: `G_{2n+1}(x) + 1 = W_{n+1}(x) X_n(x)` with
`W_0 = 1, W_1 = x + 1`, `X_0 = 1, X_1 = x - 1`, both satisfying the recurrence of `G`
(Chebyshev polynomials of the fourth and third kind in `x/2`).  The two factors are coprime
(`W_{n+2} X_n - W_{n+1} X_{n+1} = x` and `W_r ≡ ±1 mod x`), so a square `G_{2n+1}(x) + 1`
forces `W_{n+1}(x)` to be a square.  For `r ≥ 1` and `x ≥ 3` we prove `W_r(x)` is not a
square in the classes

* `x ≡ 1 mod 4`, `r ≢ 2 mod 4`   (`r` odd: `x + 2 ∣ W_r + 1`; `4 ∣ r`: `W_r ≡ -1 mod V_N`,
  `N = 2^i ≥ 2`, `V_N ≡ 7 mod 8`),
* `x ≡ 3 mod 4`, `r` even or `r ≡ 3 mod 4`   (`r` even: `W_r ≡ -1 mod V_N`, `N = 2^i`, with
  `V_1 = x`; `r = 2m + 1`, `m` odd: `x ∣ G_m ∣ W_r + 1`),

using that no positive integer `≡ 3 mod 4` divides `d^2 + 1`.  Init-only (no Mathlib).
-/
namespace AutoMath.SquareRootsOfUnityOddSquare
open AutoMath.SquareRootsOfUnityEvenSquare

/-- Chebyshev polynomials of the fourth kind: `W_r(x) = sin((2r+1)φ)/sin φ`, `x = 2 cos 2φ`. -/
def W : Nat → Int → Int
  | 0, _ => 1
  | 1, x => x + 1
  | n + 2, x => x * W (n + 1) x - W n x

/-- Chebyshev polynomials of the third kind: `X_r(x) = cos((2r+1)φ)/cos φ`. -/
def X : Nat → Int → Int
  | 0, _ => 1
  | 1, x => x - 1
  | n + 2, x => x * X (n + 1) x - X n x

theorem W_step (n : Nat) (x : Int) : W (n + 2) x = x * W (n + 1) x - W n x := rfl
theorem X_step (n : Nat) (x : Int) : X (n + 2) x = x * X (n + 1) x - X n x := rfl

/-! ### `W`, `X`, `V` in terms of `G` -/

theorem W_eq (n : Nat) (x : Int) :
    W (n + 1) x = G (n + 1) x + G n x ∧ W (n + 2) x = G (n + 2) x + G (n + 1) x := by
  induction n with
  | zero => simp only [W, G]; grind
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨h2, ?_⟩
    show W (n + 3) x = G (n + 3) x + G (n + 2) x
    have a : W (n + 3) x = x * W (n + 2) x - W (n + 1) x := W_step (n + 1) x
    have b : G (n + 3) x = x * G (n + 2) x - G (n + 1) x := G_step (n + 1) x
    have c : G (n + 2) x = x * G (n + 1) x - G n x := G_step n x
    rw [a, b, h2, h1]
    grind

theorem X_eq (n : Nat) (x : Int) :
    X (n + 1) x = G (n + 1) x - G n x ∧ X (n + 2) x = G (n + 2) x - G (n + 1) x := by
  induction n with
  | zero => simp only [X, G]; grind
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨h2, ?_⟩
    show X (n + 3) x = G (n + 3) x - G (n + 2) x
    have a : X (n + 3) x = x * X (n + 2) x - X (n + 1) x := X_step (n + 1) x
    have b : G (n + 3) x = x * G (n + 2) x - G (n + 1) x := G_step (n + 1) x
    have c : G (n + 2) x = x * G (n + 1) x - G n x := G_step n x
    rw [a, b, h2, h1]
    grind

theorem V_eq_G (n : Nat) (x : Int) :
    V (n + 2) x = G (n + 2) x - G n x ∧ V (n + 3) x = G (n + 3) x - G (n + 1) x := by
  induction n with
  | zero => simp only [V, G]; grind
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨h2, ?_⟩
    show V (n + 4) x = G (n + 4) x - G (n + 2) x
    have a : V (n + 4) x = x * V (n + 3) x - V (n + 2) x := V_step (n + 2) x
    have b : G (n + 4) x = x * G (n + 3) x - G (n + 2) x := G_step (n + 2) x
    have d : G (n + 2) x = x * G (n + 1) x - G n x := G_step n x
    rw [a, b, h1, h2]
    grind

/-- Cassini's identity for `G`. -/
theorem cassini (n : Nat) (x : Int) : G (n + 1) x * G (n + 1) x - G (n + 2) x * G n x = 1 := by
  induction n with
  | zero => simp only [G]; grind
  | succ n ih =>
    show G (n + 2) x * G (n + 2) x - G (n + 3) x * G (n + 1) x = 1
    have b : G (n + 3) x = x * G (n + 2) x - G (n + 1) x := G_step (n + 1) x
    have c : G (n + 2) x = x * G (n + 1) x - G n x := G_step n x
    rw [b]
    generalize G n x = g0 at *
    generalize G (n + 1) x = g1 at *
    generalize G (n + 2) x = g2 at *
    have z : g2 - x * g1 + g0 = 0 := by omega
    have key : g2 * g2 - (x * g2 - g1) * g1 =
        g1 * g1 - g2 * g0 + g2 * (g2 - x * g1 + g0) := by grind
    rw [key, z, Int.mul_zero, Int.add_zero]
    exact ih

/-- The factorization `G_{2n+1} + 1 = W_{n+1} X_n`. -/
theorem odd_factor (n : Nat) (x : Int) : G (2 * n + 1) x + 1 = W (n + 1) x * X n x := by
  cases n with
  | zero => simp only [G, W, X]; grind
  | succ m =>
    show G (2 * m + 3) x + 1 = W (m + 2) x * X (m + 1) x
    have a : G (2 * m + 3) x = G (m + 1) x * V (m + 2) x := (G_double (m + 1) x).2
    have b := (V_eq_G m x).1
    have c := cassini m x
    have d := (W_eq m x).2
    have e := (X_eq m x).1
    rw [a, b, d, e]
    generalize G m x = g0 at *
    generalize G (m + 1) x = g1 at *
    generalize G (m + 2) x = g2 at *
    grind

/-- Casoratian of `W` and `X`: a Bézout relation between `W_{n+1}` and `X_n` up to `x`. -/
theorem WX_invariant (n : Nat) (x : Int) :
    W (n + 2) x * X n x - W (n + 1) x * X (n + 1) x = x := by
  induction n with
  | zero => simp only [W, X]; grind
  | succ n ih =>
    show W (n + 3) x * X (n + 1) x - W (n + 2) x * X (n + 2) x = x
    have a : W (n + 3) x = x * W (n + 2) x - W (n + 1) x := W_step (n + 1) x
    have b : X (n + 2) x = x * X (n + 1) x - X n x := X_step n x
    rw [a, b]
    grind

/-- `W_r ≡ ±1 mod x`. -/
theorem W_mod_x (x : Int) (n : Nat) :
    (∃ t, W n x = x * t + 1 ∨ W n x = x * t - 1) ∧
    (∃ t, W (n + 1) x = x * t + 1 ∨ W (n + 1) x = x * t - 1) := by
  induction n with
  | zero => exact ⟨⟨0, Or.inl (by simp [W])⟩, ⟨1, Or.inl (by simp [W])⟩⟩
  | succ n ih =>
    obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := ih
    refine ⟨⟨t, ht⟩, ?_⟩
    show ∃ t, W (n + 2) x = x * t + 1 ∨ W (n + 2) x = x * t - 1
    have a : W (n + 2) x = x * W (n + 1) x - W n x := W_step n x
    rcases hs with hs | hs
    · exact ⟨W (n + 1) x - s, Or.inr (by rw [a, hs]; grind)⟩
    · exact ⟨W (n + 1) x - s, Or.inl (by rw [a, hs]; grind)⟩

theorem W_pos (x : Int) (hx : 3 ≤ x) (n : Nat) : 0 < W (n + 1) x := by
  rw [(W_eq n x).1]
  have := (pos x hx n).1.1
  have := (pos x hx (n + 1)).1.1
  omega

/-! ### Doubling and shift identities for `W` -/

theorem W_double (N : Nat) (x : Int) :
    W (2 * N) x + 1 = W N x * V N x ∧ W (2 * N + 1) x + (x + 1) = W (N + 1) x * V N x := by
  cases N with
  | zero => simp only [W, V]; grind
  | succ M =>
    have a : W (2 * M + 2) x = G (2 * M + 2) x + G (2 * M + 1) x := (W_eq (2 * M + 1) x).1
    have b : G (2 * M + 2) x + 1 = G (M + 1) x * V (M + 1) x := (G_double (M + 1) x).1
    have c : G (2 * M + 1) x = G M x * V (M + 1) x := (G_double M x).2
    have d : W (M + 1) x = G (M + 1) x + G M x := (W_eq M x).1
    have e : W (2 * M + 3) x = G (2 * M + 3) x + G (2 * M + 2) x := (W_eq (2 * M + 2) x).1
    have f : G (2 * M + 3) x = G (M + 1) x * V (M + 2) x := (G_double (M + 1) x).2
    have g : W (M + 2) x = G (M + 2) x + G (M + 1) x := (W_eq (M + 1) x).1
    have i : G (M + 2) x * V (M + 1) x - G (M + 1) x * V (M + 2) x = x :=
      (GV_invariant (M + 1) x).2
    show W (2 * M + 2) x + 1 = W (M + 1) x * V (M + 1) x ∧
      W (2 * M + 3) x + (x + 1) = W (M + 2) x * V (M + 1) x
    rw [a, e, f, d, g]
    constructor
    · grind
    · grind

theorem W_shift (N : Nat) (x : Int) (n : Nat) :
    W (n + 2 * N) x + W n x = W (n + N) x * V N x ∧
    W (n + 1 + 2 * N) x + W (n + 1) x = W (n + 1 + N) x * V N x := by
  induction n with
  | zero =>
    obtain ⟨h0, h1⟩ := W_double N x
    refine ⟨?_, ?_⟩
    · rw [Nat.zero_add, Nat.zero_add]; simp only [W]; grind
    · rw [show 0 + 1 + 2 * N = 2 * N + 1 by omega, show 0 + 1 + N = N + 1 by omega]
      simp only [W]; grind
  | succ n ih =>
    obtain ⟨h0, h1⟩ := ih
    refine ⟨h1, ?_⟩
    have e0 : W (n + 1 + 1 + 2 * N) x = x * W (n + 1 + 2 * N) x - W (n + 2 * N) x := by
      rw [show n + 1 + 1 + 2 * N = (n + 2 * N) + 2 by omega,
        show n + 1 + 2 * N = (n + 2 * N) + 1 by omega]; rfl
    have e1 : W (n + 1 + 1 + N) x = x * W (n + 1 + N) x - W (n + N) x := by
      rw [show n + 1 + 1 + N = (n + N) + 2 by omega,
        show n + 1 + N = (n + N) + 1 by omega]; rfl
    have e2 : W (n + 1 + 1) x = x * W (n + 1) x - W n x := rfl
    rw [e0, e1, e2]; grind

theorem W_period (N : Nat) (x : Int) (a r : Nat) : V N x ∣ W (a + 4 * N * r) x - W a x := by
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨c, hc⟩ := ih
    have h1 := (W_shift N x (a + 4 * N * r)).1
    have h2 := (W_shift N x (a + 4 * N * r + 2 * N)).1
    rw [show a + 4 * N * r + 2 * N + 2 * N = a + 4 * N * (r + 1) by
      rw [Nat.mul_add]; omega] at h2
    exact ⟨W (a + 4 * N * r + 2 * N + N) x - W (a + 4 * N * r + N) x + c, by grind⟩

/-! ### `W_r` is not a square -/

/-- `W_{2N(2t+1)} ≡ -1 mod V_N`; so it is not a square when `V_N ≡ 3 mod 4`. -/
theorem W_even_ne_sq (x : Int) (hx : 3 ≤ x) (N t : Nat) (hV : V N x % 4 = 3) (d : Int) :
    W (2 * N + 4 * N * t) x ≠ d * d := by
  intro hd
  obtain ⟨c, hc⟩ := W_period N x (2 * N) t
  have h0 := (W_double N x).1
  have hp := (pos x hx N).2.1
  refine no_div_sq_add_one _ (V N x) hp rfl hV d ⟨c + W N x, ?_⟩
  rw [← hd]; grind

theorem VX (n : Nat) (x : Int) :
    V n x + V (n + 1) x = (x + 2) * X n x ∧ V (n + 1) x + V (n + 2) x = (x + 2) * X (n + 1) x := by
  induction n with
  | zero => simp only [V, X]; grind
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨h2, ?_⟩
    show V (n + 2) x + V (n + 3) x = (x + 2) * X (n + 2) x
    have a : V (n + 3) x = x * V (n + 2) x - V (n + 1) x := V_step (n + 1) x
    have b : V (n + 2) x = x * V (n + 1) x - V n x := V_step n x
    have c : X (n + 2) x = x * X (n + 1) x - X n x := X_step n x
    have h2x : x * (V (n + 1) x + V (n + 2) x) = x * ((x + 2) * X (n + 1) x) := by rw [h2]
    rw [a, c]
    grind

/-- `W_{2m+1} + 1 = (x + 2) G_m X_m`. -/
theorem W_odd_add_one (m : Nat) (x : Int) : W (2 * m + 1) x + 1 = (x + 2) * G m x * X m x := by
  cases m with
  | zero => simp only [W, G, X]; grind
  | succ M =>
    show W (2 * M + 3) x + 1 = (x + 2) * G (M + 1) x * X (M + 1) x
    have e : W (2 * M + 3) x = G (2 * M + 3) x + G (2 * M + 2) x := (W_eq (2 * M + 2) x).1
    have f : G (2 * M + 3) x = G (M + 1) x * V (M + 2) x := (G_double (M + 1) x).2
    have b : G (2 * M + 2) x + 1 = G (M + 1) x * V (M + 1) x := (G_double (M + 1) x).1
    have v := (VX (M + 1) x).1
    have vG : G (M + 1) x * (V (M + 1) x + V (M + 2) x) =
        G (M + 1) x * ((x + 2) * X (M + 1) x) := by rw [v]
    rw [e, f]
    grind

/-- `x ≡ 1 mod 4`: `W_{2m+1}` is not a square since `x + 2 ∣ W_{2m+1} + 1`. -/
theorem W_odd_ne_sq_one (x : Int) (hx : 3 ≤ x) (h1 : x % 4 = 1) (m : Nat) (d : Int) :
    W (2 * m + 1) x ≠ d * d := by
  intro hd
  have h := W_odd_add_one m x
  refine no_div_sq_add_one _ (x + 2) (by omega) rfl (by omega) d ⟨G m x * X m x, ?_⟩
  rw [← hd, h]; grind

/-- `x ≡ 3 mod 4`, `m` odd: `W_{2m+1}` is not a square since `x ∣ G_m ∣ W_{2m+1} + 1`. -/
theorem W_odd_ne_sq_three (x : Int) (hx : 3 ≤ x) (h3 : x % 4 = 3) (h : Nat) (d : Int) :
    W (2 * (2 * h + 1) + 1) x ≠ d * d := by
  intro hd
  have e := W_odd_add_one (2 * h + 1) x
  obtain ⟨_, ⟨u, hu⟩, _⟩ := mod_x x h
  refine no_div_sq_add_one _ x (by omega) rfl h3 d ⟨u * X (2 * h + 1) x * (x + 2), ?_⟩
  rw [← hd, e, hu]; grind

theorem V_pow_mod (x : Int) (ho : x % 2 = 1) (i : Nat) : V (2 * 2 ^ i) x % 4 = 3 := by
  have := (V_two_pow x ho i).1
  omega

/-- The class of `(r, x)` for which `W_r(x)` is shown not to be a square. -/
def Cls (r : Nat) (x : Int) : Prop :=
  (x % 4 = 1 ∧ r % 4 ≠ 2) ∨ (x % 4 = 3 ∧ (r % 2 = 0 ∨ r % 4 = 3))

theorem W_not_square (r : Nat) (hr : 1 ≤ r) (x : Int) (hx : 3 ≤ x) (hc : Cls r x) (d : Int) :
    W r x ≠ d * d := by
  have even_case : ∀ N t : Nat, V N x % 4 = 3 → r = 2 * N * (2 * t + 1) → W r x ≠ d * d := by
    intro N t hV e
    rw [e, show 2 * N * (2 * t + 1) = 2 * N + 4 * N * t by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc 2 N (2 * t), Nat.mul_left_comm N 2 t,
        ← Nat.mul_assoc 2 2 (N * t), Nat.mul_assoc 4 N t]; omega]
    exact W_even_ne_sq x hx N t hV d
  rcases hc with ⟨h1, h2⟩ | ⟨h3, h4⟩
  · rcases Nat.mod_two_eq_zero_or_one r with he | ho
    · obtain ⟨j, t, hj⟩ := two_adic r (by omega)
      match j, hj with
      | 0, hj => rw [Nat.pow_zero, Nat.one_mul] at hj; omega
      | 1, hj => rw [Nat.pow_one] at hj; omega
      | i + 2, hj =>
        refine even_case (2 * 2 ^ i) t (V_pow_mod x (by omega) i) ?_
        rw [hj, Nat.pow_succ, Nat.pow_succ]
        ac_rfl
    · have := W_odd_ne_sq_one x hx h1 (r / 2) d
      rwa [show 2 * (r / 2) + 1 = r by omega] at this
  · rcases h4 with he | h4
    · obtain ⟨j, t, hj⟩ := two_adic r (by omega)
      match j, hj with
      | 0, hj => rw [Nat.pow_zero, Nat.one_mul] at hj; omega
      | 1, hj =>
        refine even_case 1 t (by simp only [V]; omega) ?_
        rw [hj, Nat.pow_one]
      | i + 2, hj =>
        refine even_case (2 * 2 ^ i) t (V_pow_mod x (by omega) i) ?_
        rw [hj, Nat.pow_succ, Nat.pow_succ]
        ac_rfl
    · have := W_odd_ne_sq_three x hx h3 (r / 4) d
      rwa [show 2 * (2 * (r / 4) + 1) + 1 = r by omega] at this

/-! ### Main statements -/

/-- For `n ≥ 1`, `k ≥ 3` with `(n + 1, k)` in the class `Cls`, `G_{2n+1}(k) + 1` is not a
square: `W_{n+1} X_n = l^2` with coprime factors forces `W_{n+1}` to be a square. -/
theorem odd_index_add_one_not_square_of (n : Nat) (hn : 1 ≤ n) (k : Int) (hk : 3 ≤ k)
    (hc : Cls (n + 1) k) (l : Int) : G (2 * n + 1) k + 1 ≠ l * l := by
  intro hl
  rw [odd_factor n k] at hl
  have hW := W_pos k hk n
  obtain ⟨_, ⟨t, ht⟩⟩ := W_mod_x k n
  have i := WX_invariant n k
  have hl' : X n k * W (n + 1) k = l * l := by rw [← hl]; grind
  have sq : ∃ d : Int, W (n + 1) k = d * d := by
    rcases ht with ht | ht
    · exact bezout_factor_sq (X n k) (W (n + 1) k) l (-(t * W (n + 2) k))
        (1 + t * X (n + 1) k) hW (by grind) hl'
    · exact bezout_factor_sq (X n k) (W (n + 1) k) l (t * W (n + 2) k)
        (-(1 + t * X (n + 1) k)) hW (by grind) hl'
  obtain ⟨d, hd⟩ := sq
  exact W_not_square (n + 1) (by omega) k hk hc d hd

/-- The index pairs `(2n+1, 2)` in the class: `G_{2n+1}(k)` is not `G_2(l) = l^2 - 1`. -/
theorem chain_odd_index_ne_index_two_of (n : Nat) (hn : 1 ≤ n) (k l : Int) (hk : 3 ≤ k)
    (hc : Cls (n + 1) k) : G (2 * n + 1) k ≠ G 2 l := by
  intro e
  refine odd_index_add_one_not_square_of n hn k hk hc l ?_
  rw [e]; simp only [G]; omega

/-- Explicit form of the class, in terms of `n` and `k`. -/
theorem cls_iff (n : Nat) (k : Int) : Cls (n + 1) k ↔
    (k % 4 = 1 ∧ n % 4 ≠ 1) ∨ (k % 4 = 3 ∧ (n % 2 = 1 ∨ n % 4 = 2)) := by
  unfold Cls; omega

end AutoMath.SquareRootsOfUnityOddSquare
