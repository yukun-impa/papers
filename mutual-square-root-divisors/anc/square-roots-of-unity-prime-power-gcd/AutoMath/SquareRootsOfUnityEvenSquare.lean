/-!
Even-index terms of the chains `G_0 = 1, G_1 = x, G_{i+1} = x G_i - G_{i-1}`
(S. Cherukupally, arXiv:2603.17434).

Main result: for `m ≥ 1` and `x ≥ 3`, if `m` is even, or `m ≥ 3` and `x` is odd, then
`G_{2m}(x) + 1` is not a perfect square.  So `G_{2m}(x)` is never `G_2(l) = l^2 - 1`.
Init-only (no Mathlib imports).
-/
namespace AutoMath.SquareRootsOfUnityEvenSquare

/-- The chain polynomials `G_n(x)`. -/
def G : Nat → Int → Int
  | 0, _ => 1
  | 1, x => x
  | n + 2, x => x * G (n + 1) x - G n x

/-- The companion sequence. -/
def V : Nat → Int → Int
  | 0, _ => 2
  | 1, x => x
  | n + 2, x => x * V (n + 1) x - V n x

theorem G_step (n : Nat) (x : Int) : G (n + 2) x = x * G (n + 1) x - G n x := rfl
theorem V_step (n : Nat) (x : Int) : V (n + 2) x = x * V (n + 1) x - V n x := rfl

/-! ### No positive integer congruent to 3 mod 4 divides `z^2 + 1` -/

theorem sq_mod (s : Int) :
    (s % 2 = 0 ∧ s * s % 4 = 0) ∨ (s % 2 = 1 ∧ s * s % 8 = 1) := by
  rcases (by omega : s % 2 = 0 ∨ s % 2 = 1) with h | h
  · left
    refine ⟨h, ?_⟩
    obtain ⟨t, rfl⟩ : ∃ t, s = 2 * t := ⟨s / 2, by omega⟩
    have : 2 * t * (2 * t) = 4 * (t * t) := by grind
    omega
  · right
    refine ⟨h, ?_⟩
    obtain ⟨t, rfl⟩ : ∃ t, s = 2 * t + 1 := ⟨s / 2, by omega⟩
    have e : (2 * t + 1) * (2 * t + 1) = 4 * (t * (t + 1)) + 1 := by grind
    have p : t * (t + 1) % 2 = 0 := by
      rcases (by omega : t % 2 = 0 ∨ t % 2 = 1) with h | h <;> simp [Int.mul_emod, Int.add_emod, h]
    omega

theorem no_div_sq_add_one (n : Nat) : ∀ W : Int, 0 < W → W.toNat = n → W % 4 = 3 →
    ∀ z : Int, ¬ W ∣ z * z + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W hW hn h4 z hz
    -- a representative with `2 |s| ≤ W`
    obtain ⟨s, hs1, hs2, hs⟩ : ∃ s : Int, 0 ≤ s ∧ 2 * s ≤ W ∧ W ∣ s * s + 1 := by
      have r0 := Int.emod_nonneg z (by omega : W ≠ 0)
      have r1 := Int.emod_lt_of_pos z hW
      have e := Int.mul_ediv_add_emod z W
      generalize z % W = r at *
      generalize z / W = q at *
      obtain ⟨c, hc⟩ := hz
      by_cases h : 2 * r ≤ W
      · exact ⟨r, r0, h, c - W * q * q - 2 * q * r, by grind⟩
      · exact ⟨W - r, by omega, by omega, c - W * q * q - 2 * q * r + W - 2 * r, by grind⟩
    obtain ⟨M, hM⟩ := hs
    have hss : 0 ≤ s * s := Int.mul_nonneg hs1 hs1
    have hMpos : 0 < M := by
      rcases Int.lt_or_le 0 M with h | h
      · exact h
      · have := Int.mul_nonneg (Int.le_of_lt hW) (by omega : 0 ≤ -M)
        have : W * -M = -(W * M) := by grind
        omega
    have hMlt : M < W := by
      rcases Int.lt_or_le M W with h | h
      · exact h
      · have a := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hW)
        have b := Int.mul_le_mul hs2 hs2 (by omega) (Int.le_of_lt hW)
        have c : 2 * s * (2 * s) = 4 * (s * s) := by grind
        have d := Int.mul_le_mul_of_nonneg_left (by omega : 3 ≤ W) (Int.le_of_lt hW)
        omega
    obtain ⟨a, rfl⟩ : ∃ a, W = 4 * a + 3 := ⟨W / 4, by omega⟩
    have sq := sq_mod s
    rcases (by omega : M % 2 = 0 ∨ M % 2 = 1) with hp | hp
    · obtain ⟨b, rfl⟩ : ∃ b, M = 2 * b := ⟨M / 2, by omega⟩
      have e : (4 * a + 3) * (2 * b) = 8 * (a * b) + 6 * b := by grind
      exact ih b.toNat (by omega) b (by omega) rfl (by omega) s ⟨2 * (4 * a + 3), by grind⟩
    · obtain ⟨b, rfl⟩ : ∃ b, M = 2 * b + 1 := ⟨M / 2, by omega⟩
      have e : (4 * a + 3) * (2 * b + 1) = 8 * (a * b) + 4 * a + 6 * b + 3 := by grind
      exact ih (2 * b + 1).toNat (by omega) _ (by omega) rfl (by omega) s
        ⟨4 * a + 3, by grind⟩

/-! ### Recurrence identities -/

theorem V_invariant (n : Nat) (x : Int) :
    V (n + 1) x * V (n + 1) x - x * V n x * V (n + 1) x + V n x * V n x = 4 - x * x := by
  induction n with
  | zero => simp only [V]; grind
  | succ n ih => rw [V_step n x]; grind

theorem V_double (n : Nat) (x : Int) :
    V (2 * n) x = V n x * V n x - 2 ∧ V (2 * n + 1) x = V (n + 1) x * V n x - x := by
  induction n with
  | zero => simp only [V]; grind
  | succ n ih =>
    obtain ⟨h0, h1⟩ := ih
    have i := V_invariant n x
    have e0 : V (2 * (n + 1)) x = x * V (2 * n + 1) x - V (2 * n) x := V_step (2 * n) x
    have e1 : V (2 * (n + 1) + 1) x = x * V (2 * (n + 1)) x - V (2 * n + 1) x :=
      V_step (2 * n + 1) x
    have e2 := V_step n x
    have k0 : V (2 * (n + 1)) x = V (n + 1) x * V (n + 1) x - 2 := by grind
    refine ⟨k0, ?_⟩
    rw [e1, k0, h1, show n + 1 + 1 = n + 2 from rfl, e2]
    grind

theorem V_shift (N : Nat) (x : Int) (n : Nat) :
    V (n + 2 * N) x + V n x = V (n + N) x * V N x ∧
    V (n + 1 + 2 * N) x + V (n + 1) x = V (n + 1 + N) x * V N x := by
  induction n with
  | zero =>
    obtain ⟨h0, h1⟩ := V_double N x
    refine ⟨?_, ?_⟩
    · rw [Nat.zero_add, Nat.zero_add, h0]; simp only [V]; grind
    · rw [show 0 + 1 + 2 * N = 2 * N + 1 by omega, show 0 + 1 + N = N + 1 by omega, h1]
      simp only [V]; grind
  | succ n ih =>
    obtain ⟨h0, h1⟩ := ih
    refine ⟨h1, ?_⟩
    have e0 : V (n + 1 + 1 + 2 * N) x = x * V (n + 1 + 2 * N) x - V (n + 2 * N) x := by
      rw [show n + 1 + 1 + 2 * N = (n + 2 * N) + 2 by omega,
        show n + 1 + 2 * N = (n + 2 * N) + 1 by omega]; rfl
    have e1 : V (n + 1 + 1 + N) x = x * V (n + 1 + N) x - V (n + N) x := by
      rw [show n + 1 + 1 + N = (n + N) + 2 by omega,
        show n + 1 + N = (n + N) + 1 by omega]; rfl
    have e2 : V (n + 1 + 1) x = x * V (n + 1) x - V n x := rfl
    rw [e0, e1, e2]; grind

theorem GV_invariant (n : Nat) (x : Int) :
    G (n + 1) x * V (n + 1) x - G n x * V (n + 2) x = 2 ∧
    G (n + 1) x * V n x - G n x * V (n + 1) x = x := by
  induction n with
  | zero => simp only [V, G]; grind
  | succ n ih =>
    obtain ⟨i0, i1⟩ := ih
    show G (n + 2) x * V (n + 2) x - G (n + 1) x * V (n + 3) x = 2 ∧
      G (n + 2) x * V (n + 1) x - G (n + 1) x * V (n + 2) x = x
    have b : V (n + 3) x = x * V (n + 2) x - V (n + 1) x := V_step (n + 1) x
    have c := G_step n x
    have a := V_step n x
    rw [b, c]
    generalize G n x = g0 at *
    generalize G (n + 1) x = g1 at *
    generalize V n x = v0 at *
    generalize V (n + 1) x = v1 at *
    generalize V (n + 2) x = v2 at *
    constructor
    · grind
    · grind

theorem G_double (n : Nat) (x : Int) :
    G (2 * n) x + 1 = G n x * V n x ∧ G (2 * n + 1) x = G n x * V (n + 1) x := by
  induction n with
  | zero => simp only [V, G]; grind
  | succ n ih =>
    obtain ⟨h0, h1⟩ := ih
    obtain ⟨i0, i1⟩ := GV_invariant n x
    obtain ⟨_, j1⟩ := GV_invariant (n + 1) x
    have e0 : G (2 * (n + 1)) x = x * G (2 * n + 1) x - G (2 * n) x := G_step (2 * n) x
    have e1 : G (2 * (n + 1) + 1) x = x * G (2 * (n + 1)) x - G (2 * n + 1) x :=
      G_step (2 * n + 1) x
    have e2 := V_step n x
    have e3 := G_step n x
    have h0' : G (2 * n) x = G n x * V n x - 1 := by omega
    have k0 : G (2 * (n + 1)) x + 1 = G (n + 1) x * V (n + 1) x := by
      rw [e0, h1, h0']
      rw [e2] at i0
      generalize G n x = g0 at *
      generalize G (n + 1) x = g1 at *
      generalize V n x = v0 at *
      generalize V (n + 1) x = v1 at *
      generalize V (n + 2) x = v2 at *
      grind
    refine ⟨k0, ?_⟩
    have k0' : G (2 * (n + 1)) x = G (n + 1) x * V (n + 1) x - 1 := by omega
    rw [e1, k0', h1]
    have j1' : (x * G (n + 1) x - G n x) * V (n + 1) x - G (n + 1) x * V (n + 1 + 1) x = x := by
      rw [← G_step n x]; exact j1
    generalize G n x = g0 at *
    generalize G (n + 1) x = g1 at *
    generalize V (n + 1) x = v1 at *
    generalize V (n + 1 + 1) x = v2 at *
    grind

theorem pos (x : Int) (hx : 3 ≤ x) (n : Nat) :
    (1 ≤ G n x ∧ G n x ≤ G (n + 1) x) ∧ (1 ≤ V n x ∧ V n x ≤ V (n + 1) x) := by
  induction n with
  | zero => simp only [V, G]; omega
  | succ n ih =>
    have a := Int.mul_le_mul_of_nonneg_right hx (by omega : 0 ≤ G (n + 1) x)
    have b := Int.mul_le_mul_of_nonneg_right hx (by omega : 0 ≤ V (n + 1) x)
    have c : G (n + 1 + 1) x = x * G (n + 1) x - G n x := rfl
    have d : V (n + 1 + 1) x = x * V (n + 1) x - V n x := rfl
    omega

/-- Residues modulo `x`. -/
theorem mod_x (x : Int) (h : Nat) :
    (∃ t, G (2 * h) x = x * t + 1 ∨ G (2 * h) x = x * t - 1) ∧
    (∃ u, G (2 * h + 1) x = x * u) ∧ (∃ v, V (2 * h + 1) x = x * v) := by
  induction h with
  | zero => exact ⟨⟨0, by simp [G]⟩, ⟨1, by simp [G]⟩, ⟨1, by simp [V]⟩⟩
  | succ h ih =>
    obtain ⟨⟨t, ht⟩, ⟨u, hu⟩, ⟨v, hv⟩⟩ := ih
    have e0 : G (2 * (h + 1)) x = x * G (2 * h + 1) x - G (2 * h) x := G_step (2 * h) x
    have e1 : G (2 * (h + 1) + 1) x = x * G (2 * (h + 1)) x - G (2 * h + 1) x :=
      G_step (2 * h + 1) x
    have e3 : V (2 * (h + 1) + 1) x = x * V (2 * (h + 1)) x - V (2 * h + 1) x :=
      V_step (2 * h + 1) x
    refine ⟨⟨G (2 * h + 1) x - t, ?_⟩, ⟨G (2 * (h + 1)) x - u, ?_⟩,
      ⟨V (2 * (h + 1)) x - v, ?_⟩⟩
    · rw [e0, Int.mul_sub]; omega
    · rw [e1, hu, Int.mul_sub]
    · rw [e3, hv, Int.mul_sub]

/-! ### Coprime factors of a square -/

theorem coprime_factor_sq (a b c : Nat) (hab : Nat.gcd b a = 1) (h : a * b = c * c) :
    ∃ d, b = d * d := by
  refine ⟨Nat.gcd b c, ?_⟩
  have h1 : Nat.gcd b c ^ 2 = Nat.gcd (b ^ 2) (c ^ 2) := Nat.pow_gcd_pow.symm
  rw [Nat.pow_two, Nat.pow_two, Nat.pow_two, ← h, Nat.mul_comm a b, Nat.gcd_mul_left, hab] at h1
  omega

theorem bezout_factor_sq (a b c p q : Int) (hb : 0 < b)
    (hpq : a * p + b * q = 1) (h : a * b = c * c) : ∃ d : Int, b = d * d := by
  have g : Nat.gcd b.natAbs a.natAbs = 1 := by
    have d1 : ((Int.gcd b a : Nat) : Int) ∣ b := Int.gcd_dvd_left b a
    have d2 : ((Int.gcd b a : Nat) : Int) ∣ a := Int.gcd_dvd_right b a
    have d3 : ((Int.gcd b a : Nat) : Int) ∣ 1 := by
      rw [← hpq]
      exact Int.dvd_add (Int.dvd_mul_of_dvd_left d2) (Int.dvd_mul_of_dvd_left d1)
    have := Int.eq_one_of_dvd_one (by omega) d3
    show Int.gcd b a = 1
    omega
  have h' : a.natAbs * b.natAbs = c.natAbs * c.natAbs := by
    rw [← Int.natAbs_mul, ← Int.natAbs_mul, h]
  obtain ⟨d, hd⟩ := coprime_factor_sq _ _ _ g h'
  refine ⟨d, ?_⟩
  have : ((b.natAbs : Nat) : Int) = d * d := by rw [hd]; simp
  omega

/-! ### `m` even -/

theorem not_square_even (h : Nat) (x : Int) (hx : 3 ≤ x) (l : Int) :
    G (2 * (2 * h)) x + 1 ≠ l * l := by
  intro hl
  rw [(G_double (2 * h) x).1] at hl
  have hG := (pos x hx (2 * h)).1.1
  have hV := (pos x hx (2 * h)).2.1
  have i := (GV_invariant (2 * h) x).2
  obtain ⟨⟨t, ht⟩, _⟩ := mod_x x h
  have sq : ∃ d : Int, V (2 * h) x = d * d := by
    rcases ht with ht | ht
    · exact bezout_factor_sq _ _ l (1 + t * V (2 * h + 1) x) (-(t * G (2 * h + 1) x))
        (by omega) (by grind) hl
    · exact bezout_factor_sq _ _ l (-(1 + t * V (2 * h + 1) x)) (t * G (2 * h + 1) x)
        (by omega) (by grind) hl
  obtain ⟨d, hd⟩ := sq
  have e := (V_double h x).1
  have a := sq_mod d
  have b := sq_mod (V h x)
  omega

/-! ### `m` odd, `x` odd -/

theorem two_adic (n : Nat) : 0 < n → ∃ j r, n = 2 ^ j * (2 * r + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · obtain ⟨j, r, e⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨j + 1, r, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, Nat.mul_assoc, ← e]; omega
    · exact ⟨0, n / 2, by omega⟩

/-- Step 6: for odd `x`, `V_N = 7 mod 8` and `V_N = ±2 mod x` when `N = 2^(j+1)`. -/
theorem V_two_pow (x : Int) (hx : x % 2 = 1) (j : Nat) :
    V (2 * 2 ^ j) x % 8 = 7 ∧
    ∃ t, V (2 * 2 ^ j) x = x * t + 2 ∨ V (2 * 2 ^ j) x = x * t - 2 := by
  induction j with
  | zero =>
    have e : V (2 * 2 ^ 0) x = x * x - 2 := rfl
    have := sq_mod x
    exact ⟨by omega, x, Or.inr e⟩
  | succ j ih =>
    obtain ⟨h, t, ht⟩ := ih
    have e : V (2 * 2 ^ (j + 1)) x = V (2 * 2 ^ j) x * V (2 * 2 ^ j) x - 2 := by
      rw [show 2 * 2 ^ (j + 1) = 2 * (2 * 2 ^ j) by rw [Nat.pow_succ]; omega]
      exact (V_double _ x).1
    have := sq_mod (V (2 * 2 ^ j) x)
    refine ⟨by omega, ?_⟩
    rcases ht with ht | ht
    · exact ⟨x * t * t + 4 * t, Or.inl (by rw [e, ht]; grind)⟩
    · exact ⟨x * t * t - 4 * t, Or.inl (by rw [e, ht]; grind)⟩

theorem V_period (N : Nat) (x : Int) (a r : Nat) : V N x ∣ V (a + 4 * N * r) x - V a x := by
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨c, hc⟩ := ih
    have h1 := (V_shift N x (a + 4 * N * r)).1
    have h2 := (V_shift N x (a + 4 * N * r + 2 * N)).1
    rw [show a + 4 * N * r + 2 * N + 2 * N = a + 4 * N * (r + 1) by
      rw [Nat.mul_add]; omega] at h2
    exact ⟨V (a + 4 * N * r + 2 * N + N) x - V (a + 4 * N * r + N) x + c, by grind⟩

/-- Step 5: for odd `m ≥ 3` some `V_N`, `N = 2^(j+1)`, divides `V_m + x`. -/
theorem V_odd_reduction (x : Int) (h : Nat) (hh : 1 ≤ h) :
    ∃ j, V (2 * 2 ^ j) x ∣ V (2 * h + 1) x + x := by
  obtain ⟨K, hK, hm⟩ : ∃ K, 0 < K ∧ (2 * h + 1 = 4 * K + 1 ∨ 2 * h + 1 + 1 = 4 * K) :=
    ⟨(h + 1) / 2, by omega, by omega⟩
  obtain ⟨j, r, e⟩ := two_adic K hK
  refine ⟨j, ?_⟩
  have hp : 0 < 2 ^ j := Nat.pow_pos (by decide)
  generalize 2 ^ j = p at *
  have e' : 4 * K = 4 * (2 * p) * r + 2 * (2 * p) := by rw [e]; grind
  rcases hm with hm | hm
  · obtain ⟨c, hc⟩ := V_period (2 * p) x (2 * (2 * p) + 1) r
    rw [show 2 * (2 * p) + 1 + 4 * (2 * p) * r = 2 * h + 1 by omega,
      (V_double (2 * p) x).2] at hc
    exact ⟨c + V (2 * p + 1) x, by grind⟩
  · obtain ⟨N, hN⟩ : ∃ N, 2 * p = N + 1 := ⟨2 * p - 1, by omega⟩
    rw [hN] at e' ⊢
    obtain ⟨c, hc⟩ := V_period (N + 1) x (2 * N + 1) r
    rw [show 2 * N + 1 + 4 * (N + 1) * r = 2 * h + 1 by omega, (V_double N x).2] at hc
    exact ⟨c + V N x, by grind⟩

/-- For odd `x ≥ 3` and odd `m ≥ 3`, `V_m` is not `x` times a square. -/
theorem V_odd_ne (x : Int) (hx : 3 ≤ x) (ho : x % 2 = 1) (h : Nat) (hh : 1 ≤ h) (y : Int) :
    V (2 * h + 1) x ≠ x * (y * y) := by
  intro hy
  obtain ⟨j, c, hc⟩ := V_odd_reduction x h hh
  obtain ⟨h8, t, ht⟩ := V_two_pow x ho j
  have hp := (pos x hx (2 * 2 ^ j)).2.1
  generalize V (2 * 2 ^ j) x = W at *
  rw [hy] at hc
  obtain ⟨r, hr⟩ : ∃ r, x = 2 * r + 1 := ⟨x / 2, by omega⟩
  refine no_div_sq_add_one _ W (by omega) rfl (by omega) y ?_
  have key : ∃ s, 2 * (y * y + 1) = W * s := by
    rcases ht with ht | ht
    · exact ⟨y * y + 1 - t * c, by grind⟩
    · exact ⟨t * c - (y * y + 1), by grind⟩
  obtain ⟨s, hs⟩ := key
  exact ⟨c - r * s, by grind⟩

theorem not_square_odd (h : Nat) (hh : 1 ≤ h) (x : Int) (hx : 3 ≤ x) (ho : x % 2 = 1)
    (l : Int) : G (2 * (2 * h + 1)) x + 1 ≠ l * l := by
  intro hl
  rw [(G_double (2 * h + 1) x).1] at hl
  have hG := (pos x hx (2 * h + 1)).1.1
  have hV := (pos x hx (2 * h + 1)).2.1
  have i := (GV_invariant (2 * h + 1) x).2
  obtain ⟨_, ⟨u, hu⟩, ⟨v, hv⟩⟩ := mod_x x h
  rw [hu] at hl hG i
  rw [hv] at hl hV i
  have hu0 : 0 < u := Int.pos_of_mul_pos_right (by omega : 0 < x * u) (by omega)
  have hv0 : 0 < v := Int.pos_of_mul_pos_right (by omega : 0 < x * v) (by omega)
  -- `x ∣ l`
  have hxl : x ∣ l := by
    have d : x.natAbs ^ 2 ∣ l.natAbs ^ 2 := by
      rw [Nat.pow_two, Nat.pow_two, ← Int.natAbs_mul, ← Int.natAbs_mul, Int.natAbs_dvd_natAbs]
      exact ⟨u * v, by grind⟩
    exact Int.natAbs_dvd_natAbs.mp ((Nat.pow_dvd_pow_iff (by decide)).mp d)
  obtain ⟨w, rfl⟩ := hxl
  have hx0 : x ≠ 0 := by omega
  have huv : u * v = w * w := by
    apply Int.eq_of_mul_eq_mul_left hx0
    apply Int.eq_of_mul_eq_mul_left hx0
    grind
  have bz : u * (-V (2 * h + 1 + 1) x) + v * G (2 * h + 1 + 1) x = 1 := by
    apply Int.eq_of_mul_eq_mul_left hx0
    grind
  obtain ⟨y, hy⟩ := bezout_factor_sq u v w _ _ hv0 bz huv
  exact V_odd_ne x hx ho h hh y (by rw [hv, hy])

/-! ### Main statements -/

/-- For `m ≥ 2` and `k ≥ 3` with `m` even or `k` odd, `G_{2m}(k) + 1` is not a square. -/
theorem even_index_add_one_not_square (m : Nat) (hm : 2 ≤ m) (k : Int) (hk : 3 ≤ k)
    (h : m % 2 = 0 ∨ k % 2 = 1) (l : Int) : G (2 * m) k + 1 ≠ l * l := by
  rcases Nat.mod_two_eq_zero_or_one m with e | e
  · have := not_square_even (m / 2) k hk l
    rwa [show 2 * (m / 2) = m by omega] at this
  · have := not_square_odd (m / 2) (by omega) k hk (by omega) l
    rwa [show 2 * (m / 2) + 1 = m by omega] at this

/-- The index pairs `(2m, 2)`: the chain term `G_{2m}(k)` is not the term `G_2(l)`. -/
theorem chain_even_index_ne_index_two (m : Nat) (hm : 2 ≤ m) (k l : Int) (hk : 3 ≤ k)
    (h : m % 2 = 0 ∨ k % 2 = 1) : G (2 * m) k ≠ G 2 l := by
  intro e
  refine even_index_add_one_not_square m hm k hk h l ?_
  rw [e]; simp only [G]; omega

/-! ### The pair (6, 2) for all bases -/

/-- A square strictly between consecutive squares does not exist. -/
theorem no_square_between (a w : Int) (h0 : 0 ≤ a) (h1 : a * a < w * w) (h2 : w * w < (a + 1) * (a + 1)) :
    False := by
  have e1 : (a.natAbs * a.natAbs : Nat) < w.natAbs * w.natAbs := by
    have := Int.natAbs_mul_self (a := a); have := Int.natAbs_mul_self (a := w); omega
  have e2 : (w.natAbs * w.natAbs : Nat) < (a + 1).natAbs * (a + 1).natAbs := by
    have := Int.natAbs_mul_self (a := a + 1); have := Int.natAbs_mul_self (a := w); omega
  have f1 := Nat.mul_self_lt_mul_self_iff.mp e1
  have f2 := Nat.mul_self_lt_mul_self_iff.mp e2
  omega

/-- The pair `(6, 2)` for every base: `G_6(k) + 1 = k^2 (k^2 - 2)(k^2 - 3)` is not a square. -/
theorem not_square_six (x : Int) (hx : 3 ≤ x) (l : Int) : G 6 x + 1 ≠ l * l := by
  intro hl
  have h : x * x * ((x * x - 2) * (x * x - 3)) = l * l := by
    rw [← hl]; simp only [G]; grind
  have hxl : x ∣ l := by
    have d : x.natAbs ^ 2 ∣ l.natAbs ^ 2 := by
      rw [Nat.pow_two, Nat.pow_two, ← Int.natAbs_mul, ← Int.natAbs_mul, Int.natAbs_dvd_natAbs]
      exact ⟨(x * x - 2) * (x * x - 3), h.symm⟩
    exact Int.natAbs_dvd_natAbs.mp ((Nat.pow_dvd_pow_iff (by decide)).mp d)
  obtain ⟨w, rfl⟩ := hxl
  have hw : (x * x - 2) * (x * x - 3) = w * w := by
    have hx2 : x * x ≠ 0 := Int.mul_ne_zero (by omega) (by omega)
    apply Int.eq_of_mul_eq_mul_left hx2; grind
  have h9 : 9 ≤ x * x := Int.mul_le_mul hx hx (by omega) (by omega)
  refine no_square_between (x * x - 3) w (by omega) ?_ ?_
  · rw [← hw]; have := Int.mul_lt_mul_of_pos_left (by omega : x * x - 3 < x * x - 2) (by omega : 0 < x * x - 3); grind
  · rw [← hw]; have := Int.mul_lt_mul_of_pos_right (by omega : x * x - 3 < x * x - 2) (by omega : 0 < x * x - 2); grind

theorem chain_six_ne_index_two (k l : Int) (hk : 3 ≤ k) : G 6 k ≠ G 2 l := by
  intro e
  refine not_square_six k hk l ?_
  rw [e]; simp only [G]; omega

end AutoMath.SquareRootsOfUnityEvenSquare
