import AutoMath.SquareRootsOfUnityEvenSquare

/-!
Index pairs `(2m, 2)` with `m` odd and even base in the chains
`G_0 = 1, G_1 = x, G_{i+1} = x G_i - G_{i-1}` (S. Cherukupally, arXiv:2603.17434).

For odd `m = 2h + 1` and `x ≥ 3` write `G_m = x u`, `V_m = x v`.  `GV_invariant` gives
`G_{m+1} v - u V_{m+1} = 1`, so `G_{2m} + 1 = G_m V_m = l^2` forces `u` to be a square.
For even `x`:

* `G_{2i} ≡ (-1)^i mod 4`, `V_{2i} ≡ 2 mod 4`, `V_{2i+1} = x v` with `v ≡ 1 mod 4`;
* hence for `m ≡ 5 mod 8`, `u = G_{(m-1)/2} · V_{(m+1)/2}/x ≡ 3 mod 4`;
* and for `m + 1 = 2^(j+1) (2r+1)`, `u = 2^j · odd` (via `G_{2n+1} = G_n V_{n+1}`).

So `G_{2m}(k) + 1` is not a square for every `k ≥ 3` when `m ≡ 5 mod 8` or `v_2(m+1)` is
even (`m ≡ 3 mod 8`, `m ≡ 15 mod 32`, ...).  Init-only (no Mathlib).
-/
namespace AutoMath.SquareRootsOfUnityOddM
open AutoMath.SquareRootsOfUnityEvenSquare

/-- If `G_{2m}(x) + 1` is a square for odd `m`, then `G_m(x) / x` is a square. -/
theorem quotient_square (h : Nat) (x : Int) (hx : 3 ≤ x) (l : Int)
    (hl : G (2 * (2 * h + 1)) x + 1 = l * l) :
    ∃ u y : Int, G (2 * h + 1) x = x * u ∧ u = y * y := by
  rw [(G_double (2 * h + 1) x).1] at hl
  have hG := (pos x hx (2 * h + 1)).1.1
  have hV := (pos x hx (2 * h + 1)).2.1
  have i := (GV_invariant (2 * h + 1) x).2
  obtain ⟨_, ⟨u, hu⟩, ⟨v, hv⟩⟩ := mod_x x h
  rw [hu] at hl hG i
  rw [hv] at hl hV i
  have hu0 : 0 < u := Int.pos_of_mul_pos_right (by omega : 0 < x * u) (by omega)
  have hxl : x ∣ l := by
    have d : x.natAbs ^ 2 ∣ l.natAbs ^ 2 := by
      rw [Nat.pow_two, Nat.pow_two, ← Int.natAbs_mul, ← Int.natAbs_mul, Int.natAbs_dvd_natAbs]
      exact ⟨u * v, by grind⟩
    exact Int.natAbs_dvd_natAbs.mp ((Nat.pow_dvd_pow_iff (by decide)).mp d)
  obtain ⟨w, rfl⟩ := hxl
  have hx0 : x ≠ 0 := by omega
  have huv : v * u = w * w := by
    apply Int.eq_of_mul_eq_mul_left hx0
    apply Int.eq_of_mul_eq_mul_left hx0
    grind
  have bz : v * G (2 * h + 1 + 1) x + u * (-V (2 * h + 1 + 1) x) = 1 := by
    apply Int.eq_of_mul_eq_mul_left hx0
    grind
  obtain ⟨y, hy⟩ := bezout_factor_sq v u w _ _ hu0 bz huv
  exact ⟨u, y, hu, hy⟩

/-- Residues modulo 4 for an even base `x = 2t`. -/
theorem even_base_mod (t : Int) (i : Nat) :
    G (2 * i) (2 * t) % 4 = (if i % 2 = 0 then 1 else 3) ∧
    (∃ u, G (2 * i + 1) (2 * t) = 2 * t * u) ∧
    V (2 * i) (2 * t) % 4 = 2 ∧
    (∃ v, V (2 * i + 1) (2 * t) = 2 * t * v ∧ v % 4 = 1) := by
  induction i with
  | zero => exact ⟨by simp [G], ⟨1, by simp [G]⟩, by simp [V], ⟨1, by simp [V], by decide⟩⟩
  | succ i ih =>
    obtain ⟨g0, ⟨u, hu⟩, v0, ⟨v, hv, hv4⟩⟩ := ih
    have e0 : G (2 * (i + 1)) (2 * t) = 2 * t * G (2 * i + 1) (2 * t) - G (2 * i) (2 * t) :=
      G_step (2 * i) (2 * t)
    have e1 : G (2 * (i + 1) + 1) (2 * t) =
        2 * t * G (2 * (i + 1)) (2 * t) - G (2 * i + 1) (2 * t) := G_step (2 * i + 1) (2 * t)
    have f0 : V (2 * (i + 1)) (2 * t) = 2 * t * V (2 * i + 1) (2 * t) - V (2 * i) (2 * t) :=
      V_step (2 * i) (2 * t)
    have f1 : V (2 * (i + 1) + 1) (2 * t) =
        2 * t * V (2 * (i + 1)) (2 * t) - V (2 * i + 1) (2 * t) := V_step (2 * i + 1) (2 * t)
    have a0 : 2 * t * (2 * t * u) = 4 * (t * t * u) := by grind
    have b0 : 2 * t * (2 * t * v) = 4 * (t * t * v) := by grind
    refine ⟨?_, ⟨G (2 * (i + 1)) (2 * t) - u, ?_⟩, ?_, ⟨V (2 * (i + 1)) (2 * t) - v, ?_, ?_⟩⟩
    · rw [e0, hu, a0]
      split at g0 <;> split <;> omega
    · rw [e1, hu, Int.mul_sub]
    · rw [f0, hv, b0]; omega
    · rw [f1, hv, Int.mul_sub]
    · have : V (2 * (i + 1)) (2 * t) % 4 = 2 := by rw [f0, hv, b0]; omega
      omega

theorem odd_mul_odd (a b : Int) (ha : a % 2 = 1) (hb : b % 2 = 1) : a * b % 2 = 1 := by
  rw [Int.mul_emod, ha, hb]; decide

/-- `v_2(G_n(x)/x) = j` when `n + 1 = 2^(j+1) (2r+1)` and `x` is even. -/
theorem two_adic_quotient (t : Int) (j : Nat) : ∀ n r : Nat, n + 1 = 2 ^ (j + 1) * (2 * r + 1) →
    ∃ w, G n (2 * t) = 2 * t * (2 ^ j * w) ∧ w % 2 = 1 := by
  induction j with
  | zero =>
    intro n r hn
    have hn' : n = 2 * (2 * r) + 1 := by simp at hn; omega
    subst hn'
    have g := (even_base_mod t r).1
    obtain ⟨v, hv, hv4⟩ := (even_base_mod t r).2.2.2
    refine ⟨G (2 * r) (2 * t) * v, ?_, ?_⟩
    · rw [(G_double (2 * r) (2 * t)).2, hv]; simp; grind
    · apply odd_mul_odd
      · split at g <;> omega
      · omega
  | succ j ih =>
    intro n r hn
    have p : n + 1 = 2 * (2 ^ (j + 1) * (2 * r + 1)) := by rw [hn, Nat.pow_succ]; grind
    obtain ⟨n', rfl⟩ : ∃ n', n = 2 * n' + 1 := ⟨n / 2, by omega⟩
    have hn' : n' + 1 = 2 ^ (j + 1) * (2 * r + 1) := by omega
    obtain ⟨w, hw, hw2⟩ := ih n' r hn'
    have pj : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ]; omega
    obtain ⟨i, hi⟩ : ∃ i, n' + 1 = 2 * i := ⟨2 ^ j * (2 * r + 1), by rw [hn', pj]; grind⟩
    have hV := (even_base_mod t i).2.2.1
    rw [← hi] at hV
    refine ⟨w * (V (n' + 1) (2 * t) / 2), ?_, odd_mul_odd _ _ hw2 (by omega)⟩
    rw [(G_double n' (2 * t)).2, hw]
    have e : V (n' + 1) (2 * t) = 2 * (V (n' + 1) (2 * t) / 2) := by omega
    generalize V (n' + 1) (2 * t) / 2 = c at e
    rw [e, Int.pow_succ]
    grind

/-- `2^(2j+1) · w` with `w` odd is never a square. -/
theorem odd_power_not_square (j : Nat) : ∀ w y : Int, w % 2 = 1 → 2 ^ (2 * j + 1) * w ≠ y * y := by
  induction j with
  | zero =>
    intro w y hw h
    have e : (2 : Int) ^ (2 * 0 + 1) * w = 2 * w := by rw [show 2 * 0 + 1 = 1 from rfl, Int.pow_succ, Int.pow_zero]; grind
    rw [e] at h
    have := sq_mod y
    omega
  | succ j ih =>
    intro w y hw h
    have p : (2 : Int) ^ (2 * (j + 1) + 1) * w = 4 * (2 ^ (2 * j + 1) * w) := by
      rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by omega, Int.pow_succ, Int.pow_succ]; grind
    rw [p] at h
    have := sq_mod y
    have hy : y % 2 = 0 := by
      rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · omega
    obtain ⟨z, rfl⟩ : ∃ z, y = 2 * z := ⟨y / 2, by omega⟩
    apply ih w z hw
    have : 2 * z * (2 * z) = 4 * (z * z) := by grind
    omega

/-- Case (a): `m ≡ 5 mod 8`, even base. -/
theorem not_square_five_mod_eight (s : Nat) (t : Int) (ht : 2 ≤ t) (l : Int) :
    G (2 * (8 * s + 5)) (2 * t) + 1 ≠ l * l := by
  intro hl
  rw [show 8 * s + 5 = 2 * (4 * s + 2) + 1 by omega] at hl
  obtain ⟨u, y, hu, hy⟩ := quotient_square (4 * s + 2) (2 * t) (by omega) l hl
  have g := (even_base_mod t (2 * s + 1)).1
  obtain ⟨v, hv, hv4⟩ := (even_base_mod t (2 * s + 1)).2.2.2
  rw [show 2 * (2 * s + 1) = 4 * s + 2 by omega] at g hv
  rw [(G_double (4 * s + 2) (2 * t)).2, hv] at hu
  have hu' : u = G (4 * s + 2) (2 * t) * v := by
    apply Int.eq_of_mul_eq_mul_left (by omega : (2 * t) ≠ 0)
    rw [← hu]; grind
  have g3 : G (4 * s + 2) (2 * t) % 4 = 3 := by
    rw [if_neg (by omega)] at g; exact g
  have m4 : u % 4 = 3 := by
    rw [hu', Int.mul_emod, g3]
    have : v % 4 = 1 := hv4
    rw [this]; decide
  have := sq_mod y
  omega

/-- Case (b): `m + 1 = 2^(2e+2) (2r+1)` (`v_2(m+1)` even), even base. -/
theorem not_square_even_valuation (e r : Nat) (m : Nat) (hm : m + 1 = 2 ^ (2 * e + 2) * (2 * r + 1))
    (t : Int) (ht : 2 ≤ t) (l : Int) : G (2 * m) (2 * t) + 1 ≠ l * l := by
  intro hl
  have p : m + 1 = 2 * (2 ^ (2 * e + 1) * (2 * r + 1)) := by rw [hm, Nat.pow_succ]; grind
  obtain ⟨h, rfl⟩ : ∃ h, m = 2 * h + 1 := ⟨m / 2, by omega⟩
  obtain ⟨u, y, hu, hy⟩ := quotient_square h (2 * t) (by omega) l hl
  obtain ⟨w, hw, hw2⟩ := two_adic_quotient t (2 * e + 1) (2 * h + 1) r hm
  have hu' : u = 2 ^ (2 * e + 1) * w := by
    apply Int.eq_of_mul_eq_mul_left (by omega : (2 * t) ≠ 0)
    rw [← hu, hw]
  exact odd_power_not_square e w y hw2 (by rw [← hu', hy])

/-! ### Main statements -/

/-- For odd `m` with `m ≡ 5 mod 8` or `v_2(m+1)` even, and every `k ≥ 3`,
`G_{2m}(k) + 1` is not a square. -/
theorem odd_index_add_one_not_square (m : Nat) (k : Int) (hk : 3 ≤ k)
    (h : m % 8 = 5 ∨ ∃ e r : Nat, m + 1 = 2 ^ (2 * e + 2) * (2 * r + 1)) (l : Int) :
    G (2 * m) k + 1 ≠ l * l := by
  have hm3 : 3 ≤ m ∧ m % 2 = 1 := by
    rcases h with h | ⟨e, r, h⟩
    · omega
    · have p : m + 1 = 4 * (2 ^ (2 * e) * (2 * r + 1)) := by
        rw [h, show 2 * e + 2 = 2 * e + 1 + 1 by omega, Nat.pow_succ, Nat.pow_succ]; grind
      have : 0 < 2 ^ (2 * e) * (2 * r + 1) := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
      omega
  rcases (by omega : k % 2 = 1 ∨ k % 2 = 0) with ho | he
  · exact even_index_add_one_not_square m (by omega) k hk (Or.inr ho) l
  · obtain ⟨t, rfl⟩ : ∃ t, k = 2 * t := ⟨k / 2, by omega⟩
    rcases h with h | ⟨e, r, h⟩
    · have := not_square_five_mod_eight (m / 8) t (by omega) l
      rwa [show 8 * (m / 8) + 5 = m by omega] at this
    · exact not_square_even_valuation e r m h t (by omega) l

/-- Combined with `SquareRootsOfUnityEvenSquare`: `G_{2m}(k) + 1` is not a square for every
`k ≥ 3` when `m ≥ 2` is even, `m ≡ 5 mod 8`, or `v_2(m+1)` is even. -/
theorem index_add_one_not_square (m : Nat) (hm : 2 ≤ m) (k : Int) (hk : 3 ≤ k)
    (h : m % 2 = 0 ∨ m % 8 = 5 ∨ ∃ e r : Nat, m + 1 = 2 ^ (2 * e + 2) * (2 * r + 1)) (l : Int) :
    G (2 * m) k + 1 ≠ l * l := by
  rcases h with h | h
  · exact even_index_add_one_not_square m hm k hk (Or.inl h) l
  · exact odd_index_add_one_not_square m k hk h l

/-- The index pairs `(2m, 2)` for the same `m` and every base `k ≥ 3`. -/
theorem chain_index_ne_index_two (m : Nat) (hm : 2 ≤ m) (k l : Int) (hk : 3 ≤ k)
    (h : m % 2 = 0 ∨ m % 8 = 5 ∨ ∃ e r : Nat, m + 1 = 2 ^ (2 * e + 2) * (2 * r + 1)) :
    G (2 * m) k ≠ G 2 l := by
  intro e
  refine index_add_one_not_square m hm k hk h l ?_
  rw [e]; simp only [G]; omega

end AutoMath.SquareRootsOfUnityOddM
