import AutoMath.Statements.SquareRootsOfUnityChains

/-!
Cherukupally, arXiv:2603.17434v1, Conjecture 3.4 (v2: Conjecture 3.3), via the square
roots of 1 modulo n rather than chain collisions.

* `complement_int` / `complement`: if 1 < a < n − 1 and both a and n − a lie in A(n),
  then a(n − a) ∣ n² − 1 with a cofactor that is ≡ 1 (mod n) and strictly between 1 and
  n + 1, which is impossible.
* `length_le_three_of_roots`: if every square root of 1 in [1,n) lies in {1, r, n−r, n−1},
  the frozen filter has length at most three.
* `length_le_three_of_unitRoots`: the same whenever n has at most four square roots of 1.
* Explicit families: `length_le_three_two_odd_primes` (n = 2^e p^s q^t, e ≤ 1),
  `length_le_three_four_prime_pow` (n = 4 p^s), `length_le_three_two_pow` (n = 2^e).
* `frozen_of_many_roots`: the frozen statement follows from its restriction to n with more
  than four square roots of 1.

Prior art: lefttosolve2/open-math-agents reductions/arxiv-2603.17434.R2.lean
(`no_ordered_pair`, `at_most_four_roots`, Mathlib) proves the complement lemma and the
four-root bound by a different size argument. This file is Init-only and targets the
frozen filter.
-/
namespace AutoMath.SquareRootsOfUnityComplement

theorem complement_int {n a : Int} (h1 : 1 < a) (h2 : a + 1 < n)
    (hn : n ∣ a*a - 1) (ha : a ∣ n*n - 1) (hb : n - a ∣ n*n - 1) : False := by
  obtain ⟨s, hs⟩ := hn
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  have bez : a*(a-s) - (n-a)*s = 1 := by grind
  have hm : n*n - 1 = (a*(n-a))*((a-s)*v - s*u) := by grind
  generalize hc : (a-s)*v - s*u = c at hm
  have hc1 : c - 1 = n*((a-s)*c - n) := by grind
  generalize ht : (a-s)*c - n = t at hc1
  have hb2 : 2 ≤ n - a := by omega
  have hmlo := Int.mul_nonneg (show 0 ≤ a - 2 by omega) (show 0 ≤ n - a - 2 by omega)
  have hmpos := Int.mul_pos (show 0 < a by omega) (show 0 < n - a by omega)
  have hmhi := Int.mul_le_mul (show a ≤ n - 2 by omega) (show n - a ≤ n - 2 by omega)
    (by omega) (by omega)
  rcases (show t ≤ -1 ∨ t = 0 ∨ 1 ≤ t by omega) with h | h | h
  · have := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ n by omega)
    have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hmpos) (show c ≤ 0 by grind)
    have := Int.mul_pos (show 0 < n by omega) (show 0 < n by omega)
    grind
  · subst h
    have hc' : c = 1 := by omega
    subst hc'
    grind
  · have := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ n by omega)
    have h3 := Int.mul_le_mul_of_nonneg_left (show n + 1 ≤ c by grind) (Int.le_of_lt hmpos)
    have h4 := Int.mul_le_mul_of_nonneg_right (show 2*n - 4 ≤ a*(n-a) by grind)
      (show 0 ≤ n + 1 by omega)
    have h5 := Int.mul_pos (show 0 < n - 3 by omega) (show 0 < n + 1 by omega)
    grind


/-- The list in the frozen statement. -/
def roots (n : Nat) : List Nat :=
  (List.range n).filter
    (fun a => 1 ≤ a && (a * a - 1) % n == 0 && (n * n - 1) % a == 0)

theorem mem_roots {a n : Nat} :
    a ∈ roots n ↔ a < n ∧ 1 ≤ a ∧ n ∣ a*a - 1 ∧ a ∣ n*n - 1 := by
  simp only [roots, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero, and_assoc]

theorem roots_nodup (n : Nat) : (roots n).Nodup :=
  List.nodup_range.filter _

/-- Natural subtraction in the filter is exact on positive entries. -/
theorem dvd_square_pred {x y : Nat} (hx : 1 ≤ x) :
    y ∣ x*x - 1 ↔ (y : Int) ∣ (x : Int)*x - 1 := by
  rw [← Int.ofNat_dvd, Int.ofNat_sub (Nat.le_trans hx (Nat.le_mul_self x)),
    Int.natCast_mul, Int.natCast_one]

/-- Complement lemma: a and n − a are never both interior members. -/
theorem complement {n a : Nat} (h1 : 1 < a) (h2 : a + 1 < n)
    (hn : n ∣ a*a - 1) (ha : a ∣ n*n - 1) (hb : n - a ∣ n*n - 1) : False := by
  rw [dvd_square_pred (by omega)] at hn ha hb
  rw [Int.ofNat_sub (by omega)] at hb
  exact complement_int (n := (n : Int)) (a := (a : Int)) (by omega) (by omega) hn ha hb

theorem not_both_mem {n a : Nat} (h1 : 1 < a) (h2 : a + 1 < n)
    (ha : a ∈ roots n) (hb : n - a ∈ roots n) : False := by
  rw [mem_roots] at ha hb
  exact complement h1 h2 ha.2.2.1 ha.2.2.2 hb.2.2.2

/-- If the square roots of 1 in [1,n) lie in {1, r, n − r, n − 1}, the frozen filter
has length at most three. -/
theorem length_le_three_of_roots (n r : Nat) (hn : 1 < n)
    (hroots : ∀ a : Nat, 1 ≤ a → a < n → n ∣ a*a - 1 →
      a = 1 ∨ a = r ∨ a = n - r ∨ a = n - 1) :
    ((List.range n).filter
      (fun a => 1 ≤ a && (a * a - 1) % n == 0 && (n * n - 1) % a == 0)).length ≤ 3 := by
  change (roots n).length ≤ 3
  have sub : ∀ a ∈ roots n, a = 1 ∨ a = r ∨ a = n - r ∨ a = n - 1 := by
    intro a h
    obtain ⟨h1, h2, h3, -⟩ := mem_roots.mp h
    exact hroots a h2 h1 h3
  have three : ∀ x : Nat, (∀ a ∈ roots n, a = 1 ∨ a = x ∨ a = n - 1) →
      (roots n).length ≤ 3 := by
    intro x hx
    have := (roots_nodup n).length_le_of_subset (l₂ := [1, x, n-1]) (by
      intro a h
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact hx a h)
    simpa using this
  by_cases hr : r ∈ roots n
  · by_cases hr' : n - r ∈ roots n
    · have := (mem_roots.mp hr)
      by_cases hmid : 1 < r ∧ r + 1 < n
      · exact (not_both_mem hmid.1 hmid.2 hr hr').elim
      · apply three r
        intro a h
        rcases sub a h with h | h | h | h <;> omega
    · apply three r
      intro a h
      rcases sub a h with h' | h' | h' | h'
      · exact .inl h'
      · exact .inr (.inl h')
      · subst h'; exact (hr' h).elim
      · exact .inr (.inr h')
  · apply three (n - r)
    intro a h
    rcases sub a h with h' | h' | h' | h'
    · exact .inl h'
    · subst h'; exact (hr h).elim
    · exact .inr (.inl h')
    · exact .inr (.inr h')

/-! ## Moduli with at most four square roots of unity -/

/-- All square roots of 1 in [1,n), as a list. -/
def unitRoots (n : Nat) : List Nat :=
  (List.range n).filter (fun a => 1 ≤ a && (a * a - 1) % n == 0)

theorem mem_unitRoots {a n : Nat} :
    a ∈ unitRoots n ↔ a < n ∧ 1 ≤ a ∧ n ∣ a*a - 1 := by
  simp only [unitRoots, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero]

theorem neg_root {n a : Nat} (h1 : 1 ≤ a) (h2 : a < n) (h : n ∣ a*a - 1) :
    n ∣ (n - a)*(n - a) - 1 := by
  rw [dvd_square_pred (by omega)] at h ⊢
  rw [Int.ofNat_sub (by omega)]
  obtain ⟨s, hs⟩ := h
  exact ⟨n - 2*a + s, by grind⟩

/-- n = 2a forces a = 1. -/
theorem not_half {n a : Nat} (h1 : 1 < a) (h : n ∣ a*a - 1) (he : n = 2*a) : False := by
  rw [dvd_square_pred (by omega)] at h
  obtain ⟨s, hs⟩ := h
  subst he
  have e : (a : Int)*((a : Int) - 2*s) = 1 := by push_cast at hs; grind
  have := Int.eq_one_of_mul_eq_one_right (by omega) e
  omega

/-- The conjecture for every n with at most four square roots of 1 modulo n. -/
theorem length_le_three_of_unitRoots (n : Nat) (hn : 1 < n)
    (hcount : (unitRoots n).length ≤ 4) :
    ((List.range n).filter
      (fun a => 1 ≤ a && (a * a - 1) % n == 0 && (n * n - 1) % a == 0)).length ≤ 3 := by
  by_cases hex : ∃ r, 1 < r ∧ r + 1 < n ∧ n ∣ r*r - 1
  · obtain ⟨r, hr1, hr2, hr⟩ := hex
    apply length_le_three_of_roots n r hn
    intro b hb1 hb2 hb
    by_cases hc : b = 1 ∨ b = r ∨ b = n - r ∨ b = n - 1
    · exact hc
    exfalso
    simp only [not_or] at hc
    obtain ⟨hc1, hc2, hc3, hc4⟩ := hc
    have hrn : ¬ n = 2*r := fun h => not_half hr1 hr h
    have nd : [1, n-1, r, n-r, b].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, List.nodup_nil, and_true, not_or]
      and_intros
      all_goals first | omega | simp
    have sub : [1, n-1, r, n-r, b] ⊆ unitRoots n := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rw [mem_unitRoots]
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · simp; omega
      · exact ⟨by omega, by omega, by
          have := neg_root (Nat.le_refl 1) hn (by simp)
          simpa using this⟩
      · exact ⟨by omega, by omega, hr⟩
      · exact ⟨by omega, by omega, neg_root (by omega) (by omega) hr⟩
      · exact ⟨hb2, hb1, hb⟩
    have := nd.length_le_of_subset sub
    simp at this
    omega
  · apply length_le_three_of_roots n 1 hn
    intro b hb1 hb2 hb
    by_cases h : b = 1 ∨ b = n - 1
    · omega
    exact (hex ⟨b, by omega, by omega, hb⟩).elim


/-! ## Explicit families: products of two coprime moduli with only ±1 as roots -/

/-- Only ±1 square to 1 modulo P. -/
def Rigid (P : Nat) : Prop :=
  ∀ x : Int, (P : Int) ∣ x*x - 1 → (P : Int) ∣ x - 1 ∨ (P : Int) ∣ x + 1

/-- Primality without Mathlib. -/
def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem small_dvd {n : Nat} {z : Int} (h : (n : Int) ∣ z) (h1 : -(n : Int) < z)
    (h2 : z < n) : z = 0 := by
  have h' := Int.natAbs_dvd_natAbs.mpr h
  simp only [Int.natAbs_natCast] at h'
  have := Nat.eq_zero_of_dvd_of_lt h' (by omega)
  omega

theorem crt {P Q : Nat} (hc : Nat.Coprime P Q) {z : Int} (hP : (P : Int) ∣ z)
    (hQ : (Q : Int) ∣ z) : ((P*Q : Nat) : Int) ∣ z := by
  rw [← Int.natAbs_dvd_natAbs] at hP hQ ⊢
  simp only [Int.natAbs_natCast] at hP hQ ⊢
  exact hc.mul_dvd_of_dvd_of_dvd hP hQ

theorem rigid_one : Rigid 1 := fun _ _ => .inl (by simp)

theorem odd_of_two_dvd {x : Int} (h : (2 : Int) ∣ x*x - 1) : ∃ y, x = 2*y + 1 := by
  rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with h0 | h1
  · exfalso
    obtain ⟨y, rfl⟩ : ∃ y, x = 2*y := ⟨x / 2, by omega⟩
    have : (2*y)*(2*y) - 1 = 2*(2*(y*y)) - 1 := by grind
    omega
  · exact ⟨x / 2, by omega⟩

theorem rigid_four : Rigid 4 := by
  intro x h
  obtain ⟨y, rfl⟩ := odd_of_two_dvd (Int.dvd_trans ⟨2, rfl⟩ h)
  rcases (show y % 2 = 0 ∨ y % 2 = 1 by omega) with h0 | h1
  · exact .inl ⟨y / 2, by push_cast; omega⟩
  · exact .inr ⟨y / 2 + 1, by push_cast; omega⟩

/-- Doubling an odd rigid modulus keeps it rigid. -/
theorem rigid_two_mul {P : Nat} (hP : Rigid P) (hodd : P % 2 = 1) : Rigid (2*P) := by
  intro x h
  have hc : Nat.Coprime 2 P := by
    rw [Nat.Coprime, Nat.gcd_rec, Nat.gcd_comm]
    simp [hodd]
  have h2 : (2 : Int) ∣ x*x - 1 := Int.dvd_trans ⟨P, by push_cast; rfl⟩ h
  have hP' : (P : Int) ∣ x*x - 1 := Int.dvd_trans ⟨2, by push_cast; grind⟩ h
  obtain ⟨y, rfl⟩ := odd_of_two_dvd h2
  rcases hP _ hP' with h' | h'
  · exact .inl (crt hc ⟨y, by omega⟩ h')
  · exact .inr (crt hc ⟨y + 1, by omega⟩ h')

theorem rigid_two : Rigid 2 := rigid_two_mul rigid_one rfl

theorem coprime_prime {p m : Nat} (hp : IsPrime p) (h : ¬ p ∣ m) : Nat.Coprime p m := by
  rcases hp.2 _ (Nat.gcd_dvd_left p m) with h1 | h1
  · exact h1
  · exact (h (h1 ▸ Nat.gcd_dvd_right p m)).elim

/-- Odd prime powers are rigid: p^s ∣ (x−1)(x+1) and p divides at most one factor. -/
theorem rigid_prime_pow {p : Nat} (hp : IsPrime p) (hodd : 2 < p) (s : Nat) :
    Rigid (p^s) := by
  intro x h
  have hf : x*x - 1 = (x-1)*(x+1) := by grind
  rw [hf, ← Int.natAbs_dvd_natAbs, Int.natAbs_mul] at h
  simp only [Int.natAbs_natCast] at h
  by_cases hm : p ∣ (x-1).natAbs
  · by_cases hm' : p ∣ (x+1).natAbs
    · exfalso
      have a := Int.natAbs_dvd_natAbs.mp (show (p : Int).natAbs ∣ (x-1).natAbs by simpa using hm)
      have b := Int.natAbs_dvd_natAbs.mp (show (p : Int).natAbs ∣ (x+1).natAbs by simpa using hm')
      have c : (p : Int) ∣ 2 := by
        have := Int.dvd_sub b a
        grind
      have := Int.le_of_dvd (by decide) c
      omega
    · have hc := (coprime_prime hp hm').pow_left s
      have := hc.dvd_of_dvd_mul_right h
      exact .inl (Int.natAbs_dvd_natAbs.mp (by simpa using this))
  · have hc := (coprime_prime hp hm).pow_left s
    have := hc.dvd_of_dvd_mul_left h
    exact .inr (Int.natAbs_dvd_natAbs.mp (by simpa using this))

theorem small_int {n z : Int} (h : n ∣ z) (h1 : -n < z) (h2 : z < n) : z = 0 := by
  obtain ⟨k, rfl⟩ := h
  rcases (show k ≤ -1 ∨ k = 0 ∨ 1 ≤ k by omega) with hk | hk | hk
  · have := Int.mul_le_mul_of_nonneg_left hk (show 0 ≤ n by omega)
    omega
  · subst hk; simp
  · have := Int.mul_le_mul_of_nonneg_left hk (show 0 ≤ n by omega)
    omega

/-- An interior root has opposite signs modulo the two rigid factors. -/
theorem sign_split {P Q : Nat} {n : Int} (hc : Nat.Coprime P Q) (hP : Rigid P)
    (hQ : Rigid Q) (hn : ((P*Q : Nat) : Int) = n) {x : Int} (h0 : 0 < x) (h1 : x < n)
    (hx : n ∣ x*x - 1) (hx1 : x ≠ 1) (hx2 : x ≠ n - 1) :
    ((P : Int) ∣ x - 1 ∧ (Q : Int) ∣ x + 1) ∨ ((P : Int) ∣ x + 1 ∧ (Q : Int) ∣ x - 1) := by
  have dP : (P : Int) ∣ n := ⟨Q, by rw [← hn]; push_cast; rfl⟩
  have dQ : (Q : Int) ∣ n := ⟨P, by rw [← hn]; push_cast; grind⟩
  rcases hP x (Int.dvd_trans dP hx) with pa | pa <;>
    rcases hQ x (Int.dvd_trans dQ hx) with qa | qa
  · have := small_int (hn ▸ crt hc pa qa) (by omega) (by omega)
    omega
  · exact .inl ⟨pa, qa⟩
  · exact .inr ⟨pa, qa⟩
  · have := small_int (hn ▸ crt hc (Int.dvd_sub pa dP) (Int.dvd_sub qa dQ)) (by omega) (by omega)
    omega

/-- Roots modulo n = PQ with P, Q coprime and rigid: every square root of 1 is ±1 or ±r
for a single r. -/
theorem roots_of_rigid_product {P Q : Nat} {n : Int} (hc : Nat.Coprime P Q) (hP : Rigid P)
    (hQ : Rigid Q) (hn : ((P*Q : Nat) : Int) = n) (a b : Int) (ha0 : 0 < a) (han : a < n)
    (hb0 : 0 < b) (hbn : b < n) (ha : n ∣ a*a - 1) (hb : n ∣ b*b - 1)
    (ha1 : a ≠ 1) (ha2 : a ≠ n - 1) :
    b = 1 ∨ b = a ∨ b = n - a ∨ b = n - 1 := by
  by_cases hb1 : b = 1
  · exact .inl hb1
  by_cases hb2 : b = n - 1
  · exact .inr (.inr (.inr hb2))
  have dP : (P : Int) ∣ n := ⟨Q, by rw [← hn]; push_cast; rfl⟩
  have dQ : (Q : Int) ∣ n := ⟨P, by rw [← hn]; push_cast; grind⟩
  have same : ∀ {u v w z : Int}, (P : Int) ∣ u → (P : Int) ∣ v → (Q : Int) ∣ w → (Q : Int) ∣ z →
      b - a = u - v → b - a = w - z → b = a := by
    intro u v w z hu hv hw hz e1 e2
    have h1 : (P : Int) ∣ b - a := e1 ▸ Int.dvd_sub hu hv
    have h2 : (Q : Int) ∣ b - a := e2 ▸ Int.dvd_sub hw hz
    have := small_int (hn ▸ crt hc h1 h2) (by omega) (by omega)
    omega
  have opp : ∀ {u v w z : Int}, (P : Int) ∣ u → (P : Int) ∣ v → (Q : Int) ∣ w → (Q : Int) ∣ z →
      b + a - n = u + v - n → b + a - n = w + z - n → b = n - a := by
    intro u v w z hu hv hw hz e1 e2
    have h1 : (P : Int) ∣ b + a - n := e1 ▸ Int.dvd_sub (Int.dvd_add hu hv) dP
    have h2 : (Q : Int) ∣ b + a - n := e2 ▸ Int.dvd_sub (Int.dvd_add hw hz) dQ
    have := small_int (hn ▸ crt hc h1 h2) (by omega) (by omega)
    omega
  rcases sign_split hc hP hQ hn ha0 han ha ha1 ha2 with ⟨pa, qa⟩ | ⟨pa, qa⟩ <;>
    rcases sign_split hc hP hQ hn hb0 hbn hb hb1 hb2 with ⟨pb, qb⟩ | ⟨pb, qb⟩
  · exact .inr (.inl (same pb pa qb qa (by omega) (by omega)))
  · exact .inr (.inr (.inl (opp pb pa qb qa (by omega) (by omega))))
  · exact .inr (.inr (.inl (opp pb pa qb qa (by omega) (by omega))))
  · exact .inr (.inl (same pb pa qb qa (by omega) (by omega)))

/-- Conjecture 3.4 for every n = P·Q with P, Q coprime rigid moduli. -/
theorem length_le_three_of_rigid_product (P Q : Nat) (hc : Nat.Coprime P Q)
    (hP : Rigid P) (hQ : Rigid Q) (hn : 1 < P*Q) :
    let n := P*Q
    ((List.range n).filter
      (fun a => 1 ≤ a && (a * a - 1) % n == 0 && (n * n - 1) % a == 0)).length ≤ 3 := by
  intro n
  by_cases hex : ∃ r, 1 < r ∧ r + 1 < n ∧ n ∣ r*r - 1
  · obtain ⟨r, hr1, hr2, hr⟩ := hex
    apply length_le_three_of_roots n r hn
    intro b hb1 hb2 hb
    rw [dvd_square_pred (by omega)] at hr hb
    have hn' : ((P*Q : Nat) : Int) = (n : Int) := rfl
    have := roots_of_rigid_product hc hP hQ hn' r b (by omega) (by omega) (by omega)
      (by omega) hr hb (by omega) (by omega)
    omega
  · apply length_le_three_of_roots n 1 hn
    intro b hb1 hb2 hb
    by_cases h : b = 1 ∨ b = n - 1
    · omega
    exact (hex ⟨b, by omega, by omega, hb⟩).elim


theorem odd_prime_mod_two {p : Nat} (hp : IsPrime p) (h2 : 2 < p) : p % 2 = 1 := by
  rcases (show p % 2 = 0 ∨ p % 2 = 1 by omega) with h | h
  · rcases hp.2 2 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  · exact h

theorem odd_pow {p : Nat} (h : p % 2 = 1) (s : Nat) : p^s % 2 = 1 := by
  rw [Nat.pow_mod, h, Nat.one_pow]

theorem coprime_primes {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hpq : p ≠ q) :
    Nat.Coprime p q := by
  apply coprime_prime hp
  intro h
  rcases hq.2 p h with h' | h'
  · have := hp.1; omega
  · exact hpq h'

theorem coprime_two_odd {m : Nat} (h : m % 2 = 1) : Nat.Coprime 2 m := by
  rw [Nat.Coprime, Nat.gcd_rec, Nat.gcd_comm]
  simp [h]

/-- Conjecture 3.4 for n = 2^e p^s q^t with e ≤ 1 and p, q distinct odd primes
(s = 0 or t = 0 allowed). These are the n with at most two distinct odd prime
factors and v₂(n) ≤ 1. -/
theorem length_le_three_two_odd_primes (e p q s t : Nat) (he : e ≤ 1)
    (hp : IsPrime p) (hq : IsPrime q) (hp2 : 2 < p) (hq2 : 2 < q) (hpq : p ≠ q)
    (hn : 1 < 2^e * p^s * q^t) :
    let n := 2^e * p^s * q^t
    ((List.range n).filter
      (fun a => 1 ≤ a && (a * a - 1) % n == 0 && (n * n - 1) % a == 0)).length ≤ 3 := by
  have hcpq : Nat.Coprime (p^s) (q^t) := (coprime_primes hp hq hpq).pow s t
  have hq2' : Nat.Coprime 2 (q^t) := coprime_two_odd (odd_pow (odd_prime_mod_two hq hq2) t)
  have hPrig : Rigid (2^e * p^s) := by
    rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
    · simpa using rigid_prime_pow hp hp2 s
    · simpa using rigid_two_mul (rigid_prime_pow hp hp2 s) (odd_pow (odd_prime_mod_two hp hp2) s)
  have hc : Nat.Coprime (2^e * p^s) (q^t) := by
    apply Nat.Coprime.mul_left _ hcpq
    rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
    · simp
    · simpa using hq2'
  exact length_le_three_of_rigid_product _ _ hc hPrig (rigid_prime_pow hq hq2 t) hn

/-- Conjecture 3.4 for n = 4 p^s with p an odd prime. -/
theorem length_le_three_four_prime_pow (p s : Nat) (hp : IsPrime p) (hp2 : 2 < p) :
    let n := 4 * p^s
    ((List.range n).filter
      (fun a => 1 ≤ a && (a * a - 1) % n == 0 && (n * n - 1) % a == 0)).length ≤ 3 := by
  have hc : Nat.Coprime 4 (p^s) := by
    have : Nat.Coprime 2 (p^s) := coprime_two_odd (odd_pow (odd_prime_mod_two hp hp2) s)
    simpa using Nat.Coprime.pow_left 2 this
  have hpos : 0 < p^s := Nat.pos_of_ne_zero (by simp; omega)
  exact length_le_three_of_rigid_product 4 (p^s) hc rigid_four (rigid_prime_pow hp hp2 s)
    (by omega)

/-- If M is coprime to every odd number, square roots of 1 modulo 4M are ±1 modulo 2M. -/
theorem two_pow_roots (M : Nat) (hM : ∀ m : Nat, m % 2 = 1 → Nat.Coprime M m) (x : Int)
    (h : (4*(M : Int)) ∣ x*x - 1) :
    (2*(M : Int)) ∣ x - 1 ∨ (2*(M : Int)) ∣ x + 1 := by
  obtain ⟨y, rfl⟩ := odd_of_two_dvd (Int.dvd_trans ⟨2*M, by grind⟩ h)
  have e : (2*y+1)*(2*y+1) - 1 = 4*(y*(y+1)) := by grind
  rw [e] at h
  have h' : (M : Int) ∣ y*(y+1) := Int.dvd_of_mul_dvd_mul_left (by decide) h
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_natCast] at h'
  rcases (show y % 2 = 0 ∨ y % 2 = 1 by omega) with hy | hy
  · have hc : Nat.Coprime M (y+1).natAbs := hM _ (by omega)
    have h2 := hc.dvd_of_dvd_mul_right h'
    have h3 : (M : Int) ∣ y := Int.natAbs_dvd_natAbs.mp (by simpa using h2)
    obtain ⟨c, hc⟩ := h3
    exact .inl ⟨c, by rw [hc]; grind⟩
  · have hc : Nat.Coprime M y.natAbs := hM _ (by omega)
    have h2 := hc.dvd_of_dvd_mul_left h'
    have h3 : (M : Int) ∣ y + 1 := Int.natAbs_dvd_natAbs.mp (by simpa using h2)
    obtain ⟨c, hc⟩ := h3
    exact .inr ⟨c, by grind⟩

/-- Conjecture 3.4 for powers of two. -/
theorem length_le_three_two_pow (e : Nat) (he : 1 ≤ e) :
    let n := 2^e
    ((List.range n).filter
      (fun a => 1 ≤ a && (a * a - 1) % n == 0 && (n * n - 1) % a == 0)).length ≤ 3 := by
  intro n
  rcases (show e = 1 ∨ 2 ≤ e by omega) with rfl | he2
  · decide
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 2 := ⟨e - 2, by omega⟩
  have hM : ∀ m : Nat, m % 2 = 1 → Nat.Coprime (2^k) m :=
    fun m hm => Nat.Coprime.pow_left k (coprime_two_odd hm)
  have hpos : 0 < 2^k := Nat.two_pow_pos k
  have hn : n = 4*2^k := by
    show 2^(k+2) = 4*2^k
    rw [Nat.pow_add]; omega
  generalize 2^k = M at hM hpos hn
  apply length_le_three_of_roots n (2*M + 1) (by omega)
  intro b hb1 hb2 hb
  rw [dvd_square_pred hb1, hn] at hb
  have hb' : (4*(M : Int)) ∣ (b : Int)*b - 1 := by simpa using hb
  have hlt : (b : Int) < 4*(M : Int) := by omega
  by_cases hb1' : b = 1
  · exact .inl hb1'
  by_cases hbn : b = n - 1
  · exact .inr (.inr (.inr hbn))
  have hb0 : (1 : Int) < b := by omega
  have hb3 : (b : Int) + 1 < 4*(M : Int) := by omega
  rcases two_pow_roots M hM b hb' with h | h
  · have l1 : -(2*(M : Int)) < (b : Int) - 1 - 2*(M : Int) := by omega
    have l2 : (b : Int) - 1 - 2*(M : Int) < 2*(M : Int) := by omega
    have := small_int (Int.dvd_sub h (Int.dvd_refl _)) l1 l2
    omega
  · have l1 : -(2*(M : Int)) < (b : Int) + 1 - 2*(M : Int) := by omega
    have l2 : (b : Int) + 1 - 2*(M : Int) < 2*(M : Int) := by omega
    have := small_int (Int.dvd_sub h (Int.dvd_refl _)) l1 l2
    omega


/-- The frozen statement reduces to moduli with more than four square roots of 1. -/
theorem frozen_of_many_roots
    (h : ∀ n : Nat, 1 < n → 4 < (unitRoots n).length → (roots n).length ≤ 3) :
    AutoMath.Statements.SquareRootsOfUnityChains := by
  intro n hn
  by_cases hc : (unitRoots n).length ≤ 4
  · exact length_le_three_of_unitRoots n hn hc
  · exact h n hn (by omega)

end AutoMath.SquareRootsOfUnityComplement
