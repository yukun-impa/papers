import AutoMath.SquareRootsOfUnityThreePrimes

/-!
Cherukupally, arXiv:2603.17434v1, Conjecture 3.4 for n = cM with
M a product of three pairwise coprime odd prime powers and n ≥ 2²³c⁴⁸.
Only M needs a missing pair of signs. No restriction on gcd(c,M).
-/
namespace AutoMath.SquareRootsOfUnityCofactor

open AutoMath.SquareRootsOfUnityEvenSquare
open AutoMath.SquareRootsOfUnityThreePrimes
open AutoMath.SquareRootsOfUnityIndexThree (G_three cube pell)
open AutoMath.SquareRootsOfUnityComplement (IsPrime roots mem_roots roots_nodup)

private theorem term_mono {k : Int} (hk : 3 ≤ k) {a b : Nat} (h : a ≤ b) :
    G a k ≤ G b k := by
  induction h with
  | refl => exact Int.le_refl _
  | step _ ih => exact Int.le_trans ih (pos k hk _).1.2

/-- The cubic and quartic estimates hold right down to base three. -/
theorem initial_bounds {k : Int} (hk : 3 ≤ k) :
    k^3 ≤ 2 * G 3 k ∧ k^4 ≤ 2 * G 4 k := by
  have sq := Int.mul_self_le_mul_self (by decide : (0 : Int) ≤ 3) hk
  have h₃ := Int.mul_nonneg (by omega : 0 ≤ k) (by omega : 0 ≤ k*k-4)
  have h₄ := Int.mul_nonneg (by omega : 0 ≤ k*k) (by omega : 0 ≤ k*k-6)
  have e₃ : 2 * G 3 k = k^3 + k*(k*k-4) := by simp only [G]; grind
  have e₄ : 2 * G 4 k = k^4 + (k*k)*(k*k-6) + 2 := by simp only [G]; grind
  omega

/-- Even if j is large, the smaller base cannot have index three. -/
theorem collision_bounds {n k l : Int} {i j : Nat}
    (hi : 3 ≤ i) (hj : 3 ≤ j) (hk : 3 ≤ k) (hkl : k < l)
    (ha : n = G i k) (hb : n = G j l) :
    4 ≤ i ∧ k^4 ≤ 2*n ∧ l^3 ≤ 2*n := by
  have hl : 3 ≤ l := by omega
  have lower := term_mono hl hj
  have h₄ : 4 ≤ i := by
    by_cases h : i = 3
    · subst i
      have kk := Int.mul_self_le_mul_self (by decide : (0 : Int) ≤ 3) hk
      have kl := Int.mul_self_le_mul_self (by omega : 0 ≤ k) (Int.le_of_lt hkl)
      have lt : k*(k*k-2) < l*(l*l-2) :=
        Int.mul_lt_mul hkl (by omega) (by omega) (by omega)
      rw [G_three, cube] at ha lower
      omega
    omega
  have := term_mono hk h₄
  have := (initial_bounds hk).2
  have := (initial_bounds hl).1
  omega

/-- The exponents 3 and 8 on the two growth bounds cost eleven
powers of n. The twelfth pays for the entire cofactor. -/
theorem twelfth_bound {n c k l : Nat} (hc : 1 ≤ c) (hk : 3 ≤ k) (hkl : k < l)
    (h₄ : k^4 ≤ 2*n) (h₃ : l^3 ≤ 2*n) (hlarge : 2^23*c^48 ≤ n) :
    c^4 * (k*l*(k+l)) < n := by
  have lt : k*l*(k+l) < 2*(k*l^2) := by
    have eq : 2*(k*l^2) = k*l*(l+l) := by rw [Nat.pow_two, ← Nat.two_mul]; ac_rfl
    rw [eq]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos (by omega) (by omega))
  apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left lt (Nat.pow_pos hc))
  apply (Nat.pow_le_pow_iff_left (by decide : 12 ≠ 0)).mp
  calc
    _ = c^48 * (2^12 * ((k^4)^3 * (l^3)^8)) := by
      simp only [Nat.mul_pow, ← Nat.pow_mul]
    _ ≤ c^48 * (2^12 * ((2*n)^3 * (2*n)^8)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul (Nat.pow_le_pow_left h₄ 3) (Nat.pow_le_pow_left h₃ 8)))
    _ = 2^23*c^48 * n^11 := by
      rw [← Nat.pow_add, Nat.mul_pow, ← Nat.mul_assoc (2^12), ← Nat.pow_add]
      ac_rfl
    _ ≤ n * n^11 := Nat.mul_le_mul_right _ hlarge
    _ = n^12 := Nat.pow_succ'.symm

/-- Scale both bases by c to use the original product bound at M. -/
theorem scaled_size {n c M : Nat} {k l : Int} (he : n = c*M)
    (hc : 1 ≤ c) (hlarge : 2^23*c^48 ≤ n) (hk : 3 ≤ k) (hkl : k < l)
    (h₄ : k^4 ≤ 2*(n : Int)) (h₃ : l^3 ≤ 2*(n : Int)) :
    1 < M ∧ k*c*(l*c)*(k*c+l*c) < (M : Int) := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, k = (K : Int) := ⟨k.toNat, by omega⟩
  obtain ⟨L, rfl⟩ : ∃ L : Nat, l = (L : Int) := ⟨l.toNat, by omega⟩
  norm_cast at hk hkl h₄ h₃ ⊢
  have size := twelfth_bound hc hk hkl h₄ h₃ hlarge
  have scaled : K*c*(L*c)*(K*c+L*c) < M := by
    apply Nat.lt_of_mul_lt_mul_left (a := c)
    rw [← he, ← Nat.add_mul]
    rw [show c*(K*c*(L*c)*((K+L)*c)) = c^4*(K*L*(K+L)) by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      ac_rfl]
    exact size
  have kp := Nat.mul_pos (by omega : 0 < K) hc
  have lp := Nat.mul_pos (by omega : 0 < L) hc
  have := Nat.mul_pos (Nat.mul_pos kp lp) (Nat.add_pos_left kp (L*c))
  omega

-- Adapt the private trace and list arguments of ThreePrimes. The traces
-- are taken at n, but the two lifts and the product bound are taken at M.
private structure Trace (n : Nat) (k v : Int) : Prop where
  base : 3 ≤ k
  term : ∃ i : Nat, 3 ≤ i ∧ (n : Int) = G i k
  lower : 2 < v
  upper : v+2 < k*n
  eqn : v*v - 4 = (k*k-4)*n*n

private theorem Trace.dvd {n c M : Nat} {k v : Int} (a : Trace n k v)
    (he : n = c*M) : ((M^2 : Nat) : Int) ∣ v*v-4 := by
  rw [a.eqn, he, Int.natCast_mul, Int.natCast_pow]
  exact ⟨(k*k-4)*c*c, by grind⟩

private theorem Trace.lt {n : Nat} {k l v w : Int} (hn : 1 < n)
    (a : Trace n k v) (b : Trace n l w) (hkl : k < l) : v < w := by
  have np : (0 : Int) < n := by omega
  have hk := a.base
  have h := Int.mul_self_lt_mul_self (by omega : 0 ≤ k) hkl
  have h' := Int.mul_lt_mul_of_pos_right
    (Int.mul_lt_mul_of_pos_right (by omega : k*k-4 < l*l-4) np) np
  rw [← a.eqn, ← b.eqn] at h'
  have hw := b.lower
  by_cases hwv : w ≤ v
  · have := Int.mul_self_le_mul_self (by omega) hwv
    omega
  omega

private theorem Trace.unique {n : Nat} {k v w : Int}
    (a : Trace n k v) (b : Trace n k w) : v = w := by
  have av := a.lower
  have bw := b.lower
  have eq := a.eqn.trans b.eqn.symm
  apply Int.eq_of_mul_eq_mul_left (by omega : v+w ≠ 0)
  grind

private theorem no_ordered_pair {n c M : Nat} (hn : 1 < n)
    (he : n = c*M) (hc : 1 ≤ c) (hlarge : 2^23*c^48 ≤ n) (h : FourthPowerProperty M)
    {k l v w : Int} (a : Trace n k v) (b : Trace n l w) (hkl : k < l) : False := by
  obtain ⟨i, hi, ha⟩ := a.term
  obtain ⟨j, hj, hb⟩ := b.term
  obtain ⟨_, h₄, h₃⟩ := collision_bounds hi hj a.base hkl ha hb
  obtain ⟨hm, size⟩ := scaled_size he hc hlarge a.base hkl h₄ h₃
  obtain ⟨x, y, hx, hy, hd⟩ := h v w (a.dvd he) (b.dvd he)
  have up {t z : Int} (hz : z+2 < t*n) : z+2 < t*c*M := by
    rw [Int.mul_assoc, ← Int.natCast_mul, ← he]
    exact hz
  obtain ⟨hp, hlt⟩ := product_bounds hm a.lower (a.lt hn b hkl)
    (up a.upper) (up b.upper) size hx hy
  have d := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_natCast] at d
  exact Nat.not_le_of_lt hlt (Nat.le_of_dvd hp d)

open AutoMath.SquareRootsOfUnityOddSquare (V_eq_G)
open AutoMath.SquareRootsOfUnitySquareList (chain_of_mutual roots_eq_three)

private theorem trace_of_mutual {n a : Nat}
    (hns : ¬ ∃ s : Nat, 3 ≤ s ∧ n = s*s-1)
    (ha : 1 < a) (han : a < n-1) (hn : n ∣ a*a-1) (hd : a ∣ n*n-1) :
    ∃ k : Int, Trace n k (k*n-2*a) := by
  obtain ⟨i, k, hi, hk, h₁, h₂⟩ := chain_of_mutual ha han hn hd
  have hi' : 3 ≤ i := by
    by_cases he : i = 2
    · subst i
      change (a : Int) = k at h₁
      change (n : Int) = k*k-1 at h₂
      rw [← h₁, ← Int.natCast_mul] at h₂
      exact False.elim (hns ⟨a, by omega, by omega⟩)
    omega
  refine ⟨k, hk, ⟨i, hi', h₂⟩, ?_, by omega, ?_⟩
  · have := Int.mul_le_mul_of_nonneg_right hk (Int.natCast_nonneg n)
    omega
  · cases i with
    | zero => omega
    | succ j =>
      change (a : Int) = G j k at h₁
      have e := pell (j+1) k
      rw [(V_eq_G j k).1, G_step j, ← h₂, ← h₁] at e
      grind

/-- The sign condition need only hold on the divisor M of n. -/
theorem length_of_large_divisor {n c M : Nat} (hn : 1 < n)
    (he : n = c*M) (hc : 1 ≤ c) (hlarge : 2^23*c^48 ≤ n) (h : FourthPowerProperty M) :
    (roots n).length ≤ 3 := by
  by_cases hs : ∃ s : Nat, 3 ≤ s ∧ n = s*s-1
  · obtain ⟨s, hs, rfl⟩ := hs
    exact Nat.le_of_eq (SquareRootsOfUnitySquareList.length_square_sub_one s hs)
  by_cases hex : ∃ b : Nat, 1 < b ∧ b < n-1 ∧ n ∣ b*b-1 ∧ b ∣ n*n-1
  · obtain ⟨b, hb, hbn, hb₁, hb₂⟩ := hex
    obtain ⟨l, B⟩ := trace_of_mutual hs hb hbn hb₁ hb₂
    have eq : roots n = [1, b, n-1] := by
      apply roots_eq_three hb hbn hb₁ hb₂
      intro a ha han ha₁ ha₂
      obtain ⟨k, A⟩ := trace_of_mutual hs ha han ha₁ ha₂
      by_cases hkl : k < l
      · exact (no_ordered_pair hn he hc hlarge h A B hkl).elim
      by_cases hlk : l < k
      · exact (no_ordered_pair hn he hc hlarge h B A hlk).elim
      have eqkl : k = l := by omega
      subst k
      have := A.unique B
      omega
    rw [eq]
    exact Nat.le_refl _
  · have sub : roots n ⊆ [1, n-1] := by
      intro a hmem
      obtain ⟨hlt, hle, ha₁, ha₂⟩ := mem_roots.mp hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      by_cases hi : 1 < a ∧ a < n-1
      · exact (hex ⟨a, hi.1, hi.2, ha₁, ha₂⟩).elim
      omega
    exact Nat.le_trans ((roots_nodup n).length_le_of_subset sub) (by decide : 2 ≤ 3)

/-- The frozen filter for n = cM, n ≥ 2²³c⁴⁸, where M is a product
of three pairwise coprime odd prime powers. Exponents may vanish.
The cofactor may be even and may share prime divisors with M. -/
theorem length_le_three_cofactor (n c M p q r i j k : Nat) (hn : 1 < n)
    (hnm : n = c*M) (hc : 1 ≤ c) (hlarge : 2^23*c^48 ≤ n)
    (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r)
    (hp2 : 2 < p) (hq2 : 2 < q) (hr2 : 2 < r)
    (he : M = p^i*q^j*r^k)
    (hpq : Nat.Coprime (p^i) (q^j)) (hpr : Nat.Coprime (p^i) (r^k))
    (hqr : Nat.Coprime (q^j) (r^k)) :
    ((List.range n).filter
      (fun a => 1 ≤ a && (a * a - 1) % n == 0 && (n * n - 1) % a == 0)).length ≤ 3 := by
  apply length_of_large_divisor hn hnm hc hlarge
  rw [he]
  exact divisor_three_powers hp hq hr hp2 hq2 hr2 hpq hpr hqr

end AutoMath.SquareRootsOfUnityCofactor
