import AutoMath.SquareRootsOfUnityThreePrimes

/-!
Cherukupally, arXiv:2603.17434v1, Conjecture 3.4 for odd n with an interior mutual divisor a
for which one of gcd(n,a−1), gcd(n,a+1) is a prime power. Only that
part requires a common sign for the second trace.
-/
namespace AutoMath.SquareRootsOfUnityPrimePowerGcd

open AutoMath.SquareRootsOfUnityComplement
open AutoMath.SquareRootsOfUnityThreePrimes

/-- The two parts exhaust n, since their gcd divides both n and 2. -/
theorem gcd_split {n a : Nat} (ho : n % 2 = 1) (ha : 1 < a) (hd : n ∣ a*a-1) :
    n = Nat.gcd n (a-1) * Nat.gcd n (a+1) ∧
    Nat.Coprime (Nat.gcd n (a-1)) (Nat.gcd n (a+1)) := by
  have hl := Nat.gcd_dvd_left n (a-1)
  have hr := Nat.gcd_dvd_left n (a+1)
  have hc : Nat.Coprime (Nat.gcd n (a-1)) (Nat.gcd n (a+1)) := by
    have hm := Nat.gcd_dvd_left (Nat.gcd n (a-1)) (Nat.gcd n (a+1))
    have hp := Nat.gcd_dvd_right (Nat.gcd n (a-1)) (Nat.gcd n (a+1))
    have d := Nat.dvd_sub (Nat.dvd_trans hp (Nat.gcd_dvd_right _ _))
      (Nat.dvd_trans hm (Nat.gcd_dvd_right _ _))
    rw [show a+1-(a-1) = 2 by omega] at d
    exact ((coprime_two_odd ho).symm.coprime_dvd_left (Nat.dvd_trans hm hl)).eq_one_of_dvd d
  refine ⟨Nat.dvd_antisymm (Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr ?_)
    (hc.mul_dvd_of_dvd_of_dvd hl hr), hc⟩
  rw [Nat.mul_comm, ← Nat.mul_self_sub_mul_self_eq]
  exact hd

private theorem restrict_square {Q n : Nat} {z : Int} (hQ : Q ∣ n)
    (hz : ((n^2 : Nat) : Int) ∣ z) : ((Q^2 : Nat) : Int) ∣ z :=
  Int.dvd_trans (Int.ofNat_dvd.mpr ((Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mpr hQ)) hz

/-- An already known sign lifts even on a composite part. Subtract
the square of the error from the Pell congruence and cancel 4. -/
theorem lift_sign {n Q : Nat} {v s : Int} (ho : n % 2 = 1) (hQ : Q ∣ n)
    (hs : Sign s) (hv : ((n^2 : Nat) : Int) ∣ v*v-4) (h : (Q : Int) ∣ v-2*s) :
    ((Q^2 : Nat) : Int) ∣ v-2*s := by
  have d := restrict_square hQ hv
  have e : ((Q^2 : Nat) : Int) ∣ (v-2*s)*(v-2*s) := by
    rw [Nat.pow_two, Int.natCast_mul]
    exact Int.mul_dvd_mul h h
  have t : ((Q^2 : Nat) : Int) ∣ 4*(v-2*s) := by
    rcases hs with rfl | rfl
    · rw [show 4*(v-2*1) = (v*v-4) - (v-2*1)*(v-2*1) by grind]
      exact Int.dvd_sub d e
    · rw [show 4*(v-2*(-1)) = (v-2*(-1))*(v-2*(-1)) - (v*v-4) by grind]
      exact Int.dvd_sub e d
  have hc := ((coprime_two_odd ho).symm.coprime_dvd_left hQ).pow 2 2
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast] at t ⊢
  rw [Int.natAbs_mul] at t
  exact hc.dvd_of_dvd_mul_left t

/-- No sign for w is needed on B. One factor supplies B² and the
other two together supply another B². -/
theorem unrestricted_dvd {B : Nat} {v w x y : Int} (hy : Sign y)
    (hv : ((B^2 : Nat) : Int) ∣ v+2*x) (hw : ((B^2 : Nat) : Int) ∣ w*w-4) :
    ((B^4 : Nat) : Int) ∣ product v w x y := by
  have eq : (w+2*y)*(v+x*y*w) = (w+2*y)*(v+2*x) + x*y*(w*w-4) := by
    rcases hy with rfl | rfl <;> grind
  unfold product
  rw [show B^4 = B^2 * B^2 from Nat.pow_add B 2 2, Int.natCast_mul,
    Int.mul_assoc (v+2*x), eq]
  exact Int.mul_dvd_mul hv (Int.dvd_add (Int.dvd_mul_of_dvd_right hv)
    (Int.dvd_mul_of_dvd_right hw))

/-- The first trace has opposite signs on A and B. The second trace
is constrained to a single sign only on A. -/
theorem two_part_dvd {n A B : Nat} {v w x t : Int} (ho : n % 2 = 1)
    (he : n = A*B) (hc : Nat.Coprime A B) (hx : Sign x) (ht : Sign t)
    (hv : ((n^2 : Nat) : Int) ∣ v*v-4) (hw : ((n^2 : Nat) : Int) ∣ w*w-4)
    (ha : (A : Int) ∣ v-2*x) (hb : (B : Int) ∣ v+2*x) (htw : (A : Int) ∣ w-2*t) :
    ((n^4 : Nat) : Int) ∣ product v w x (-t) := by
  have da : A ∣ n := he ▸ Nat.dvd_mul_right _ _
  have db : B ∣ n := he ▸ Nat.dvd_mul_left _ _
  have hA : Lift A v w x t :=
    ⟨hx, ht, lift_sign ho da hx hv ha, lift_sign ho da ht hw htw⟩
  have hy : Sign (-t) := by unfold Sign at *; omega
  have ne : (x,-t) ≠ (x,t) := by simp; unfold Sign at ht; omega
  have hB := lift_sign ho db (show Sign (-x) by unfold Sign at *; omega) hv
    (by rw [show v-2*(-x) = v+2*x by omega]; exact hb)
  rw [show v-2*(-x) = v+2*x by omega] at hB
  rw [he, Nat.mul_pow]
  exact crt (hc.pow 4 4) (factor_dvd hA hx hy ne)
    (unrestricted_dvd hy hB (restrict_square db hw))

private theorem trace_mod {n Q a : Nat} {x : Int} (k : Int)
    (hd : Q ∣ n) (h : (Q : Int) ∣ (a : Int)+x) :
    (Q : Int) ∣ k*n-2*a-2*x := by
  rw [show k*n-2*a-2*x = k*n-2*((a : Int)+x) by omega]
  exact Int.dvd_sub (Int.dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hd))
    (Int.dvd_mul_of_dvd_right h)

/-- A single sign for b on the whole modulus Q. -/
def SingleSign (Q b : Nat) : Prop :=
  (Q : Int) ∣ (b : Int)-1 ∨ (Q : Int) ∣ (b : Int)+1

/-- Orient the parts so that b has a single sign modulo A. -/
private theorem product_of_gcd {n a b : Nat} {k l : Int}
    (ho : n % 2 = 1) (ha : 1 < a) (ha' : n ∣ a*a-1)
    (hr : SingleSign (Nat.gcd n (a-1)) b ∨ SingleSign (Nat.gcd n (a+1)) b)
    (hv : ((n^2 : Nat) : Int) ∣ (k*n-2*a)*(k*n-2*a)-4)
    (hw : ((n^2 : Nat) : Int) ∣ (l*n-2*b)*(l*n-2*b)-4) :
    ∃ x y, Sign x ∧ Sign y ∧
      ((n^4 : Nat) : Int) ∣ product (k*n-2*a) (l*n-2*b) x y := by
  obtain ⟨he, hc⟩ := gcd_split ho ha ha'
  have hm := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right n (a-1))
  have hp := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right n (a+1))
  rw [Int.ofNat_sub (by omega : 1 ≤ a), Int.natCast_one] at hm
  rw [Int.natCast_add, Int.natCast_one] at hp
  obtain ⟨A, B, x, eq, cp, signAtA, sx, ax, bx⟩ :
      ∃ (A B : Nat) (x : Int), n = A*B ∧ Nat.Coprime A B ∧ SingleSign A b ∧
        Sign x ∧ (A : Int) ∣ (a : Int)+x ∧ (B : Int) ∣ (a : Int)+(-x) := by
    rcases hr with h | h
    · exact ⟨_, _, -1, he, hc, h, .inr rfl, by simpa [Int.sub_eq_add_neg] using hm,
        by simpa using hp⟩
    · rw [Nat.mul_comm] at he
      exact ⟨_, _, 1, he, hc.symm, h, .inl rfl, hp, by simpa [Int.sub_eq_add_neg] using hm⟩
  have da : A ∣ n := eq ▸ Nat.dvd_mul_right _ _
  have db : B ∣ n := eq ▸ Nat.dvd_mul_left _ _
  obtain ⟨t, st, bt⟩ : ∃ t, Sign t ∧ (A : Int) ∣ (b : Int)+t := by
    rcases signAtA with h | h
    · exact ⟨-1, .inr rfl, by simpa [Int.sub_eq_add_neg] using h⟩
    · exact ⟨1, .inl rfl, h⟩
  have d := trace_mod k db bx
  rw [show k*n-2*a-2*(-x) = k*n-2*a+2*x by omega] at d
  exact ⟨x, -t, sx, by unfold Sign at st ⊢; omega,
    two_part_dvd ho eq cp sx st hv hw (trace_mod k da ax) d (trace_mod l da bt)⟩

open AutoMath.SquareRootsOfUnityEvenSquare (G G_step)
open AutoMath.SquareRootsOfUnityOddSquare (V_eq_G)
open AutoMath.SquareRootsOfUnityIndexThree (pell)
open AutoMath.SquareRootsOfUnitySquareList (chain_of_mutual filter_square_sub_one roots_eq_three)

/-- The trace construction follows the private one in ThreePrimes. Here
we retain the distinguished entry when the two bases change order. -/
private structure Trace (n : Nat) (k v : Int) : Prop where
  base : 3 ≤ k
  term : ∃ i : Nat, 3 ≤ i ∧ (n : Int) = G i k
  lower : 2 < v
  upper : v+2 < k*n
  eqn : v*v-4 = (k*k-4)*n*n

private theorem trace_of_entry {n a : Nat} (hs : ¬ ∃ s : Nat, 3 ≤ s ∧ n = s*s-1)
    (ha : 1 < a) (han : a < n-1) (ha' : n ∣ a*a-1) (hd : a ∣ n*n-1) :
    ∃ k : Int, Trace n k (k*n-2*a) := by
  obtain ⟨i, k, hi, hk, haG, hnG⟩ := chain_of_mutual ha han ha' hd
  obtain ⟨j, rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
  change (a : Int) = G j k at haG
  have hj : 3 ≤ j+1 := by
    by_cases h : j = 1
    · subst j
      change (a : Int) = k at haG
      change (n : Int) = k*k-1 at hnG
      rw [← haG, ← Int.natCast_mul] at hnG
      exact (hs ⟨a, by omega, by omega⟩).elim
    omega
  have e := pell (j+1) k
  rw [(V_eq_G j k).1, G_step j, ← hnG, ← haG] at e
  have := Int.mul_le_mul_of_nonneg_right hk (Int.natCast_nonneg n)
  exact ⟨k, hk, ⟨_, hj, hnG⟩, by omega, by omega, by grind⟩

private theorem Trace.dvd {n : Nat} {k v : Int} (h : Trace n k v) :
    ((n^2 : Nat) : Int) ∣ v*v-4 := by
  rw [h.eqn, Int.natCast_pow]
  exact ⟨k*k-4, by grind⟩

private theorem ordered {n : Nat} {k l v w x y : Int} (hn : 1 < n)
    (a : Trace n k v) (b : Trace n l w) (hkl : k < l) (hx : Sign x) (hy : Sign y)
    (hd : ((n^4 : Nat) : Int) ∣ product v w x y) : False := by
  obtain ⟨i, hi, ei⟩ := a.term
  obtain ⟨j, hj, ej⟩ := b.term
  have sz := base_size hi hj a.base hkl (ei.symm.trans ej)
  rw [← ej] at sz
  have hvw : v < w := by
    have np : (0 : Int) < n := by omega
    have hk := a.base
    have := Int.mul_self_lt_mul_self (by omega : 0 ≤ k) hkl
    have gap := Int.mul_lt_mul_of_pos_right
      (Int.mul_lt_mul_of_pos_right (by omega : k*k-4 < l*l-4) np) np
    rw [← a.eqn, ← b.eqn] at gap
    have := b.lower
    by_cases h : w ≤ v
    · have := Int.mul_self_le_mul_self (by omega) h
      omega
    omega
  obtain ⟨pos, lt⟩ := product_bounds hn a.lower hvw a.upper b.upper sz hx hy
  have d := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_natCast] at d
  exact Nat.not_le_of_lt lt (Nat.le_of_dvd pos d)

/-- Swapping traces multiplies the product by xy, so the distinguished
entry a can be on either side of the base comparison. -/
private theorem trace_eq {n : Nat} {k l v w x y : Int} (hn : 1 < n)
    (a : Trace n k v) (b : Trace n l w) (hx : Sign x) (hy : Sign y)
    (hd : ((n^4 : Nat) : Int) ∣ product v w x y) : k = l ∧ v = w := by
  by_cases h : k < l
  · exact (ordered hn a b h hx hy hd).elim
  by_cases h' : l < k
  · have eq : product w v y x = x*y*product v w x y := by
      unfold product
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> grind
    apply False.elim
    apply ordered hn b a h' hy hx
    rw [eq]
    exact Int.dvd_mul_of_dvd_right hd
  have kl : k = l := by omega
  subst l
  have := a.lower
  have := b.lower
  have eq := a.eqn.trans b.eqn.symm
  refine ⟨rfl, Int.eq_of_mul_eq_mul_left (by omega : v+w ≠ 0) ?_⟩
  grind

/-- Distinct interior entries must split both parts of each other's
gcd decomposition, with no assumption on the number of prime factors. -/
theorem eq_of_single_sign {n a b : Nat} (ho : n % 2 = 1)
    (ha : 1 < a) (han : a < n-1) (ha' : n ∣ a*a-1) (da : a ∣ n*n-1)
    (hb : 1 < b) (hbn : b < n-1) (hb' : n ∣ b*b-1) (db : b ∣ n*n-1)
    (h : SingleSign (Nat.gcd n (a-1)) b ∨ SingleSign (Nat.gcd n (a+1)) b) :
    b = a := by
  by_cases hs : ∃ s : Nat, 3 ≤ s ∧ n = s*s-1
  · obtain ⟨s, hs, rfl⟩ := hs
    have eq : roots (s*s-1) = [1, s, s*s-1-1] := filter_square_sub_one s hs
    have ma := mem_roots.mpr ⟨by omega, by omega, ha', da⟩
    have mb := mem_roots.mpr ⟨by omega, by omega, hb', db⟩
    simp only [eq, List.mem_cons, List.not_mem_nil, or_false] at ma mb
    omega
  obtain ⟨k, A⟩ := trace_of_entry hs ha han ha' da
  obtain ⟨l, B⟩ := trace_of_entry hs hb hbn hb' db
  obtain ⟨x, y, hx, hy, hd⟩ := product_of_gcd ho ha ha' h A.dvd B.dvd
  obtain ⟨rfl, e⟩ := trace_eq (by omega) A B hx hy hd
  omega

/-- Positive powers of primes, using the project's Init-only definition of primality. -/
def PrimePower (m : Nat) : Prop :=
  ∃ p e : Nat, IsPrime p ∧ 1 ≤ e ∧ m = p^e

private theorem single_of_power {n Q b : Nat} (ho : n % 2 = 1)
    (hd : Q ∣ n) (hp : PrimePower Q) (hb : 1 < b) (hb' : n ∣ b*b-1) :
    SingleSign Q b := by
  obtain ⟨p, e, hp, he, rfl⟩ := hp
  have hp2 : 2 < p := by
    have := hp.1
    have d := Nat.dvd_of_pow_dvd he hd
    by_cases h : p = 2
    · subst p
      have := Nat.mod_eq_zero_of_dvd d
      omega
    omega
  exact rigid_prime_pow hp hp2 e b
    ((dvd_square_pred (by omega : 1 ≤ b)).mp (Nat.dvd_trans hd hb'))

/-- The specified interior member gives the entire list in order. -/
theorem filter_eq_of_prime_power_gcd (n a : Nat) (ho : n % 2 = 1)
    (ha : 1 < a) (han : a < n-1) (ha' : n ∣ a*a-1) (da : a ∣ n*n-1)
    (hp : PrimePower (Nat.gcd n (a-1)) ∨ PrimePower (Nat.gcd n (a+1))) :
    (List.range n).filter
      (fun a => 1 ≤ a && (a * a - 1) % n == 0 && (n * n - 1) % a == 0) = [1, a, n-1] := by
  apply roots_eq_three ha han ha' da
  intro b hb hbn hb' db
  apply eq_of_single_sign ho ha han ha' da hb hbn hb' db
  rcases hp with h | h
  · exact .inl (single_of_power ho (Nat.gcd_dvd_left _ _) h hb hb')
  · exact .inr (single_of_power ho (Nat.gcd_dvd_left _ _) h hb hb')

/-- The frozen bound with no factorization or size condition on the other gcd. -/
theorem length_le_three_of_prime_power_gcd (n a : Nat) (ho : n % 2 = 1)
    (ha : 1 < a) (han : a < n-1) (ha' : n ∣ a*a-1) (da : a ∣ n*n-1)
    (hp : PrimePower (Nat.gcd n (a-1)) ∨ PrimePower (Nat.gcd n (a+1))) :
    ((List.range n).filter
      (fun a => 1 ≤ a && (a * a - 1) % n == 0 && (n * n - 1) % a == 0)).length ≤ 3 := by
  rw [filter_eq_of_prime_power_gcd n a ho ha han ha' da hp]
  exact Nat.le_refl _

end AutoMath.SquareRootsOfUnityPrimePowerGcd
