import AutoMath.SquareRootsOfUnityComplement
import AutoMath.SquareRootsOfUnityIndexThree
import AutoMath.SquareRootsOfUnitySquareList

/-!
Cherukupally, arXiv:2603.17434v1, Conjecture 3.4 for a product of
three pairwise coprime odd prime powers (exponents may vanish).
Two distinct interior entries would give two traces with all four
possible joint signs. See `length_le_three_odd_prime_powers` below.
-/
namespace AutoMath.SquareRootsOfUnityThreePrimes

open AutoMath.SquareRootsOfUnityComplement

def Sign (s : Int) : Prop := s = 1 ∨ s = -1

/-- The joint signs assigned to a factor Q. For Q = 1 any assignment works. -/
structure Lift (Q : Nat) (v w s t : Int) : Prop where
  left : Sign s
  right : Sign t
  dvd₁ : ((Q^2 : Nat) : Int) ∣ v - 2*s
  dvd₂ : ((Q^2 : Nat) : Int) ∣ w - 2*t

/-- Halve the trace modulo the odd modulus M to apply rigidity at 1. -/
private theorem half_sign {M : Nat} (hM : Rigid M) (ho : M % 2 = 1)
    {v : Int} (hv : (M : Int) ∣ v*v - 4) :
    ∃ s : Int, Sign s ∧ (M : Int) ∣ v - 2*s := by
  obtain ⟨u, hu⟩ : ∃ u : Int, 2*u = (M : Int)+1 := ⟨((M : Int)+1)/2, by omega⟩
  have h : (M : Int) ∣ (u*v)*(u*v) - 1 := by
    obtain ⟨d, hd⟩ := hv
    refine ⟨u*u*d + M + 2, ?_⟩
    calc
      _ = u*u*(v*v-4) + (2*u)*(2*u) - 1 := by grind
      _ = _ := by rw [hd, hu]; grind
  rcases hM (u*v) h with ⟨d, hd⟩ | ⟨d, hd⟩
  · exact ⟨1, .inl rfl, 2*d-v, by grind⟩
  · exact ⟨-1, .inr rfl, 2*d-v, by grind⟩

private theorem lift_factor {p e n : Nat} (hp : IsPrime p) (hp2 : 2 < p)
    (hd : p^e ∣ n) {v w : Int} (hv : ((n^2 : Nat) : Int) ∣ v*v - 4)
    (hw : ((n^2 : Nat) : Int) ∣ w*w - 4) : ∃ s t, Lift (p^e) v w s t := by
  have hm : Rigid ((p^e)^2) := by
    rw [← Nat.pow_mul]
    exact rigid_prime_pow hp hp2 _
  have ho := odd_pow (odd_pow (odd_prime_mod_two hp hp2) e) 2
  have d : (((p^e)^2 : Nat) : Int) ∣ ((n^2 : Nat) : Int) :=
    Int.ofNat_dvd.mpr ((Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mpr hd)
  obtain ⟨s, hs, h₁⟩ := half_sign hm ho (Int.dvd_trans d hv)
  obtain ⟨t, ht, h₂⟩ := half_sign hm ho (Int.dvd_trans d hw)
  exact ⟨s, t, hs, ht, h₁, h₂⟩

/-- If a occurs twice in the first column, use −a and avoid the
remaining second coordinate. Otherwise (a,−b) is missing. -/
private theorem missing {a b c d e f : Int}
    (ha : Sign a) (hb : Sign b) (hd : Sign d) (hf : Sign f) :
    ∃ x y, Sign x ∧ Sign y ∧ (x,y) ≠ (a,b) ∧ (x,y) ≠ (c,d) ∧ (x,y) ≠ (e,f) := by
  unfold Sign at *
  by_cases h : a = c
  · exact ⟨-a, -f, by omega, by omega, by simp; omega, by simp; omega, by simp; omega⟩
  by_cases h' : a = e
  · exact ⟨-a, -d, by omega, by omega, by simp; omega, by simp; omega, by simp; omega⟩
  exact ⟨a, -b, ha, by omega, by simp; omega, by simp; omega, by simp; omega⟩

def product (v w x y : Int) : Int := (v + 2*x)*(w + 2*y)*(v + x*y*w)

/-- Each differing coordinate makes its factor vanish modulo Q². When
only one differs, the mixed factor vanishes modulo Q² as well. -/
theorem factor_dvd {Q : Nat} {v w s t x y : Int} (h : Lift Q v w s t)
    (hx : Sign x) (hy : Sign y) (hne : (x,y) ≠ (s,t)) :
    ((Q^4 : Nat) : Int) ∣ product v w x y := by
  obtain ⟨hs, ht, h₁, h₂⟩ := h
  unfold Sign at *
  unfold product
  rw [show Q^4 = Q^2 * Q^2 from Nat.pow_add Q 2 2, Int.natCast_mul]
  by_cases hxs : x = s
  · have hyt : t = -y := by simp at hne; omega
    rw [← hxs] at h₁
    rw [hyt, show w - 2*(-y) = w + 2*y by omega] at h₂
    have mix : v + x*y*w = (v-2*x) + x*y*(w+2*y) := by
      rcases hy with rfl | rfl <;> grind
    rw [mix, Int.mul_assoc]
    exact Int.dvd_mul_of_dvd_right (Int.mul_dvd_mul h₂
      (Int.dvd_add h₁ (Int.dvd_mul_of_dvd_right h₂)))
  have hsx : s = -x := by omega
  rw [hsx, show v - 2*(-x) = v + 2*x by omega] at h₁
  by_cases hyt : y = t
  · rw [← hyt] at h₂
    have mix : v + x*y*w = (v+2*x) + x*y*(w-2*y) := by
      rcases hy with rfl | rfl <;> grind
    rw [mix]
    exact Int.mul_dvd_mul (Int.dvd_mul_of_dvd_left h₁)
      (Int.dvd_add h₁ (Int.dvd_mul_of_dvd_right h₂))
  have hty : t = -y := by omega
  rw [hty, show w - 2*(-y) = w + 2*y by omega] at h₂
  exact Int.dvd_mul_of_dvd_left (Int.mul_dvd_mul h₁ h₂)

/-- Combine the three fourth powers for any pair absent from the assignments. -/
theorem fourth_power_dvd {P Q R : Nat} (hpq : Nat.Coprime P Q)
    (hpr : Nat.Coprime P R) (hqr : Nat.Coprime Q R)
    {v w a b c d e f x y : Int}
    (hP : Lift P v w a b) (hQ : Lift Q v w c d) (hR : Lift R v w e f)
    (hx : Sign x) (hy : Sign y)
    (h₁ : (x,y) ≠ (a,b)) (h₂ : (x,y) ≠ (c,d)) (h₃ : (x,y) ≠ (e,f)) :
    (((P*Q*R)^4 : Nat) : Int) ∣ product v w x y := by
  rw [Nat.mul_pow, Nat.mul_pow]
  exact crt ((hpr.pow 4 4).mul_left (hqr.pow 4 4))
    (crt (hpq.pow 4 4) (factor_dvd hP hx hy h₁) (factor_dvd hQ hx hy h₂))
    (factor_dvd hR hx hy h₃)

/-- The property of n needed below, uniform in the two lifts. -/
def FourthPowerProperty (n : Nat) : Prop :=
  ∀ v w : Int, ((n^2 : Nat) : Int) ∣ v*v - 4 → ((n^2 : Nat) : Int) ∣ w*w - 4 →
    ∃ x y, Sign x ∧ Sign y ∧ ((n^4 : Nat) : Int) ∣ product v w x y

theorem divisor_three_powers {p q r i j k : Nat}
    (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r)
    (hp2 : 2 < p) (hq2 : 2 < q) (hr2 : 2 < r)
    (hpq : Nat.Coprime (p^i) (q^j)) (hpr : Nat.Coprime (p^i) (r^k))
    (hqr : Nat.Coprime (q^j) (r^k)) : FourthPowerProperty (p^i*q^j*r^k) := by
  intro v w hv hw
  obtain ⟨a, b, hP⟩ := lift_factor (e := i) hp hp2
    (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right _ _) _) hv hw
  obtain ⟨c, d, hQ⟩ := lift_factor (e := j) hq hq2
    (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left _ _) _) hv hw
  obtain ⟨e, f, hR⟩ := lift_factor (e := k) hr hr2 (Nat.dvd_mul_left _ _) hv hw
  obtain ⟨x, y, hx, hy, u, z, t⟩ := missing (c := c) (e := e)
    hP.left hP.right hQ.right hR.right
  exact ⟨x, y, hx, hy, fourth_power_dvd hpq hpr hqr hP hQ hR hx hy u z t⟩

/-- The mixed factor can be negative, but cannot be zero since v < w. -/
theorem product_bounds {n : Nat} {k l v w x y : Int} (hn : 1 < n)
    (hv : 2 < v) (hvw : v < w) (h₁ : v+2 < k*n) (h₂ : w+2 < l*n)
    (hsize : k*l*(k+l) < n) (hx : Sign x) (hy : Sign y) :
    0 < (product v w x y).natAbs ∧ (product v w x y).natAbs < n^4 := by
  have hxy : Sign (x*y) := by
    unfold Sign
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
  have mix : v+x*y*w = v+w ∨ v+x*y*w = v-w := by
    rcases hxy with h | h <;> rw [h] <;> simp [Int.sub_eq_add_neg]
  unfold Sign at hx hy
  have A : 0 < (v+2*x).natAbs ∧ ((v+2*x).natAbs : Int) < k*n := by omega
  have B : 0 < (w+2*y).natAbs ∧ ((w+2*y).natAbs : Int) < l*n := by omega
  have C : 0 < (v+x*y*w).natAbs ∧ ((v+x*y*w).natAbs : Int) < (k+l)*n := by
    rw [Int.add_mul]; omega
  unfold product
  rw [Int.natAbs_mul, Int.natAbs_mul]
  refine ⟨Nat.mul_pos (Nat.mul_pos A.1 B.1) C.1, ?_⟩
  have ab := Int.mul_lt_mul A.2 (Int.le_of_lt B.2) (by omega) (by omega)
  have abc := Int.mul_lt_mul ab (Int.le_of_lt C.2) (by omega)
    (Int.mul_nonneg (by omega) (by omega))
  have np : (0 : Int) < n := by omega
  have top : k*n*(l*n)*((k+l)*n) < ((n^4 : Nat) : Int) := by
    calc
      _ = k*l*(k+l)*((n : Int)*n*n) := by grind
      _ < (n : Int)*(n*n*n) :=
        Int.mul_lt_mul_of_pos_right hsize (Int.mul_pos (Int.mul_pos np np) np)
      _ = _ := by rw [Int.natCast_pow]; grind
  have h := Int.lt_trans abc top
  rw [← Int.natCast_mul, ← Int.natCast_mul] at h
  omega

open AutoMath.SquareRootsOfUnityEvenSquare
open AutoMath.SquareRootsOfUnityIndexThree (G_three cube large_base pell)

private theorem fourth_lower_bound {l : Int} (hl : 4 ≤ l) : l*(2*l*l) < G 4 l := by
  have h := Int.mul_le_mul_of_nonneg_right hl (by omega : 0 ≤ l)
  have t := Int.mul_le_mul_of_nonneg_left (by omega : 2*l+3 ≤ l*l) (by omega : 0 ≤ l*l)
  have e : G 4 l = l*(2*l*l) + l*l*(l*l) - l*l*(2*l+3) + 1 := by
    simp only [G]
    grind
  omega

/-- A collision away from index two has enough room for the product
estimate. Only the cubic at the larger base requires separation. -/
theorem base_size {i j : Nat} {k l : Int} (hi : 3 ≤ i) (hj : 3 ≤ j)
    (hk : 3 ≤ k) (hkl : k < l) (hit : G i k = G j l) :
    k*l*(k+l) < G j l := by
  have lp : 0 < l := by omega
  have klp := Int.mul_pos (by omega : 0 < k) lp
  have up : k*l*(k+l) ≤ l*(2*k*l) := by
    rw [show l*(2*k*l) = k*l*(l+l) by grind]
    exact Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  apply Int.lt_of_le_of_lt up
  by_cases h3 : j = 3
  · subst j
    have hi' : 3 < i := by
      by_cases he : i = 3
      · subst i
        have kk := Int.mul_self_le_mul_self (by decide : (0:Int) ≤ 3) hk
        have kl := Int.mul_self_le_mul_self (by omega : 0 ≤ k) (Int.le_of_lt hkl)
        have lt : cube k < cube l :=
          Int.mul_lt_mul hkl (by omega : k*k-2 ≤ l*l-2) (by omega) (by omega)
        rw [G_three, G_three] at hit
        omega
      omega
    have sep := large_base i hi' k l hk (by omega) hit
    have bound := Int.mul_le_mul_of_nonneg_right (by omega : 2*k ≤ l-1) (Int.le_of_lt lp)
    rw [Int.sub_mul, Int.one_mul] at bound
    rw [G_three]
    exact Int.mul_lt_mul_of_pos_left (by omega : 2*k*l < l*l-2) lp
  have step : l*(2*k*l) ≤ l*(2*l*l) :=
    Int.mul_le_mul_of_nonneg_left
      (Int.mul_le_mul_of_nonneg_right (by omega : 2*k ≤ 2*l) (by omega)) (by omega)
  have lower : G 4 l ≤ G j l := by
    have h4 : 4 ≤ j := by omega
    clear hit hj h3
    induction h4 with
    | refl => exact Int.le_refl _
    | step _ ih => exact Int.le_trans ih (pos l (by omega) _).1.2
  exact Int.lt_of_le_of_lt step (Int.lt_of_lt_of_le (fourth_lower_bound (by omega)) lower)

private structure Trace (n : Nat) (k v : Int) : Prop where
  base : 3 ≤ k
  term : ∃ i : Nat, 3 ≤ i ∧ (n : Int) = G i k
  lower : 2 < v
  upper : v+2 < k*n
  eqn : v*v - 4 = (k*k-4)*n*n

private theorem Trace.dvd {n : Nat} {k v : Int} (h : Trace n k v) :
    ((n^2 : Nat) : Int) ∣ v*v-4 := by
  rw [h.eqn, Int.natCast_pow]
  exact ⟨k*k-4, by grind⟩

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

private theorem no_ordered_pair {n : Nat} (hn : 1 < n) (h : FourthPowerProperty n)
    {k l v w : Int} (a : Trace n k v) (b : Trace n l w) (hkl : k < l) : False := by
  obtain ⟨i, hi, ha⟩ := a.term
  obtain ⟨j, hj, hb⟩ := b.term
  have size := base_size hi hj a.base hkl (ha.symm.trans hb)
  rw [← hb] at size
  obtain ⟨x, y, hx, hy, hd⟩ := h v w a.dvd b.dvd
  obtain ⟨hp, hlt⟩ := product_bounds hn a.lower (a.lt hn b hkl) a.upper b.upper size hx hy
  have d := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_natCast] at d
  exact Nat.not_le_of_lt hlt (Nat.le_of_dvd hp d)

open AutoMath.SquareRootsOfUnityOddSquare (V_eq_G)
open AutoMath.SquareRootsOfUnitySquareList (chain_of_mutual filter_square_sub_one roots_eq_three)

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

private theorem length_of_fourth_power {n : Nat} (hn : 1 < n) (h : FourthPowerProperty n) :
    (roots n).length ≤ 3 := by
  by_cases hs : ∃ s : Nat, 3 ≤ s ∧ n = s*s-1
  · obtain ⟨s, hs, rfl⟩ := hs
    have eq : roots (s*s-1) = [1, s, s*s-1-1] := filter_square_sub_one s hs
    rw [eq]
    exact Nat.le_refl _
  by_cases hex : ∃ b : Nat, 1 < b ∧ b < n-1 ∧ n ∣ b*b-1 ∧ b ∣ n*n-1
  · obtain ⟨b, hb, hbn, hb₁, hb₂⟩ := hex
    obtain ⟨l, B⟩ := trace_of_mutual hs hb hbn hb₁ hb₂
    have eq : roots n = [1, b, n-1] := by
      apply roots_eq_three hb hbn hb₁ hb₂
      intro a ha han ha₁ ha₂
      obtain ⟨k, A⟩ := trace_of_mutual hs ha han ha₁ ha₂
      by_cases hkl : k < l
      · exact (no_ordered_pair hn h A B hkl).elim
      by_cases hlk : l < k
      · exact (no_ordered_pair hn h B A hlk).elim
      have he : k = l := by omega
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

/-- The frozen filter has length at most three for n > 1 a product of
three pairwise coprime odd prime powers. Zero exponents are allowed. -/
theorem length_le_three_odd_prime_powers (n p q r i j k : Nat) (hn : 1 < n)
    (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r)
    (hp2 : 2 < p) (hq2 : 2 < q) (hr2 : 2 < r)
    (he : n = p^i*q^j*r^k)
    (hpq : Nat.Coprime (p^i) (q^j)) (hpr : Nat.Coprime (p^i) (r^k))
    (hqr : Nat.Coprime (q^j) (r^k)) :
    ((List.range n).filter
      (fun a => 1 ≤ a && (a * a - 1) % n == 0 && (n * n - 1) % a == 0)).length ≤ 3 := by
  subst n
  exact length_of_fourth_power hn (divisor_three_powers hp hq hr hp2 hq2 hr2 hpq hpr hqr)

end AutoMath.SquareRootsOfUnityThreePrimes
