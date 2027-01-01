import AutoMath.SquareRootsOfUnityComplement
import AutoMath.SquareRootsOfUnityIndexThree
import AutoMath.SquareRootsOfUnitySquareList

/-!
Cherukupally, arXiv:2603.17434v1, Conjecture 3.4 for even n = d*m,
d = gcd(n,4), with m a product of three pairwise coprime prime powers.
We normalize both traces before choosing signs, so a power of two
in m behaves just like an odd prime power.
-/
namespace AutoMath.SquareRootsOfUnityEvenModuli

open AutoMath.SquareRootsOfUnityComplement

/-- After removing d the two factors differ by 4/d, a unit modulo m. -/
private theorem gap_coprime {d m : Nat} (hd : d = 4 ∨ d = 2 ∧ m % 2 = 1) :
    Nat.Coprime m (4/d) := by
  rcases hd with rfl | ⟨rfl, ho⟩
  · exact Nat.coprime_one_right _
  · change Nat.Coprime m 2
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]
    simp [ho]

private theorem even_trace {v : Int} (hv : (4 : Int) ∣ v*v-4) :
    ∃ z : Int, v = 2*z := by
  by_cases he : v % 2 = 0
  · exact ⟨v/2, by omega⟩
  obtain ⟨z, rfl⟩ : ∃ z : Int, v = 2*z+1 := ⟨v/2, by omega⟩
  have : (2*z+1)*(2*z+1)-4 = 4*(z*z+z)-3 := by grind
  omega

/-- Normalize first, including the extra parity step when 4 divides n. -/
theorem normalize {d m : Nat} (hd : d = 4 ∨ d = 2 ∧ m % 2 = 1)
    {v : Int} (hv : (((d*m)^2 : Nat) : Int) ∣ v*v-4) :
    ∃ t : Int, v = 2 + d*t ∧ ((m^2 : Nat) : Int) ∣ t*(t + ↑(4/d : Nat)) := by
  obtain ⟨c, hc⟩ := hv
  rw [Nat.mul_pow, Int.natCast_mul, Int.mul_assoc] at hc
  rcases hd with rfl | ⟨rfl, _⟩
  · change v*v-4 = 16 * (↑(m^2 : Nat) * c) at hc
    obtain ⟨z, rfl⟩ := even_trace (v := v) (by omega)
    have : (2*z)*(2*z)-4 = 4*(z*z-1) := by grind
    obtain ⟨t, rfl⟩ := odd_of_two_dvd (x := z) (by omega)
    refine ⟨t, by omega, c, ?_⟩
    change t*(t+1) = _
    rw [show 2*(2*t+1)*(2*(2*t+1))-4 = 16*(t*(t+1)) by grind] at hc
    omega
  · change v*v-4 = 4 * (↑(m^2 : Nat) * c) at hc
    obtain ⟨z, rfl⟩ := even_trace (v := v) (by omega)
    refine ⟨z-1, by omega, c, ?_⟩
    change (z-1)*(z-1+2) = _
    rw [show 2*z*(2*z)-4 = 4*((z-1)*(z-1+2)) by grind] at hc
    omega

def Sign (s : Int) : Prop := s = 1 ∨ s = -1

/-- For v = 2 + d*t and h = 4/d, this represents (v - 2*s)/d. -/
private def shift (h : Nat) (t s : Int) : Int := if s = 1 then t else t + h

/-- A nontrivial power has its prime dividing m, so the prime cannot
divide both t and t+h. The unit factor imposes no sign constraint. -/
private theorem choose_sign {m h p i : Nat} (hp : IsPrime p)
    (hcop : Nat.Coprime m h) (hd : p^i ∣ m) {t : Int}
    (ht : ((m^2 : Nat) : Int) ∣ t*(t+h)) :
    ∃ s, Sign s ∧ (((p^i)^2 : Nat) : Int) ∣ shift h t s := by
  cases i with
  | zero => exact ⟨1, .inl rfl, by simp⟩
  | succ i =>
    have hpm : p ∣ m := Nat.dvd_trans (by rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _) hd
    have hf := Int.dvd_trans
      (Int.ofNat_dvd.mpr ((Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mpr hd)) ht
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_natCast] at hf
    by_cases hpt : p ∣ t.natAbs
    · have hn : ¬ p ∣ (t+h).natAbs := by
        intro hu
        have a : (p : Int) ∣ t := Int.natAbs_dvd_natAbs.mp (by simpa using hpt)
        have b : (p : Int) ∣ t+h := Int.natAbs_dvd_natAbs.mp (by simpa using hu)
        have hh := Int.dvd_sub b a
        rw [show t + (h : Int) - t = h by omega] at hh
        have one : p ∣ 1 := hcop ▸ Nat.dvd_gcd hpm (Int.ofNat_dvd.mp hh)
        have := hp.1
        have := Nat.le_of_dvd (by decide) one
        omega
      have hc := ((coprime_prime hp hn).pow_left (i+1)).pow_left 2
      exact ⟨1, .inl rfl, Int.natAbs_dvd_natAbs.mp
        (by simpa [shift] using hc.dvd_of_dvd_mul_right hf)⟩
    · have hc := ((coprime_prime hp hpt).pow_left (i+1)).pow_left 2
      exact ⟨-1, .inr rfl, Int.natAbs_dvd_natAbs.mp
        (by simpa [shift] using hc.dvd_of_dvd_mul_left hf)⟩

private structure Lift (Q h : Nat) (t u a b : Int) : Prop where
  left : Sign a
  right : Sign b
  dvd₁ : ((Q^2 : Nat) : Int) ∣ shift h t a
  dvd₂ : ((Q^2 : Nat) : Int) ∣ shift h u b

private theorem lift_factor {m h p i : Nat} (hp : IsPrime p)
    (hcop : Nat.Coprime m h) (hd : p^i ∣ m) {t u : Int}
    (ht : ((m^2 : Nat) : Int) ∣ t*(t+h)) (hu : ((m^2 : Nat) : Int) ∣ u*(u+h)) :
    ∃ a b, Lift (p^i) h t u a b := by
  obtain ⟨a, ha, h₁⟩ := choose_sign hp hcop hd ht
  obtain ⟨b, hb, h₂⟩ := choose_sign hp hcop hd hu
  exact ⟨a, b, ha, hb, h₁, h₂⟩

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

/-- The three factors with one copy of d already removed from each.
The last factor represents (v + xyw)/d, using y² = 1. -/
private def normalized (h : Nat) (t u x y : Int) : Int :=
  shift h t (-x) * shift h u (-y) * (shift h t (-x) + x*y*shift h u y)

private theorem factor_dvd {Q h : Nat} {t u a b x y : Int} (hl : Lift Q h t u a b)
    (hx : Sign x) (hy : Sign y) (hne : (x,y) ≠ (a,b)) :
    ((Q^4 : Nat) : Int) ∣ normalized h t u x y := by
  obtain ⟨ha, hb, h₁, h₂⟩ := hl
  unfold normalized
  rw [show Q^4 = Q^2 * Q^2 from Nat.pow_add Q 2 2, Int.natCast_mul]
  unfold Sign at *
  by_cases hxa : x = a
  · have hby : b = -y := by simp at hne; omega
    rw [← hxa] at h₁
    rw [hby] at h₂
    have mix : shift h t (-x) + x*y*shift h u y =
        shift h t x + x*y*shift h u (-y) := by
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [shift] <;> omega
    rw [mix, Int.mul_assoc]
    exact Int.dvd_mul_of_dvd_right (Int.mul_dvd_mul h₂
      (Int.dvd_add h₁ (Int.dvd_mul_of_dvd_right h₂)))
  rw [show a = -x by omega] at h₁
  by_cases hyb : y = b
  · rw [← hyb] at h₂
    exact Int.mul_dvd_mul (Int.dvd_mul_of_dvd_left h₁)
      (Int.dvd_add h₁ (Int.dvd_mul_of_dvd_right h₂))
  rw [show b = -y by omega] at h₂
  exact Int.dvd_mul_of_dvd_left (Int.mul_dvd_mul h₁ h₂)

/-- Only combine the coprime Q⁴ here, never the overlapping d*Q². -/
private theorem combine {p q r i j k h : Nat}
    (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r)
    (hpq : Nat.Coprime (p^i) (q^j)) (hpr : Nat.Coprime (p^i) (r^k))
    (hqr : Nat.Coprime (q^j) (r^k)) (hcop : Nat.Coprime (p^i*q^j*r^k) h)
    {t u : Int} (ht : (((p^i*q^j*r^k)^2 : Nat) : Int) ∣ t*(t+h))
    (hu : (((p^i*q^j*r^k)^2 : Nat) : Int) ∣ u*(u+h)) :
    ∃ x y, Sign x ∧ Sign y ∧ (((p^i*q^j*r^k)^4 : Nat) : Int) ∣ normalized h t u x y := by
  obtain ⟨a, b, hP⟩ := lift_factor (i := i) hp hcop
    (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right _ _) _) ht hu
  obtain ⟨c, d, hQ⟩ := lift_factor (i := j) hq hcop
    (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left _ _) _) ht hu
  obtain ⟨e, f, hR⟩ := lift_factor (i := k) hr hcop (Nat.dvd_mul_left _ _) ht hu
  obtain ⟨x, y, hx, hy, h₁, h₂, h₃⟩ := missing (c := c) (e := e)
    hP.left hP.right hQ.right hR.right
  refine ⟨x, y, hx, hy, ?_⟩
  rw [Nat.mul_pow, Nat.mul_pow]
  exact crt ((hpr.pow 4 4).mul_left (hqr.pow 4 4))
    (crt (hpq.pow 4 4) (factor_dvd hP hx hy h₁) (factor_dvd hQ hx hy h₂))
    (factor_dvd hR hx hy h₃)

def product (v w x y : Int) : Int := (v + 2*x)*(w + 2*y)*(v + x*y*w)

private theorem scale_shift {d h : Nat} (hd : (d : Int)*h = 4)
    {v t s : Int} (hv : v = 2 + d*t) (hs : Sign s) :
    d * shift h t s = v - 2*s := by
  rcases hs with rfl | rfl <;> simp [shift, Int.mul_add] <;> omega

/-- One extra copy of d restores the fourth power of d*m. -/
private theorem restore {d m h : Nat} (hd : (d : Int)*h = 4)
    {v w t u x y : Int} (hv : v = 2 + d*t) (hw : w = 2 + d*u)
    (hx : Sign x) (hy : Sign y) (hm : ((m^4 : Nat) : Int) ∣ normalized h t u x y) :
    (((d*m)^4 : Nat) : Int) ∣ d * product v w x y := by
  have neg {s : Int} (hs : Sign s) : Sign (-s) := by unfold Sign at *; omega
  have A := scale_shift hd hv (neg hx)
  have B := scale_shift hd hw (neg hy)
  rw [show v - 2*(-x) = v + 2*x by omega] at A
  rw [show w - 2*(-y) = w + 2*y by omega] at B
  have C : d * (shift h t (-x) + x*y*shift h u y) = v + x*y*w := by
    rw [Int.mul_add, A, Int.mul_left_comm (d : Int) (x*y), scale_shift hd hw hy]
    rcases hy with rfl | rfl <;> grind
  rw [Nat.mul_pow, Int.natCast_mul, Int.natCast_pow]
  have eq : d * product v w x y = (d : Int)^4 * normalized h t u x y := by
    unfold product normalized
    rw [← A, ← B, ← C]
    grind
  rw [eq]
  exact Int.mul_dvd_mul_left _ hm

def FourthPowerProperty (n d : Nat) : Prop :=
  ∀ v w : Int, ((n^2 : Nat) : Int) ∣ v*v - 4 → ((n^2 : Nat) : Int) ∣ w*w - 4 →
    ∃ x y, Sign x ∧ Sign y ∧ ((n^4 : Nat) : Int) ∣ d * product v w x y

theorem fourth_power_dvd {d m p q r i j k : Nat}
    (hd : d = 4 ∨ d = 2 ∧ m % 2 = 1)
    (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r) (he : m = p^i*q^j*r^k)
    (hpq : Nat.Coprime (p^i) (q^j)) (hpr : Nat.Coprime (p^i) (r^k))
    (hqr : Nat.Coprime (q^j) (r^k)) : FourthPowerProperty (d*m) d := by
  subst m
  intro v w hv hw
  obtain ⟨t, hv', ht⟩ := normalize hd hv
  obtain ⟨u, hw', hu⟩ := normalize hd hw
  obtain ⟨x, y, hx, hy, hm⟩ := combine hp hq hr hpq hpr hqr (gap_coprime hd) ht hu
  have dh : (d : Int) * ↑(4/d : Nat) = 4 := by rcases hd with rfl | ⟨rfl, _⟩ <;> rfl
  exact ⟨x, y, hx, hy, restore dh hv' hw' hx hy hm⟩

/-- The mixed factor may be negative, but v < w keeps it nonzero. -/
theorem product_bounds {d n : Nat} {k l v w x y : Int} (hn : 1 < n)
    (hd : d = 4 ∨ d = 2) (hv : 2 < v) (hvw : v < w)
    (h₁ : v+2 < k*n) (h₂ : w+2 < l*n) (hsize : 4*k*l*(k+l) < n)
    (hx : Sign x) (hy : Sign y) :
    0 < (d * product v w x y).natAbs ∧ (d * product v w x y).natAbs < n^4 := by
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
  rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_mul]
  refine ⟨Nat.mul_pos (by omega) (Nat.mul_pos (Nat.mul_pos A.1 B.1) C.1), ?_⟩
  have ab := Int.mul_lt_mul A.2 (Int.le_of_lt B.2) (by omega) (by omega)
  have abc := Int.mul_lt_mul ab (Int.le_of_lt C.2) (by omega)
    (Int.mul_nonneg (by omega) (by omega))
  have np : (0 : Int) < n := by omega
  have top : 4*(k*n*(l*n)*((k+l)*n)) < ((n^4 : Nat) : Int) := by
    calc
      _ = 4*k*l*(k+l)*((n : Int)*n*n) := by grind
      _ < (n : Int)*(n*n*n) :=
        Int.mul_lt_mul_of_pos_right hsize (Int.mul_pos (Int.mul_pos np np) np)
      _ = _ := by rw [Int.natCast_pow]; grind
  have h := Int.lt_trans (Int.mul_lt_mul_of_pos_left abc (by decide : (0:Int) < 4)) top
  rw [← Int.natCast_mul, ← Int.natCast_mul] at h
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : d ≤ 4)) (by omega)

open AutoMath.SquareRootsOfUnityEvenSquare
open AutoMath.SquareRootsOfUnityIndexThree (G_three cube large_base pell)

/-- z(z-3) is even, here with z = l². -/
theorem fourth_odd (l : Int) : G 4 l % 2 = 1 := by
  have e : G 4 l = l*l*(l*l-3) + 1 := by simp only [G]; grind
  rw [e]
  generalize l*l = z
  by_cases h : z % 2 = 0
  · obtain ⟨t, rfl⟩ : ∃ t : Int, z = 2*t := ⟨z/2, by omega⟩
    rw [Int.mul_assoc]
    omega
  · obtain ⟨t, ht⟩ : ∃ t : Int, z-3 = 2*t := ⟨(z-3)/2, by omega⟩
    rw [ht, Int.mul_left_comm]
    omega

theorem fifth_lower_bound {l : Int} (hl : 4 ≤ l) : l*(8*(l*l)) < G 5 l := by
  have h := Int.mul_self_le_mul_self (by decide : (0:Int) ≤ 4) hl
  have u := Int.mul_le_mul_of_nonneg_right (by omega : 8 ≤ l*l-4) (by omega : 0 ≤ l*l)
  have e : G 5 l = l*((l*l-4)*(l*l)+3) := by simp only [G]; grind
  rw [e]
  exact Int.mul_lt_mul_of_pos_left (by omega) (by omega)

/-- At j = 3 the separation 5k ≤ l pays for the factor four.
Index four is odd. Higher indices dominate the fifth term. -/
theorem base_size {i j : Nat} {k l : Int} (hi : 3 ≤ i) (hj : 3 ≤ j)
    (hk : 3 ≤ k) (hkl : k < l) (hit : G i k = G j l) (he : G j l % 2 = 0) :
    4*k*l*(k+l) < G j l := by
  have lp : 0 < l := by omega
  rw [show 4*k*l*(k+l) = l*(4*k*(k+l)) by grind]
  by_cases h3 : j = 3
  · subst j
    have hi' : 3 < i := by
      by_cases eq : i = 3
      · subst i
        have kk := Int.mul_self_le_mul_self (by decide : (0:Int) ≤ 3) hk
        have kl := Int.mul_self_le_mul_self (by omega : 0 ≤ k) (Int.le_of_lt hkl)
        have lt : cube k < cube l :=
          Int.mul_lt_mul hkl (by omega : k*k-2 ≤ l*l-2) (by omega) (by omega)
        rw [G_three, G_three] at hit
        omega
      omega
    have sep := large_base i hi' k l hk (by omega) hit
    have sq := Int.mul_self_le_mul_self (by decide : (0:Int) ≤ 15) (by omega : 15 ≤ l)
    have u := Int.mul_le_mul sep (by omega : 5*(k+l) ≤ 6*l) (by omega) (by omega)
    rw [show 5*k*(5*(k+l)) = 25*(k*(k+l)) by grind,
      show l*(6*l) = 6*(l*l) by grind] at u
    rw [G_three, cube, Int.mul_assoc 4]
    exact Int.mul_lt_mul_of_pos_left (by omega) lp
  have h5 : 5 ≤ j := by
    by_cases h4 : j = 4
    · rw [h4, fourth_odd] at he
      contradiction
    omega
  have lower : G 5 l ≤ G j l := by
    clear hit he hj h3
    induction h5 with
    | refl => exact Int.le_refl _
    | step _ ih => exact Int.le_trans ih (pos l (by omega) _).1.2
  have up : 4*k*(k+l) ≤ 8*(l*l) := by
    rw [show 8*(l*l) = 4*l*(2*l) by grind]
    exact Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  exact Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_left up (by omega))
    (Int.lt_of_lt_of_le (fifth_lower_bound (by omega)) lower)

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

private theorem no_ordered_pair {n d : Nat} (hn : 1 < n) (hd : d = 4 ∨ d = 2)
    (he : (n : Int) % 2 = 0) (h : FourthPowerProperty n d)
    {k l v w : Int} (a : Trace n k v) (b : Trace n l w) (hkl : k < l) : False := by
  obtain ⟨i, hi, ha⟩ := a.term
  obtain ⟨j, hj, hb⟩ := b.term
  rw [hb] at he
  have size := base_size hi hj a.base hkl (ha.symm.trans hb) he
  rw [← hb] at size
  obtain ⟨x, y, hx, hy, hdiv⟩ := h v w a.dvd b.dvd
  obtain ⟨hp, hlt⟩ := product_bounds hn hd a.lower (a.lt hn b hkl) a.upper b.upper size hx hy
  have hmul := Int.natAbs_dvd_natAbs.mpr hdiv
  rw [Int.natAbs_natCast] at hmul
  exact Nat.not_le_of_lt hlt (Nat.le_of_dvd hp hmul)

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

private theorem length_of_fourth_power {n d : Nat} (hn : 1 < n) (hd : d = 4 ∨ d = 2)
    (heven : (n : Int) % 2 = 0) (h : FourthPowerProperty n d) :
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
      · exact (no_ordered_pair hn hd heven h A B hkl).elim
      by_cases hlk : l < k
      · exact (no_ordered_pair hn hd heven h B A hlk).elim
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

/-- The frozen filter bound for n = d*m > 1, with d = 4 or d = 2 and m
odd. In m, the three coprime powers may include powers of two or units. -/
theorem length_le_three_even_moduli (n d m p q r i j k : Nat) (hn : 1 < n)
    (hnm : n = d*m) (hd : d = 4 ∨ d = 2 ∧ m % 2 = 1)
    (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r) (he : m = p^i*q^j*r^k)
    (hpq : Nat.Coprime (p^i) (q^j)) (hpr : Nat.Coprime (p^i) (r^k))
    (hqr : Nat.Coprime (q^j) (r^k)) :
    ((List.range n).filter
      (fun a => 1 ≤ a && (a * a - 1) % n == 0 && (n * n - 1) % a == 0)).length ≤ 3 := by
  subst n
  have h : d = 4 ∨ d = 2 := by omega
  have heven : ((d*m : Nat) : Int) % 2 = 0 := by rcases h with rfl | rfl <;> omega
  exact length_of_fourth_power hn h heven (fourth_power_dvd hd hp hq hr he hpq hpr hqr)

end AutoMath.SquareRootsOfUnityEvenModuli
