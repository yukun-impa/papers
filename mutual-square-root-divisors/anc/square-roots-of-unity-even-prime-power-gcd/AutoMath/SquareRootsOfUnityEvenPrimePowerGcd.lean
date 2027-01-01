import AutoMath.SquareRootsOfUnityEvenModuli
import AutoMath.SquareRootsOfUnityPrimePowerGcd

/-!
Cherukupally, arXiv:2603.17434v1, Conjecture 3.4 for even n with a
prime power on either side of the normalized gcd split of an interior
entry a. No bound on the number of prime factors is assumed.
-/
namespace AutoMath.SquareRootsOfUnityEvenPrimePowerGcd

open AutoMath.SquareRootsOfUnityComplement
open AutoMath.SquareRootsOfUnityEvenModuli
open AutoMath.SquareRootsOfUnityPrimePowerGcd (PrimePower)

def plusPart (d m a : Nat) := Nat.gcd m ((a+1)/(d/2))
def minusPart (d m a : Nat) := Nat.gcd m ((a-1)/(d/2))

/-- The normalization used throughout is determined by n alone. -/
theorem even_split {n : Nat} (he : n % 2 = 0) :
    let d := Nat.gcd n 4
    let m := n/d
    n = d*m ∧ (d = 4 ∨ d = 2 ∧ m % 2 = 1) := by
  have h : n % 4 = 0 ∨ n % 4 = 2 := by omega
  dsimp only
  rw [Nat.gcd_comm n, Nat.gcd_rec 4 n]
  rcases h with h | h
  · rw [h, show Nat.gcd 0 4 = 4 by decide]; omega
  · rw [h, show Nat.gcd 2 4 = 2 by decide]; omega

theorem odd_of_root {n a : Nat} (he : n % 2 = 0) (ha : 1 < a) (hr : n ∣ a*a-1) :
    a % 2 = 1 := by
  have h := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero he) hr
  obtain ⟨z, hz⟩ := odd_of_two_dvd ((dvd_square_pred (by omega)).mp h)
  omega

private theorem gap_coprime {d m : Nat} (hd : d = 4 ∨ d = 2 ∧ m % 2 = 1) :
    Nat.Coprime m (4/d) := by
  rcases hd with rfl | ⟨rfl, ho⟩
  · exact Nat.coprime_one_right _
  · exact (coprime_two_odd ho).symm

/-- The two quotients have gap 4/d. For d = 4 each contributes
one factor of 2 to a²−1 before division. -/
theorem gcd_split {d m a : Nat} (hd : d = 4 ∨ d = 2 ∧ m % 2 = 1)
    (ha : 1 < a) (hr : d*m ∣ a*a-1) :
    m = plusPart d m a * minusPart d m a ∧
    Nat.Coprime (plusPart d m a) (minusPart d m a) := by
  have he : (d*m) % 2 = 0 := by rcases hd with rfl | ⟨rfl, _⟩ <;> omega
  have ho := odd_of_root he ha hr
  have gap : (a+1)/(d/2) - (a-1)/(d/2) = 4/d := by
    rcases hd with rfl | ⟨rfl, _⟩ <;> omega
  have hl := Nat.gcd_dvd_left m ((a+1)/(d/2))
  have hr' := Nat.gcd_dvd_left m ((a-1)/(d/2))
  have hc : Nat.Coprime (plusPart d m a) (minusPart d m a) := by
    have hp := Nat.gcd_dvd_left (plusPart d m a) (minusPart d m a)
    have hm := Nat.gcd_dvd_right (plusPart d m a) (minusPart d m a)
    have g := Nat.dvd_sub (Nat.dvd_trans hp (Nat.gcd_dvd_right _ _))
      (Nat.dvd_trans hm (Nat.gcd_dvd_right _ _))
    rw [gap] at g
    exact ((gap_coprime hd).coprime_dvd_left (Nat.dvd_trans hp hl)).eq_one_of_dvd g
  refine ⟨Nat.dvd_antisymm (Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr ?_)
    (hc.mul_dvd_of_dvd_of_dvd hl hr'), hc⟩
  rw [show a*a-1 = (a+1)*(a-1) from Nat.mul_self_sub_mul_self_eq a 1] at hr
  rcases hd with rfl | ⟨rfl, _⟩
  · apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4)
    change 4*m ∣ 4*((a+1)/2*((a-1)/2))
    rw [show 4*((a+1)/2*((a-1)/2)) = 2*((a+1)/2) * (2*((a-1)/2)) by grind,
      show 2*((a+1)/2) = a+1 by omega, show 2*((a-1)/2) = a-1 by omega]
    exact hr
  · simpa using Nat.dvd_trans (Nat.dvd_mul_left m 2) hr

/-- A second entry b has a constant normalized sign on Q. -/
def SingleSign (d m Q b : Nat) : Prop :=
  Q ∣ plusPart d m b ∨ Q ∣ minusPart d m b

theorem single_of_power {d m Q b : Nat} (hd : d = 4 ∨ d = 2 ∧ m % 2 = 1)
    (hQ : Q ∣ m) (hp : PrimePower Q) (hb : 1 < b) (hr : d*m ∣ b*b-1) :
    SingleSign d m Q b := by
  obtain ⟨p, e, hp, _, rfl⟩ := hp
  obtain ⟨he, hc⟩ := gcd_split hd hb hr
  have h : p^e ∣ plusPart d m b * minusPart d m b := by
    rw [← he]
    exact hQ
  by_cases h₁ : p ∣ plusPart d m b
  · have h₂ : ¬ p ∣ minusPart d m b := by
      intro h₂
      have := (hc.coprime_dvd_left h₁).eq_one_of_dvd h₂
      have := hp.1
      omega
    exact .inl (((coprime_prime hp h₂).pow_left e).dvd_of_dvd_mul_right h)
  · exact .inr (((coprime_prime hp h₁).pow_left e).dvd_of_dvd_mul_left h)

private theorem restrict_square {m Q : Nat} {z : Int} (hQ : Q ∣ m)
    (h : ((m^2 : Nat) : Int) ∣ z) : ((Q^2 : Nat) : Int) ∣ z :=
  Int.dvd_trans (Int.ofNat_dvd.mpr ((Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mpr hQ)) h

/-- Subtract the square of the factor with known sign. The remaining
multiplier is ±h, a unit on every divisor of m, even at 2. -/
theorem lift_sign {m Q h : Nat} {z r : Int} (hc : Nat.Coprime m h) (hQ : Q ∣ m)
    (gap : r-z = h ∨ z-r = h) (hp : ((m^2 : Nat) : Int) ∣ z*r) (hz : (Q : Int) ∣ z) :
    ((Q^2 : Nat) : Int) ∣ z := by
  have hr := restrict_square hQ hp
  have hs : ((Q^2 : Nat) : Int) ∣ z*z := by
    rw [Nat.pow_two, Int.natCast_mul]
    exact Int.mul_dvd_mul hz hz
  have hdiv : ((Q^2 : Nat) : Int) ∣ z*h := by
    rcases gap with g | g
    · rw [← g, Int.mul_sub]
      exact Int.dvd_sub hr hs
    · rw [← g, Int.mul_sub]
      exact Int.dvd_sub hs hr
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at hdiv
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
  exact ((hc.coprime_dvd_left hQ).pow_left 2).dvd_of_dvd_mul_right hdiv

/-- The two normalized factors of the trace are km−(a±1)/(d/2).
Each of the corresponding gcds lifts in full, even if composite. -/
theorem lift_trace {d m a : Nat} {v k : Int} (hd : d = 4 ∨ d = 2 ∧ m % 2 = 1)
    (ha : 1 < a) (hr : d*m ∣ a*a-1) (hv : v = k*↑(d*m : Nat)-2*a)
    (hp : (((d*m)^2 : Nat) : Int) ∣ v*v-4) :
    ∃ t r : Int, (d : Int)*t = v-2 ∧ (d : Int)*r = v+2 ∧
      ((m^2 : Nat) : Int) ∣ t*r ∧
      (((plusPart d m a)^2 : Nat) : Int) ∣ t ∧
      (((minusPart d m a)^2 : Nat) : Int) ∣ r := by
  obtain ⟨t, ht, htr⟩ := normalize hd hp
  have ho := odd_of_root (by rcases hd with rfl | ⟨rfl, _⟩ <;> omega) ha hr
  let r := t + ↑(4/d : Nat)
  have h₁ : (d : Int)*t = v-2 := by omega
  have h₂ : (d : Int)*r = v+2 := by
    have dh : (d : Int)*↑(4/d : Nat) = 4 := by rcases hd with rfl | ⟨rfl, _⟩ <;> rfl
    unfold r
    rw [Int.mul_add, dh]
    omega
  have eq : t = k*m-↑((a+1)/(d/2) : Nat) ∧ r = k*m-↑((a-1)/(d/2) : Nat) := by
    rw [Int.natCast_mul, Int.mul_left_comm] at hv
    rcases hd with rfl | ⟨rfl, _⟩ <;> omega
  have gap : r-t = ↑(4/d : Nat) := by unfold r; omega
  have hc := gap_coprime hd
  refine ⟨t, r, h₁, h₂, htr, lift_sign hc (Nat.gcd_dvd_left _ _) (.inl gap) htr ?_,
    lift_sign hc (Nat.gcd_dvd_left _ _) (.inr gap) (by rw [Int.mul_comm]; exact htr) ?_⟩
  · rw [eq.1]
    exact Int.dvd_sub (Int.dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)))
      (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _))
  · rw [eq.2]
    exact Int.dvd_sub (Int.dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)))
      (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _))

/-- On the unrestricted side R supplies B². The remaining two factors
together supply another B² since U*Z is the second normalized norm. -/
theorem unrestricted_dvd {B : Nat} {R U Z c : Int}
    (hr : ((B^2 : Nat) : Int) ∣ R) (hu : ((B^2 : Nat) : Int) ∣ U*Z) :
    ((B^4 : Nat) : Int) ∣ R*U*(R+c*Z) := by
  rw [show B^4 = B^2*B^2 from Nat.pow_add B 2 2, Int.natCast_mul, Int.mul_assoc R U,
    Int.mul_add, Int.mul_left_comm U c]
  exact Int.mul_dvd_mul hr (Int.dvd_add (Int.dvd_mul_of_dvd_right hr)
    (Int.dvd_mul_of_dvd_right hu))

/-- Orient the split with the single sign on A. Then T, U vanish
modulo A² and R vanishes modulo B². The mixed factor has two forms.
Only after combining A⁴ and B⁴ do we restore the powers of d. -/
theorem two_part_dvd {d m A B : Nat} {v w x y T R U Z : Int}
    (hd : 0 < d) (he : m = A*B) (hc : Nat.Coprime A B) (hy : Sign y)
    (hT : d*T = v-2*x) (hR : d*R = v+2*x) (hU : d*U = w+2*y) (hZ : d*Z = w-2*y)
    (ht : ((A^2 : Nat) : Int) ∣ T) (hr : ((B^2 : Nat) : Int) ∣ R)
    (hu : ((A^2 : Nat) : Int) ∣ U) (hw : ((m^2 : Nat) : Int) ∣ U*Z) :
    (((d*m)^4 : Nat) : Int) ∣ d * product v w x y := by
  have ht' : d*(T+x*y*U) = v+x*y*w := by
    rw [Int.mul_add, hT, Int.mul_left_comm (d : Int) (x*y), hU]
    rcases hy with rfl | rfl <;> grind
  have mix : T+x*y*U = R+x*y*Z := by
    apply Int.eq_of_mul_eq_mul_left (by omega : (d : Int) ≠ 0)
    rw [ht', Int.mul_add (d : Int), hR, Int.mul_left_comm (d : Int) (x*y), hZ]
    rcases hy with rfl | rfl <;> grind
  have H : ((m^4 : Nat) : Int) ∣ R*U*(T+x*y*U) := by
    have db : B ∣ m := he ▸ Nat.dvd_mul_left _ _
    rw [he, Nat.mul_pow]
    apply crt (hc.pow 4 4)
    · rw [show A^4 = A^2*A^2 from Nat.pow_add A 2 2, Int.natCast_mul]
      exact Int.mul_dvd_mul (Int.dvd_mul_of_dvd_right hu)
        (Int.dvd_add ht (Int.dvd_mul_of_dvd_right hu))
    · rw [mix]
      exact unrestricted_dvd hr (restrict_square db hw)
  have restore : d * product v w x y = (d : Int)^4 * (R*U*(T+x*y*U)) := by
    unfold product
    rw [← hR, ← hU, ← ht']
    grind
  rw [restore, Nat.mul_pow, Int.natCast_mul, Int.natCast_pow]
  exact Int.mul_dvd_mul_left _ H

/-- A single sign on either gcd suffices, without counting its prime
factors or those on the other side. -/
theorem product_of_gcd {d m a b : Nat} {v w k l : Int} (hd : d = 4 ∨ d = 2 ∧ m % 2 = 1)
    (ha : 1 < a) (hra : d*m ∣ a*a-1) (hb : 1 < b) (hrb : d*m ∣ b*b-1)
    (hs : SingleSign d m (plusPart d m a) b ∨ SingleSign d m (minusPart d m a) b)
    (hv : v = k*↑(d*m : Nat)-2*a) (hw : w = l*↑(d*m : Nat)-2*b)
    (hp : (((d*m)^2 : Nat) : Int) ∣ v*v-4) (hq : (((d*m)^2 : Nat) : Int) ∣ w*w-4) :
    ∃ x y, Sign x ∧ Sign y ∧ (((d*m)^4 : Nat) : Int) ∣ d * product v w x y := by
  obtain ⟨he, hc⟩ := gcd_split hd ha hra
  obtain ⟨t, r, dt, dr, _, ht, hr⟩ := lift_trace hd ha hra hv hp
  obtain ⟨u, z, du, dz, huz, hu, hz⟩ := lift_trace hd hb hrb hw hq
  obtain ⟨A, B, x, T, R, eq, cp, sx, hT, hR, h₁, h₂, single⟩ :
      ∃ (A B : Nat) (x T R : Int), m = A*B ∧ Nat.Coprime A B ∧ Sign x ∧
        d*T = v-2*x ∧ d*R = v+2*x ∧ ((A^2 : Nat) : Int) ∣ T ∧
        ((B^2 : Nat) : Int) ∣ R ∧ SingleSign d m A b := by
    rcases hs with h | h
    · exact ⟨_, _, 1, t, r, he, hc, .inl rfl, by omega, by omega, ht, hr, h⟩
    · rw [Nat.mul_comm] at he
      exact ⟨_, _, -1, r, t, he, hc.symm, .inr rfl, by omega, by omega, hr, ht, h⟩
  rcases single with h | h
  · exact ⟨x, -1, sx, .inr rfl, two_part_dvd (by omega) eq cp (.inr rfl)
      hT hR (by omega) (by omega) h₁ h₂ (restrict_square h hu) huz⟩
  · rw [Int.mul_comm u z] at huz
    exact ⟨x, 1, sx, .inl rfl, two_part_dvd (by omega) eq cp (.inl rfl)
      hT hR (by omega) (by omega) h₁ h₂ (restrict_square h hz) huz⟩

open AutoMath.SquareRootsOfUnityEvenSquare (G G_step pos)
open AutoMath.SquareRootsOfUnityOddSquare (V_eq_G)
open AutoMath.SquareRootsOfUnityIndexThree (pell)
open AutoMath.SquareRootsOfUnitySquareList (chain_of_mutual filter_square_sub_one roots_eq_three)

/-- Keep the trace attached to its entry until the signs are chosen.
The interval [(k−1)n, kn−2) orders traces by their bases. -/
private structure Trace (n : Nat) (k v : Int) : Prop where
  base : 3 ≤ k
  term : ∃ i : Nat, 3 ≤ i ∧ (n : Int) = G i k
  lower : (k-1)*n ≤ v
  upper : v+2 < k*n
  eqn : v*v-4 = (k*k-4)*n*n

private theorem trace_of_entry {n a : Nat} (hs : ¬ ∃ s : Nat, 3 ≤ s ∧ n = s*s-1)
    (ha : 1 < a) (han : a < n-1) (hr : n ∣ a*a-1) (da : a ∣ n*n-1) :
    ∃ k : Int, Trace n k (k*n-2*a) := by
  obtain ⟨i, k, hi, hk, haG, hnG⟩ := chain_of_mutual ha han hr da
  obtain ⟨j, rfl⟩ : ∃ j, i = j+2 := ⟨i-2, by omega⟩
  change (a : Int) = G (j+1) k at haG
  have hj : 3 ≤ j+2 := by
    by_cases h : j = 0
    · subst j
      change (a : Int) = k at haG
      change (n : Int) = k*k-1 at hnG
      rw [← haG, ← Int.natCast_mul] at hnG
      exact (hs ⟨a, by omega, by omega⟩).elim
    omega
  refine ⟨k, hk, ⟨_, hj, hnG⟩, ?_, by omega, ?_⟩
  · have := (pos k hk j).1.2
    have := Int.mul_le_mul_of_nonneg_right hk (Int.natCast_nonneg a)
    rw [G_step, ← haG] at hnG
    rw [Int.sub_mul, Int.one_mul]
    omega
  · have h := pell (j+2) k
    rw [(V_eq_G (j+1) k).1, G_step (j+1), ← hnG, ← haG] at h
    grind

private theorem Trace.dvd {n : Nat} {k v : Int} (a : Trace n k v) :
    ((n^2 : Nat) : Int) ∣ v*v-4 := by
  rw [a.eqn, Int.natCast_pow]
  exact ⟨k*k-4, by grind⟩

private theorem Trace.gt_two {n : Nat} {k v : Int} (a : Trace n k v) (hn : 1 < n) :
    2 < v := by
  have := a.base
  have h := Int.mul_le_mul_of_nonneg_right (by omega : 2 ≤ k-1) (Int.natCast_nonneg n)
  have := a.lower
  omega

private theorem Trace.unique {n : Nat} {k v w : Int} (hn : 1 < n)
    (a : Trace n k v) (b : Trace n k w) : v = w := by
  have := a.gt_two hn
  have := b.gt_two hn
  have eq := a.eqn.trans b.eqn.symm
  apply Int.eq_of_mul_eq_mul_left (by omega : v+w ≠ 0)
  grind

private theorem ordered {n d : Nat} {k l v w x y : Int} (hn : 1 < n) (he : n % 2 = 0)
    (hd : d = 4 ∨ d = 2) (a : Trace n k v) (b : Trace n l w) (hkl : k < l)
    (hx : Sign x) (hy : Sign y) (hdiv : ((n^4 : Nat) : Int) ∣ d * product v w x y) : False := by
  obtain ⟨i, hi, ei⟩ := a.term
  obtain ⟨j, hj, ej⟩ := b.term
  have size := base_size hi hj a.base hkl (ei.symm.trans ej) (by omega)
  rw [← ej] at size
  have hvw : v < w := by
    have := Int.mul_le_mul_of_nonneg_right (by omega : k ≤ l-1) (Int.natCast_nonneg n)
    have := a.upper
    have := b.lower
    omega
  obtain ⟨hp, lt⟩ := product_bounds hn hd (a.gt_two hn) hvw a.upper b.upper size hx hy
  have h := Int.natAbs_dvd_natAbs.mpr hdiv
  rw [Int.natAbs_natCast] at h
  exact Nat.not_le_of_lt lt (Nat.le_of_dvd hp h)

/-- Two distinct interior entries would have to split both gcds. -/
theorem eq_of_single_sign {d m a b : Nat} (hd : d = 4 ∨ d = 2 ∧ m % 2 = 1)
    (ha : 1 < a) (han : a < d*m-1) (hra : d*m ∣ a*a-1) (da : a ∣ (d*m)*(d*m)-1)
    (hb : 1 < b) (hbn : b < d*m-1) (hrb : d*m ∣ b*b-1) (db : b ∣ (d*m)*(d*m)-1)
    (h : SingleSign d m (plusPart d m a) b ∨ SingleSign d m (minusPart d m a) b) :
    b = a := by
  have hn : 1 < d*m := by omega
  have hd' : d = 4 ∨ d = 2 := by omega
  have he : (d*m) % 2 = 0 := by rcases hd' with rfl | rfl <;> omega
  by_cases hs : ∃ s : Nat, 3 ≤ s ∧ d*m = s*s-1
  · obtain ⟨s, hs, es⟩ := hs
    have eq : roots (d*m) = [1, s, d*m-1] := by rw [es]; exact filter_square_sub_one s hs
    have ma := mem_roots.mpr ⟨by omega, by omega, hra, da⟩
    have mb := mem_roots.mpr ⟨by omega, by omega, hrb, db⟩
    simp only [eq, List.mem_cons, List.not_mem_nil, or_false] at ma mb
    omega
  obtain ⟨k, A⟩ := trace_of_entry hs ha han hra da
  obtain ⟨l, B⟩ := trace_of_entry hs hb hbn hrb db
  obtain ⟨x, y, hx, hy, hdiv⟩ :=
    product_of_gcd (k := k) (l := l) hd ha hra hb hrb h rfl rfl A.dvd B.dvd
  by_cases kl : k < l
  · exact (ordered hn he hd' A B kl hx hy hdiv).elim
  by_cases lk : l < k
  · have swap (v w : Int) : d * product w v y x = x*y*(d * product v w x y) := by
      unfold product
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> grind
    apply False.elim
    apply ordered hn he hd' B A lk hy hx
    rw [swap]
    exact Int.dvd_mul_of_dvd_right hdiv
  have eq : k = l := by omega
  subst l
  have := A.unique hn B
  omega

/-- Either normalized gcd is a positive power of a prime. -/
def HasPrimePart (n a : Nat) : Prop :=
  let d := Nat.gcd n 4
  let m := n/d
  PrimePower (plusPart d m a) ∨ PrimePower (minusPart d m a)

/-- The exact ordered list, with no restriction on the complementary gcd. -/
theorem filter_eq_of_prime_power_gcd (n a : Nat) (he : n % 2 = 0)
    (ha : 1 < a) (han : a < n-1) (hra : n ∣ a*a-1) (da : a ∣ n*n-1)
    (hp : HasPrimePart n a) :
    (List.range n).filter
      (fun a => 1 ≤ a && (a * a - 1) % n == 0 && (n * n - 1) % a == 0) = [1, a, n-1] := by
  apply roots_eq_three ha han hra da
  intro b hb hbn hrb db
  obtain ⟨eq, hd⟩ := even_split he
  rw [eq] at han hra da hbn hrb db
  apply eq_of_single_sign hd ha han hra da hb hbn hrb db
  rcases hp with h | h
  · exact .inl (single_of_power hd (Nat.gcd_dvd_left _ _) h hb hrb)
  · exact .inr (single_of_power hd (Nat.gcd_dvd_left _ _) h hb hrb)

theorem length_eq_three_of_prime_power_gcd (n a : Nat) (he : n % 2 = 0)
    (ha : 1 < a) (han : a < n-1) (hra : n ∣ a*a-1) (da : a ∣ n*n-1)
    (hp : HasPrimePart n a) :
    ((List.range n).filter
      (fun a => 1 ≤ a && (a * a - 1) % n == 0 && (n * n - 1) % a == 0)).length = 3 := by
  rw [filter_eq_of_prime_power_gcd n a he ha han hra da hp]
  rfl

/-- The frozen inequality for this family. -/
theorem length_le_three_of_prime_power_gcd (n a : Nat) (he : n % 2 = 0)
    (ha : 1 < a) (han : a < n-1) (hra : n ∣ a*a-1) (da : a ∣ n*n-1)
    (hp : HasPrimePart n a) :
    ((List.range n).filter
      (fun a => 1 ≤ a && (a * a - 1) % n == 0 && (n * n - 1) % a == 0)).length ≤ 3 :=
  Nat.le_of_eq (length_eq_three_of_prime_power_gcd n a he ha han hra da hp)

end AutoMath.SquareRootsOfUnityEvenPrimePowerGcd
