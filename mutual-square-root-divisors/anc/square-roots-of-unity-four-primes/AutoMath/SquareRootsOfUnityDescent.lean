import AutoMath.SquareRootsOfUnityOddSquare

/-!
An integral descent for the even subscript of W. Inspired by Ljunggren,
"Ein Satz über die Diophantische Gleichung Ax² - By⁴ = C", Hilfssatz 1,
first case (1954, pp. 189–190, reprinted in arXiv:2209.09637).
We use four integer coordinates, with no unit group or analytic input.

Write K = k-2, E + E⁻¹ = k, t = E-1, f² = 1-E⁻¹ = t-K.
Thus t² = K(1+t), t f² = K. A vector represents C + f Z, where
C = c + d t, Z = r + s t. The step multiplies by U or U⁻¹ with
U = 1 + 2t + 2f(1+t). We descend on |d|, and study U^(4n ± 1)
by extracting the two-part of n.
-/
namespace AutoMath.SquareRootsOfUnityDescent
open AutoMath.SquareRootsOfUnityEvenSquare AutoMath.SquareRootsOfUnityOddSquare

structure Q where
  c : Int
  d : Int
  r : Int
  s : Int

/-- C² - f² Z² = 1. -/
def unitEq (K : Int) (z : Q) : Prop :=
  z.c*z.c + K*(z.d*z.d + z.r*z.r - 2*z.r*z.s) = 1 ∧
  2*z.c*z.d + K*z.d*z.d = z.r*z.r + K*z.s*z.s

def step (K e : Int) (z : Q) : Q :=
  ⟨z.c + 2*K*(z.d + e*z.s),
   2*z.c + (1+2*K)*z.d + 2*e*(z.r + K*z.s),
   z.r + 2*K*z.s + 2*e*(z.c + K*z.d),
   2*z.r + (1+2*K)*z.s + 2*e*(z.c + (1+K)*z.d)⟩

def seq (K : Int) : Nat → Q
  | 0 => ⟨1,0,0,0⟩
  | n+1 => step K 1 (seq K n)

def flip (z : Q) : Q := ⟨z.c,z.d,-z.r,-z.s⟩

private theorem inverse (K e : Int) (he : e = 1 ∨ e = -1) (z : Q) :
    step K (-e) (step K e z) = z := by
  cases z
  rcases he with rfl|rfl <;> simp only [step, Q.mk.injEq] <;> grind

set_option maxHeartbeats 1000000 in
private theorem preserve (K e : Int) (he : e = 1 ∨ e = -1) (z : Q) (h : unitEq K z) :
    unitEq K (step K e z) := by
  obtain ⟨h₁,h₂⟩ := h
  rcases he with rfl|rfl <;> simp only [unitEq, step] <;> constructor <;> grind

private theorem nn (a : Int) : 0 ≤ a*a := by
  rw [show a*a = a^2 by rw [Int.pow_succ,Int.pow_one]]
  exact Int.sq_nonneg a

private theorem between (d l m : Int) (hd : 0 < d) (hl : 0 ≤ l)
    (h₁ : l*l < m*m) (h₂ : m*m < (l+d)*(l+d)) :
    ∃ e : Int, (e = 1 ∨ e = -1) ∧ (2*l+d+2*e*m).natAbs < d.natAbs := by
  have aux (x : Int) (hx : 0 ≤ x) (eq : m*m = x*x) : l < x ∧ x < l+d := by
    rw [eq] at h₁ h₂
    constructor
    · by_cases h : x ≤ l
      · have := Int.mul_self_le_mul_self hx h
        omega
      · omega
    · by_cases h : l+d ≤ x
      · have := Int.mul_self_le_mul_self (by omega) h
        omega
      · omega
  by_cases h : 0 ≤ m
  · have := aux m h rfl
    exact ⟨-1, Or.inr rfl, by omega⟩
  · have := aux (-m) (by omega) (Int.neg_mul_neg _ _).symm
    exact ⟨1, Or.inl rfl, by omega⟩

private theorem reduce_pos (K : Int) (hK : 3 ≤ K) (z : Q) (h : unitEq K z)
    (hd : 0 < z.d) :
    ∃ e : Int, (e = 1 ∨ e = -1) ∧ (step K e z).d.natAbs < z.d.natAbs := by
  let l := z.c + K*z.d
  let m := z.r + K*z.s
  obtain ⟨h₁,h₂⟩ := h
  have rr := nn z.r
  have dd := nn z.d
  have ks := Int.mul_nonneg (show 0 ≤ K by omega) (nn z.s)
  have kd := Int.mul_le_mul hK (Int.mul_self_le_mul_self (by decide : (0:Int) ≤ 1)
    (show 1 ≤ z.d by omega)) (by decide) (by omega)
  have hl : 0 ≤ l := by
    have : 2*(l*z.d) = z.r*z.r + K*(z.s*z.s) + K*(z.d*z.d) := by unfold l; grind
    exact Int.nonneg_of_mul_nonneg_left (by omega : 0 ≤ l*z.d) hd
  have a : m*m - l*l = z.r*z.r + K*(z.d*z.d) - 1 := by unfold m l; grind
  have b : (l+z.d)*(l+z.d) - m*m = K*(z.s*z.s) + z.d*z.d + 1 := by unfold m l; grind
  obtain ⟨e,he,lt⟩ := between z.d l m hd hl (by omega) (by omega)
  exact ⟨e,he,by rw [show (step K e z).d = 2*l+z.d+2*e*m by simp only [step,l,m]; grind]; exact lt⟩

private theorem reduce_abs (K : Int) (hK : 3 ≤ K) (z : Q) (h : unitEq K z)
    (hd : z.d ≠ 0) :
    ∃ e : Int, (e = 1 ∨ e = -1) ∧ (step K e z).d.natAbs < z.d.natAbs := by
  by_cases p : 0 < z.d
  · exact reduce_pos K hK z h p
  let v : Q := ⟨-z.c,-z.d,-z.r,-z.s⟩
  have hv : unitEq K v := by obtain ⟨_,_⟩ := h; simp only [unitEq,v]; grind
  obtain ⟨e,he,lt⟩ := reduce_pos K hK v hv (by show 0 < -z.d; omega)
  rw [show (step K e v).d = -(step K e z).d by simp only [v,step]; grind] at lt
  exact ⟨e,he,by simpa [v] using lt⟩

def Orbit (K : Int) (z : Q) : Prop := ∃ n, z = seq K n ∨ z = flip (seq K n)

private theorem orbit_step (K e : Int) (he : e = 1 ∨ e = -1) (z : Q) (h : Orbit K z) :
    Orbit K (step K e z) := by
  have f (w : Q) (a : Int) : step K a (flip w) = flip (step K (-a) w) := by
    simp only [step,flip,Q.mk.injEq]; grind
  obtain ⟨n,rfl|rfl⟩ := h
  · rcases he with rfl|rfl
    · exact ⟨n+1,Or.inl rfl⟩
    · cases n with
      | zero => exact ⟨1,Or.inr (f (seq K 0) (-1))⟩
      | succ n => exact ⟨n,Or.inl (inverse K 1 (Or.inl rfl) _)⟩
  · rw [f]
    rcases he with rfl|rfl
    · cases n with
      | zero => exact ⟨1,Or.inl (by simp [seq,step,flip])⟩
      | succ n =>
        rw [seq, inverse K 1 (Or.inl rfl)]
        exact ⟨n,Or.inr rfl⟩
    · exact ⟨n+1,Or.inr rfl⟩

private theorem complete (K : Int) (hK : 3 ≤ K) (n : Nat) :
    ∀ z : Q, unitEq K z → K ∣ z.c-1 → z.d.natAbs = n → Orbit K z := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro z h hc hn
    by_cases hd : z.d = 0
    · obtain ⟨h₁,h₂⟩ := h
      rw [hd] at h₁ h₂
      have := nn z.r
      have := Int.mul_nonneg (show 0 ≤ K by omega) (nn z.s)
      rw [Int.mul_assoc K z.s] at h₂
      have hr : z.r*z.r = 0 := by simp only [Int.mul_zero] at h₂; omega
      have hs : K*(z.s*z.s) = 0 := by simp only [Int.mul_zero] at h₂; omega
      simp only [Int.mul_eq_zero] at hr hs
      have r : z.r = 0 := by omega
      have s : z.s = 0 := by omega
      simp [r,s] at h₁
      have cc : (z.c-1)*(z.c+1) = 0 := by grind
      rw [Int.mul_eq_zero] at cc
      have c : z.c = 1 := by
        rcases cc with p | p
        · omega
        · have h2 : K ∣ 2 := by rw [show (2:Int) = -(z.c-1) by omega]; exact Int.dvd_neg.mpr hc
          have := Int.le_of_dvd (by decide : (0:Int) < 2) h2
          omega
      refine ⟨0,Or.inl ?_⟩
      cases z
      simp only [seq,Q.mk.injEq] at *
      omega
    obtain ⟨e,he,lt⟩ := reduce_abs K hK z h hd
    have hc' : K ∣ (step K e z).c-1 := by
      obtain ⟨q,hq⟩ := hc
      exact ⟨q+2*(z.d+e*z.s),by simp only [step]; grind⟩
    have prev := ih _ (by omega : (step K e z).d.natAbs < n) _ (preserve K e he z h) hc' rfl
    have back := orbit_step K (-e) (by omega) _ prev
    rwa [inverse K e he] at back

/-! ## Powers near the identity -/

def mul (K : Int) (x y : Q) : Q :=
  ⟨x.c*y.c + K*(x.d*y.d + x.r*y.s + x.s*y.r - x.r*y.r),
   x.c*y.d + x.d*y.c + K*x.d*y.d + x.r*y.r + K*x.s*y.s,
   x.c*y.r + x.r*y.c + K*(x.d*y.s + x.s*y.d),
   x.c*y.s + x.s*y.c + x.d*y.r + x.r*y.d + K*(x.d*y.s + x.s*y.d)⟩

private theorem mul_step (K : Int) (x y : Q) :
    mul K x (step K 1 y) = step K 1 (mul K x y) := by
  simp only [step,mul,Q.mk.injEq]
  exact ⟨by grind,by grind,by grind,by grind⟩

private theorem seq_add (K : Int) (m n : Nat) :
    seq K (m+n) = mul K (seq K m) (seq K n) := by
  induction n with
  | zero => simp [seq,mul]
  | succ n ih => rw [← Nat.add_assoc,seq,ih,seq,mul_step]

/-- 1 + q (K c + d t + f (r + s t)). -/
def near (K q : Int) (z : Q) : Q := ⟨1+q*K*z.c,q*z.d,q*z.r,q*z.s⟩

def cross (K : Int) (x y : Q) : Q :=
  ⟨K*x.c*y.c + x.d*y.d + x.r*y.s + x.s*y.r - x.r*y.r,
   K*(x.c*y.d + x.d*y.c + x.d*y.d + x.s*y.s) + x.r*y.r,
   K*(x.c*y.r + x.r*y.c + x.d*y.s + x.s*y.d),
   K*(x.c*y.s + x.s*y.c + x.d*y.s + x.s*y.d) + x.d*y.r + x.r*y.d⟩

def combine (K q : Int) (x y : Q) : Q :=
  let z := cross K x y
  ⟨x.c+y.c+q*z.c,x.d+y.d+q*z.d,x.r+y.r+q*z.r,x.s+y.s+q*z.s⟩

def dbl (K q : Int) (x : Q) : Q :=
  let z := cross K x x
  ⟨x.c+q*z.c,x.d+q*z.d,x.r+q*z.r,x.s+q*z.s⟩

private theorem near_mul (K q : Int) (x y : Q) :
    mul K (near K q x) (near K q y) = near K q (combine K q x y) := by
  simp only [near,mul,combine,cross,Q.mk.injEq]
  exact ⟨by grind,by grind,by grind,by grind⟩

private theorem near_sq (K q : Int) (x : Q) :
    mul K (near K (2*q) x) (near K (2*q) x) = near K (4*q) (dbl K q x) := by
  rw [near_mul]
  simp only [near,combine,dbl,Q.mk.injEq]
  exact ⟨by grind,by grind,by grind,by grind⟩

private theorem seq_two (K : Int) :
    seq K 2 = near K 4 ⟨2,2+2*K,1+2*K,3+2*K⟩ := by
  simp only [seq,step,near,Q.mk.injEq]
  exact ⟨by grind,by grind,by grind,by grind⟩

private theorem seq_even (K : Int) (n : Nat) : ∃ z, seq K (2*n) = near K 4 z := by
  induction n with
  | zero => exact ⟨⟨0,0,0,0⟩,by simp [seq,near]⟩
  | succ n ih =>
    obtain ⟨z,h⟩ := ih
    rw [Nat.mul_succ,seq_add,h,seq_two,near_mul]
    exact ⟨_,rfl⟩

def Good (z : Q) : Prop := z.c % 4 = 0 ∧ z.d % 4 = 0 ∧ z.r % 2 = 1

private theorem seq_four (K : Int) :
    ∃ z, seq K 4 = near K 8 z ∧ Good z := by
  let w : Q := ⟨2,2+2*K,1+2*K,3+2*K⟩
  rw [show 4 = 2+2 from rfl, seq_add,seq_two]
  refine ⟨dbl K 2 w, near_sq K 2 w, ?_⟩
  have c : (dbl K 2 w).c = 20 + 48*K + 16*(K*K) := by simp only [dbl,cross,w]; grind
  have d : (dbl K 2 w).d = 4 + 52*K + 64*(K*K) + 16*(K*K*K) := by simp only [dbl,cross,w]; grind
  have r : (dbl K 2 w).r = 1+2*K+2*(cross K w w).r := rfl
  unfold Good
  omega

private theorem odd_four (K : Int) (r : Nat) :
    ∃ z, seq K (4*(2*r+1)) = near K 8 z ∧ Good z := by
  obtain ⟨w,hw,gw⟩ := seq_four K
  induction r with
  | zero => exact seq_four K
  | succ r ih =>
    obtain ⟨z,hz,hg⟩ := ih
    rw [show 4*(2*(r+1)+1) = 4*(2*r+1)+(4+4) by omega,seq_add,seq_add K 4 4,
        hw,hz,near_mul,near_mul]
    refine ⟨_,rfl,?_⟩
    simp only [Good,combine] at gw hg ⊢
    omega

private theorem mult_four (K : Int) (n : Nat) (hn : 0 < n) :
    ∃ (q : Int) (z : Q), 0 < q ∧ seq K (4*n) = near K (8*q) z ∧ Good z := by
  obtain ⟨j,r,rfl⟩ := two_adic n hn
  clear hn
  induction j with
  | zero =>
    obtain ⟨z,hz,hg⟩ := odd_four K r
    exact ⟨1,z,by decide,by simpa using hz,hg⟩
  | succ j ih =>
    obtain ⟨q,z,hq,hz,hg⟩ := ih
    let m := 4*(2^j*(2*r+1))
    rw [show 4*(2^(j+1)*(2*r+1)) = m+m by unfold m; rw [Nat.pow_succ]; grind,seq_add]
    change seq K m = near K (8*q) z at hz
    rw [hz, show 8*q = 2*(4*q) by omega,near_sq]
    refine ⟨2*q,dbl K (4*q) z,by omega,by rw [show 4*(4*q) = 8*(2*q) by omega],?_⟩
    simp only [Good,dbl,Int.mul_assoc] at hg ⊢
    omega

/-- N(C+1)-4 must vanish for a square W at even subscript. -/
def defect (K : Int) (z : Q) : Int :=
  (z.c+1)*(z.c+1) + K*((z.c+1)*z.d-z.d*z.d) - 4

private theorem neighbor (K e : Int) (hK : 3 ≤ K) (he : e = 1 ∨ e = -1)
    (n : Nat) (hn : 0 < n) : defect K (step K e (seq K (4*n))) ≠ 0 := by
  obtain ⟨q,z,hq,hz,hg⟩ := mult_four K n hn
  let a := z.c + 2*z.d + 2*e*z.s
  let b := 2*K*z.c + (1+2*K)*z.d + 2*e*(z.r+K*z.s)
  let p := step K e (near K (8*q) z)
  have c : p.c = 1 + 8*q*K*a := by simp only [p,step,near,a]; grind
  have d : p.d = 2 + 8*q*b := by simp only [p,step,near,b]; grind
  have lin : (4+2*K)*a - 2*b = 4*z.c - 2*(K*z.c) + 6*z.d + 4*e*(2*z.s-z.r) := by
    unfold a b; grind
  rw [hz]
  change defect K p ≠ 0
  unfold defect
  rw [c,d, show (1+8*q*K*a+1)*(1+8*q*K*a+1) +
      K*((1+8*q*K*a+1)*(2+8*q*b)-(2+8*q*b)*(2+8*q*b))-4 =
      8*q*K*((4+2*K)*a - 2*b + 8*(q*(K*a*a + K*a*b - b*b))) by grind,lin]
  apply Int.mul_ne_zero (Int.mul_ne_zero (by omega) (by omega))
  have kc : (K*z.c) % 4 = 0 := by rw [Int.mul_emod,hg.1]; simp
  unfold Good at hg
  rcases he with rfl|rfl <;> omega

private theorem index_one (K : Int) (hK : 3 ≤ K) (n : Nat)
    (hd : (seq K n).d % 4 = 2) (hz : defect K (seq K n) = 0) : n = 1 := by
  rcases Nat.mod_two_eq_zero_or_one n with h|h
  · obtain ⟨z,hz⟩ := seq_even K (n/2)
    rw [show 2*(n/2) = n by omega] at hz
    rw [hz] at hd
    simp only [near] at hd
    omega
  by_cases hn : n = 1
  · exact hn
  rcases (by omega : n = 4*(n/4)+1 ∨ n+1 = 4*((n+1)/4)) with g|g
  · have := neighbor K 1 hK (Or.inl rfl) (n/4) (by omega)
    rw [g,seq] at hz
    contradiction
  · have := neighbor K (-1) hK (Or.inr rfl) ((n+1)/4) (by omega)
    rw [← g, seq, inverse K 1 (Or.inl rfl)] at this
    contradiction

private theorem force_two (K : Int) (hK : 3 ≤ K) (z : Q) (hu : unitEq K z)
    (hc : K ∣ z.c-1) (hd : z.d%4 = 2) (hz : defect K z = 0) : z.d = 2 := by
  obtain ⟨n,h|h⟩ := complete K hK _ z hu hc rfl
  · rw [h] at hd hz ⊢
    rw [index_one K hK n hd hz]
    simp [seq,step]
  · rw [h] at hd hz ⊢
    rw [index_one K hK n hd hz]
    simp [seq,step,flip]

/-! ## Constructing the unit from a hypothetical square -/

/-- Coordinates of c + d t. -/
structure P where
  c : Int
  d : Int

def timesE (K : Int) (x : P) : P := ⟨x.c+K*x.d,x.c+(1+K)*x.d⟩

def epow (K : Int) : Nat → P
  | 0 => ⟨1,0⟩
  | n+1 => timesE K (epow K n)

def pmul (K : Int) (x y : P) : P :=
  ⟨x.c*y.c + K*x.d*y.d,x.c*y.d + x.d*y.c + K*x.d*y.d⟩

private theorem epow_add (K : Int) (m n : Nat) :
    epow K (m+n) = pmul K (epow K m) (epow K n) := by
  induction n with
  | zero => simp [pmul,epow]
  | succ n ih =>
    rw [← Nat.add_assoc,epow,ih,epow]
    simp only [timesE,pmul,P.mk.injEq]
    constructor <;> grind

private theorem epow_norm (K : Int) (n : Nat) :
    (epow K n).c*(epow K n).c + K*((epow K n).c*(epow K n).d -
      (epow K n).d*(epow K n).d) = 1 := by
  induction n with
  | zero => simp [epow]
  | succ n ih => rw [epow]; simp only [timesE]; grind

private theorem epow_bounds (K : Int) (hK : 3 ≤ K) (n : Nat) :
    1 ≤ (epow K n).c ∧ (n:Int) ≤ (epow K n).d ∧ K ∣ (epow K n).c-1 := by
  induction n with
  | zero => simp [epow]
  | succ n ih =>
    obtain ⟨hc,hd,q,hq⟩ := ih
    have := Int.mul_nonneg (show 0 ≤ K by omega) (show 0 ≤ (epow K n).d by omega)
    rw [epow]
    simp only [timesE,Int.add_mul,Int.one_mul]
    exact ⟨by omega,by omega,q+(epow K n).d,by grind⟩

private theorem epow_parity (K : Int) (he : K%2 = 0) (n : Nat) :
    (epow K n).c % 2 = 1 ∧ (epow K n).d % 2 = (n:Int)%2 := by
  induction n with
  | zero => simp [epow]
  | succ n ih =>
    have h : (K*(epow K n).d)%2 = 0 := by rw [Int.mul_emod,he]; simp
    rw [epow]
    simp only [timesE,Int.add_mul,Int.one_mul]
    omega

private theorem W_epow (K : Int) (n : Nat) :
    W n (K+2) = (epow K n).c + (K+2)*(epow K n).d ∧
    W (n+1) (K+2) = (epow K (n+1)).c + (K+2)*(epow K (n+1)).d := by
  induction n with
  | zero => simp [epow,timesE,W]; omega
  | succ n ih =>
    refine ⟨ih.2,?_⟩
    change W (n+2) (K+2) = (epow K (n+2)).c + (K+2)*(epow K (n+2)).d
    rw [W_step,ih.1,ih.2,show epow K (n+2) = timesE K (epow K (n+1)) from rfl,epow]
    simp only [timesE]
    clear ih
    grind

/-- E^(2r+1) = 1 + t W_r E^r. -/
private theorem geometric (K : Int) (r : Nat) (a : Int) (ha : W r (K+2) = a) :
    (epow K (2*r+1)).c = 1 + K*a*(epow K r).d ∧
    (epow K (2*r+1)).d = a*((epow K r).c + K*(epow K r).d) := by
  rw [← ha,(W_epow K r).1,epow,show 2*r = r+r by omega,epow_add]
  have := epow_norm K r
  simp only [timesE,pmul]
  constructor <;> grind

/-- For r = 2n, let u = E^r, v = E^(2r+1), w = E^(3n+1).
Then w² = E v u, and v-1 = t y² u gives v(v-1) = f² y² w². -/
private theorem lift_unit (K y : Int) (u v w : P)
    (h : pmul K w w = timesE K (pmul K v u))
    (hc : v.c = 1 + K*(y*y)*u.d) (hd : v.d = y*y*(u.c + K*u.d)) :
    unitEq K ⟨2*v.c-1,2*v.d,2*y*w.c,2*y*w.d⟩ := by
  have f : (pmul K w w).d - (pmul K w w).c = (pmul K v u).d := by
    rw [h]; simp only [timesE]; grind
  have g : (pmul K w w).c = (pmul K v u).c + K*(pmul K v u).d := by rw [h]; rfl
  have c : v.c*(v.c-1)+K*v.d*v.d = K*(y*y)*(pmul K v u).d := by
    simp only [pmul]; rw [hc,hd]; clear h hc hd f g; grind
  have d : (2*v.c-1)*v.d+K*v.d*v.d = (y*y)*((pmul K v u).c+K*(pmul K v u).d) := by
    simp only [pmul]; rw [hc,hd]; clear h hc hd f g; grind
  rw [← f] at c
  rw [← g] at d
  simp only [pmul] at c d
  simp only [unitEq]
  constructor <;> grind

/-- Even k ≥ 6 and positive even r suffice. In particular no restriction on
the prime factors of 2r+1 or on the square part of (k+2)/4 is needed. -/
theorem W_even_nonsquare (k : Int) (hk : 6 ≤ k) (he : k%2 = 0)
    (n : Nat) (hn : 0 < n) (y : Int) : W (2*n) k ≠ y*y := by
  intro h
  let K := k-2
  have hK : 3 ≤ K := by unfold K; omega
  let u := epow K (2*n)
  let v := epow K (2*(2*n)+1)
  let w := epow K (3*n+1)
  let z : Q := ⟨2*v.c-1,2*v.d,2*y*w.c,2*y*w.d⟩
  obtain ⟨hc,hd⟩ := geometric K (2*n) (y*y) (by rw [show K+2 = k by unfold K; omega]; exact h)
  have hw : pmul K w w = timesE K (pmul K v u) := by
    unfold w v u
    rw [← epow_add, ← epow_add, show 3*n+1+(3*n+1) = (2*(2*n)+1+2*n)+1 by omega]
    rfl
  have hu : unitEq K z := lift_unit K y u v w hw hc hd
  obtain ⟨_,hv,q,hq⟩ := epow_bounds K hK (2*(2*n)+1)
  have hp := (epow_parity K (by unfold K; omega) (2*(2*n)+1)).2
  have hz : defect K z = 0 := by
    have := epow_norm K (2*(2*n)+1)
    simp only [defect,z,v]
    grind
  have := force_two K hK z hu ⟨2*q,by simp only [z,v]; grind⟩ (by simp only [z,v]; omega) hz
  simp only [z,v] at this
  omega

end AutoMath.SquareRootsOfUnityDescent
