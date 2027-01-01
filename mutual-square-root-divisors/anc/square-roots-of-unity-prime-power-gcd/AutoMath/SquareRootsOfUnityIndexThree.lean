import AutoMath.SquareRootsOfUnityOddSquare

/-!
An obstruction at the third chain index. Write n = l(l²-2) and
v = V_{i+1}(k), so v² - 4 = (k²-4)n². A factor q of l supported
on one sign of the root of unity gives v = ±2 + q² t. Reducing
the Pell equation a second time modulo q² gives a small nonzero
multiple of q². This forces l to split between the signs.
-/
namespace AutoMath.SquareRootsOfUnityIndexThree
open AutoMath.SquareRootsOfUnityEvenSquare AutoMath.SquareRootsOfUnityOddSquare

def cube (x : Int) := x * (x*x-2)

theorem G_three (l : Int) : G 3 l = cube l := by
  simp only [G, cube]
  grind

private theorem cube_inc {x y : Int} (hx : 1 ≤ x) (h : x ≤ y) : cube x ≤ cube y := by
  by_cases hy : y ≤ 1
  · rw [show y = x by omega]; exact Int.le_refl _
  have hsq := Int.mul_self_le_mul_self (by omega : 0 ≤ x) h
  have hy2 := Int.mul_self_le_mul_self (by decide : (0:Int) ≤ 2) (show 2 ≤ y by omega)
  unfold cube
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left (by omega) (by omega))
    (Int.mul_le_mul_of_nonneg_right h (by omega))

private theorem gap {l a n : Int} (hl : 3 ≤ l) (ha : 1 ≤ a)
    (lo : cube a < n) (hi : n < cube (a+1)) : n ≠ cube l := by
  intro e
  by_cases h : l ≤ a
  · have := cube_inc (by omega : 1 ≤ l) h
    omega
  · have := cube_inc (by omega : 1 ≤ a+1) (by omega : a+1 ≤ l)
    omega

private theorem mono (k : Int) (hk : 3 ≤ k) {i j : Nat} (h : i ≤ j) :
    G i k ≤ G j k := by
  induction h with
  | refl => exact Int.le_refl _
  | step h ih => exact Int.le_trans ih (pos k hk _).1.2

private theorem growth (k : Int) (hk : 3 ≤ k) (i : Nat) :
    2 * G i k ≤ G (i+1) k ∧ 5 * G i k ≤ 2 * G (i+1) k := by
  induction i with
  | zero => simp only [G]; omega
  | succ i ih =>
    have := Int.mul_le_mul_of_nonneg_right hk (show 0 ≤ G (i+1) k from
      Int.le_trans (by decide) (pos k hk _).1.1)
    change 2 * G (i+1) k ≤ G (i+2) k ∧ 5 * G (i+1) k ≤ 2 * G (i+2) k
    rw [G_step i]
    have := (pos k hk i).1.1
    omega

private theorem ninth (k : Int) (hk : 3 ≤ k) : cube (5*k) ≤ G 9 k := by
  have s := Int.mul_self_le_mul_self (by decide : (0:Int) ≤ 3) hk
  have u := Int.mul_le_mul_of_nonneg_left s (by omega : 0 ≤ k)
  have e : cube (5*k) = 125 * cube k + 240*k := by unfold cube; grind
  have f : cube k = k*(k*k)-2*k := by unfold cube; grind
  have g : 5 * G 3 k ≤ 2 * G 4 k := (growth k hk 3).2
  rw [G_three] at g
  have : 5 * G 4 k ≤ 2 * G 5 k := (growth k hk 4).2
  have : 5 * G 5 k ≤ 2 * G 6 k := (growth k hk 5).2
  have : 5 * G 6 k ≤ 2 * G 7 k := (growth k hk 6).2
  have : 5 * G 7 k ≤ 2 * G 8 k := (growth k hk 7).2
  have : 5 * G 8 k ≤ 2 * G 9 k := (growth k hk 8).2
  omega

private theorem fourth (k : Int) (hk : 126 ≤ k) : cube (5*k) ≤ G 4 k := by
  have h := Int.mul_le_mul_of_nonneg_left (show 126 ≤ k from hk) (by omega : 0 ≤ k)
  have u := Int.mul_le_mul_of_nonneg_left (show 125*k+3 ≤ k*k by omega)
    (by omega : 0 ≤ k*k)
  have e : G 4 k = cube (5*k) + (k*k)*(k*k) - (k*k)*(125*k+3) + 10*k + 1 := by
    simp only [G,cube]
    grind
  omega

-- Only the two strict inequalities returned by this search are trusted.
private def lower (n : Int) : Nat → Int → Int → Int
  | 0, a, _ => a
  | t+1, a, b =>
    let m := (a+b)/2
    if cube m < n then lower n t m b else lower n t a m

private def small (k : Int) (i : Nat) : Bool :=
  let n := G i k
  let a := lower n 10 1 (5*k)
  decide (cube (5*k) ≤ n) ||
    (decide (1 ≤ a) && decide (cube a < n) && decide (n < cube (a+1)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem small_check :
    (List.range 123).all (fun j =>
      (List.range 5).all (fun h => small (j+3) (h+4))) = true := by
  decide +kernel

/-- A uniform separation before applying the divisibility argument. -/
theorem large_base (i : Nat) (hi : 3 < i) (k l : Int) (hk : 3 ≤ k) (hl : 3 ≤ l)
    (h : G i k = G 3 l) : 5*k ≤ l := by
  rw [G_three] at h
  by_cases hle : l < 5*k
  · have lt : G i k < cube (5*k) := by
      have u := Int.mul_self_le_mul_self (by omega : 0 ≤ l) (show l ≤ 5*k by omega)
      have v := Int.mul_self_le_mul_self (by decide : (0:Int) ≤ 3) hl
      rw [h]
      exact Int.lt_of_lt_of_le (Int.mul_lt_mul_of_pos_right hle (by omega : 0 < l*l-2))
        (Int.mul_le_mul_of_nonneg_left (by omega) (by omega))
    have h₁ : k < 126 := by
      by_cases e : 126 ≤ k
      · have := Int.le_trans (fourth k e) (mono k hk (show 4 ≤ i by omega))
        omega
      · omega
    have h₂ : i < 9 := by
      by_cases e : 9 ≤ i
      · have := Int.le_trans (ninth k hk) (mono k hk e)
        omega
      · omega
    have sc := List.all_eq_true.mp (List.all_eq_true.mp small_check
      (k-3).toNat (List.mem_range.mpr (by omega))) (i-4) (List.mem_range.mpr (by omega))
    rw [show ((k-3).toNat : Int)+3 = k by omega, show i-4+4 = i by omega] at sc
    simp only [small, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at sc
    rcases sc with e | ⟨⟨a,b⟩,c⟩
    · omega
    · exact False.elim (gap hl a b c h)
  · omega

private theorem trace_eq (i : Nat) (k : Int) :
    V (i+2) k = k * G (i+1) k - 2 * G i k := by
  rw [(V_eq_G i k).1, G_step]
  omega

theorem pell (i : Nat) (k : Int) :
    (V (i+1) k - 2)*(V (i+1) k + 2) = (k*k-4)*G i k*G i k := by
  cases i with
  | zero => simp only [V,G]; grind
  | succ i =>
    rw [trace_eq]
    have h := cassini i k
    rw [G_step] at h
    grind

private theorem bounds (i : Nat) (k : Int) (hk : 3 ≤ k) :
    (k-1)*G (i+1) k ≤ V (i+2) k ∧ V (i+2) k + 2 ≤ k*G (i+1) k := by
  rw [trace_eq, Int.sub_mul, Int.one_mul]
  have := (growth k hk i).1
  have := (pos k hk i).1.1
  omega

private theorem trace_bounds (i : Nat) (hi : 3 < i) (k l : Int) (hk : 3 ≤ k) (hl : 3 ≤ l)
    (h : G i k = G 3 l) :
    (k*k-4)*(l*l) < V (i+1) k - 2 ∧ V (i+1) k + 2 ≤ k*l*(l*l) := by
  have big := large_base i hi k l hk hl h
  cases i with
  | zero => omega
  | succ i =>
    obtain ⟨lo,hi'⟩ := bounds i k hk
    rw [h, G_three] at lo hi'
    have ls := Int.mul_self_le_mul_self (by decide : (0:Int) ≤ 3) hl
    have a : k*k ≤ (k-1)*(l-1) := by
      have r := Int.mul_le_mul_of_nonneg_left (show 2*k ≤ l-1 by omega)
        (show 0 ≤ k-1 by omega)
      have e : (k-1)*(2*k) = 2*(k*k)-2*k := by grind
      have := Int.mul_le_mul_of_nonneg_left hk (by omega : 0 ≤ k)
      omega
    have d : (l-1)*(l*l) ≤ cube l := by
      have e : cube l = (l-1)*(l*l) + l*l - 2*l := by unfold cube; grind
      have := Int.mul_le_mul_of_nonneg_left hl (by omega : 0 ≤ l)
      omega
    have r := Int.mul_le_mul_of_nonneg_right a (show 0 ≤ l*l by omega)
    rw [Int.mul_assoc (k-1)] at r
    have := Int.mul_le_mul_of_nonneg_left d (by omega : 0 ≤ k-1)
    have e : k*cube l = k*l*(l*l) - 2*(k*l) := by unfold cube; grind
    have := Int.mul_nonneg (by omega : 0 ≤ k) (by omega : 0 ≤ l)
    change _ < V (i+2) k - 2 ∧ V (i+2) k + 2 ≤ _
    rw [Int.sub_mul]
    omega

-- After cancelling q² the next residue fixes 4t modulo q².
private theorem second_lift (D v q b t : Int) (hq : 0 < q)
    (h : (v-2)*(v+2) = D * cube (q*b) * cube (q*b))
    (hs : v-2 = q*q*t ∨ v+2 = q*q*t) :
    q*q ∣ 4*(t-D*(b*b)) ∨ q*q ∣ 4*(t+D*(b*b)) := by
  let u := D*(b*b)*(b*b)*((q*b)*(q*b)-4)
  have e : D * cube (q*b) * cube (q*b) = q*q*(4*D*(b*b) + q*q*u) := by
    unfold cube u
    grind
  rw [e] at h
  have ne := Int.mul_ne_zero (by omega : q ≠ 0) (by omega : q ≠ 0)
  rcases hs with p|p
  · left
    refine ⟨u-t*t, ?_⟩
    apply Int.eq_of_mul_eq_mul_left ne
    rw [p, show v+2 = q*q*t+4 by omega] at h
    grind
  · right
    refine ⟨t*t-u, ?_⟩
    apply Int.eq_of_mul_eq_mul_left ne
    rw [p, show v-2 = q*q*t-4 by omega] at h
    grind

/-- A factor q of l with one sign of the lifted root must leave a
large complementary factor b. No primality or parity assumption. -/
theorem sign_bound (i : Nat) (hi : 3 < i) (k l q b : Int)
    (hk : 3 ≤ k) (hl : 3 ≤ l) (hq : 0 < q) (hb : 0 < b) (e : l = q*b)
    (h : G i k = G 3 l)
    (hs : q*q ∣ V (i+1) k - 2 ∨ q*q ∣ V (i+1) k + 2) :
    q*q < 4*k*(l+k)*(b*b) := by
  obtain ⟨t,ht⟩ : ∃ t, V (i+1) k - 2 = q*q*t ∨ V (i+1) k + 2 = q*q*t := by
    rcases hs with ⟨z,hz⟩|⟨z,hz⟩
    · exact ⟨z,Or.inl hz⟩
    · exact ⟨z,Or.inr hz⟩
  obtain ⟨lo,up⟩ := trace_bounds i hi k l hk hl h
  have qq := Int.mul_pos hq hq
  have tl : (k*k-4)*(b*b) < t := by
    apply Int.lt_of_mul_lt_mul_left (a := q*q) _ (by omega)
    rw [show q*q*((k*k-4)*(b*b)) = (k*k-4)*(l*l) by grind]
    omega
  have tu : t ≤ k*l*(b*b) := by
    by_cases hr : k*l*(b*b) < t
    · have u := Int.mul_lt_mul_of_pos_left hr qq
      rw [show q*q*(k*l*(b*b)) = k*l*(l*l) by grind] at u
      omega
    · omega
  have p := pell i k
  rw [h, G_three, e] at p
  have d := second_lift _ _ _ _ _ hq p ht
  have kk := Int.mul_self_le_mul_self (by decide : (0:Int) ≤ 3) hk
  have bb := Int.mul_pos hb hb
  have dp := Int.mul_pos (show 0 < k*k-4 by omega) bb
  have f : 4*k*(l+k)*(b*b) = 4*(k*l*(b*b)) + 4*((k*k-4)*(b*b)) + 16*(b*b) := by grind
  rcases d with d|d
  · have := Int.le_of_dvd (by omega) d
    omega
  · have := Int.le_of_dvd (by omega) d
    omega

private theorem incompatible (k l : Int) (hk : 3 ≤ k) (h : 5*k ≤ l) :
    ¬ l*l < 4*k*(l+k)*(1*1) := by
  have := Int.mul_le_mul_of_nonneg_left h (by omega : 0 ≤ l)
  have := Int.mul_le_mul_of_nonneg_left h (by omega : 0 ≤ k)
  have : 4*k*(l+k)*(1*1) = 4*(l*k) + 4*(k*k) := by grind
  have : l*(5*k) = 5*(l*k) := by grind
  have : k*(5*k) = 5*(k*k) := by grind
  have : k*l = l*k := by grind
  have := Int.mul_nonneg (by omega : 0 ≤ k) (by omega : 0 ≤ k)
  omega

theorem both_signs (i : Nat) (hi : 3 < i) (k l : Int) (hk : 3 ≤ k) (hl : 3 ≤ l)
    (h : G i k = G 3 l) :
    ¬ (l*l ∣ V (i+1) k - 2 ∨ l*l ∣ V (i+1) k + 2) :=
  fun hs => incompatible k l hk (large_base i hi k l hk hl h)
    (sign_bound i hi k l l 1 hk hl (by omega) (by decide) (by omega) h hs)

/-- Primality by Euclid's lemma, over the integers. -/
def Prime (p : Int) : Prop :=
  2 ≤ p ∧ ∀ a b : Int, p ∣ a*b → p ∣ a ∨ p ∣ b

private theorem cancel_pow (p : Int) (hp : Prime p) (a : Int) (ha : ¬p ∣ a)
    (r : Nat) (b : Int) (hd : p^r ∣ a*b) : p^r ∣ b := by
  induction r generalizing b with
  | zero => exact ⟨b, by rw [Int.pow_zero, Int.one_mul]⟩
  | succ r ih =>
    obtain ⟨z,hz⟩ := hd
    rw [Int.pow_succ] at hz
    obtain ⟨w,hw⟩ := (hp.2 a b ⟨p^r*z,by grind⟩).resolve_left ha
    have e : a*w = p^r*z := by
      apply Int.eq_of_mul_eq_mul_left (show p ≠ 0 by have := hp.1; omega)
      grind
    obtain ⟨s,hs⟩ := ih w ⟨z,e⟩
    exact ⟨s,by rw [Int.pow_succ]; grind⟩

private theorem power_sign (v q p : Int) (r : Nat) (hp : Prime p) (e : q = p^r)
    (hd : q*q ∣ (v-2)*(v+2))
    (h2 : p = 2 → 16 ∣ (v-2)*(v+2) ∧ 4*(q*q) ∣ (v-2)*(v+2)) :
    q*q ∣ v-2 ∨ q*q ∣ v+2 := by
  have pow : q*q = p^(r+r) := by rw [Int.pow_add, e]
  have along (a b : Int) (ha : ¬p ∣ a) (h : q*q ∣ a*b) : q*q ∣ b := by
    rw [pow] at h ⊢
    exact cancel_pow p hp a ha _ b h
  by_cases pe : p = 2
  · obtain ⟨⟨t,ht⟩,⟨s,hs⟩⟩ := h2 pe
    have ev : 2 ∣ v := by
      have d := hp.2 v v ⟨8*t+2, by rw [pe]; grind⟩
      rw [pe] at d
      exact d.elim id id
    obtain ⟨x,hx⟩ := ev
    have xodd : x % 2 = 1 := by
      by_cases g : x % 2 = 0
      · obtain ⟨y,hy⟩ : ∃ y, x = 2*y := ⟨x/2,by omega⟩
        have : 16*t = 16*(y*y) - 4 := by rw [← ht,hx,hy]; grind
        omega
      · omega
    have side : (∃ y, v-2 = 4*y ∧ ¬p ∣ y) ∨ (∃ y, v+2 = 4*y ∧ ¬p ∣ y) := by
      by_cases g : x % 4 = 3
      · left
        exact ⟨(x-1)/2, by omega, fun ⟨z,hz⟩ => by rw [pe] at hz; omega⟩
      · right
        exact ⟨(x+1)/2, by omega, fun ⟨z,hz⟩ => by rw [pe] at hz; omega⟩
    rcases side with ⟨y,hy,n⟩|⟨y,hy,n⟩
    · right
      apply along y _ n
      exact ⟨s, by apply Int.eq_of_mul_eq_mul_left (by decide : (4:Int) ≠ 0); grind⟩
    · left
      apply along y _ n
      exact ⟨s, by apply Int.eq_of_mul_eq_mul_left (by decide : (4:Int) ≠ 0); grind⟩
  · by_cases hv : p ∣ v-2
    · have hn : ¬p ∣ v+2 := by
        rintro ⟨z,hz⟩
        obtain ⟨w,hw⟩ := hv
        have f := hp.2 2 2 ⟨z-w,by grind⟩
        have := Int.le_of_dvd (by decide : (0:Int) < 2) (f.elim id id)
        have := hp.1
        omega
      exact Or.inl (along _ _ hn (by rw [Int.mul_comm (v+2)]; exact hd))
    · exact Or.inr (along _ _ hv hd)

private theorem power_on_sign (i : Nat) (k l q b p : Int) (r : Nat)
    (hp : Prime p) (e : q = p^r) (hq : 2 ≤ q) (h : G i k = G 3 l)
    (hf : cube l = q*b) (he : p = 2 → 2 ∣ b) :
    q*q ∣ V (i+1) k - 2 ∨ q*q ∣ V (i+1) k + 2 := by
  have a := pell i k
  rw [h,G_three,hf] at a
  apply power_sign _ _ _ r hp e
  · exact ⟨(k*k-4)*b*b,by grind⟩
  intro pe
  obtain ⟨c,hc⟩ := he pe
  obtain ⟨d,hd⟩ : 2 ∣ q := by
    cases r with
    | zero => rw [Int.pow_zero] at e; omega
    | succ r => exact ⟨p^r,by rw [e,Int.pow_succ,pe,Int.mul_comm]⟩
  exact ⟨⟨(k*k-4)*d*d*c*c, by grind⟩, ⟨(k*k-4)*c*c, by grind⟩⟩

/-- Every prime power q dividing l leaves b = l/q with q² < 4k(l+k)b². -/
theorem prime_power_bound (i : Nat) (hi : 3 < i) (k l q b p : Int) (r : Nat)
    (hk : 3 ≤ k) (hl : 3 ≤ l) (hp : Prime p) (e : q = p^r) (hq : 2 ≤ q)
    (hb : 0 < b) (hf : l = q*b) (h : G i k = G 3 l) :
    q*q < 4*k*(l+k)*(b*b) := by
  apply sign_bound i hi k l q b hk hl (by omega) hb hf h
  apply power_on_sign i k l q (b*(l*l-2)) p r hp e hq h
  · unfold cube; grind
  · intro pe
    cases r with
    | zero => rw [Int.pow_zero] at e; omega
    | succ r =>
      have hq' : q = p^r*2 := by rw [e, Int.pow_succ, pe]
      exact ⟨b*(p^r*b*l-1),by grind⟩

/-- No crossing at index three for a prime power base l, including powers of 2. -/
theorem chain_index_three_prime_power (i : Nat) (hi : 3 < i) (k l p : Int) (r : Nat)
    (hk : 3 ≤ k) (hl : 3 ≤ l) (hp : Prime p) (e : l = p^r) :
    G i k ≠ G 3 l := by
  intro h
  exact incompatible k l hk (large_base i hi k l hk hl h)
    (prime_power_bound i hi k l l 1 p r hk hl hp e (by omega) (by decide) (by omega) h)

/-- Even on the larger factor, no single sign can account for its square. -/
theorem other_signs (i : Nat) (hi : 3 < i) (k l : Int) (hk : 3 ≤ k) (hl : 3 ≤ l)
    (h : G i k = G 3 l) :
    ¬ ((l*l-2)*(l*l-2) ∣ V (i+1) k - 2 ∨ (l*l-2)*(l*l-2) ∣ V (i+1) k + 2) := by
  have big := large_base i hi k l hk hl h
  obtain ⟨lo,up⟩ := trace_bounds i hi k l hk hl h
  have ls := Int.mul_self_le_mul_self (by decide : (0:Int) ≤ 3) hl
  have ks := Int.mul_self_le_mul_self (by decide : (0:Int) ≤ 3) hk
  have := Int.mul_pos (by omega : 0 < k*k-4) (by omega : 0 < l*l)
  have v := Int.mul_le_mul_of_nonneg_right big (by omega : 0 ≤ l)
  rw [Int.mul_assoc] at v
  have u := Int.mul_le_mul_of_nonneg_right (by omega : k*l + 4 ≤ l*l) (by omega : 0 ≤ l*l)
  have e : (l*l-2)*(l*l-2) = (l*l)*(l*l)-4*(l*l)+4 := by grind
  rw [Int.add_mul] at u
  intro d
  rcases d with d | d <;> have := Int.le_of_dvd (by omega) d <;> omega

theorem chain_index_three_other_power (i : Nat) (hi : 3 < i) (k l p : Int) (r : Nat)
    (hk : 3 ≤ k) (hl : 3 ≤ l) (hp : Prime p) (e : l*l-2 = p^r) :
    G i k ≠ G 3 l := by
  intro h
  have ls := Int.mul_self_le_mul_self (by decide : (0:Int) ≤ 3) hl
  apply other_signs i hi k l hk hl h
  apply power_on_sign i k l (l*l-2) l p r hp e (by omega) h (by unfold cube; grind)
  intro pe
  cases r with
  | zero => rw [Int.pow_zero] at e; omega
  | succ r =>
    rw [Int.pow_succ] at e
    have d := hp.2 l l ⟨p^r+1, by grind⟩
    rw [pe] at d
    exact d.elim id id

-- V_{2m+2} ± 2 are squares up to the discriminant factor.
private theorem odd_split (m : Nat) (k : Int) :
    V (2*m+1+1) k - 2 = (k*k-4)*G m k*G m k ∧
    V (2*m+1+1) k + 2 = V (m+1) k*V (m+1) k := by
  rw [show 2*m+1+1 = 2*(m+1) by omega, (V_double (m+1) k).1]
  have h := pell m k
  constructor <;> grind

private theorem even_split (m : Nat) (k : Int) :
    V (2*(m+1)+1) k - 2 = (k-2)*W (m+1) k*W (m+1) k ∧
    V (2*(m+1)+1) k + 2 = (k+2)*X (m+1) k*X (m+1) k := by
  have h := cassini m k
  rw [G_step] at h
  have e : V (m+1) k = 2*G (m+1) k - k*G m k := by
    cases m with
    | zero => simp only [G,V]; grind
    | succ m => rw [trace_eq, G_step]; grind
  rw [(V_double (m+1) k).2, trace_eq, e, (X_eq m k).1, (W_eq m k).1]
  constructor <;> grind

private theorem factor_dvd {l a : Int} (d : l ∣ a) (s : Int) : l*l ∣ s*a*a := by
  obtain ⟨z,hz⟩ := d
  exact ⟨s*z*z,by grind⟩

/-- Odd indices with the entire base l dividing either factor in G_double. -/
theorem chain_index_three_odd (m : Nat) (hm : 2 ≤ m) (k l : Int)
    (hk : 3 ≤ k) (hl : 3 ≤ l) (hd : l ∣ G m k ∨ l ∣ V (m+1) k) :
    G (2*m+1) k ≠ G 3 l := by
  intro h
  apply both_signs _ (by omega : 3 < 2*m+1) k l hk hl h
  rw [(odd_split m k).1, (odd_split m k).2]
  rcases hd with d|d
  · exact Or.inl (factor_dvd d _)
  · right
    obtain ⟨z,hz⟩ := d
    exact ⟨z*z,by grind⟩

/-- Even indices with the entire base l dividing either W or X. -/
theorem chain_index_three_even (m : Nat) (hm : 1 ≤ m) (k l : Int)
    (hk : 3 ≤ k) (hl : 3 ≤ l) (hd : l ∣ W (m+1) k ∨ l ∣ X (m+1) k) :
    G (2*(m+1)) k ≠ G 3 l := by
  intro h
  apply both_signs _ (by omega : 3 < 2*(m+1)) k l hk hl h
  rw [(even_split m k).1, (even_split m k).2]
  rcases hd with d|d
  · exact Or.inl (factor_dvd d _)
  · exact Or.inr (factor_dvd d _)

/-! ### Equal discriminant square classes, with arbitrary indices -/

-- For x,y in this window the only way the product can be a
-- square is if x=y. Otherwise it lies strictly between (xy-5)²
-- and (xy-4)².
private theorem window (n x y z : Int) (hn : 6 ≤ n)
    (hx : 3*n ≤ 4*x) (hx' : x ≤ n) (hy : 3*n ≤ 4*y) (hy' : y ≤ n)
    (h : z*z = (x*x-4)*(y*y-4)) : x = y := by
  have ns := Int.mul_self_le_mul_self (by decide : (0:Int) ≤ 6) hn
  have p : 9*(n*n) ≤ 16*(x*y) := by
    have := Int.mul_le_mul hx hy (by omega) (by omega)
    rw [show 9*(n*n) = 3*n*(3*n) by grind, show 16*(x*y) = 4*x*(4*y) by grind]
    assumption
  have d : 16*((x-y)*(x-y)) ≤ n*n := by
    by_cases e : x < y
    · have := Int.mul_self_le_mul_self (by omega : 0 ≤ 4*(y-x)) (show 4*(y-x) ≤ n by omega)
      rw [show 16*((x-y)*(x-y)) = 4*(y-x)*(4*(y-x)) by grind]
      assumption
    · have := Int.mul_self_le_mul_self (by omega : 0 ≤ 4*(x-y)) (show 4*(x-y) ≤ n by omega)
      rw [show 16*((x-y)*(x-y)) = 4*(x-y)*(4*(x-y)) by grind]
      assumption
  have f : z*z = (x*y-5)*(x*y-5) + 2*(x*y) - 4*((x-y)*(x-y)) - 9 := by grind
  have a : (x*y-5)*(x*y-5) < z*z := by omega
  have g : (x*y-4)*(x*y-4) = z*z + 4*((x-y)*(x-y)) := by grind
  have b : (x*y-4)*(x*y-4) ≤ z*z := by
    obtain ⟨w,hw,he⟩ : ∃ w : Int, 0 ≤ w ∧ z*z = w*w := by
      by_cases e : 0 ≤ z
      · exact ⟨z,e,rfl⟩
      · exact ⟨-z,by omega,by grind⟩
    rw [he] at a ⊢
    by_cases e : w ≤ x*y-5
    · have := Int.mul_self_le_mul_self hw e
      omega
    · exact Int.mul_self_le_mul_self (by omega) (by omega)
  rcases Int.lt_or_le x y with u|u
  · have := Int.mul_pos (show 0 < y-x by omega) (show 0 < y-x by omega)
    rw [show (y-x)*(y-x) = (x-y)*(x-y) by grind] at this
    omega
  by_cases e : y < x
  · have := Int.mul_pos (show 0 < x-y by omega) (show 0 < x-y by omega)
    omega
  · omega

private theorem window_bounds (i : Nat) (k : Int) (hk : 3 ≤ k) :
    6 ≤ G (i+2) k ∧ 3*G (i+2) k ≤ 4*V (i+2) k ∧ V (i+2) k ≤ G (i+2) k := by
  have a := (growth k hk i).2
  have b : 5*G (i+1) k ≤ 2*G (i+2) k := (growth k hk (i+1)).2
  have := (pos k hk i).1.1
  rw [(V_eq_G i k).1]
  omega

/-- In one real quadratic field there is no crossing at any two
indices ≥ 2 for distinct bases. The square condition is on the
product of the two discriminants. -/
theorem common_order (i j : Nat) (k l d : Int) (hk : 3 ≤ k) (hl : 3 ≤ l)
    (hd : (k*k-4)*(l*l-4) = d*d) (h : G (i+2) k = G (j+2) l) : k = l := by
  obtain ⟨hn,hx,hx'⟩ := window_bounds i k hk
  obtain ⟨_,hy,hy'⟩ := window_bounds j l hl
  rw [← h] at hy hy'
  have a : V (i+2) k * V (i+2) k - 4 = (k*k-4)*G (i+1) k*G (i+1) k := by
    rw [show V (i+2) k * V (i+2) k - 4 = (V (i+2) k - 2)*(V (i+2) k + 2) by grind]
    exact pell (i+1) k
  have b : V (j+2) l * V (j+2) l - 4 = (l*l-4)*G (j+1) l*G (j+1) l := by
    rw [show V (j+2) l * V (j+2) l - 4 = (V (j+2) l - 2)*(V (j+2) l + 2) by grind]
    exact pell (j+1) l
  have e := window _ _ _ (d*G (i+1) k*G (j+1) l) hn hx hx' hy hy' (by rw [a,b]; grind)
  rw [(V_eq_G i k).1, (V_eq_G j l).1, h] at e
  have f : G i k = G j l := by omega
  have g := cassini i k
  rw [h,f] at g
  have := cassini j l
  have u := (pos k hk (i+1)).1.1
  have v := (pos l hl (j+1)).1.1
  have r : G (i+1) k = G (j+1) l := by
    apply Int.eq_of_mul_eq_mul_left (show G (i+1) k + G (j+1) l ≠ 0 by omega)
    have : G (i+1) k * G (i+1) k = G (j+1) l * G (j+1) l := by omega
    grind
  rw [G_step, G_step, r, f] at h
  apply Int.eq_of_mul_eq_mul_left (show G (j+1) l ≠ 0 by omega)
  grind

theorem chain_index_three_common_order (i : Nat) (hi : 3 < i) (k l d : Int)
    (hk : 3 ≤ k) (hl : 3 ≤ l) (hd : (k*k-4)*(l*l-4) = d*d) :
    G i k ≠ G 3 l := by
  intro h
  have := large_base i hi k l hk hl h
  have := common_order (i-2) 1 k l d hk hl hd (by rw [show i-2+2 = i by omega]; exact h)
  omega

/-! ### A cubic form when i+1 is a multiple of three -/

private theorem addition (k : Int) (a b : Nat) :
    G (a+b+2) k = G (a+1) k * G (b+1) k - G a k * G b k ∧
    G (a+b+3) k = G (a+1) k * G (b+2) k - G a k * G (b+1) k := by
  induction b with
  | zero =>
    rw [Nat.add_zero, G_step (a+1), G_step a]
    simp only [G]
    constructor <;> grind
  | succ b ih =>
    refine ⟨ih.2, ?_⟩
    change G (a+b+2+2) k = G (a+1) k*G (b+1+2) k - G a k*G (b+2) k
    rw [G_step (a+b+2), ih.1, ih.2, G_step (b+1), G_step b]
    grind

theorem triple (m : Nat) (k : Int) :
    G (3*m+2) k = (k*k-4)*G m k*G m k*G m k + 3*G m k := by
  have diff : V (m+2) k - V m k = (k*k-4)*G m k := by
    cases m with
    | zero => simp only [V,G]; grind
    | succ m =>
      rw [trace_eq, G_step, show V (m+1) k = k*V (m+2) k - V (m+3) k by
        rw [V_step (m+1), show m+1+1 = m+2 from rfl]; omega, trace_eq m, trace_eq, G_step]
      grind
  rw [show 3*m+2 = 2*m+m+2 by omega, (addition k (2*m) m).1, (G_double m k).2]
  have := (G_double m k).1
  have := (GV_invariant m k).1
  grind

/-- The common divisor of the two cubic variables is small.
No coprimality hypothesis on the quotients is needed. -/
theorem triple_divisor (m : Nat) (k l d : Int)
    (hk : 3 ≤ k) (hl : 3 ≤ l)
    (h : G (3*m+2) k = G 3 l) (hu : d ∣ G m k) (hv : d ∣ l) :
    d*d*d ∣ 2*l+3*G m k ∧ d*d*d < 5*l := by
  rw [triple,G_three] at h
  unfold cube at h
  have g := (pos k hk m).1.1
  have kk := Int.mul_self_le_mul_self (by decide : (0:Int) ≤ 3) hk
  have lt : G m k < l := by
    by_cases e : l ≤ G m k
    · have p := Int.mul_self_le_mul_self (by omega : 0 ≤ l) e
      have t := Int.mul_le_mul e p (Int.mul_nonneg (by omega) (by omega))
        (by omega : 0 ≤ G m k)
      have u := Int.mul_nonneg (by omega : 0 ≤ k*k-5)
        (Int.mul_nonneg (by omega : 0 ≤ G m k)
          (Int.mul_nonneg (by omega : 0 ≤ G m k) (by omega : 0 ≤ G m k)))
      have f : l*(l*l) = (k*k-5)*(G m k*(G m k*G m k)) +
          G m k*(G m k*G m k) + 3*G m k + 2*l := by grind
      omega
    · omega
  obtain ⟨x,hx⟩ := hu
  obtain ⟨y,hy⟩ := hv
  have dv : d*d*d ∣ 2*l+3*G m k := by
    refine ⟨y*y*y-(k*k-4)*x*x*x, ?_⟩
    rw [hx,hy] at h ⊢
    grind
  exact ⟨dv, Int.lt_of_le_of_lt (Int.le_of_dvd (by omega) dv) (by omega)⟩

/-- The first factor at i = 3m+2 cannot be absorbed in l.
In particular, k dividing l is impossible at i = 5. -/
theorem chain_index_three_triple (m : Nat) (hm : 1 ≤ m) (k l : Int)
    (hk : 3 ≤ k) (hl : 3 ≤ l) (hd : G m k ∣ l) :
    G (3*m+2) k ≠ G 3 l := by
  intro h
  have big := large_base _ (by omega : 3 < 3*m+2) k l hk hl h
  have ku : k ≤ G m k := mono k hk hm
  have g : 0 < G m k := by omega
  have small := (triple_divisor m k l (G m k) hk hl h (Int.dvd_refl _) hd).2
  rw [triple,G_three] at h
  generalize G m k = u at *
  have gu : 1 ≤ k*u := by
    have := Int.mul_le_mul_of_nonneg_left ku (by omega : 0 ≤ k)
    have := Int.mul_self_le_mul_self (by decide : (0:Int) ≤ 3) hk
    omega
  have lt : l < k*u := by
    by_cases ge : k*u ≤ l
    · have c := cube_inc gu ge
      have ks := Int.mul_self_le_mul_self (by decide : (0:Int) ≤ 3) hk
      have us := Int.mul_self_le_mul_self (by omega) ku
      have r : 2*k+4 ≤ k*k*k-(k*k-4) := by
        have t := Int.mul_le_mul_of_nonneg_left hk (by omega : 0 ≤ k*k)
        have := Int.mul_le_mul_of_nonneg_left hk (by omega : 0 ≤ k)
        omega
      have a := Int.mul_le_mul r (by omega : 1 ≤ u*u) (by decide) (by omega)
      have d := Int.mul_le_mul_of_nonneg_right a (show 0 ≤ u by omega)
      have e : cube (k*u) = cube l + ((k*k*k-(k*k-4))*(u*u))*u - (2*k+3)*u := by
        unfold cube at *
        grind
      rw [Int.mul_one, Int.add_mul] at d
      rw [Int.add_mul (2*k) 3 u] at e
      omega
    · omega
  have u5 : 5 ≤ u := by
    by_cases r : u ≤ 5
    · have := Int.mul_le_mul_of_nonneg_left r (by omega : 0 ≤ k)
      omega
    · omega
  have f := Int.mul_le_mul ku u5 (by decide) (by omega)
  have t := Int.mul_le_mul_of_nonneg_right f (by omega : 0 ≤ u)
  rw [show k*5*u = 5*(k*u) by grind] at t
  omega

end AutoMath.SquareRootsOfUnityIndexThree
