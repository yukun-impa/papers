import AutoMath.SquareRootsOfUnityOddResidual

/-!
An Init-only Gauss lemma for arbitrary odd moduli. We use additive notation:
the Jacobi character on units is the parity of the number of upper-half
residues, so a square has parity zero. Reciprocity follows by counting
lattice points in the two triangles of a rectangle. This discharges
both Jacobi hypotheses of `SquareRootsOfUnityOddResidual`.

For the odd index pairs (2n+1, 2) we exclude all odd parameters k
and all multiples of four. In the remaining class, k = 2 mod 4, we
show that a collision would require k ≥ 46, n ≥ 59 and 2n+3 to be a square
whose prime factors are at least eleven and all divide k-2. See
`chain_remaining` and `Rank.descend` for the remaining conditions.
-/
namespace AutoMath.SquareRootsOfUnityJacobi

/-! ### Finite sums over the integers from 1 to n -/

def total : Nat → (Int → Int) → Int
  | 0, _ => 0
  | n+1, f => total n f + f (n+1)

theorem total_congr {n : Nat} {f g : Int → Int}
    (h : ∀ i : Int, 0 < i → i ≤ n → f i = g i) : total n f = total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, total, ih (fun i hi he => h i hi (by omega)), h _ (by omega) (by omega)]

theorem total_mod {n : Nat} {f g : Int → Int}
    (h : ∀ i : Int, 0 < i → i ≤ n → f i % 2 = g i % 2) :
    total n f % 2 = total n g % 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := ih (fun i hi he => h i hi (by omega))
    have := h (n+1) (by omega) (by omega)
    rw [total, total]
    omega

theorem total_const (n : Nat) (a : Int) : total n (fun _ => a) = n * a := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]

theorem total_add (n : Nat) (f g : Int → Int) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; omega

theorem total_swap (n k : Nat) (f : Int → Int → Int) :
    total n (fun i => total k (f i)) = total k (fun j => total n (fun i => f i j)) := by
  induction n with
  | zero => simp [total, total_const]
  | succ n ih => simp only [total, ih, total_add]

theorem total_single (n : Nat) (x a : Int) :
    total n (fun i => if i = x then a else 0) = if 0 < x ∧ x ≤ n then a else 0 := by
  induction n with
  | zero => simp [total]; omega
  | succ n ih => rw [total, ih]; split <;> split <;> split <;> omega

/-- Reindex a sum by a map with a two-sided inverse on the interval. -/
theorem total_perm (n : Nat) (p q f : Int → Int)
    (hp : ∀ i : Int, 0 < i → i ≤ n → 0 < p i ∧ p i ≤ n ∧ q (p i) = i)
    (hq : ∀ j : Int, 0 < j → j ≤ n → 0 < q j ∧ q j ≤ n ∧ p (q j) = j) :
    total n (fun i => f (p i)) = total n f := by
  let t := fun i j => if j = p i then f (p i) else (0 : Int)
  calc
    _ = total n (fun i => total n (t i)) := by
      apply total_congr
      intro i hi he
      obtain ⟨h, h', _⟩ := hp i hi he
      simp [t, total_single, h, h']
    _ = _ := by
      rw [total_swap]
      apply total_congr
      intro j hj he
      obtain ⟨h, h', e⟩ := hq j hj he
      refine Eq.trans (b := total n (fun i => if i = q j then f j else 0)) ?_ ?_
      · apply total_congr
        intro i hi hi'
        have := (hp i hi hi').2.2
        unfold t
        split <;> split <;> grind
      · simp [total_single, h, h']

/-! ### Signed representatives on a half system -/

/-- A Bézout witness for a unit modulo m. -/
def UnitMod (a m : Int) : Prop := ∃ u v : Int, a * u = 1 + m * v

theorem UnitMod.symm {a m : Int} (h : UnitMod a m) : UnitMod m a := by
  obtain ⟨u, v, h⟩ := h
  exact ⟨-v, -u, by grind⟩

theorem UnitMod.factor {a b m : Int} (h : UnitMod (a * b) m) : UnitMod a m := by
  obtain ⟨u, v, h⟩ := h
  exact ⟨b*u, v, by rw [← Int.mul_assoc, h]⟩

theorem UnitMod.nonzero {a m i : Int} (h : UnitMod a m) (hi : 0 < i) (he : i < m) :
    (a * i) % m ≠ 0 := by
  obtain ⟨u, v, h⟩ := h
  intro hz
  obtain ⟨w, hw⟩ := Int.dvd_of_emod_eq_zero hz
  have e : i = m * (w*u - v*i) := by grind
  have h0 : i % m = 0 := Int.emod_eq_zero_of_dvd ⟨_, e⟩
  rw [Int.emod_eq_of_lt (by omega) he] at h0
  omega

def rep (m z : Int) := min (z % m) (m - z % m)
def bit (m z : Int) : Int := if m < 2 * (z % m) then 1 else 0

theorem neg_rem {m z : Int} (hm : 0 < m) (hz : z % m ≠ 0) :
    (-z) % m = m - z % m := by
  rw [Int.neg_emod, ite_eq_right (fun h => hz (Int.emod_eq_zero_of_dvd h))]
  omega

theorem mul_rem (a z m : Int) : (a * (z % m)) % m = (a*z) % m := by
  rw [Int.mul_emod a (z % m), Int.emod_emod, ← Int.mul_emod]

theorem rep_mul (m z a : Int) :
    (a * rep m z) % m = if m < 2 * (z % m) then (-(a*z)) % m else (a*z) % m := by
  unfold rep
  split
  · rw [Int.min_eq_right (by omega), Int.mul_sub, Int.sub_eq_add_neg, Int.mul_add_emod_self_right,
        ← Int.neg_mul, mul_rem, Int.neg_mul]
  · rw [Int.min_eq_left (by omega), mul_rem]

def half (m : Int) : Nat := (m / 2).toNat

def flips (a m : Int) : Int := total (half m) (fun i => bit m (a*i))

theorem rep_range {a m i : Int} (hm : 0 < m) (ha : UnitMod a m)
    (hi : 0 < i) (he : i ≤ half m) :
    0 < rep m (a*i) ∧ rep m (a*i) ≤ half m := by
  unfold half at *
  have := ha.nonzero hi (by omega)
  have := Int.emod_nonneg (a*i) (by omega : m ≠ 0)
  have := Int.emod_lt_of_pos (a*i) hm
  unfold rep
  omega

theorem rep_inv {a u m v i : Int} (hm : 0 < m) (h : a * u = 1 + m*v)
    (hi : 0 < i) (he : i ≤ half m) : rep m (u * rep m (a*i)) = i := by
  unfold half at he
  have e : (u * (a*i)) % m = i := by
    rw [show u*(a*i) = i + m*(v*i) by grind, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (by omega) (by omega)]
  have ne := neg_rem hm (show (u*(a*i)) % m ≠ 0 by omega)
  unfold rep
  rw [show min (a*i % m) (m - a*i % m) = rep m (a*i) from rfl, rep_mul]
  split <;> omega

theorem rep_perm {a m : Int} (hm : 0 < m) (ha : UnitMod a m) (f : Int → Int) :
    total (half m) (fun i => f (rep m (a*i))) = total (half m) f := by
  obtain ⟨u, v, h⟩ := ha
  have h' : u * a = 1 + m*v := by rw [Int.mul_comm, h]
  apply total_perm _ (fun i => rep m (a*i)) (fun j => rep m (u*j)) f
  · intro i hi he
    have hh := rep_range hm (show UnitMod a m from ⟨u,v,h⟩) hi he
    exact ⟨hh.1, hh.2, rep_inv hm h hi he⟩
  · intro j hj he
    have hh := rep_range hm (show UnitMod u m from ⟨a,v,h'⟩) hj he
    exact ⟨hh.1, hh.2, rep_inv hm h' hj he⟩

/-- Negating a nonzero residue modulo an odd number toggles the half. -/
theorem bit_mul {a z m : Int} (hm : 0 < m) (ho : m % 2 = 1) (hz : a*z % m ≠ 0) :
    bit m (a*z) % 2 = (bit m (a * rep m z) + bit m z) % 2 := by
  unfold bit
  rw [rep_mul, neg_rem hm hz]
  by_cases h : m < 2 * (z % m)
  · simp only [h, ↓reduceIte]
    split <;> split <;> omega
  · simp [h]

/-- Multiplicativity in additive notation. No primality assumption. -/
theorem flips_mul {a b m : Int} (hm : 0 < m) (ho : m % 2 = 1) (hab : UnitMod (a*b) m) :
    flips (a*b) m % 2 = (flips a m + flips b m) % 2 := by
  have hb := (show UnitMod (b*a) m by rw [Int.mul_comm]; exact hab).factor
  unfold flips
  rw [← rep_perm hm hb (fun i => bit m (a*i)), ← total_add]
  apply total_mod
  intro i hi he
  have hz := hab.nonzero hi (by unfold half at he; omega)
  rw [Int.mul_assoc] at hz ⊢
  exact bit_mul hm ho hz

theorem flips_congr {a b m : Int} (h : m ∣ a - b) : flips a m = flips b m := by
  obtain ⟨v, h⟩ := h
  apply total_congr
  intro i _ _
  unfold bit
  rw [show a*i = b*i + m*(v*i) by grind, Int.add_mul_emod_self_left]

theorem flips_neg_one {m : Int} (hm : 0 < m) (ho : m % 2 = 1) :
    flips (-1) m = m / 2 := by
  have e : flips (-1) m = total (half m) (fun _ => 1) := by
    apply total_congr
    intro i hi he
    unfold half at he
    have r := Int.emod_eq_of_lt (show 0 ≤ i by omega) (show i < m by omega)
    unfold bit
    rw [Int.neg_mul, Int.one_mul, neg_rem hm (by omega)]
    split <;> omega
  rw [e, total_const, Int.mul_one]
  unfold half
  omega

theorem flips_two (m : Int) (hm : 0 < m) (ho : m % 2 = 1) :
    flips 2 m = m / 2 - m / 4 := by
  have count (n : Nat) : total n (fun i => if m < 4*i then 1 else 0) =
      max 0 ((n : Int) - m / 4) := by
    induction n with
    | zero => rw [total]; omega
    | succ n ih => rw [total, ih]; split <;> omega
  have e : flips 2 m = total (half m) (fun i => if m < 4*i then 1 else 0) := by
    apply total_congr
    intro i hi he
    unfold half at he
    unfold bit
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    split <;> split <;> omega
  rw [e, count]
  unfold half
  omega

/-- A unit square has even parity. We will apply this to a purported
square root of `-c`, after finding a unit witness for `c`. -/
theorem nonsquare {c m : Int} (hm : 0 < m) (h7 : m % 8 = 7) (hc : UnitMod c m)
    (he : flips c m % 2 = 0) (d : Int) : ¬ m ∣ d*d + c := by
  rintro ⟨w, hw⟩
  obtain ⟨u, v, hv⟩ := hc
  have hn : UnitMod (-1 * c) m := ⟨-u, v, by grind⟩
  have hd : UnitMod (d*d) m := ⟨-u, v-w*u, by grind⟩
  have ho : m % 2 = 1 := by omega
  have hs := flips_mul hm ho hd
  have ht := flips_mul hm ho hn
  rw [flips_neg_one hm ho] at ht
  rw [flips_congr (show m ∣ d*d - -1 * c from ⟨w, by grind⟩)] at hs
  omega

/-! ### Eisenstein's lattice count -/

def floors (a m : Int) := total (half m) (fun i => a*i / m)

/-- For odd `a`, the parity of the floor sum is the sign parity.
Reduce `a*i = m*q + r` modulo two, replacing the upper-half remainder
by `m - rep`. The representatives then sum to exactly the original sum. -/
theorem flips_floors {a m : Int} (hm : 0 < m) (ho : m % 2 = 1)
    (ha : a % 2 = 1) (hu : UnitMod a m) : flips a m % 2 = floors a m % 2 := by
  have h : (flips a m + total (half m) (fun i => rep m (a*i))) % 2 =
      (floors a m + total (half m) (fun i => i)) % 2 := by
    unfold flips floors
    rw [← total_add, ← total_add]
    apply total_mod
    intro i _ _
    have eq := Int.mul_ediv_add_emod (a*i) m
    have e₁ : (a*i) % 2 = i % 2 := by
      rw [Int.mul_emod, ha, Int.one_mul, Int.emod_emod]
    have e₂ : (m * (a*i/m)) % 2 = (a*i/m) % 2 := by
      rw [Int.mul_emod, ho, Int.one_mul, Int.emod_emod]
    unfold bit rep
    split <;> omega
  rw [rep_perm hm hu (fun i => i)] at h
  omega

theorem total_below (n : Nat) (x : Int) (hx : 0 ≤ x) :
    total n (fun j => if j ≤ x then 1 else 0) = min (n : Int) x := by
  induction n with
  | zero => rw [total]; omega
  | succ n ih => rw [total, ih]; split <;> omega

theorem floors_triangle {a m : Int} (hm : 0 < m) (ho : m % 2 = 1) (ha : 0 < a) :
    floors a m = total (half m) (fun i => total (half a)
      (fun j => if m*j ≤ a*i then 1 else 0)) := by
  apply total_congr
  intro i hi he
  have h0 := (Int.ediv_nonneg_iff_of_pos hm).2 (Int.mul_nonneg
    (show 0 ≤ a by omega) (show 0 ≤ i by omega))
  have h1 : a*i/m ≤ half a := by
    unfold half at *
    have h := Int.mul_lt_mul_of_pos_left (show 2*i < m by omega) ha
    have h' := (Int.le_ediv_iff_mul_le hm).1 (Int.le_refl (a*i/m))
    have h'' : (2*(a*i/m))*m < a*m := by grind
    have : 2*(a*i/m) < a := by
      apply Classical.byContradiction
      intro hn
      have := Int.mul_le_mul_of_nonneg_right (show a ≤ 2*(a*i/m) by omega)
        (show 0 ≤ m by omega)
      omega
    omega
  simp only [Int.mul_comm m, ← Int.le_ediv_iff_mul_le hm]
  rw [total_below _ _ h0, Int.min_eq_right h1]

theorem floors_rectangle {a m : Int} (hm : 0 < m) (ho : m % 2 = 1)
    (ha : 0 < a) (ho' : a % 2 = 1) (hu : UnitMod a m) :
    floors a m + floors m a = (m/2)*(a/2) := by
  rw [floors_triangle hm ho ha, floors_triangle ha ho' hm,
      total_swap (half a) (half m) (fun j i => if a*i ≤ m*j then 1 else 0), ← total_add]
  have e : (m/2)*(a/2) = total (half m) (fun _ => total (half a) (fun _ => 1)) := by
    rw [total_const, total_const, Int.mul_one]
    unfold half
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
  rw [e]
  apply total_congr
  intro i hi he
  rw [← total_add]
  apply total_congr
  intro j _ _
  have hne : a*i ≠ m*j := fun h => hu.nonzero hi (by unfold half at he; omega)
    (Int.emod_eq_zero_of_dvd ⟨j,h⟩)
  split <;> split <;> omega

/-- Quadratic reciprocity for the Gauss sign on odd positive coprime integers. -/
theorem reciprocity {a m : Int} (hm : 0 < m) (ho : m % 2 = 1)
    (ha : 0 < a) (ho' : a % 2 = 1) (hu : UnitMod a m) :
    (flips a m + flips m a) % 2 = (m/2)*(a/2) % 2 := by
  have := flips_floors hm ho ho' hu
  have := flips_floors ha ho' ho hu.symm
  have := floors_rectangle hm ho ha ho' hu
  omega

/-! ### The two inputs for the odd-index reduction -/

theorem divisor_parity {M : Int} (hM : 0 < M) (h7 : M % 8 = 7) (n : Nat) :
    ∀ c : Int, c.toNat = n → 0 < c → c ∣ M + 1 → flips c M % 2 = 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro c hn hc ⟨u, hu⟩
    have ho : M % 2 = 1 := by omega
    have h : UnitMod c M := ⟨u, 1, by omega⟩
    by_cases ha : c % 2 = 1
    · have hr := reciprocity hM ho hc ha h
      rw [flips_congr (show c ∣ M - -1 from ⟨u, by omega⟩), flips_neg_one hc ha] at hr
      have hp : M/2 * (c/2) % 2 = c/2 % 2 := by
        rw [Int.mul_emod, show M/2 % 2 = 1 by omega, Int.one_mul, Int.emod_emod]
      omega
    · have e : c = 2 * (c/2) := by omega
      have ht := ih (c/2).toNat (by omega) (c/2) rfl (by omega)
        (show c/2 ∣ M+1 from ⟨2*u, by grind⟩)
      have hr := flips_mul hM ho (show UnitMod (2*(c/2)) M by rw [← e]; exact h)
      rw [← e, flips_two M hM ho] at hr
      omega

/-- If `x ≡ 1 mod 4` and `m = x²+x-1`, then `x` and `-(x+1)` both have even
parity modulo `m`. In the second case multiply by `x` to get `-1`. -/
theorem quadratic_parity {x M m : Int} (hx : 3 ≤ x) (h1 : x % 4 = 1)
    (em : m = x*x+x-1) (hm : 0 < m) (hm1 : m % 4 = 1)
    (hd : m ∣ M - x ∨ m ∣ M + (x+1)) : UnitMod M m ∧ flips M m % 2 = 0 := by
  have ho : m % 2 = 1 := by omega
  have hu : UnitMod x m := ⟨x+1, 1, by grind⟩
  have hr := reciprocity hm ho (by omega : 0 < x) (by omega) hu
  rw [flips_congr (show x ∣ m - -1 from ⟨x+1, by grind⟩),
      flips_neg_one (by omega) (by omega), Int.mul_emod (m/2),
      show m/2 % 2 = 0 by omega, Int.zero_mul] at hr
  have hx0 : flips x m % 2 = 0 := by omega
  rcases hd with ⟨v, hv⟩ | ⟨v, hv⟩
  · refine ⟨⟨x+1, 1 + v*(x+1), by grind⟩, ?_⟩
    rw [flips_congr (show m ∣ M-x from ⟨v, hv⟩), hx0]
  · have h : M*x = -1 + m*(v*x-1) := by grind
    have hux : UnitMod (M*x) m := ⟨-1, 1-v*x, by grind⟩
    have hmul := flips_mul hm ho hux
    rw [flips_congr (show m ∣ M*x - -1 from ⟨v*x-1, by omega⟩),
        flips_neg_one hm ho] at hmul
    exact ⟨hux.factor, by omega⟩

/-! ### Sign rules used for even parameters

`Sign a m b` records a unit with Jacobi sign (-1)^b. We only need
positive odd moduli, and include those conditions in the predicate.
-/

def Sign (a m b : Int) : Prop :=
  0 < m ∧ m % 2 = 1 ∧ UnitMod a m ∧ flips a m % 2 = b % 2

variable {a m b c d : Int}

theorem Sign.change (h : Sign a m b) (e : b % 2 = c % 2) : Sign a m c :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans e⟩

theorem Sign.congr (h : Sign a m b) (e : m ∣ c - a) : Sign c m b := by
  obtain ⟨hm, ho, ⟨u, v, hu⟩, he⟩ := h
  refine ⟨hm, ho, ?_, by rw [flips_congr e, he]⟩
  obtain ⟨w, hw⟩ := e
  exact ⟨u, v+w*u, by grind⟩

theorem Sign.swap (h : Sign a m b) (ha : 0 < a) (ho : a % 2 = 1) :
    Sign m a (b + (m/2 % 2)*(a/2 % 2)) := by
  obtain ⟨hm, hm', hu, he⟩ := h
  refine ⟨ha, ho, hu.symm, ?_⟩
  have e := reciprocity hm hm' ha ho hu
  rw [Int.mul_emod (m/2)] at e
  omega

theorem Sign.neg (h : Sign a m b) : Sign (-a) m (b + m/2) := by
  obtain ⟨hm, ho, ⟨u, v, hu⟩, he⟩ := h
  have hv : UnitMod (-1 * a) m := ⟨-u, v, by grind⟩
  have e := flips_mul hm ho hv
  rw [flips_neg_one hm ho, Int.neg_mul, Int.one_mul] at e
  rw [Int.neg_mul, Int.one_mul] at hv
  exact ⟨hm, ho, hv, by omega⟩

theorem Sign.one (hm : 0 < m) (ho : m % 2 = 1) : Sign 1 m 0 := by
  have h : Sign (-1) m (m/2) :=
    ⟨hm, ho, ⟨-1,0,by simp⟩, by rw [flips_neg_one hm ho]⟩
  have e := h.neg
  rw [Int.neg_neg] at e
  exact e.change (by omega)

theorem Sign.not_square (h : Sign a m 1) (ha : 0 < a) (ho : a % 2 = 1) (z : Int) : m ≠ z*z := by
  intro e
  have hs := h.swap ha ho
  have hm := h.1
  have hm2 := h.2.1
  have hp : 0 < z ∨ 0 < -z := by
    by_cases hz : z = 0
    · rw [hz] at e; omega
    · omega
  obtain ⟨u, hpos, hu'⟩ : ∃ u : Int, 0 < u ∧ m = u*u := by
    rcases hp with h | h
    · exact ⟨z,h,e⟩
    · exact ⟨-z,h,by grind⟩
  have ho' : u % 2 = 1 := by
    rw [hu', Int.mul_emod] at hm2
    by_cases h : u % 2 = 0
    · rw [h] at hm2; omega
    · omega
  have hm4 : m % 4 = 1 := by
    obtain ⟨v, ev⟩ : ∃ v, u = 2*v+1 := ⟨u/2, by omega⟩
    have : m = 4*(v*v+v)+1 := by grind
    omega
  rw [show m/2 % 2 = 0 by omega, Int.zero_mul, Int.add_zero, hu'] at hs
  have := flips_mul ha ho hs.2.2.1
  have := hs.2.2.2
  omega

/-! ### Every positive odd nonsquare admits a negative sign -/

namespace Detect

theorem unit_cancel {a m u v : Int} (ha : UnitMod a m)
    (e : m ∣ a*u - a*v) : m ∣ u-v := by
  obtain ⟨s,t,h⟩ := ha
  obtain ⟨w,hw⟩ := e
  exact ⟨w*s-t*(u-v), by grind⟩

theorem total_le {n : Nat} {f g : Int → Int}
    (h : ∀ i : Int, 0 < i → i ≤ n → f i ≤ g i) : total n f ≤ total n g := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih =>
    rw [total, total]
    exact Int.add_le_add (ih (fun i hi he => h i hi (by omega))) (h _ (by omega) (by omega))

theorem diagonal (n : Nat) (f : Int → Int → Int) (h : ∀ i j, f i j = f j i) :
    total n (fun i => total n (f i)) % 2 = total n (fun i => f i i) % 2 := by
  let g := fun i j => if i < j then f i j else 0
  have e : total n (fun i => total n (f i)) =
      total n (fun i => total n (g i)) + total n (fun i => total n (fun j => g j i)) +
      total n (fun i => f i i) := by
    rw [← total_add, ← total_add]
    apply total_congr
    intro i hi he
    rw [← total_add]
    have r : f i i = total n (fun j => if j = i then f i i else 0) := by
      rw [total_single, ite_eq_left ⟨hi,he⟩]
    rw [r, ← total_add]
    apply total_congr
    intro j _ _
    unfold g
    have := h i j
    split <;> split <;> split <;> grind
  rw [total_swap n n g] at e
  omega

def hit (m a i j : Int) : Int := if (i*j) % m = a % m then 1 else 0

def count (m a : Int) := total (half m) (fun i => hit m a i i)

theorem count_parity (m a : Int) :
    total (half m) (fun i => total (half m) (hit m a i)) % 2 = count m a % 2 := by
  apply diagonal
  intro i j
  unfold hit
  rw [Int.mul_comm]

/-- Local characterization of a prime, sufficient for the counting argument. -/
def FieldMod (m : Int) : Prop := ∀ i : Int, 0 < i → i < m → UnitMod i m

theorem row {i u v : Int} (hm : 0 < m) (hu : i*u = 1 + m*v) (a : Int)
    (ha : a*u % m ≠ 0) :
    total (half m) (hit m a i) = 1 - bit m (a*u) := by
  have h : total (half m) (hit m a i) =
      total (half m) (fun j => if j = a*u % m then 1 else 0) := by
    apply total_congr
    intro j hj he
    unfold half at he
    have hj' := Int.emod_eq_of_lt (show 0 ≤ j by omega) (show j < m by omega)
    have e : i*j % m = a % m ↔ j = a*u % m := by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero]
      conv => rhs; lhs; rw [← hj']
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero]
      constructor
      · rintro ⟨w,hw⟩
        exact ⟨w*u-v*j, by grind⟩
      · rintro ⟨w,hw⟩
        exact ⟨w*i+v*a, by grind⟩
    unfold hit
    simp only [e]
  rw [h, total_single]
  unfold bit half
  have := Int.emod_nonneg (a*u) (by omega : m ≠ 0)
  split <;> split <;> omega

theorem rows {i : Int} (hm : 1 < m) (ho : m % 2 = 1) (hi : UnitMod i m) :
    total (half m) (hit m 1 i) + total (half m) (hit m (-1) i) = 1 := by
  obtain ⟨u,v,hu⟩ := hi
  have ht : UnitMod u m := ⟨i,v,by rw [Int.mul_comm,hu]⟩
  have hz := ht.nonzero (by decide : (0:Int) < 1) hm
  rw [Int.mul_one] at hz
  have e := neg_rem (by omega : 0 < m) hz
  have := Int.emod_lt_of_pos u (by omega : 0 < m)
  rw [row (by omega) hu 1 (by rw [Int.one_mul]; exact hz),
    row (by omega) hu (-1) (by rw [Int.neg_mul, Int.one_mul, e]; omega),
    Int.neg_mul, Int.one_mul]
  unfold bit
  rw [e]
  split <;> split <;> omega

/-- Reindex rows of `ij = a` by the half representatives of `a*i`.
An upper-half residue exchanges the rows for 1 and -1. -/
theorem rows_reindex {i : Int} (hm : 1 < m) (ho : m % 2 = 1)
    (hi : UnitMod i m) (ha : UnitMod a m) :
    total (half m) (hit m a (rep m (a*i))) % 2 =
      (total (half m) (hit m 1 i) + bit m (a*i)) % 2 := by
  have e (j : Int) :
      hit m a (rep m (a*i)) j = if m < 2*(a*i % m) then hit m (-1) i j else hit m 1 i j := by
    unfold hit
    rw [Int.mul_comm (rep _ _), rep_mul]
    by_cases h : m < 2*(a*i % m)
    · simp only [h, ↓reduceIte]
      have iff : -(j*(a*i)) % m = a % m ↔ i*j % m = (-1) % m := by
        simp only [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero]
        constructor
        · rintro ⟨w,hw⟩
          exact unit_cancel ha ⟨-w,by grind⟩
        · rintro ⟨w,hw⟩
          exact ⟨-a*w,by grind⟩
      simp only [iff]
    · simp only [h, ↓reduceIte]
      have iff : j*(a*i) % m = a % m ↔ i*j % m = 1 % m := by
        simp only [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero]
        constructor
        · rintro ⟨w,hw⟩
          exact unit_cancel ha ⟨w,by grind⟩
        · rintro ⟨w,hw⟩
          exact ⟨a*w,by grind⟩
      simp only [iff]
  have h := rows hm ho hi
  unfold bit
  split
  · have he : hit m a (rep m (a*i)) = hit m (-1) i :=
      funext fun j => (e j).trans (ite_eq_left (by assumption))
    rw [he]; omega
  · have he : hit m a (rep m (a*i)) = hit m 1 i :=
      funext fun j => (e j).trans (ite_eq_right (by assumption))
    rw [he]; omega

theorem count_one (hm : 1 < m) (ho : m % 2 = 1) (hf : FieldMod m) : count m 1 = 1 := by
  have he : count m 1 = total (half m) (fun i => if i = 1 then 1 else 0) := by
    apply total_congr
    intro i hi he
    unfold half at he
    unfold hit
    by_cases h : i = 1
    · simp [h]
    have hz := (hf (i+1) (by omega) (by omega)).nonzero
      (show 0 < i-1 by omega) (by omega)
    have : i*i % m ≠ 1 % m := by
      intro h
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero] at h
      rw [show (i+1)*(i-1) = i*i-1 by grind] at hz
      exact hz h
    simp [this, h]
  rw [he, total_single, ite_eq_left (by unfold half; omega)]

theorem count_flip (hm : 1 < m) (ho : m % 2 = 1) (hf : FieldMod m) (ha : UnitMod a m) :
    count m a % 2 = (1 + flips a m) % 2 := by
  have e := count_parity m 1
  rw [count_one hm ho hf] at e
  have h : total (half m) (fun i => total (half m) (hit m a i)) % 2 =
      (total (half m) (fun i => total (half m) (hit m 1 i)) + flips a m) % 2 := by
    rw [← rep_perm (by omega : 0 < m) ha (fun i => total (half m) (hit m a i))]
    unfold flips
    rw [← total_add]
    apply total_mod
    intro i hi he
    exact rows_reindex hm ho (hf i hi (by unfold half at he; omega)) ha
  rw [count_parity] at h
  omega

theorem count_bound (hm : 1 < m) :
    total (m-1).toNat (count m) ≤ (half m : Int) := by
  unfold count
  rw [total_swap _ _ (fun a i => hit m a i i)]
  have he : (half m : Int) = total (half m) (fun _ => 1) := by
    rw [total_const, Int.mul_one]
  rw [he]
  apply total_le
  intro i _ _
  have e : total (m-1).toNat (fun a => hit m a i i) =
      total (m-1).toNat (fun a => if a = i*i % m then 1 else 0) := by
    apply total_congr
    intro a ha he
    unfold hit
    rw [Int.emod_eq_of_lt (show 0 ≤ a by omega) (show a < m by omega)]
    split <;> split <;> omega
  rw [e, total_single]
  split <;> omega

theorem field_detect (hm : 1 < m) (ho : m % 2 = 1) (hf : FieldMod m) :
    ∃ a, Sign a m 1 := by
  apply Classical.byContradiction
  intro h
  have he : total (m-1).toNat (fun _ => 1) ≤ total (m-1).toNat (count m) := by
    apply total_le
    intro a ha he
    have u := hf a ha (by omega)
    have hn : flips a m % 2 ≠ 1 := fun e => h ⟨a,by omega,ho,u,e⟩
    have h1 := count_flip hm ho hf u
    have h0 : total (half m) (fun _ => 0) ≤ count m a := by
      apply total_le
      intro i _ _
      unfold hit
      split <;> omega
    rw [total_const, Int.mul_zero] at h0
    omega
  rw [total_const, Int.mul_one] at he
  have := count_bound hm
  unfold half at *
  omega

end Detect

theorem UnitMod.mul {u v : Int} (hu : UnitMod u m) (hv : UnitMod v m) : UnitMod (u*v) m := by
  obtain ⟨r,s,hr⟩ := hu
  obtain ⟨t,w,ht⟩ := hv
  exact ⟨r*t, s*(v*t)+w, by grind⟩

theorem UnitMod.congr (ha : UnitMod a m) (e : m ∣ b - a) : UnitMod b m := by
  obtain ⟨u,v,hu⟩ := ha
  obtain ⟨w,hw⟩ := e
  exact ⟨u,v+w*u,by grind⟩

/-- Multiplicativity in the modulus by lifting the numerator to one mod four. -/
theorem Sign.bottom_mul {u v : Int} (hu : Sign a u b) (hv : Sign a v c) :
    Sign a (u*v) (b+c) := by
  have hm := Int.mul_pos hu.1 hv.1
  have ho : u*v % 2 = 1 := by rw [Int.mul_emod, hu.2.1, hv.2.1]; decide
  obtain ⟨p,hp,h4,hw⟩ : ∃ p : Int, 0 < p ∧ p % 4 = 1 ∧ u*v ∣ p-a := by
    let r := a % (u*v)
    let t := ((1-r)*(u*v)) % 4 + 4
    have hr : 0 ≤ r := Int.emod_nonneg _ (by omega)
    have ht : 0 < t := by unfold t; omega
    have hsq : (u*v)*(u*v) % 4 = 1 := by
      rw [Int.mul_emod]
      rcases (show u*v%4 = 1 ∨ u*v%4 = 3 by omega) with h | h <;> rw [h] <;> decide
    refine ⟨r+t*(u*v), by have := Int.mul_pos ht hm; omega, ?_, ?_⟩
    · have he : (t*(u*v)) % 4 = (1-r) % 4 := by
        rw [Int.mul_emod, show t % 4 = ((1-r)*(u*v)) % 4 by unfold t; omega,
          ← Int.mul_emod, Int.mul_assoc, Int.mul_emod, hsq, Int.mul_one, Int.emod_emod]
      omega
    · obtain ⟨w,hw⟩ := (show u*v ∣ r-a from Int.dvd_emod_sub_self)
      exact ⟨w+t,by grind⟩
  have hpo : p % 2 = 1 := by omega
  have e := (hu.congr (Int.dvd_trans (Int.dvd_mul_right u v) hw)).swap hp hpo
  have e' := (hv.congr (Int.dvd_trans (Int.dvd_mul_left u v) hw)).swap hp hpo
  have h := flips_mul hp hpo (e.2.2.1.mul e'.2.2.1)
  have g : Sign (u*v) p (b+c) := by
    have h1 := e.2.2.2
    have h2 := e'.2.2.2
    rw [show p/2%2 = 0 by omega, Int.mul_zero] at h1 h2
    exact ⟨hp,hpo,e.2.2.1.mul e'.2.2.1,by omega⟩
  have q := g.swap hm ho
  rw [show p/2%2 = 0 by omega, Int.zero_mul, Int.add_zero] at q
  obtain ⟨w,hw⟩ := hw
  exact q.congr ⟨-w,by grind⟩

namespace Detect

/-- Euclidean descent gives a unit or a nontrivial common divisor. -/
theorem unit_or_factor (n : Nat) : ∀ m a : Int, 0 < m → m.toNat = n →
    UnitMod a m ∨ ∃ p : Int, 1 < p ∧ p ∣ a ∧ p ∣ m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro m a hm hn
    have e := Int.emod_add_mul_ediv a m
    have h0 := Int.emod_nonneg a (by omega : m ≠ 0)
    have h1 := Int.emod_lt_of_pos a hm
    by_cases h : a % m = 0
    · by_cases g : m = 1
      · exact Or.inl ⟨0,-1,by grind⟩
      · exact Or.inr ⟨m,by omega,Int.dvd_of_emod_eq_zero h,Int.dvd_refl _⟩
    rcases ih (a%m).toNat (by omega) (a%m) m (by omega) rfl with hu | ⟨p,hp,⟨v,hv⟩,⟨u,hu⟩⟩
    · exact Or.inl (hu.symm.congr Int.dvd_self_sub_emod)
    · exact Or.inr ⟨p,hp,⟨u+v*(a/m),by grind⟩,v,hv⟩

theorem field_factor (n : Nat) : ∀ m : Int, 1 < m → m.toNat = n →
    ∃ p : Int, 1 < p ∧ FieldMod p ∧ p ∣ m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro m hm hn
    by_cases h : FieldMod m
    · exact ⟨m,hm,h,Int.dvd_refl _⟩
    apply Classical.byContradiction
    intro bad
    apply h
    intro a ha he
    rcases unit_or_factor _ m a (by omega) rfl with hu | ⟨p,hp,hd,hpm⟩
    · exact hu
    · have := Int.le_of_dvd ha hd
      obtain ⟨q,hq,hf,hqp⟩ := ih p.toNat (by omega) p hp rfl
      exact False.elim (bad ⟨q,hq,hf,Int.dvd_trans hqp hpm⟩)

theorem residue_unit (hm : 1 < m) (hf : FieldMod m) (h : ¬ m ∣ a) : UnitMod a m := by
  have h0 := Int.emod_nonneg a (by omega : m ≠ 0)
  have hn : a % m ≠ 0 := fun e => h (Int.dvd_of_emod_eq_zero e)
  exact (hf _ (by omega : 0 < a % m) (Int.emod_lt_of_pos _ (by omega))).congr
    Int.dvd_self_sub_emod

theorem odd_factors {u v : Int} (ho : u*v % 2 = 1) : u%2 = 1 ∧ v%2 = 1 := by
  rw [Int.mul_emod] at ho
  by_cases h : u%2 = 0
  · rw [h] at ho; omega
  by_cases e : v%2 = 0
  · rw [e, Int.mul_zero] at ho; omega
  omega

theorem detect (n : Nat) : ∀ m : Int, 0 < m → m.toNat = n → m%2 = 1 →
    (∀ z : Int, m ≠ z*z) → ∃ a, Sign a m 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro m hm hn ho h
    have h1 : 1 < m := by have := h 1; omega
    obtain ⟨p,hp,hf,v,rfl⟩ := field_factor _ m h1 rfl
    obtain ⟨hp2,hv2⟩ := odd_factors ho
    have hv := Int.pos_of_mul_pos_right hm (by omega)
    by_cases d : p ∣ v
    · obtain ⟨r,rfl⟩ := d
      have hr := Int.pos_of_mul_pos_right hv (by omega)
      have hr2 := (odd_factors hv2).2
      have hlt : r < p*(p*r) := by
        have := Int.mul_lt_mul_of_pos_right hp hr
        have := Int.mul_lt_mul_of_pos_right hp hv
        omega
      obtain ⟨a,ha⟩ := ih r.toNat (by omega) r hr rfl hr2
        (fun z he => h (p*z) (by grind))
      obtain ⟨b,hb,hbp⟩ : ∃ b, Sign b r 1 ∧ UnitMod b p := by
        by_cases hd : p ∣ a
        · have hnd : ¬ p ∣ a+r := by
            obtain ⟨u, v, e⟩ := ha.2.2.1
            obtain ⟨s,hs⟩ := hd
            rintro ⟨t,ht⟩
            have := Int.le_of_dvd (by decide : (0:Int) < 1)
              (show p ∣ 1 from ⟨s*u-(t-s)*v,by grind⟩)
            omega
          exact ⟨a+r, ha.congr ⟨1,by grind⟩, residue_unit hp hf hnd⟩
        · exact ⟨a,ha,residue_unit hp hf hd⟩
      have hs : Sign b p (flips b p) := ⟨by omega,hp2,hbp,rfl⟩
      exact ⟨b,(hs.bottom_mul (hs.bottom_mul hb)).change (by omega)⟩
    · obtain ⟨a,ha⟩ := field_detect hp hp2 hf
      obtain ⟨u,w,e⟩ := residue_unit hp hf d
      let b := 1+v*u*(a-1)
      have g : Sign b p 1 := ha.congr ⟨w*(a-1),by unfold b; grind⟩
      have g' : Sign b v 0 := (Sign.one hv hv2).congr ⟨u*(a-1),by unfold b; grind⟩
      exact ⟨b,(g.bottom_mul g').change (by decide)⟩

end Detect
theorem twoStep {motive : Nat → Prop} (zero : motive 0) (one : motive 1)
    (more : ∀ n, motive n → motive (n+1) → motive (n+2)) (s : Nat) : motive s := by
  suffices motive s ∧ motive (s+1) from this.1
  induction s with
  | zero => exact ⟨zero,one⟩
  | succ i ih => exact ⟨ih.2, more i ih.1 ih.2⟩

/-!
A prime q dividing the term at odd prime index p either divides x-2
or is strictly larger than p. We prove this by exhibiting (p+1)/2
distinct nonzero half representatives modulo q in the latter case.
-/
namespace Rank
open Detect

def F (x : Int) : Nat → Int
  | 0 => 0
  | 1 => 1
  | n+2 => x*F x (n+1) - F x n

theorem step (x : Int) (i : Nat) : F x (i+2) = x*F x (i+1) - F x i := rfl

def L (x : Int) (i : Nat) := F x (i+1) - F x i

theorem norm (x : Int) (i : Nat) :
    F x (i+1)*F x (i+1) - x*F x i*F x (i+1) + F x i*F x i = 1 := by
  induction i with
  | zero => simp [F]
  | succ i ih => rw [F]; grind

theorem add (x : Int) (i j : Nat) :
    F x (i+j+1) = F x (i+1)*F x (j+1) - F x i*F x j := by
  induction j using twoStep with
  | zero => simp [F]
  | one =>
    rw [show i+1+1 = i+2 by omega, F]
    simp only [F]; grind
  | more j ih ih' =>
    rw [show i+(j+2)+1 = i+j+1+2 by omega, step, step x (j+1), step x j]
    rw [show i+j+1+1 = i+(j+1)+1 by omega, ih, ih', step x j]
    grind

theorem prod (x : Int) (s : Nat) :
    F x (2*s+1) = (F x (s+1)+F x s)*L x s := by
  rw [show 2*s+1 = s+s+1 by omega, add]
  unfold L
  grind

theorem Lnorm (x : Int) (i : Nat) : L x i*L x i = 1+(x-2)*F x i*F x (i+1) := by
  have := norm x i
  unfold L
  grind

theorem Ldiff (x : Int) (j d : Nat) :
    L x (j+d)*L x (j+d) - L x j*L x j =
    (x-2)*F x (j+d+j+1)*F x d := by
  have h : F x (j+d) = F x (j+1)*F x d + F x j*(F x (d+1)-x*F x d) := by
    have h := add x (j+1) d
    rw [show j+1+d+1 = j+d+2 by omega, step, step x j, add] at h
    grind
  have e := norm x d
  rw [Lnorm,Lnorm,add x (j+d) j]
  have g := add x j d
  generalize F x (j+d+1) = a at *
  generalize F x (j+d) = b at *
  generalize F x (j+1) = c at *
  generalize F x j = r at *
  generalize F x (d+1) = s at *
  generalize F x d = t at *
  rw [h,g]
  grind

theorem sub_zero {x q : Int} {i j : Nat} (hj : i < j)
    (hi : q ∣ F x i) (he : q ∣ F x j) : q ∣ F x (j-i) := by
  have e := add x i (j-i-1)
  rw [show i+(j-i-1)+1 = j by omega, show j-i-1+1 = j-i by omega] at e
  have n := norm x i
  obtain ⟨s,hs⟩ := hi
  obtain ⟨t,ht⟩ := he
  have u : UnitMod (F x (i+1)) q := ⟨F x (i+1),s*(x*F x (i+1) - F x i),by grind⟩
  simpa using unit_cancel (u := F x (j-i)) (v := 0) u ⟨t+s*F x (j-i-1),by grind⟩

/-- Two zero indices cannot have a Bézout relation, by subtractive Euclid. -/
theorem no_pair {x q : Int} (hq : 1 < q) (n : Nat) :
    ∀ i j : Nat, i+j = n → 0 < i → 0 < j → UnitMod i j → q ∣ F x i → q ∣ F x j → False := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i j hn hi hj hu ei ej
    rcases Int.lt_trichotomy (i : Int) j with h | h | h
    · have v : UnitMod ((j-i : Nat) : Int) i := hu.symm.congr ⟨-1,by omega⟩
      exact ih _ (by omega) (j-i) i rfl (by omega) hi v (sub_zero (by omega) ei ej) ei
    · obtain ⟨u,v,e⟩ := hu
      have d := Int.le_of_dvd (by decide : (0:Int) < 1)
        (show (i:Int) ∣ 1 from ⟨u-v,by grind⟩)
      rw [show i = 1 by omega] at ei
      have := Int.le_of_dvd (by decide : (0:Int) < 1) ei
      omega
    · have v : UnitMod ((i-j : Nat) : Int) j := hu.congr ⟨-1,by omega⟩
      exact ih _ (by omega) (i-j) j rfl (by omega) hj v (sub_zero (by omega) ej ei) ej


theorem inject_bound (n m : Nat) (f : Int → Int)
    (h : ∀ i : Int, 0 < i → i ≤ n → 0 < f i ∧ f i ≤ m)
    (h' : ∀ i j : Int, 0 < i → i < j → j ≤ n → f i ≠ f j) : n ≤ m := by
  let g := fun i j => if j = f i then (1:Int) else 0
  have e : total n (fun i => total m (g i)) = n := by
    have he : total n (fun i => total m (g i)) = total n (fun _ => 1) := by
      apply total_congr
      intro i hi he
      unfold g
      rw [total_single, ite_eq_left (h i hi he)]
    rw [he, total_const, Int.mul_one]
  rw [total_swap] at e
  have le : total m (fun j => total n (fun i => g i j)) ≤ total m (fun _ => 1) := by
    apply total_le
    intro j _ _
    by_cases hj : ∃ i : Int, 0 < i ∧ i ≤ n ∧ j = f i
    · obtain ⟨i,hi,he,rfl⟩ := hj
      have a : total n (fun r => g r (f i)) = total n (fun r => if r = i then 1 else 0) := by
        apply total_congr
        intro r hr hr'
        unfold g
        rcases Int.lt_trichotomy i r with v | v | v
        · simp [h' i r hi v hr',show r ≠ i by omega]
        · rw [v]; simp
        · simp [Ne.symm (h' r i hr v he),show r ≠ i by omega]
      rw [a,total_single]; split <;> omega
    · have a : total n (fun i => g i j) = total n (fun _ => 0) := by
        apply total_congr
        intro i hi he
        exact ite_eq_right (fun v => hj ⟨i,hi,he,v⟩)
      rw [a,total_const]; omega
  rw [e,total_const,Int.mul_one] at le
  omega

variable {s : Nat} {x q : Int}

theorem nonzero (hq : 1 < q) (hp : FieldMod (2*(s:Int)+1))
    (hw : q ∣ F x (s+1)+F x s) (i : Nat) (hi : 0 < i) (he : i ≤ 2*s) :
    ¬ q ∣ F x i := by
  have hd : q ∣ F x (2*s+1) := by rw [prod]; exact Int.dvd_mul_of_dvd_left hw
  intro e
  apply no_pair hq _ i (2*s+1) rfl hi (by omega) _ e hd
  rw [show ((2*s+1:Nat):Int) = 2*(s:Int)+1 by omega]
  exact hp _ (by omega) (by omega)

theorem L_unit (hq : 1 < q) (h2 : q%2 = 1) (hf : FieldMod q)
    (hp : FieldMod (2*(s:Int)+1)) (hw : q ∣ F x (s+1)+F x s)
    (i : Nat) (hi : i ≤ s) : UnitMod (L x i) q := by
  apply residue_unit hq hf
  intro h
  by_cases e : i = s
  · subst i
    obtain ⟨u,hu⟩ := hw
    obtain ⟨v,hv⟩ := h
    unfold L at hv
    have n := norm x s
    have hd : q ∣ 4 := by
      refine ⟨(u+v)*(2*F x (s+1)) + (u-v)*(2*F x s-2*x*F x (s+1)),?_⟩
      grind
    have := Int.le_of_dvd (by decide : (0:Int) < 4) hd
    have : q = 3 := by omega
    rw [this] at hd
    exact (by decide : ¬ (3:Int) ∣ 4) hd
  · apply nonzero hq hp hw (2*i+1) (by omega) (by omega)
    rw [prod]
    exact Int.dvd_mul_of_dvd_right h

theorem ord_bound (hq : 1 < q) (h2 : q%2 = 1) (hf : FieldMod q)
    (hp : FieldMod (2*(s:Int)+1)) (hw : q ∣ F x (s+1)+F x s) (hx : ¬q ∣ x-2) :
    2*(s:Int)+1 < q := by
  have h : s+1 ≤ half q := by
    apply inject_bound _ _ (fun i => rep q (L x (i-1).toNat))
    · intro i hi he
      have h := rep_range (by omega : 0 < q) (L_unit hq h2 hf hp hw (i-1).toNat (by omega))
        (by decide : (0:Int) < 1) (by unfold half; omega)
      rw [Int.mul_one] at h
      exact h
    intro i j hi hj he eq
    let a := (i-1).toNat
    let b := (j-1).toNat
    have ha : a < b := by unfold a b; omega
    have hb : b ≤ s := by unfold b; omega
    change rep q (L x a) = rep q (L x b) at eq
    unfold rep at eq
    have hd : q ∣ L x b*L x b - L x a*L x a := by
      rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero,
          Int.mul_emod, Int.mul_emod (L x a)]
      rcases (show L x b % q = L x a % q ∨ L x b % q = q-L x a % q by omega) with h | h
      · rw [h]
      · rw [h, Int.emod_eq_emod_iff_emod_sub_eq_zero]
        exact Int.emod_eq_zero_of_dvd ⟨q-2*(L x a%q),by grind⟩
    have h := Ldiff x a (b-a)
    rw [show a+(b-a) = b by omega] at h
    rw [h] at hd
    have hu := ((residue_unit hq hf hx).mul (residue_unit hq hf
      (nonzero hq hp hw (b+a+1) (by omega) (by omega)))).mul
        (residue_unit hq hf (nonzero hq hp hw (b-a) (by omega) (by omega)))
    have hz := hu.nonzero (by decide : (0:Int) < 1) hq
    rw [Int.mul_one] at hz
    exact hz (Int.emod_eq_zero_of_dvd hd)
  unfold half at h
  omega

theorem reduces (hq : q ∣ x-2) (i : Nat) : q ∣ F x i - i := by
  induction i using twoStep with
  | zero => simp [F]
  | one => simp [F]
  | more i a b =>
    obtain ⟨u,hu⟩ := a
    obtain ⟨v,hv⟩ := b
    obtain ⟨w,hw⟩ := hq
    refine ⟨w*F x (i+1)+2*v-u,?_⟩
    rw [step]
    simp only [Int.natCast_succ] at hv ⊢
    grind

theorem field_dvd {p : Int} (hp0 : 0 < p) (hp : FieldMod p) (hq : 1 < q) (hd : q ∣ p) : q = p := by
  have h := Int.le_of_dvd hp0 hd
  by_cases e : q < p
  · obtain ⟨u,v,hu⟩ := hp q (by omega) e
    obtain ⟨w,hw⟩ := hd
    have := Int.le_of_dvd (by decide : (0:Int) < 1)
      (show q ∣ 1 from ⟨u-w*v, by grind⟩)
    omega
  omega

theorem field_nonsquare {p : Int} (hp : 1 < p) (hf : FieldMod p) (z : Int) : p ≠ z*z := by
  intro h
  obtain ⟨u,hu,e⟩ : ∃ u : Int, 1 < u ∧ p = u*u := by
    by_cases a : 1 < z
    · exact ⟨z,a,h⟩
    have hh : z < -1 := by
      rcases Int.lt_trichotomy z 0 with e | e | e
      · by_cases g : z = -1
        · rw [g] at h; omega
        · omega
      · rw [e] at h; omega
      · rw [show z = 1 by omega] at h; omega
    exact ⟨-z,by omega,by grind⟩
  have := field_dvd (by omega : 0 < p) hf hu (show u ∣ p from ⟨u,e⟩)
  have := Int.mul_lt_mul_of_pos_right hu (show 0 < u by omega)
  omega

theorem larger (hq : 1 < q) (h2 : q%2 = 1) (hf : FieldMod q)
    (hp : FieldMod (2*(s:Int)+1)) (hw : q ∣ F x (s+1)+F x s)
    (hx : ¬ (2*(s:Int)+1) ∣ x-2) : 2*(s:Int)+1 < q ∧ ¬ q ∣ x-2 := by
  have hn : ¬ q ∣ x-2 := by
    intro he
    obtain ⟨u,hu⟩ := reduces he s
    obtain ⟨v,hv⟩ := reduces he (s+1)
    obtain ⟨w,hw⟩ := hw
    rw [Int.natCast_succ] at hv
    have hd : q ∣ 2*(s:Int)+1 := ⟨w-u-v,by grind⟩
    exact hx (by rw [← field_dvd (by omega) hp hq hd]; exact he)
  exact ⟨ord_bound hq h2 hf hp hw hn,hn⟩

end Rank

/-! ### Two recurrences with an even parameter divisible by four -/

namespace Four

/-- Both `W` (d = 1) and `X` (d = -1) have this form. -/
structure Recurrence (x d : Int) (y : Nat → Int) : Prop where
  large : 3 ≤ x
  pm : d = 1 ∨ d = -1
  zero : y 0 = 1
  one : y 1 = x+d
  step : ∀ i, y (i+2) = x * y (i+1) - y i

structure Family (x d : Int) (y : Nat → Int) : Prop extends Recurrence x d y where
  mod4 : x % 4 = 0

namespace Recurrence
variable {x : Int} {y : Nat → Int} (f : Recurrence x d y)
include f

theorem positive (s : Nat) : 0 < y s := by
  suffices 0 < y s ∧ y s ≤ y (s+1) from this.1
  induction s with
  | zero =>
    rw [f.zero, f.one]
    have := f.large
    have := f.pm
    omega
  | succ i ih =>
    rw [f.step]
    have := Int.mul_le_mul_of_nonneg_right f.large (show 0 ≤ y (i+1) by omega)
    omega

/-- Reflection about index s negates the residue modulo y s. -/
theorem reflect (h n : Nat) : y (n+h) ∣ y (n+2*h) + y n := by
  induction h using twoStep generalizing n with
  | zero => exact ⟨2, by simp; grind⟩
  | one => exact ⟨x, by rw [show n + 2*1 = n+2 by omega, f.step]; grind⟩
  | more h ih ih' =>
    obtain ⟨u, hu⟩ := ih (n+2)
    obtain ⟨v, hv⟩ := ih' (n+1)
    rw [show n+2+h = n+(h+2) by omega, show n+2+2*h = n+2*(h+1) by omega] at hu
    rw [show n+1+(h+1) = n+(h+2) by omega, show n+1+2*(h+1) = n+2*(h+1)+1 by omega] at hv
    refine ⟨x*v-u, ?_⟩
    rw [show n+2*(h+2) = n+2*(h+1)+2 by omega, f.step]
    rw [f.step n] at hu
    grind

theorem travel (s : Nat) (hs : 0 < s) (j : Nat) :
    y s ∣ y (2*s+1+j) - d*y j := by
  obtain ⟨u, hu⟩ := f.reflect s 0
  obtain ⟨v, hv⟩ := f.reflect (s-1) 1
  rw [Nat.zero_add, Nat.zero_add, f.zero] at hu
  rw [show 1+(s-1) = s by omega, show 1+2*(s-1) = 2*s-1 by omega, f.one] at hv
  have e : y (2*s+1) - d = y s * (x*u-v) := by
    have h := f.step (2*s-1)
    rw [show 2*s-1+2 = 2*s+1 by omega, show 2*s-1+1 = 2*s by omega] at h
    grind
  induction j using twoStep with
  | zero => rw [f.zero, Int.mul_one]; exact ⟨_,e⟩
  | one =>
    refine ⟨x*(x*u-v)-u, ?_⟩
    rw [f.one, show 2*s+1+1 = 2*s+2 by omega, f.step]
    rcases f.pm with h | h <;> grind
  | more j ih ih' =>
    obtain ⟨w, hw⟩ := ih
    obtain ⟨q, hq⟩ := ih'
    refine ⟨x*q-w, ?_⟩
    rw [← Nat.add_assoc, f.step, f.step j]
    rw [← Nat.add_assoc] at hq
    grind

end Recurrence

namespace Family
variable {x : Int} {y : Nat → Int} (f : Family x d y)
include f

theorem mod_four (s : Nat) :
    y s % 4 = (if s % 4 < 2 then 1 else 3) * (if s % 2 = 0 then 1 else d) % 4 := by
  induction s using twoStep with
  | zero => rw [f.zero]; rfl
  | one =>
    rw [f.one]
    have := f.mod4
    simp
    omega
  | more s ih _ =>
    rw [f.step]
    have : x * y (s+1) % 4 = 0 := by rw [Int.mul_emod, f.mod4, Int.zero_mul]; decide
    rcases f.pm with e | e <;> rw [e] at ih ⊢ <;>
      split at ih <;> split at ih <;> split <;> split <;> omega

theorem odd (s : Nat) : y s % 2 = 1 := by
  have h := f.mod_four s
  rcases f.pm with e | e <;> rw [e] at h <;> split at h <;> split at h <;> omega

theorem even_mod (s : Nat) (hs : s % 2 = 0) :
    y s % 4 = if s % 4 = 0 then 1 else 3 := by
  rw [f.mod_four, ite_eq_left hs]
  split <;> split <;> omega

theorem fourfold (s : Nat) (hs : 0 < s) : y s ∣ y (4*s) - -(d*y 1) := by
  obtain ⟨u, hu⟩ := f.reflect (s-1) 1
  obtain ⟨v, hv⟩ := f.travel s hs (2*s-1)
  rw [show 1+(s-1) = s by omega, show 1+2*(s-1) = 2*s-1 by omega] at hu
  rw [show 2*s+1+(2*s-1) = 4*s by omega] at hv
  exact ⟨v+d*u, by grind⟩

theorem at_one (t : Nat) (ht : 0 < t) (h3 : t % 3 = 0) :
    Sign (y (2*t)) (y 1) 0 ∧ Sign (y (2*t-1)) (y 1) 0 := by
  have h := Sign.one (f.positive 1) (f.odd 1)
  have h2 : Sign (y 2) (y 1) (0 + y 1 / 2) :=
    h.neg.congr (c := y 2) ⟨x, by have := f.step 0; have := f.zero; grind⟩
  have move (j : Nat) : y 1 ∣ y (j+6) - y j := by
    obtain ⟨u, hu⟩ := f.travel 1 (by decide) j
    obtain ⟨v, hv⟩ := f.travel 1 (by decide) (3+j)
    rw [show 2*1+1+(3+j) = j+6 by omega] at hv
    change y (3+j) - d*y j = y 1 * u at hu
    exact ⟨v+d*u, by rcases f.pm with e | e <;> grind⟩
  have moves (j k : Nat) : y 1 ∣ y (j+6*k) - y j := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨u, hu⟩ := ih
      obtain ⟨v, hv⟩ := move (j+6*k)
      rw [show j+6*k+6 = j+6*(k+1) by omega] at hv
      exact ⟨u+v, by grind⟩
  have e := moves 0 (t/3)
  rw [show 0+6*(t/3) = 2*t by omega, f.zero] at e
  refine ⟨h.congr e, ?_⟩
  have e' := moves 5 (t/3-1)
  rw [show 5+6*(t/3-1) = 2*t-1 by omega] at e'
  have h5 : Sign (y 5) (y 1) 0 := by
    have hd := f.travel 1 (by decide) 2
    change y 1 ∣ y 5 - d*y 2 at hd
    apply Sign.congr _ hd
    have := f.one
    have := f.mod4
    rcases f.pm with e | e
    · rw [e, Int.one_mul]
      exact h2.change (by omega)
    · rw [e, Int.neg_mul, Int.one_mul]
      exact h2.neg.change (by omega)
  exact h5.congr e'

/-- Reciprocity with `y 1 = x + d` cancels precisely the sign of d. -/
theorem swap_one {s : Nat} (h : Sign (y s) (y 1) 0) : Sign (d*y 1) (y s) 0 := by
  have hs := h.swap (f.positive s) (f.odd s)
  have := f.one
  have := f.mod4
  rcases f.pm with e | e
  · rw [e, Int.one_mul]
    rw [show y 1 / 2 % 2 = 0 by omega, Int.zero_mul] at hs
    exact hs
  · rw [e, Int.neg_mul, Int.one_mul]
    rw [show y 1 / 2 % 2 = 1 by omega, Int.one_mul] at hs
    exact hs.neg.change (by omega)

/-- For h congruent to two mod four, consecutive entries spaced h apart
alternate between one and three mod four. Reciprocity contributes no
sign, and reflection contributes the sign of -1 at the new modulus. -/
theorem advance {s h : Nat} (hs : s % 2 = 0) (hh : h % 4 = 2)
    (e : Sign (y (s+h)) (y s) b) :
    Sign (y (s+h+h)) (y (s+h)) (b + if s % 4 = 0 then 1 else 0) := by
  have z := (e.swap (f.positive _) (f.odd _)).neg
  have r := f.reflect h s
  rw [show s+2*h = s+h+h by omega, ← Int.sub_neg] at r
  apply Sign.congr _ r
  have h0 := f.even_mod s hs
  have h1 := f.even_mod (s+h) (by omega)
  split
  · rw [show y s / 2 % 2 = 0 by split at h0 <;> omega, Int.zero_mul] at z
    exact z.change (by split at h1 <;> omega)
  · rw [show y (s+h) / 2 % 2 = 0 by split at h1 <;> omega, Int.mul_zero] at z
    exact z.change (by split at h1 <;> omega)

theorem advance_twice {s h : Nat} (hs : s % 4 = 0) (hh : h % 4 = 2)
    (e : Sign (y (s+h)) (y s) b) :
    Sign (y (s+2*h+h)) (y (s+2*h)) (b+1) := by
  have z := f.advance (s := s+h) (by omega) hh (f.advance (by omega) hh e)
  rw [show s+h+h = s+2*h by omega, ite_eq_left hs,
    ite_eq_right (show ¬ (s+h)%4 = 0 by omega), Int.add_zero] at z
  exact z

theorem exclude_progression {s h : Nat} (hs : s % 4 = 0) (hh : h % 4 = 2)
    (e : Sign (y (s+h)) (y s) 1) (k : Nat) (z : Int) : y (s+4*h*k) ≠ z*z := by
  suffices Sign (y (s+4*h*k+h)) (y (s+4*h*k)) 1 from
    this.not_square (f.positive _) (f.odd _) z
  induction k with
  | zero => simpa using e
  | succ k ih =>
    have hm : (s+4*h*k) % 4 = 0 := by rw [Nat.mul_assoc]; omega
    have u := f.advance_twice hm hh ih
    have v := f.advance_twice (s := s+4*h*k+2*h) (by omega) hh u
    rw [show s+4*h*k+2*h+2*h = s+4*h*(k+1) by rw [Nat.mul_succ]; omega] at v
    exact v.change (by decide)

/-- The starting sign at 8t comes from reducing `y (8t)` modulo `y (2t)`. -/
theorem eight (t : Nat) (ht : 0 < t) (ho : t % 2 = 1)
    (e : Sign (y (2*t)) (y 1) 0) (k : Nat) (z : Int) :
    y (8*t+4*(6*t)*k) ≠ z*z := by
  have q := (f.swap_one e).neg.congr (f.fourfold (2*t) (by omega))
  have h4 := f.even_mod (2*t) (by omega)
  rw [ite_eq_right (show ¬ 2*t%4 = 0 by omega)] at h4
  rw [show 4*(2*t) = 2*t+6*t by omega] at q
  have h := f.advance (by omega) (by omega) q
  rw [show 2*t+6*t = 8*t by omega] at h
  exact f.exclude_progression (by omega) (by omega) (h.change (by split <;> omega)) k z

/-- At 4t reduce `y (10t)` first to `d*y (2t-1)`, then swap and
reduce `y (4t)` to `d*y 1`. Two advances reverse the sign at 16t. -/
theorem sixteen (t : Nat) (ht : 0 < t) (ho : t % 2 = 1)
    (e : Sign (y (2*t-1)) (y 1) 0) (k : Nat) (z : Int) :
    y (16*t+4*(6*t)*k) ≠ z*z := by
  have r := f.travel (2*t-1) (by omega) 1
  rw [show 2*(2*t-1)+1+1 = 4*t by omega] at r
  have q := ((f.swap_one e).congr r).swap (f.positive _) (f.odd _)
  have h4 := f.even_mod (4*t) (by omega)
  rw [ite_eq_left (show 4*t%4 = 0 by omega)] at h4
  rw [show y (4*t) / 2 % 2 = 0 by omega, Int.mul_zero] at q
  have q' : Sign (d*y (2*t-1)) (y (4*t)) 0 := by
    rcases f.pm with h | h
    · rw [h, Int.one_mul]; exact q
    · rw [h, Int.neg_mul, Int.one_mul]; exact q.neg.change (by omega)
  have r' := f.travel (4*t) (by omega) (2*t-1)
  rw [show 2*(4*t)+1+(2*t-1) = 4*t+6*t by omega] at r'
  have h := f.advance_twice (by omega) (by omega) (q'.congr r')
  rw [show 4*t+2*(6*t) = 16*t by omega] at h
  exact f.exclude_progression (by omega) (by omega) h k z

/-- The same shift with h = 2 excludes indices congruent to four mod eight. -/
theorem four (k : Nat) (z : Int) : y (4+8*k) ≠ z*z := by
  have e : Sign (y 2) (y 0) 0 := by
    rw [f.zero]
    exact (Sign.one (by decide : (0:Int) < 1) (by decide)).congr (Int.one_dvd _)
  have q := f.advance_twice (s := 0) (h := 2) (by decide) (by decide) e
  exact f.exclude_progression (s := 4) (h := 2) (by decide) (by decide) q k z

end Family

theorem split_three (n : Nat) (hn : 0 < n) :
    ∃ t k : Nat, 0 < t ∧ t % 2 = 1 ∧ (t = 1 ∨ t % 3 = 0) ∧
      (n = t+3*t*k ∨ n = 2*t+3*t*k) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n % 3 = 0
    · obtain ⟨t,k,ht,ho,_,he⟩ := ih (n/3) (by omega) (by omega)
      refine ⟨3*t,k,by omega,by omega,Or.inr (by omega),?_⟩
      rw [show 3*(3*t)*k = 3*(3*t*k) by grind]
      omega
    · exact ⟨1,n/3,by decide,by decide,Or.inl rfl,by omega⟩

/-- Strip the power of three. If the exceptional terms with t = 1 are
handled separately, both families obey the same exclusion. -/
theorem Family.exclude (f : Family x d y) (s : Nat) (hs : 0 < s) (h4 : s % 4 = 0)
    (h8 : s % 24 = 8 → Sign (y 2) (y 1) 0)
    (h16 : s % 24 ≠ 16) (z : Int) : y s ≠ z*z := by
  by_cases h : s % 8 = 4
  · rw [show s = 4+8*(s/8) by omega]
    exact f.four _ z
  obtain ⟨t,k,ht,ho,h3,e⟩ := split_three (s/8) (by omega)
  have q : 4*(6*t)*k = 8*(3*t*k) := by grind
  rcases e with e | e
  · have g : Sign (y (2*t)) (y 1) 0 := by
      rcases h3 with h1 | h1
      · subst t; exact h8 (by omega)
      · exact (f.at_one t ht h1).1
    rw [show s = 8*t+4*(6*t)*k by omega]
    exact f.eight t ht ho g k z
  · have g : t % 3 = 0 := by
      rcases h3 with h1 | h1
      · subst t; omega
      · exact h1
    rw [show s = 16*t+4*(6*t)*k by omega]
    exact f.sixteen t ht ho (f.at_one t ht g).2 k z

/-- Modulo x-1 the recurrence has period six, with a sign change
after three steps. -/
theorem Family.shift_three (f : Family x d y) (s : Nat) : x-1 ∣ y (s+3) + y s := by
  have h := f.step s
  have h' := f.step (s+1)
  exact ⟨y (s+2) + y (s+1), by grind⟩

theorem Family.minus_one (f : Family x d y) (s : Nat)
    (hs : s % 6 = 3 ∨ (s % 6 = 5 ∧ d = 1)) : x-1 ∣ y s + 1 := by
  have e : x-1 ∣ y (s%6) + 1 := by
    rcases hs with h | ⟨h, hd⟩
    · have := f.shift_three 0
      rwa [Nat.zero_add, f.zero, ← h] at this
    · rw [h]
      obtain ⟨v, hv⟩ := f.shift_three 2
      have := f.zero
      have := f.one
      have := f.step 0
      exact ⟨v-(x+2), by grind⟩
  have move (k : Nat) : x-1 ∣ y (s%6+6*k) + 1 := by
    induction k with
    | zero => simpa using e
    | succ k ih =>
      obtain ⟨u, hu⟩ := ih
      obtain ⟨v, hv⟩ := f.shift_three (s%6+6*k)
      obtain ⟨w, hw⟩ := f.shift_three (s%6+6*k+3)
      rw [show s%6+6*k+3+3 = s%6+6*(k+1) by omega] at hw
      exact ⟨u-v+w, by grind⟩
  have h := move (s/6)
  rwa [show s%6+6*(s/6) = s by omega] at h


end Four

/-! For x congruent to two mod four the initial terms are 1,3 and the
residues continue as the odd indices 2i+1. -/
namespace Two

variable {x : Int} {y : Nat → Int} (f : Four.Recurrence x 1 y) (hx : x % 4 = 2)
include f hx

theorem index_mod (i : Nat) : y i % 4 = (2*(i:Int)+1) % 4 := by
  induction i using twoStep with
  | zero => rw [f.zero]; decide
  | one => rw [f.one]; omega
  | more i hi hj =>
    rw [f.step]
    have : x*y (i+1) % 4 = 2 := by
      rw [Int.mul_emod, hx]
      omega
    omega

theorem index_odd (i : Nat) : y i % 2 = 1 := by
  have := index_mod f hx i
  omega

/-- Signed Euclidean algorithm on the odd indices. Subtracting twice
the denominator uses the recurrence period. Reflection changes both
signs by the same parity, as does reciprocity. -/
theorem transfer (n : Nat) : ∀ i j : Nat, 2*(i+j)+(if i<j then 1 else 0) = n →
    ∀ b : Int, Sign (2*(i:Int)+1) (2*(j:Int)+1) b → Sign (y i) (y j) b := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i j hn b h
    by_cases hj : j = 0
    · subst j
      have e := h.2.2.2
      change 0 = b%2 at e
      rw [f.zero]
      exact ⟨by decide,by decide,⟨0,-1,by simp⟩,e⟩
    by_cases he : i < j
    · have q := h.swap (by omega) (by omega)
      have r := ih _ (by split at hn <;> split <;> omega) j i rfl _ q
      have v := r.swap (f.positive _) (index_odd f hx _)
      have hi := index_mod f hx i
      have hj' := index_mod f hx j
      rw [show y j / 2 % 2 = (2*(j:Int)+1)/2%2 by omega,
          show y i / 2 % 2 = (2*(i:Int)+1)/2%2 by omega, Int.mul_comm (b := (2*(j:Int)+1)/2%2)] at v
      exact v.change (by omega)
    by_cases hi : i = j
    · subst i
      have hz := h.2.2.1.nonzero (by decide : (0:Int) < 1) (by omega)
      rw [Int.mul_one, Int.emod_self] at hz
      exact False.elim (hz rfl)
    by_cases hp : 2*j+1 ≤ i
    · let r := i-(2*j+1)
      have er : 2*j+1+r = i := by unfold r; omega
      have g : Sign (2*(r:Int)+1) (2*(j:Int)+1) b := h.congr ⟨-2,by omega⟩
      have v := ih _ (by split at hn <;> split <;> omega) r j rfl _ g
      have a := f.travel j (by omega) r
      rw [er, Int.one_mul] at a
      exact v.congr a
    · let r := 2*j-i
      have er : i+r = 2*j := by unfold r; omega
      have g : Sign (2*(r:Int)+1) (2*(j:Int)+1) (b+(2*(j:Int)+1)/2) :=
        h.neg.congr ⟨2,by omega⟩
      have v := ih _ (by split at hn <;> split <;> omega) r j rfl _ g
      have a := f.reflect (i-j) r
      rw [show r+(i-j) = j by omega, show r+2*(i-j) = i by omega, ← Int.sub_neg] at a
      have h4 := index_mod f hx j
      exact (v.neg.congr a).change (by omega)

/-- A square term forces the corresponding odd index to be a square. -/
theorem square_index (j : Nat) (z : Int) (hz : y j = z*z) : ∃ u : Int, 2*(j:Int)+1 = u*u := by
  apply Classical.byContradiction
  intro bad
  let m := 2*(j:Int)+1
  have hm : 0 < m := by unfold m; omega
  obtain ⟨a,ha⟩ := Detect.detect _ m hm rfl (by unfold m; omega) (fun u e => bad ⟨u,e⟩)
  have hr := Int.emod_nonneg a (by omega : m ≠ 0)
  have h2 := ha.2.1
  obtain ⟨i,hi⟩ : ∃ i : Nat, m ∣ (2*(i:Int)+1) - a := by
    obtain ⟨v,hv⟩ := Int.dvd_emod_sub_self (x := a) (m := m)
    by_cases h : a%m%2 = 1
    · exact ⟨(a%m/2).toNat,v,by omega⟩
    · exact ⟨((a%m+m)/2).toNat,v+1,by rw [Int.mul_add, Int.mul_one]; omega⟩
  have h := transfer f hx _ i j rfl 1 (ha.congr hi)
  exact h.not_square (f.positive _) (index_odd f hx _) z hz

end Two

open AutoMath.SquareRootsOfUnityEvenSquare AutoMath.SquareRootsOfUnityOddSquare
open AutoMath.SquareRootsOfUnityOddResidual

theorem jac_c : JacC := by
  intro M c d hM h7 hc hd
  have he := divisor_parity hM h7 _ c rfl hc hd
  obtain ⟨u, hu⟩ := hd
  exact nonsquare hM h7 ⟨u, 1, by omega⟩ he d

theorem jac_b : JacB := by
  intro M x d hM h7 hx h1 hd
  generalize em : x*x+x-1 = m at *
  have hm : 0 < m := by
    have := Int.mul_pos (show 0 < x by omega) (show 0 < x by omega)
    omega
  have hm1 : m % 4 = 1 := by
    have : x*x % 4 = 1 := by rw [Int.mul_emod, h1]; decide
    omega
  obtain ⟨hu, he⟩ := quadratic_parity hx h1 em.symm hm hm1 hd
  apply nonsquare hM h7 hu.symm _ d
  have hr := reciprocity hM (by omega) hm (by omega) hu.symm
  rw [Int.mul_emod (M/2), show m/2 % 2 = 0 by omega, Int.mul_zero] at hr
  omega

theorem W_not_square_odd' (r : Nat) (hr : 2 ≤ r) (x : Int) (hx : 3 ≤ x)
    (ho : x % 2 = 1) (d : Int) : W r x ≠ d * d :=
  W_not_square_odd jac_c jac_b r hr x hx ho d

theorem odd_index_add_one_not_square_odd' (n : Nat) (hn : 1 ≤ n)
    (k : Int) (hk : 3 ≤ k) (ho : k % 2 = 1) (l : Int) : G (2*n+1) k + 1 ≠ l*l :=
  odd_index_add_one_not_square_odd jac_c jac_b n hn k hk ho l

/-- The index pair (2n+1, 2) is impossible for every odd parameter k ≥ 3. -/
theorem chain_index_ne_index_two (n : Nat) (hn : 1 ≤ n)
    (k l : Int) (hk : 3 ≤ k) (ho : k % 2 = 1) : G (2*n+1) k ≠ G 2 l :=
  chain_odd_index_ne_index_two_odd jac_c jac_b n hn k l hk ho

namespace Four

theorem w_family {x : Int} (hx : 3 ≤ x) (h : x % 4 = 0) :
    Family x 1 (fun i => W i x) :=
  ⟨⟨hx, Or.inl rfl, rfl, rfl, fun i => W_step i x⟩, h⟩

theorem x_family {x : Int} (hx : 3 ≤ x) (h : x % 4 = 0) :
    Family x (-1) (fun i => X i x) :=
  ⟨⟨hx, Or.inr rfl, rfl, rfl, fun i => X_step i x⟩, h⟩

theorem w_start {x : Int} (hx : 3 ≤ x) (h : x % 4 = 0) :
    Sign (W 2 x) (W 1 x) 0 := by
  have f := w_family hx h
  have e := (Sign.one (f.positive 1) (f.odd 1)).neg
  have h1 : W 1 x = x+1 := rfl
  change Sign (-1) (W 1 x) (0 + W 1 x / 2) at e
  apply Sign.congr (e.change (c := 0) (by omega))
  exact ⟨x, by rw [show W 2 x = x * W 1 x - 1 from rfl]; grind⟩

/-- In the residue class n = 0 mod 4 we use the second factor X.
The same Bézout identity separates either factor. -/
theorem of_X (n : Nat) (x : Int) (hx : 3 ≤ x) (h : x % 4 = 0)
    (hn : ∀ z : Int, X n x ≠ z*z) (l : Int) : G (2*n+1) x + 1 ≠ l*l := by
  intro hl
  rw [odd_factor n x] at hl
  have hp : 0 < X n x := (x_family hx h).positive n
  obtain ⟨_, ⟨t, ht⟩⟩ := W_mod_x x n
  have i := WX_invariant n x
  have sq : ∃ z : Int, X n x = z*z := by
    rcases ht with ht | ht
    · exact bezout_factor_sq _ _ l (1 + t*X (n+1) x) (-(t*W (n+2) x)) hp (by grind) hl
    · exact bezout_factor_sq _ _ l (-(1 + t*X (n+1) x)) (t*W (n+2) x) hp (by grind) hl
  obtain ⟨z,hz⟩ := sq
  exact hn z hz

end Four

/-- All odd indices above one when the parameter is divisible by four. -/
theorem odd_index_add_one_not_square_four (n : Nat) (hn : 1 ≤ n)
    (k : Int) (hk : 3 ≤ k) (h : k % 4 = 0) (l : Int) : G (2*n+1) k + 1 ≠ l*l := by
  have w := Four.w_family hk h
  have u := Four.x_family hk h
  have neg (z : Int) := no_div_sq_add_one _ (k-1) (by omega) rfl (by omega) z
  by_cases h6 : (n+1) % 6 = 3 ∨ (n+1) % 6 = 5
  · apply add_one_not_square_of_W n k hk _ l
    intro z hz
    apply neg z
    rw [← hz]
    exact w.minus_one _ (by omega)
  by_cases h3 : n % 6 = 3
  · apply Four.of_X n k hk h _ l
    intro z hz
    apply neg z
    rw [← hz]
    exact u.minus_one _ (Or.inl h3)
  rcases (by omega : n % 4 = 0 ∨ (n+1) % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2) with e | e | e
  · exact Four.of_X n k hk h (u.exclude n hn e (by intro; omega) (by omega)) l
  · exact add_one_not_square_of_W n k hk
      (w.exclude (n+1) (by omega) e (fun _ => Four.w_start hk h) (by omega)) l
  · exact odd_index_add_one_not_square_even n hn k hk (Or.inl ⟨h,by omega⟩) l

theorem chain_index_ne_index_two_four (n : Nat) (hn : 1 ≤ n)
    (k l : Int) (hk : 3 ≤ k) (h : k % 4 = 0) : G (2*n+1) k ≠ G 2 l := by
  intro e
  apply odd_index_add_one_not_square_four n hn k hk h l
  rw [e]; simp only [G]; omega

/-- For parameters congruent to two modulo four the sign of W transfers
from the ordinary Jacobi character of its odd index. -/
theorem W_square_index (r : Nat) (k : Int) (hk : 3 ≤ k) (h : k % 4 = 2)
    (d : Int) (hd : W r k = d*d) : ∃ u : Int, 2*(r:Int)+1 = u*u :=
  Two.square_index (y := fun i => W i k)
    ⟨hk, Or.inl rfl, rfl, rfl, fun i => W_step i k⟩ h r d hd

/-- Necessary conditions for the remaining pairs of odd index against two. -/
theorem odd_square_restriction (n : Nat) (hn : 1 ≤ n) (k l : Int) (hk : 3 ≤ k)
    (hs : G (2*n+1) k + 1 = l*l) :
    k % 4 = 2 ∧ n % 4 = 3 ∧ ∃ u : Int, 2*(n:Int)+3 = u*u := by
  have ho : k % 2 ≠ 1 := fun h => odd_index_add_one_not_square_odd' n hn k hk h l hs
  have h0 : k % 4 ≠ 0 := fun h => odd_index_add_one_not_square_four n hn k hk h l hs
  have h2 : k % 4 = 2 := by omega
  have h3 : n % 4 = 3 := by
    apply Classical.byContradiction
    intro h
    exact odd_index_add_one_not_square_even n hn k hk (Or.inr ⟨h2,h⟩) l hs
  refine ⟨h2,h3,?_⟩
  apply Classical.byContradiction
  intro bad
  apply add_one_not_square_of_W n k hk _ l hs
  intro d hd
  obtain ⟨u,hu⟩ := W_square_index (n+1) k hk h2 d hd
  exact bad ⟨u,by omega⟩

theorem chain_odd_restriction (n : Nat) (hn : 1 ≤ n) (k l : Int) (hk : 3 ≤ k)
    (hs : G (2*n+1) k = G 2 l) :
    k % 4 = 2 ∧ n % 4 = 3 ∧ ∃ u : Int, 2*(n:Int)+3 = u*u := by
  apply odd_square_restriction n hn k l hk
  rw [hs]; simp only [G]; omega

/-- The first residual odd index would have 2n+3 = 9. For even k the
polynomial W₄ is strictly between the squares with roots
k²+k/2-2 and k²+k/2-1. -/
theorem W_four (k : Int) (hk : 3 ≤ k) (he : k % 2 = 0) (z : Int) : W 4 k ≠ z*z := by
  intro hz
  obtain ⟨u, rfl⟩ : ∃ u, k = 2*u := ⟨k/2,by omega⟩
  have hu : 2 ≤ u := by omega
  have h4 := Int.mul_le_mul hu hu (by omega) (by omega)
  let a := 4*(u*u)+u-2
  have e : W 4 (2*u) = a*a + 3*(u*u) - 3 := by
    simp only [W,a]
    grind
  have e' : (a+1)*(a+1) = a*a+2*a+1 := by grind
  exact no_square_between a z (by unfold a; omega) (by omega) (by unfold a at *; omega)

theorem seven_ne_two (k l : Int) (hk : 3 ≤ k) : G 7 k ≠ G 2 l := by
  intro hs
  have h := (chain_odd_restriction 3 (by decide) k l hk hs).1
  apply add_one_not_square_of_W 3 k hk (W_four k hk (by omega)) l
  change G 7 k + 1 = _
  rw [hs]; simp only [G]; omega

/-! ### A further test on every divisor of the odd index -/

theorem WV (s : Nat) (x : Int) :
    V s x = W (s+1) x - (x-1)*W s x ∧ V (s+1) x = W (s+1) x - W s x ∧
    W (s+1) x * V s x - W s x * V (s+1) x = x+2 := by
  induction s with
  | zero => simp only [W,V]; grind
  | succ s ih =>
    obtain ⟨e,g,i⟩ := ih
    rw [V_step, W_step]
    exact ⟨by grind, by grind, by grind⟩

theorem WV_odd (s : Nat) (x : Int) :
    V (2*s+1) x = 2 + (x-2)*W s x*W s x ∧ W (3*s+1) x = (V (2*s+1) x + 1)*W s x := by
  obtain ⟨e,g,i⟩ := WV s x
  have h := (W_shift s x (s+1)).1
  rw [show s+1+2*s = 3*s+1 by omega, show s+1+s = 2*s+1 by omega] at h
  have h' := (W_double s x).2
  rw [(V_double s x).2]
  generalize W (3*s+1) x = w at *
  generalize W (2*s+1) x = a at *
  generalize V (s+1) x = v at *
  generalize V s x = u at *
  generalize W (s+1) x = b at *
  generalize W s x = c at *
  constructor <;> grind

namespace Rank

theorem F_eq_G (x : Int) (i : Nat) : F x (i+1) = G i x := by
  induction i using twoStep with
  | zero => rfl
  | one => simp [F,G]
  | more i a b => rw [step x (i+1), G_step, b, a]

theorem W_eq_F (x : Int) (i : Nat) : W i x = F x (i+1) + F x i := by
  cases i with
  | zero => rfl
  | succ i => rw [(W_eq i x).1, F_eq_G, F_eq_G]

end Rank

/-- Multiplication of odd indices in D(2s+1) = W s. -/
theorem W_comp (s t : Nat) (x : Int) :
    W (s+(2*s+1)*t) x = W t (V (2*s+1) x)*W s x := by
  induction t using twoStep with
  | zero => simp [W]
  | one =>
    rw [show s+(2*s+1)*1 = 3*s+1 by omega, (WV_odd s x).2]
    rfl
  | more t ih ih' =>
    have h := (W_shift (2*s+1) x (s+(2*s+1)*t)).1
    rw [show s+(2*s+1)*t+2*(2*s+1) = s+(2*s+1)*(t+2) by grind,
        show s+(2*s+1)*t+(2*s+1) = s+(2*s+1)*(t+1) by grind, ih, ih'] at h
    rw [W_step]
    grind

theorem W_linear (t : Nat) (x : Int) : x-2 ∣ W t x - (2*(t:Int)+1) := by
  rw [Rank.W_eq_F]
  obtain ⟨u,hu⟩ := Rank.reduces (Int.dvd_refl (x-2)) t
  obtain ⟨v,hv⟩ := Rank.reduces (Int.dvd_refl (x-2)) (t+1)
  exact ⟨u+v,by rw [Int.natCast_succ] at hv; grind⟩

/-- For D(2s+1) = W s x, D(uv) / D(u) is v modulo D(u). -/
theorem W_multiple (s t : Nat) (x : Int) :
    ∃ q : Int, W (s+(2*s+1)*t) x = (2*(t:Int)+1 + W s x*q)*W s x := by
  obtain ⟨u,hu⟩ := W_linear t (V (2*s+1) x)
  rw [(WV_odd s x).1] at hu
  rw [W_comp,(WV_odd s x).1]
  exact ⟨(x-2)*W s x*u,by grind⟩

/-- At a collision, every nonsquare divisor u = 2s+1 of 2n+3
forces a common divisor of W s k and the complementary factor. -/
theorem chain_divisor_restriction (n : Nat) (hn : 1 ≤ n) (k l : Int) (hk : 3 ≤ k)
    (hs : G (2*n+1) k = G 2 l) (s t : Nat) (e : 2*n+3 = (2*s+1)*(2*t+1))
    (hu : ∀ z : Int, 2*(s:Int)+1 ≠ z*z) :
    ∃ p : Int, 1 < p ∧ p ∣ 2*(t:Int)+1 ∧ p ∣ W s k := by
  have h2 := (chain_odd_restriction n hn k l hk hs).1
  have f : Four.Recurrence k 1 (fun i => W i k) :=
    ⟨hk,Or.inl rfl,rfl,rfl,fun i => W_step i k⟩
  have hp : 0 < W s k := f.positive _
  rcases Detect.unit_or_factor _ _ (2*(t:Int)+1) hp rfl with h | h
  · apply False.elim
    apply add_one_not_square_of_W n k hk _ l
    · rw [hs]; simp only [G]; omega
    intro z hz
    obtain ⟨q,hq⟩ := W_multiple s t k
    rw [show s+(2*s+1)*t = n+1 by grind, hz] at hq
    obtain ⟨u,v,he⟩ := h.congr
      (show W s k ∣ (2*(t:Int)+1 + W s k*q) - (2*(t:Int)+1) from ⟨q,by omega⟩)
    obtain ⟨w,hw⟩ := bezout_factor_sq _ _ z u (-v) hp (by grind) hq.symm
    obtain ⟨a,ha⟩ := W_square_index s k hk h2 w hw
    exact hu a ha
  · exact h


set_option maxHeartbeats 1000000 in
/-- The second surviving odd index, 2n+3 = 25. Substitute k = 6+4u.
The polynomial p is the polynomial part of 64√W₁₂ rounded up.
Both differences from the consecutive squares have positive coefficients. -/
theorem W_twelve (k : Int) (hk : 3 ≤ k) (he : k % 4 = 2) (z : Int) : W 12 k ≠ z*z := by
  intro hz
  obtain ⟨u,hu,rfl⟩ : ∃ u, 0 ≤ u ∧ k = 6+4*u := ⟨k/4-1, by omega, by omega⟩
  let p := 2756520 + u*(11493079 + u*(19735960 + u*(17870080 +
           u*(9000960 + u*(2392064 + u*262144)))))
  let q := 3673664 + u*(11873328 + u*(15515665 + u*(10343760 +
           u*(3629120 + u*(606208 + u*32768)))))
  let r := 1839375 + u*(11112830 + u*(23956255 + u*(25396400 +
           u*(14372800 + u*(4177920 + u*491520)))))
  have step (a b : Int) (ha : 0 < a) (hb : 0 < b) : 0 < a + u*b := by
    have := Int.mul_nonneg hu (show 0 ≤ b by omega)
    omega
  have hp : 0 < p := by unfold p; repeat first | apply step | decide
  have hq : 0 < q := by unfold q; repeat first | apply step | decide
  have hr : 0 < r := by unfold r; repeat first | apply step | decide
  have eq : p*p - 4096*W 12 (6+4*u) = q := by
    simp only [W,p,q]
    grind
  have er : 2*p-1-q = r := by unfold p q r; grind
  rw [hz] at eq
  apply no_square_between (p-1) (64*z) (by omega)
  · have e : 64*z*(64*z) - (p-1)*(p-1) = r := by grind
    omega
  · have e : (p-1+1)*(p-1+1) - 64*z*(64*z) = q := by grind
    omega

theorem chain_residual (n : Nat) (hn : 1 ≤ n) (k l : Int) (hk : 3 ≤ k)
    (hs : G (2*n+1) k = G 2 l) :
    k % 4 = 2 ∧ n % 4 = 3 ∧ 23 ≤ n ∧ ∃ u : Int, 2*(n:Int)+3 = u*u := by
  obtain ⟨h2,h3,u,hu⟩ := chain_odd_restriction n hn k l hk hs
  refine ⟨h2,h3,?_,u,hu⟩
  have h7 : n ≠ 3 := by
    intro e
    subst n
    exact seven_ne_two k l hk hs
  have h23 : n ≠ 11 := by
    intro e
    subst n
    apply add_one_not_square_of_W 11 k hk (W_twelve k hk h2) l
    rw [hs]; simp only [G]; omega
  by_cases h : 7 ≤ u ∨ u ≤ -7
  · have hsq : 49 ≤ u*u := by
      rcases h with h | h
      · exact Int.mul_le_mul h h (by omega) (by omega)
      · have he : 7 ≤ -u := by omega
        have := Int.mul_le_mul he he (by omega) (by omega)
        rwa [Int.neg_mul_neg] at this
    omega
  have hodd := sq_mod u
  rcases (by omega : u = -5 ∨ u = -3 ∨ u = -1 ∨ u = 1 ∨ u = 3 ∨ u = 5) with
    e | e | e | e | e | e <;> subst u <;> omega

namespace Rank

/-- If a prime factor p of 2n+3 misses k-2, nonsquareness at index p
forces a factor q of the complementary index. The half-system bound
makes q strictly larger, and q still misses k-2. -/
theorem next_prime (n : Nat) (hn : 1 ≤ n) (k l : Int) (hk : 3 ≤ k)
    (hs : G (2*n+1) k = G 2 l) (p : Int) (hp : 1 < p) (hf : Detect.FieldMod p)
    (hd : p ∣ 2*(n:Int)+3) (h : ¬ p ∣ k-2) :
    ∃ q : Int, p < q ∧ Detect.FieldMod q ∧ q ∣ 2*(n:Int)+3 ∧ ¬ q ∣ k-2 := by
  obtain ⟨v,hv⟩ := hd
  have hvp := Int.pos_of_mul_pos_right (show 0 < p*v by omega) (by omega)
  obtain ⟨hpo,hvo⟩ := Detect.odd_factors (show p*v % 2 = 1 by omega)
  let s := (p/2).toNat
  let t := (v/2).toNat
  have ep : p = 2*(s:Int)+1 := by unfold s; omega
  have ev : v = 2*(t:Int)+1 := by unfold t; omega
  have e : 2*n+3 = (2*s+1)*(2*t+1) := by
    have hz : 2*(n:Int)+3 = ((2*s+1:Nat):Int)*((2*t+1:Nat):Int) := by
      rw [show ((2*s+1:Nat):Int) = p by omega, show ((2*t+1:Nat):Int) = v by omega,hv]
    rw [← Int.natCast_mul] at hz
    omega
  obtain ⟨r,hr,hd,hw⟩ := chain_divisor_restriction n hn k l hk hs s t e
    (by rw [← ep]; exact field_nonsquare hp hf)
  obtain ⟨q,hq,hfq,hqr⟩ := Detect.field_factor _ r hr rfl
  rw [← ev] at hd
  have hvq := Int.dvd_trans hqr hd
  have hqo : q % 2 = 1 := by
    obtain ⟨u,hu⟩ := hvq
    rw [hu] at hvo
    exact (Detect.odd_factors hvo).1
  rw [W_eq_F] at hw
  have g := larger hq hqo hfq (s := s) (by rwa [← ep]) (Int.dvd_trans hqr hw)
    (by rwa [← ep])
  rw [← ep] at g
  exact ⟨q,g.1,hfq,by rw [hv]; exact Int.dvd_mul_of_dvd_right hvq,g.2⟩

end Rank

/-- Every prime divisor of 2n+3 divides k-2. Primality is expressed
by invertibility of all residues from 1 to p-1. -/
theorem chain_prime_restriction (n : Nat) (hn : 1 ≤ n) (k l : Int) (hk : 3 ≤ k)
    (hs : G (2*n+1) k = G 2 l) (p : Int) (hp : 1 < p) (hf : Detect.FieldMod p)
    (hd : p ∣ 2*(n:Int)+3) : p ∣ k-2 := by
  suffices ∀ m : Nat, ∀ r : Int, 1 < r → Detect.FieldMod r → r ∣ 2*(n:Int)+3 →
      (2*(n:Int)+3-r).toNat = m → r ∣ k-2 from this _ p hp hf hd rfl
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro r hr hfr hd' hm
    apply Classical.byContradiction
    intro e
    obtain ⟨q,hq,hfq,hqd,hqk⟩ := Rank.next_prime n hn k l hk hs r hr hfr hd' e
    have := Int.le_of_dvd (by omega : 0 < 2*(n:Int)+3) hqd
    exact hqk (ih _ (by omega) q (by omega) hfq hqd rfl)

/-- In particular the entire family k = 2 + 2^j is excluded. -/
theorem chain_index_ne_index_two_power (n : Nat) (hn : 1 ≤ n) (k l : Int) (hk : 3 ≤ k)
    (j : Nat) (hj : k-2 = 2^j) : G (2*n+1) k ≠ G 2 l := by
  intro hs
  obtain ⟨p,hp,hf,hd⟩ := Detect.field_factor _ (2*(n:Int)+3) (by omega) rfl
  have h := chain_prime_restriction n hn k l hk hs p hp hf hd
  rw [hj] at h
  obtain ⟨u,hu⟩ := hd
  have ho := (Detect.odd_factors (show p*u%2 = 1 by omega)).1
  have hu2 : UnitMod 2 p := ⟨p/2+1,1,by omega⟩
  have un (i : Nat) : UnitMod (2^i) p := by
    induction i with
    | zero => exact ⟨1,0,by simp⟩
    | succ i ih => rw [Int.pow_succ]; exact ih.mul hu2
  have hz := (un j).nonzero (by decide : (0:Int) < 1) hp
  rw [Int.mul_one] at hz
  exact hz (Int.emod_eq_zero_of_dvd h)

namespace Rank

theorem field_square {p a : Int} (hp : 1 < p) (hf : Detect.FieldMod p)
    (h : p ∣ a*a) : p ∣ a := by
  apply Classical.byContradiction
  intro e
  have hu := Detect.residue_unit hp hf e
  have := (hu.mul hu).nonzero (by decide : (0:Int) < 1) hp
  rw [Int.mul_one,Int.emod_eq_zero_of_dvd h] at this
  exact this rfl

/-- If p divides A, the second factor is p² times a unit modulo A.
Otherwise the second factor itself is a unit. -/
theorem extract {p A B k z : Int} (hp : 1 < p) (hf : Detect.FieldMod p)
    (hk : p ∣ k-2) (hb : 0 < B)
    (e : (k-2)*A*A ∣ B - p*p) (hz : B*A = z*z) : ∃ w : Int, B = w*w := by
  obtain ⟨r,hr⟩ := e
  by_cases h : p ∣ A
  · obtain ⟨u,hu⟩ := h
    obtain ⟨v,hv⟩ := hk
    let C := 1+A*(v*u*r)
    have hB : B = p*p*C := by unfold C; grind
    have hz' : p ∣ z*z := ⟨p*C*A,by grind⟩
    obtain ⟨j,hj⟩ := field_square hp hf hz'
    have hC : 0 < C := Int.pos_of_mul_pos_right
      (by rw [← hB]; exact hb : 0 < p*p*C)
      (Int.mul_pos (show 0 < p by omega) (show 0 < p by omega))
    have e' : A*C = j*j := by
      apply Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero (by omega : p ≠ 0) (by omega : p ≠ 0))
      grind
    obtain ⟨w,hw⟩ := bezout_factor_sq A C j (-(v*u*r)) 1 hC (by unfold C; grind) e'
    exact ⟨p*w,by grind⟩
  · have hu := (Detect.residue_unit hp hf h).symm
    have hg : UnitMod B A := (hu.mul hu).congr ⟨(k-2)*A*r,by grind⟩
    obtain ⟨u,v,hv⟩ := hg.symm
    exact bezout_factor_sq A B z u (-v) hb (by grind) (by rw [Int.mul_comm,hz])

/-- Taking a prime square out of the odd index leaves a square term
at index p², possibly with a different parameter. -/
theorem descend (n : Nat) (hn : 1 ≤ n) (k l : Int) (hk : 3 ≤ k)
    (hs : G (2*n+1) k = G 2 l) (p : Int) (hp : 1 < p) (hf : Detect.FieldMod p)
    (hd : p ∣ 2*(n:Int)+3) (t : Nat) (ht : 2*(t:Int)+1 = p*p) :
    ∃ x w : Int, 3 ≤ x ∧ x % 4 = 2 ∧ p ∣ x-2 ∧ W t x = w*w := by
  obtain ⟨h2,_,a,ha⟩ := chain_odd_restriction n hn k l hk hs
  have hpk := chain_prime_restriction n hn k l hk hs p hp hf hd
  obtain ⟨v,hv⟩ := field_square hp hf (show p ∣ a*a by rwa [← ha])
  have he : 2*(n:Int)+3 = v*v*(p*p) := by rw [ha,hv]; grind
  have hv2 := (Detect.odd_factors (show v*v*(p*p)%2 = 1 by omega)).1
  have hv0 : 0 < v*v := by
    have := Int.sq_nonneg v
    rw [Int.pow_succ,Int.pow_one] at this
    omega
  let s := (v*v/2).toNat
  have es : 2*(s:Int)+1 = v*v := by unfold s; omega
  have en : n+1 = s+(2*s+1)*t := by
    have eq : 2*(n:Int)+3 = ((2*s+1:Nat):Int)*((2*t+1:Nat):Int) := by
      rw [show ((2*s+1:Nat):Int) = v*v by omega,show ((2*t+1:Nat):Int) = p*p by omega,he]
    rw [← Int.natCast_mul] at eq
    have eq' : 2*n+3 = (2*s+1)*(2*t+1) := by omega
    grind
  let x := V (2*s+1) k
  have ex : x = 2+(k-2)*W s k*W s k := (WV_odd s k).1
  have posW (r : Nat) (b : Int) (hb : 3 ≤ b) : 0 < W r b := by
    cases r with
    | zero => exact Int.zero_lt_one
    | succ r => exact W_pos b hb r
  have hx : 3 ≤ x := by
    have := Int.mul_pos (Int.mul_pos (show 0 < k-2 by omega) (posW s k hk)) (posW s k hk)
    omega
  have h4 : x%4 = 2 := by
    have h : (k-2)*W s k*W s k % 4 = 0 := by
      rw [Int.mul_emod,Int.mul_emod (k-2),show (k-2)%4 = 0 by omega]
      simp
    omega
  have he' := W_linear t x
  rw [ht,show x-2 = (k-2)*W s k*W s k by omega] at he'
  apply Classical.byContradiction
  intro bad
  apply add_one_not_square_of_W n k hk _ l
  · rw [hs]; simp only [G]; omega
  intro z hz
  rw [en,W_comp] at hz
  obtain ⟨w,hw⟩ := extract hp hf hpk (posW t x hx) he' hz
  have hpx : p ∣ x-2 := by
    rw [show x-2 = (k-2)*W s k*W s k by omega]
    exact Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_left hpk)
  exact bad ⟨x,w,hx,h4,hpx,hw⟩

end Rank

/-! ### The prime seven

For x = 30+28u, P is the polynomial part of 2^22 √W₂₄(x).
The two exact polynomial identities below bound the distance to
the preceding integer multiple of 2^22. Coefficients are in
ascending degree. No floating-point calculation enters the test.
-/
namespace Seven

def P (u : Int) : Int :=
    2237096200446785735176119 + u*(
    25075221490073056708239008 + u*(
    128795361365363299618534656 + u*(
    400853457695776858549374976 + u*(
    841954777395565247788580864 + u*(
    1257312829764872555391352832 + u*(
    1368796120134568003095232512 + u*(
    1094598083528755228683796480 + u*(
    638133495229381305199230976 + u*(
    264496576335813434077609984 + u*(
    73985497217840326926925824 + u*(
    12540172726010578913460224 + u*(
    973993998136743993278464))))))))))))

def Q (u : Int) : Int :=
    8859727061225580708476138705 + u*(
    90439280615780734041480726720 + u*(
    419554955527183642211285707264 + u*(
    1167588038761272972466325921792 + u*(
    2165793453102982080936768831488 + u*(
    2811644817235139748071869513728 + u*(
    2606717297173857338848530399232 + u*(
    1725907757336050507046321127424 + u*(
    799756159167451256332014845952 + u*(
    247015836175242469755697758208 + u*(
    45767988842914329448887091200 + u*(
    3853850752127561795404562432)))))))))))

def R (u : Int) : Int :=
    25030694221314724318611308850 + u*(
    298528017521759090989317354660 + u*(
    1624448454439859130909473713920 + u*(
    5335769582851660455512969422848 + u*(
    11787852383018376555355321565184 + u*(
    18459106665495741492490255466496 + u*(
    21015921819694207290911968198656 + u*(
    17532433817788659029745057398784 + u*(
    10639252399386617788642589933568 + u*(
    4580907381709837160121949487104 + u*(
    1328631560125023463874207154176 + u*(
    233103244215947180318853693440 + u*(
    18711398698204988854872571904))))))))))))


def ok : Nat → Bool
  | 0 => true
  | n+1 => ok n && decide (130000 ≤ (30+28*(n:Int)) * (P n % 4194304))

set_option maxRecDepth 4096 in
theorem checked : ok 202 = true := by decide +kernel

theorem small (n : Nat) (h : ok n = true) (i : Nat) (hi : i < n) :
    130000 ≤ (30+28*(i:Int)) * (P i % 4194304) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases e : i = n
    · rw [e]; exact h.2
    · exact ih h.1 (by omega)

theorem distance (u : Int) (hu : 0 ≤ u) :
    130000 ≤ (30+28*u)*(P u % 4194304) := by
  by_cases h : u < 202
  · have e := small 202 checked u.toNat (by omega)
    rwa [Int.toNat_of_nonneg hu] at e
  have step (a b : Int) (hb : b%32 = 0) (he : a%32 = 0) :
      (a+u*b)%32 = 0 := by rw [Int.add_emod, he, Int.mul_emod, hb]; simp
  have q : P u % 32 = 23 := by
    unfold P
    rw [Int.add_emod,Int.mul_emod]
    have top (a b : Int) (ha : a%32 = 23) (hb : b%32 = 0) :
        (a%32+u%32*(b%32)%32)%32 = 23 := by rw [ha,hb,Int.mul_zero]; decide
    apply top
    · decide
    · repeat first | apply step | decide
  have := Int.mul_le_mul (show 5686 ≤ 30+28*u by omega)
    (show 23 ≤ P u % 4194304 by omega) (by omega) (by omega)
  omega

set_option maxHeartbeats 3000000 in
theorem identities (u : Int) :
    P u*P u - 4194304*4194304*W 24 (30+28*u) = Q u ∧
    130000*P u - (30+28*u)*Q u = R u := by
  constructor
  · simp only [P,Q,W]; grind
  · unfold P Q R; grind

theorem exclude (x : Int) (hx : 3 ≤ x) (he : x%4 = 2) (hd : 7 ∣ x-2)
    (z : Int) : W 24 x ≠ z*z := by
  intro hz
  obtain ⟨u,hu,rfl⟩ : ∃ u : Int, 0 ≤ u ∧ x = 30 + 28*u := ⟨x/28-1,by omega,by omega⟩
  have step (a b : Int) (ha : 0 < a) (hb : 0 < b) : 0 < a + u*b := by
    have := Int.mul_nonneg hu (show 0 ≤ b by omega)
    omega
  have hp : 0 < P u := by unfold P; repeat first | apply step | decide
  have hq : 0 < Q u := by unfold Q; repeat first | apply step | decide
  have hr : 0 < R u := by unfold R; repeat first | apply step | decide
  obtain ⟨a,ha,ea⟩ : ∃ a : Int, 0 ≤ a ∧ W 24 (30+28*u) = a*a := by
    by_cases h : 0 ≤ z
    · exact ⟨z,h,hz⟩
    · exact ⟨-z,by omega,by rw [Int.neg_mul_neg,hz]⟩
  obtain ⟨q,r⟩ := identities u
  rw [ea] at q
  let d := P u - 4194304*a
  have de : d * (P u + 4194304*a) = Q u := by unfold d; grind
  have dp := Int.pos_of_mul_pos_left (by omega : 0 < d*(P u + 4194304*a)) (by omega)
  have dm : P u % 4194304 ≤ d := by unfold d at *; omega
  have le := Int.mul_le_mul_of_nonneg_left dm (by omega : 0 ≤ 30+28*u)
  have bound := distance u hu
  have h := Int.mul_le_mul (show 130000 ≤ (30+28*u)*d by omega)
    (show P u ≤ P u+4194304*a by omega) (by omega) (by omega)
  rw [Int.mul_assoc (30+28*u) d, de] at h
  omega

end Seven

theorem chain_no_small_primes (n : Nat) (hn : 1 ≤ n) (k l : Int) (hk : 3 ≤ k)
    (hs : G (2*n+1) k = G 2 l) :
    ¬ (3:Int) ∣ 2*(n:Int)+3 ∧ ¬ (5:Int) ∣ 2*(n:Int)+3 ∧ ¬ (7:Int) ∣ 2*(n:Int)+3 := by
  have hf3 : Detect.FieldMod 3 := by
    intro a ha he
    rcases Detect.unit_or_factor _ 3 a (by decide) rfl with h | ⟨p,hp,hpa,hp3⟩
    · exact h
    · have := Int.le_of_dvd ha hpa
      rw [show p = 2 by omega] at hp3; omega
  have hf5 : Detect.FieldMod 5 := by
    intro a ha he
    rcases Detect.unit_or_factor _ 5 a (by decide) rfl with h | ⟨p,hp,hpa,hp5⟩
    · exact h
    · have := Int.le_of_dvd ha hpa
      rcases (show p=2 ∨ p=3 ∨ p=4 by omega) with e|e|e <;> rw [e] at hp5 <;> omega
  have hf7 : Detect.FieldMod 7 := by
    intro a ha he
    rcases Detect.unit_or_factor _ 7 a (by decide) rfl with h | ⟨p,hp,hpa,hp7⟩
    · exact h
    · have := Int.le_of_dvd ha hpa
      rcases (show p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 by omega) with e|e|e|e|e <;>
        rw [e] at hp7 <;> omega
  refine ⟨?_,?_,?_⟩
  · intro h
    obtain ⟨x,w,hx,he,_,hw⟩ := Rank.descend n hn k l hk hs 3 (by decide) hf3 h 4 (by decide)
    exact W_four x hx (by omega) w hw
  · intro h
    obtain ⟨x,w,hx,he,_,hw⟩ := Rank.descend n hn k l hk hs 5 (by decide) hf5 h 12 (by decide)
    exact W_twelve x hx he w hw
  · intro h
    obtain ⟨x,w,hx,he,hd,hw⟩ := Rank.descend n hn k l hk hs 7 (by decide) hf7 h 24 (by decide)
    exact Seven.exclude x hx he hd w hw

/-- Summary for all parameters. FieldMod p and p > 1 say that p is prime. -/
theorem chain_remaining (n : Nat) (hn : 1 ≤ n) (k l : Int) (hk : 3 ≤ k)
    (hs : G (2*n+1) k = G 2 l) :
    k % 4 = 2 ∧ 46 ≤ k ∧ n % 4 = 3 ∧ 59 ≤ n ∧ (∃ u : Int, 2*(n:Int)+3 = u*u) ∧
    ∀ p : Int, 1 < p → Detect.FieldMod p → p ∣ 2*(n:Int)+3 → 11 ≤ p ∧ p ∣ k-2 := by
  obtain ⟨h2,h3,hn',hu⟩ := chain_residual n hn k l hk hs
  obtain ⟨h3',h5',h7'⟩ := chain_no_small_primes n hn k l hk hs
  have bound (p : Int) (hp : 1 < p) (hf : Detect.FieldMod p)
      (hd : p ∣ 2*(n:Int)+3) : 11 ≤ p ∧ p ∣ k-2 := by
    refine ⟨?_,chain_prime_restriction n hn k l hk hs p hp hf hd⟩
    obtain ⟨v,hv⟩ := hd
    have := (Detect.odd_factors (show p*v%2 = 1 by omega)).1
    have : p ≠ 3 := fun e => h3' ⟨v,by rw [e] at hv; exact hv⟩
    have : p ≠ 5 := fun e => h5' ⟨v,by rw [e] at hv; exact hv⟩
    have : p ≠ 7 := fun e => h7' ⟨v,by rw [e] at hv; exact hv⟩
    have : p ≠ 9 := by intro e; rw [e] at hv; omega
    omega
  obtain ⟨p,hp,hf,hd⟩ := Detect.field_factor _ (2*(n:Int)+3) (by omega) rfl
  obtain ⟨h11,u,he⟩ := bound p hp hf hd
  have hn59 : 59 ≤ n := by
    obtain ⟨z,hz⟩ := hu
    obtain ⟨w,hw⟩ := Rank.field_square hp hf (show p ∣ z*z by rwa [← hz])
    have hpp : p*p ∣ 2*(n:Int)+3 := ⟨w*w,by rw [hz,hw]; grind⟩
    have := Int.le_of_dvd (by omega : 0 < 2*(n:Int)+3) hpp
    have := Int.mul_le_mul h11 h11 (by omega) (by omega)
    omega
  refine ⟨h2,?_,h3,hn59,hu,bound⟩
  obtain ⟨v,hv⟩ := hd
  have ho := (Detect.odd_factors (show p*v%2 = 1 by omega)).1
  have e : p*u%4 = 0 := by omega
  rw [Int.mul_emod] at e
  have hu0 : 0 < u := Int.pos_of_mul_pos_right (by omega : 0 < p*u) (by omega)
  have h4 : 4 ≤ u := by
    rcases (show p%4 = 1 ∨ p%4 = 3 by omega) with h|h <;> rw [h] at e <;> omega
  have := Int.mul_le_mul h11 h4 (by omega) (by omega)
  omega

end AutoMath.SquareRootsOfUnityJacobi
