import AutoMath.SquareRootsOfUnityOddM

/-!
The pairs `(2m, 2)` of chain indices in Cherukupally's reformulation
(arXiv:2603.17434). We prove `G (2*m) k + 1 ≠ l*l` for all `m ≥ 2`,
`k ≥ 3` and all integers `l`. This file uses only Init and earlier chain lemmas.

By `even_index_add_one_not_square` and `quotient_square`, it remains to
exclude a square `G_m(x)/x` when `x = 2t` and `m` is odd.

* For `m ≡ 7 mod 8`, the last two doublings expose odd factors `A, 2A²-1`
  with `A = 2T²-1 > 1`. Bézout forces both to be squares. The resulting
  negative Pell equations have incompatible divisibilities.
* For `m ≡ 1 mod 4`, write the quotient as `XY` with both factors odd.
  They satisfy `t² X² - (t²-1) Y² = 1`. The integer descent in
  `Quartic.odd_product` shows that a square product forces `X = Y = 1`.
* For `m ≡ 3 mod 8`, the quotient has 2-adic valuation one by the earlier work.
-/
namespace AutoMath.SquareRootsOfUnityEvenResidual
open AutoMath.SquareRootsOfUnityEvenSquare
open AutoMath.SquareRootsOfUnityOddM (quotient_square even_base_mod)

/-! ### A negative Pell obstruction -/

/-- The two coefficients of `(1 + √2)^n`. -/
def pell : Nat → Int × Int
  | 0 => (1, 0)
  | n + 1 => ((pell n).1 + 2 * (pell n).2, (pell n).1 + (pell n).2)

private theorem pell_add (m n : Nat) :
    pell (m + n) = ((pell m).1 * (pell n).1 + 2 * (pell m).2 * (pell n).2,
      (pell m).1 * (pell n).2 + (pell m).2 * (pell n).1) := by
  induction n with
  | zero => simp [pell]
  | succ n ih =>
    rw [← Nat.add_assoc]
    simp only [pell, ih]
    apply Prod.ext <;> simp only <;> grind

/-- Descent by multiplication by `3 - 2√2`. -/
private theorem pell_complete (n : Nat) : ∀ a b : Int, 0 < a → 0 < b → b.toNat = n →
    a * a + 1 = 2 * (b * b) → ∃ j, pell (2 * j + 1) = (a, b) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b ha hb hn h
    by_cases h1 : b = 1
    · subst b
      have : a = 1 := by
        have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ a by omega) (Int.le_of_lt ha)
        omega
      subst a
      exact ⟨0, by decide⟩
    have b4 := Int.mul_le_mul (show 2 ≤ b by omega) (show 2 ≤ b by omega) (by omega) (by omega)
    have ab : b < a := by
      by_cases ba : a ≤ b
      · have := Int.mul_le_mul ba ba (by omega) (by omega)
        omega
      · omega
    have b3 : 3 ≤ b := by
      by_cases e : b = 2
      · subst b
        have := Int.mul_le_mul (show 3 ≤ a by omega) (show 3 ≤ a by omega)
          (by omega) (by omega)
        omega
      · omega
    have b9 := Int.mul_le_mul b3 b3 (by omega) (by omega)
    have pa : 0 < 3 * a - 4 * b := by
      by_cases hle : 3 * a ≤ 4 * b
      · have le := Int.mul_le_mul hle hle (by omega) (by omega)
        have : 3 * a * (3 * a) = 9 * (a * a) := by grind
        have : 4 * b * (4 * b) = 16 * (b * b) := by grind
        omega
      · omega
    have pb : 0 < 3 * b - 2 * a := by
      by_cases hle : 3 * b ≤ 2 * a
      · have le := Int.mul_le_mul hle hle (by omega) (by omega)
        have : 3 * b * (3 * b) = 9 * (b * b) := by grind
        have : 2 * a * (2 * a) = 4 * (a * a) := by grind
        omega
      · omega
    obtain ⟨j, hj⟩ := ih (3 * b - 2 * a).toNat (by omega) (3 * a - 4 * b) (3 * b - 2 * a) pa pb rfl (by grind)
    refine ⟨j + 1, ?_⟩
    rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega, pell_add, hj, show pell 2 = (3, 2) by decide]
    simp only
    apply Prod.ext <;> simp only <;> omega

private theorem real_dvd_odd (i j : Nat) : (pell i).1 ∣ (pell (i * (2 * j + 1))).1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨z, hz⟩ := ih
    rw [show i * (2 * (j + 1) + 1) = i * (2 * j + 1) + (i + i) by grind,
      pell_add (i * (2 * j + 1)) (i + i), pell_add i i]
    simp only
    rw [hz]
    exact ⟨z * ((pell i).1 * (pell i).1 + 2 * (pell i).2 * (pell i).2) +
      4 * (pell (i * (2 * j + 1))).2 * (pell i).2, by grind⟩

private theorem imag_dvd (i j : Nat) : (pell i).2 ∣ (pell (i * j)).2 := by
  induction j with
  | zero => simp [pell]
  | succ j ih =>
    obtain ⟨z, hz⟩ := ih
    rw [Nat.mul_succ, pell_add]
    simp only
    exact ⟨(pell (i * j)).1 + z * (pell i).1, by grind⟩

private theorem pell_coprime (d : Int) (n : Nat)
    (ha : d ∣ (pell n).1) (hb : d ∣ (pell n).2) : d ∣ 1 := by
  induction n with
  | zero => exact ha
  | succ n ih =>
    simp only [pell] at ha hb
    obtain ⟨u, hu⟩ := ha
    obtain ⟨v, hv⟩ := hb
    exact ih ⟨2 * v - u, by grind⟩ ⟨u - v, by grind⟩

/-- If `A = 2t²-1 > 1`, then `A` and `2A²-1` cannot both be squares.
Indeed, the real coefficient of one odd power of `1+√2` would divide
the second coefficient of another. Take the product of the exponents. -/
theorem successive_not_squares (t A a b : Int) (ht : 0 < t) (hA : 1 < A)
    (h : A = 2 * (t * t) - 1) (ha : A = a * a) (hb : 2 * (A * A) - 1 = b * b) : False := by
  obtain ⟨u, hu, eu⟩ : ∃ u : Int, 0 < u ∧ u * u = A := by
    by_cases p : 0 < a
    · exact ⟨a, p, ha.symm⟩
    · exact ⟨-a, by grind, by grind⟩
  have u1 : 1 < u := by
    by_cases e : u = 1
    · subst u; omega
    · omega
  have A4 := Int.mul_le_mul (show 2 ≤ A by omega) (show 2 ≤ A by omega) (by omega) (by omega)
  obtain ⟨v, hv, ev⟩ : ∃ v : Int, 0 < v ∧ v * v = 2 * (A * A) - 1 := by
    by_cases p : 0 < b
    · exact ⟨b, p, hb.symm⟩
    · exact ⟨-b, by grind, by grind⟩
  obtain ⟨i, hi⟩ := pell_complete _ u t hu ht rfl (by omega)
  obtain ⟨j, hj⟩ := pell_complete _ v A hv (by omega) rfl (by omega)
  have h₁ := real_dvd_odd (2 * i + 1) j
  have h₂ := imag_dvd (2 * j + 1) (2 * i + 1)
  rw [hi] at h₁
  rw [hj, Nat.mul_comm (2 * j + 1)] at h₂
  have d := pell_coprime u _ h₁ (Int.dvd_trans (show u ∣ A from ⟨u, eu.symm⟩) h₂)
  have := Int.eq_one_of_dvd_one (by omega : 0 ≤ u) d
  omega

/-! ### The last two doublings -/

/-- For odd `n`, write `G_n = x w` and `V_{n+1} = 2 A`. Then
`G_{2n+1}/x = 2 w A`. The Bézout relation separates `A` even from `2 w`. -/
private theorem split_odd (i : Nat) (t : Int) (ht : 2 ≤ t) :
    ∃ w A p q : Int,
      G (2 * i + 1) (2 * t) = 2 * t * w ∧ V (2 * i + 2) (2 * t) = 2 * A ∧
      1 < A ∧ 0 < w ∧ 2 * w * p + A * q = 1 := by
  obtain ⟨_, ⟨w, hw⟩, _, v, hv, _⟩ := even_base_mod t i
  have hV := (even_base_mod t (i + 1)).2.2.1
  change V (2 * i + 2) (2 * t) % 4 = 2 at hV
  obtain ⟨A, hA⟩ : ∃ A, V (2 * i + 2) (2 * t) = 2 * A :=
    ⟨V (2 * i + 2) (2 * t) / 2, by omega⟩
  have b := (GV_invariant (2 * i) (2 * t)).1
  rw [hw, hv, hA] at b
  have hg := (pos (2 * t) (by omega) (2 * i + 1)).1.1
  rw [hw] at hg
  refine ⟨w, A, t * t * v, -G (2 * i) (2 * t), hw, hA, ?_,
    Int.pos_of_mul_pos_right (by omega : 0 < 2 * t * w) (by omega), by grind⟩
  have v4 : ∀ n : Nat, 4 ≤ V (n + 1) (2 * t) := by
    intro n
    induction n with
    | zero => change 4 ≤ 2 * t; omega
    | succ n ih =>
      have := (pos (2 * t) (by omega) (n + 1)).2.2
      omega
  have : 4 ≤ V (2 * i + 2) (2 * t) := v4 (2 * i + 1)
  omega

/-- If the last two odd factors are extracted from a square,
the penultimate factor is a square too. -/
private theorem penultimate (w A z p q : Int) (ha : 1 < A)
    (h : 2 * w * p + A * q = 1) (hz : 2 * (w * (2 * A)) = z * z) : ∃ a : Int, A = a * a := by
  have hz2 : z % 2 = 0 := by
    have := sq_mod z
    omega
  obtain ⟨y, rfl⟩ : ∃ y, z = 2 * y := ⟨z / 2, by omega⟩
  exact bezout_factor_sq w A y (2 * p) q (by omega) (by grind) (by grind)

/-- The class `m ≡ 7 (mod 8)`, for even bases. -/
theorem not_square_seven_mod_eight (s : Nat) (t : Int) (ht : 2 ≤ t) (l : Int) :
    G (2 * (8 * s + 7)) (2 * t) + 1 ≠ l * l := by
  intro hl
  let i := 2 * s + 1
  let n := 2 * i + 1
  rw [show 8 * s + 7 = 2 * n + 1 by unfold n i; omega] at hl
  obtain ⟨u, y, hu, hy⟩ := quotient_square n (2 * t) (by omega) l hl
  obtain ⟨W, B, p, q, hW, hB, hB1, hW0, bz⟩ := split_odd i t ht
  have e : 2 * W * B = y * y := by
    apply Int.eq_of_mul_eq_mul_left (by omega : 2 * t ≠ 0)
    rw [← hy, ← hu, (G_double n (2 * t)).2]
    unfold n
    rw [hW, show 2 * i + 1 + 1 = 2 * i + 2 from rfl, hB]
    grind
  obtain ⟨b, hb⟩ := bezout_factor_sq (2 * W) B y p q (by omega) bz e
  obtain ⟨z, hz⟩ := bezout_factor_sq B (2 * W) y q p (by omega) (by omega) (by grind)
  obtain ⟨w, A, r, d, hw, hA, hA1, _, bz'⟩ := split_odd s t ht
  have e' : W = w * (2 * A) := by
    apply Int.eq_of_mul_eq_mul_left (by omega : 2 * t ≠ 0)
    rw [← hW]
    unfold i
    rw [(G_double (2 * s + 1) (2 * t)).2, hw, show 2 * s + 1 + 1 = 2 * s + 2 from rfl, hA]
    grind
  obtain ⟨a, ha⟩ := penultimate w A z r d hA1 bz' (by rw [← e', hz])
  have b2 := (V_double (2 * s + 2) (2 * t)).1
  rw [show 2 * (2 * s + 2) = 2 * i + 2 by unfold i; omega, hB, hA] at b2
  have a2 := (V_double (s + 1) (2 * t)).1
  rw [show 2 * (s + 1) = 2 * s + 2 by omega, hA] at a2
  have vp := (pos (2 * t) (by omega) (s + 1)).2.1
  have ve : ∀ j, ∃ T, V j (2 * t) = 2 * T := by
    intro j
    rcases Nat.mod_two_eq_zero_or_one j with h | h
    · have := (even_base_mod t (j / 2)).2.2.1
      rw [show 2 * (j / 2) = j by omega] at this
      exact ⟨V j (2 * t) / 2, by omega⟩
    · obtain ⟨v, hv, _⟩ := (even_base_mod t (j / 2)).2.2.2
      rw [show 2 * (j / 2) + 1 = j by omega] at hv
      exact ⟨t * v, by rw [hv, Int.mul_assoc]⟩
  obtain ⟨T, hT⟩ := ve (s + 1)
  rw [hT] at vp a2
  exact successive_not_squares T A a b (by omega) hA1 (by grind) ha (by grind)

/-! ### A quartic equation

For the other residual class we need the odd positive case of
`(B+1) x⁴ - B y⁴ = 1` (a special case of Ljunggren's theorem).
We work directly with `X,Y` and their square product `T² = XY`.
Write `A = B+1`, `D = AB`. Use four coordinates in the basis
`1, √D, R, S`, where `R⁴ = A³B`, `S⁴ = AB³` and `RS = D`.
The operations below are explicit polynomial formulas. No field
construction or independence assumption is needed.

A putative solution gives the nonnegative vector
`(AX² + BY², 2XY, 2XT, 2YT)`. Its relative norm is one and
`rs - d² = 0`. First descend on `d` to show every such norm-one
vector is a power of `(2B+1, 2, 2, 2)`. Then show that at odd
exponents above one, `rs - d²` is nonzero by a congruence modulo four
after extracting a power of two.
-/
namespace Quartic

structure Q where
  c : Int
  d : Int
  r : Int
  s : Int

/-- The product with the conjugate that negates `R,S` is one. -/
def unitEq (B : Int) (z : Q) : Prop :=
  z.c * z.c + (B + 1) * B * (z.d * z.d) = 1 + 2 * ((B + 1) * B) * (z.r * z.s) ∧
  2 * (z.c * z.d) = (B + 1) * (z.r * z.r) + B * (z.s * z.s)

/-- Multiply by `2B+1 + 2√D + 2ε(R+S)`, for `ε = ±1`. -/
def step (B ε : Int) (z : Q) : Q :=
  ⟨(2 * B + 1) * z.c + 2 * ((B + 1) * B) * (z.d + ε * (z.r + z.s)),
   2 * z.c + (2 * B + 1) * z.d + 2 * ε * ((B + 1) * z.r + B * z.s),
   2 * ε * (z.c + B * z.d) + (2 * B + 1) * z.r + 2 * B * z.s,
   2 * ε * (z.c + (B + 1) * z.d) + (2 * B + 1) * z.s + 2 * (B + 1) * z.r⟩

def seq (B : Int) : Nat → Q
  | 0 => ⟨1, 0, 0, 0⟩
  | n + 1 => step B 1 (seq B n)

private theorem step_inv (B : Int) (z : Q) : step B 1 (step B (-1) z) = z := by
  cases z
  simp only [step, Q.mk.injEq]
  exact ⟨by grind, by grind, by grind, by grind⟩

private theorem inv_step (B : Int) (z : Q) : step B (-1) (step B 1 z) = z := by
  cases z
  simp only [step, Q.mk.injEq]
  exact ⟨by grind, by grind, by grind, by grind⟩

set_option maxHeartbeats 1000000 in
private theorem inv_unit (B : Int) (z : Q) (h : unitEq B z) : unitEq B (step B (-1) z) := by
  obtain ⟨h₁, h₂⟩ := h
  simp only [unitEq, step]
  constructor <;> grind

private theorem nn (a : Int) : 0 ≤ a * a := by
  rw [show a * a = a^2 by rw [Int.pow_succ, Int.pow_one]]
  exact Int.sq_nonneg _

/-- The second coordinate strictly decreases under the inverse step
when it is positive and the last two coordinates are nonnegative. -/
private theorem decrease (B : Int) (hB : 3 ≤ B) (z : Q) (h : unitEq B z)
    (hd : 0 < z.d) (hr : 0 ≤ z.r) (hs : 0 ≤ z.s) :
    (step B (-1) z).d < z.d := by
  obtain ⟨h₁, h₂⟩ := h
  let M := (B + 1) * z.r + B * z.s
  have e : M * M - (z.c + B * z.d) * (z.c + B * z.d) = (B + 1) * (z.r * z.r) + B * (z.d * z.d) - 1 := by
    unfold M
    grind
  have dr := Int.mul_nonneg (show 0 ≤ B + 1 by omega) (nn z.r)
  have dd := Int.mul_le_mul hB (Int.mul_le_mul (show 1 ≤ z.d by omega)
    (show 1 ≤ z.d by omega) (by omega) (by omega)) (by decide) (by omega)
  have gt : z.c + B * z.d < M := by
    by_cases bad : M ≤ z.c + B * z.d
    · have hm : 0 ≤ M := Int.add_nonneg (Int.mul_nonneg (show 0 ≤ B + 1 by omega) hr)
        (Int.mul_nonneg (show 0 ≤ B by omega) hs)
      have := Int.mul_self_le_mul_self hm bad
      omega
    · omega
  change 2 * z.c + (2 * B + 1) * z.d + 2 * (-1) * M < z.d
  rw [show (2 * B + 1) * z.d = 2 * (B * z.d) + z.d by grind]
  omega

/- Squaring the two unit equations gives this useful bound. -/
set_option maxHeartbeats 1200000 in
private theorem imbalance (B : Int) (hB : 3 ≤ B) (z : Q) (h : unitEq B z) (hd : 0 < z.d) :
    (B + 1) * (z.r * z.r) - B * (z.s * z.s) ≤ 2 * z.d := by
  let D := (B + 1) * B
  let L := (B + 1) * (z.r * z.r) - B * (z.s * z.s)
  let t := z.c * z.c - D * (z.d * z.d) - 1
  have dp : 0 < D := Int.mul_pos (by omega) (by omega)
  have e : D * (L * L) + t * t = D * ((2 * z.d) * (2 * z.d)) := by
    obtain ⟨h₁, h₂⟩ := h
    have e₁ := congrArg (fun a : Int => a * a) (show z.c * z.c + D * (z.d * z.d) - 1 =
      2 * D * (z.r * z.s) by unfold D; omega)
    have e₂ := congrArg (fun a : Int => D * (a * a)) h₂
    unfold t L D at *
    grind
  change L ≤ 2 * z.d
  by_cases bad : 2 * z.d < L
  · have := Int.mul_lt_mul_of_pos_left (Int.mul_self_lt_mul_self (by omega) bad) dp
    have := nn t
    omega
  · omega

private theorem prev_nonneg (B : Int) (hB : 3 ≤ B) (z : Q) (h : unitEq B z)
    (hc : 0 ≤ z.c) (hd : 0 < z.d) : 0 ≤ (step B (-1) z).d := by
  have le := imbalance B hB z h hd
  obtain ⟨h₁, h₂⟩ := h
  let M := 2 * ((B + 1) * z.r + B * z.s)
  let N := 2 * z.c + (2 * B + 1) * z.d
  have e : M * M - N * N = 2 * ((B + 1) * (z.r * z.r) - B * (z.s * z.s)) - z.d * z.d - 4 := by
    unfold M N
    grind
  have dd : 4 * z.d ≤ z.d * z.d + 4 := by
    have := nn (z.d - 2)
    grind
  have np : 0 ≤ N := Int.add_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
  have mn : M ≤ N := by
    by_cases bad : N < M
    · have := Int.mul_self_lt_mul_self np bad
      omega
    · omega
  change 0 ≤ N + 2 * (-1) * ((B + 1) * z.r + B * z.s)
  unfold M at mn
  omega

private theorem zero_d (B : Int) (hB : 3 ≤ B) (z : Q) (h : unitEq B z) (hd : z.d = 0) :
    z.r = 0 ∧ z.s = 0 ∧ z.c * z.c = 1 := by
  obtain ⟨h₁, h₂⟩ := h
  rw [hd, Int.mul_zero] at h₂
  have ar := Int.mul_nonneg (show 0 ≤ B + 1 by omega) (nn z.r)
  have bs := Int.mul_nonneg (show 0 ≤ B by omega) (nn z.s)
  have hr : z.r = 0 := by
    have e : (B + 1) * (z.r * z.r) = 0 := by omega
    simp only [Int.mul_eq_zero] at e; omega
  have hs : z.s = 0 := by
    have e : B * (z.s * z.s) = 0 := by omega
    simp only [Int.mul_eq_zero] at e; omega
  exact ⟨hr, hs, by rw [hd, hr] at h₁; simpa using h₁⟩

private theorem signs (B : Int) (hB : 3 ≤ B) (z : Q) (h : unitEq B z) (hd : 0 < z.d) :
    0 ≤ z.c ∧ (0 ≤ z.r ∧ 0 ≤ z.s ∨ z.r ≤ 0 ∧ z.s ≤ 0) := by
  obtain ⟨h₁, h₂⟩ := h
  have ar := Int.mul_nonneg (show 0 ≤ B + 1 by omega) (nn z.r)
  have bs := Int.mul_nonneg (show 0 ≤ B by omega) (nn z.s)
  have hc := Int.nonneg_of_mul_nonneg_left (by omega : 0 ≤ z.c * z.d) hd
  have dp : 0 < (B + 1) * B := Int.mul_pos (by omega) (by omega)
  have cc := nn z.c
  have dd := Int.mul_pos dp (Int.mul_pos hd hd)
  have rs := Int.nonneg_of_mul_nonneg_right (by omega : 0 ≤ 2 * ((B + 1) * B) * (z.r * z.s))
    (by omega : 0 < 2 * ((B + 1) * B))
  refine ⟨hc, ?_⟩
  rcases Int.lt_or_le 0 z.r with h | h
  · exact Or.inl ⟨by omega, Int.nonneg_of_mul_nonneg_right rs h⟩
  · rcases Int.lt_or_le 0 z.s with h' | h'
    · exact Or.inl ⟨Int.nonneg_of_mul_nonneg_left rs h', by omega⟩
    · exact Or.inr ⟨h, h'⟩

/-- If both last coordinates were negative, conjugating and applying
`decrease` would force the forward step to decrease `d` too. -/
private theorem prev_signs (B : Int) (hB : 3 ≤ B) (w : Q) (h : unitEq B w)
    (hd : 0 ≤ w.d) (hlt : w.d < (step B 1 w).d) :
    0 ≤ w.c ∧ 0 ≤ w.r ∧ 0 ≤ w.s := by
  rcases Int.lt_or_le 0 w.d with p | e
  · obtain ⟨hc, hp | hn⟩ := signs B hB w h p
    · exact ⟨hc, hp⟩
    · let z : Q := ⟨w.c, w.d, -w.r, -w.s⟩
      have hz : unitEq B z := by
        simpa [unitEq, z, Int.neg_mul_neg] using h
      have lt := decrease B hB z hz p (by show 0 ≤ -w.r; omega) (by show 0 ≤ -w.s; omega)
      have eq : (step B (-1) z).d = (step B 1 w).d := by simp only [step, z]; grind
      rw [eq] at lt
      exact False.elim (Int.lt_irrefl _ (Int.lt_trans hlt lt))
  · obtain ⟨hr, hs, _⟩ := zero_d B hB w h (by omega)
    have eq : (step B 1 w).d = 2 * w.c := by simp [step, hr, hs, show w.d = 0 by omega]
    omega

/-- All solutions in the nonnegative orthant occur along this one orbit. -/
private theorem complete (B : Int) (hB : 3 ≤ B) (n : Nat) : ∀ z : Q,
    unitEq B z → 0 ≤ z.c → 0 ≤ z.d → 0 ≤ z.r → 0 ≤ z.s → z.d.toNat = n →
    ∃ j, seq B j = z := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro z h hc hd hr hs hn
    rcases Int.lt_or_le 0 z.d with p | e
    · let w := step B (-1) z
      have hw : unitEq B w := inv_unit B z h
      have wd : 0 ≤ w.d := prev_nonneg B hB z h hc p
      have lt : w.d < z.d := decrease B hB z h p hr hs
      have rwz : step B 1 w = z := step_inv B z
      obtain ⟨wc, wr, ws⟩ := prev_signs B hB w hw wd (by rw [rwz]; exact lt)
      obtain ⟨j, hj⟩ := ih w.d.toNat (by omega) w hw wc wd wr ws rfl
      exact ⟨j + 1, by rw [seq, hj, rwz]⟩
    · obtain ⟨r, s, c⟩ := zero_d B hB z h (by omega)
      have c1 : z.c = 1 := by
        by_cases hi : 1 < z.c
        · have := Int.mul_self_lt_mul_self (by decide) hi
          omega
        · by_cases hz : z.c = 0
          · rw [hz] at c; omega
          · omega
      refine ⟨0, ?_⟩
      cases z
      simp only [seq, Q.mk.injEq] at *
      omega

/-! ### Powers with index divisible by four -/

def prod (B : Int) (v w : Q) : Q :=
  ⟨v.c * w.c + (B + 1) * B * (v.d * w.d + v.r * w.s + v.s * w.r),
   v.c * w.d + v.d * w.c + (B + 1) * v.r * w.r + B * v.s * w.s,
   v.c * w.r + v.r * w.c + B * (v.s * w.d + v.d * w.s),
   v.c * w.s + v.s * w.c + (B + 1) * (v.r * w.d + v.d * w.r)⟩

private theorem prod_step (B : Int) (v w : Q) :
    prod B v (step B 1 w) = step B 1 (prod B v w) := by
  simp only [prod, step, Q.mk.injEq]
  exact ⟨by grind, by grind, by grind, by grind⟩

private theorem seq_add (B : Int) (m n : Nat) :
    seq B (m + n) = prod B (seq B m) (seq B n) := by
  induction n with
  | zero => simp [seq, prod]
  | succ n ih => rw [← Nat.add_assoc, seq, ih, seq, prod_step]

/-- Coordinate notation for `1 + k z`. -/
def near (k : Int) (z : Q) : Q := ⟨1 + k * z.c, k * z.d, k * z.r, k * z.s⟩

def sumProd (B k : Int) (z w : Q) : Q :=
  let p := prod B z w
  ⟨z.c + w.c + k * p.c, z.d + w.d + k * p.d, z.r + w.r + k * p.r, z.s + w.s + k * p.s⟩

private theorem near_mul (B k : Int) (z w : Q) :
    prod B (near k z) (near k w) = near k (sumProd B k z w) := by
  simp only [prod, near, sumProd, Q.mk.injEq]
  exact ⟨by grind, by grind, by grind, by grind⟩

def dbl (B k : Int) (z : Q) : Q :=
  let p := prod B z z
  ⟨z.c + k * p.c, z.d + k * p.d, z.r + k * p.r, z.s + k * p.s⟩

private theorem near_sq (B k : Int) (z : Q) :
    prod B (near (2 * k) z) (near (2 * k) z) = near (4 * k) (dbl B k z) := by
  rw [near_mul]
  simp only [near, sumProd, dbl, Q.mk.injEq]
  exact ⟨by grind, by grind, by grind, by grind⟩

private theorem seq_two (B : Int) :
    seq B 2 = near 4 ⟨4 * ((B + 1) * B), 2 * (2 * B + 1), 4 * B + 1, 4 * B + 3⟩ := by
  simp only [seq, step, near, Q.mk.injEq]
  exact ⟨by grind, by grind, by grind, by grind⟩

private theorem seq_even (B : Int) (n : Nat) : ∃ w, seq B (2 * n) = near 4 w := by
  induction n with
  | zero => exact ⟨⟨0, 0, 0, 0⟩, by simp [near, seq]⟩
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih
    rw [Nat.mul_succ, seq_add, hw, seq_two, near_mul]
    exact ⟨_, rfl⟩

private theorem seq_four (B : Int) :
    ∃ w, seq B 4 = near 8 w ∧ (w.r - w.s) % 4 = 2 := by
  rw [show 4 = 2 + 2 from rfl, seq_add, seq_two]
  let z : Q := ⟨4 * ((B + 1) * B), 2 * (2 * B + 1), 4 * B + 1, 4 * B + 3⟩
  refine ⟨dbl B 2 z, near_sq B 2 z, ?_⟩
  have e : (prod B z z).r - (prod B z z).s =
      2 * (z.c * (z.r - z.s) + z.d * (B * z.s - (B + 1) * z.r)) := by
    simp only [prod]
    grind
  have h : z.r - z.s = -2 := by simp only [z]; omega
  simp only [dbl]
  omega

private theorem odd_four (B : Int) (r : Nat) :
    ∃ w, seq B (4 * (2 * r + 1)) = near 8 w ∧ (w.r - w.s) % 4 = 2 := by
  obtain ⟨z, hz, _⟩ := seq_four B
  induction r with
  | zero => exact seq_four B
  | succ r ih =>
    obtain ⟨w, hw, hl⟩ := ih
    rw [show 4 * (2 * (r + 1) + 1) = 4 * (2 * r + 1) + (4 + 4) by omega, seq_add,
      seq_add B 4 4, hw, hz, near_mul, near_mul]
    refine ⟨_, rfl, ?_⟩
    simp only [sumProd]
    omega

/-- In a nonzero power of index `4n`, factor out `8` times the
two-part of `n` from the increment. Its last coordinates differ by
exactly two modulo four after the division. -/
private theorem mult_four (B : Int) (n : Nat) (hn : 0 < n) :
    ∃ (k : Int) (w : Q), 0 < k ∧ seq B (4 * n) = near (8 * k) w ∧ (w.r - w.s) % 4 = 2 := by
  obtain ⟨j, r, rfl⟩ := two_adic n hn
  clear hn
  induction j with
  | zero =>
    obtain ⟨w, hw, h⟩ := odd_four B r
    exact ⟨1, w, by decide, by simpa using hw, h⟩
  | succ j ih =>
    obtain ⟨k, w, hk, hw, h⟩ := ih
    let m := 4 * (2^j * (2 * r + 1))
    rw [show 4 * (2^(j + 1) * (2 * r + 1)) = m + m by unfold m; rw [Nat.pow_succ]; grind, seq_add]
    change seq B m = near (8 * k) w at hw
    rw [hw, show 8 * k = 2 * (4 * k) by omega, near_sq]
    refine ⟨2 * k, dbl B (4 * k) w, by omega, by rw [show 4 * (4 * k) = 8 * (2 * k) by omega], ?_⟩
    simp only [dbl, Int.mul_assoc]
    omega

/-- This expression vanishes on the vectors coming from square products. -/
def defect (z : Q) : Int := z.r * z.s - z.d * z.d

/-- The linear term of the defect at either neighbor of the identity
detects `r-s`. The quadratic term has an extra factor of four. -/
private theorem defect_step (B k ε : Int) (w : Q) (he : ε = 1 ∨ ε = -1) :
    defect (step B ε (near (8 * k) w)) =
      16 * k * (ε * (w.s - w.r) + 4 * (k * defect (step B ε w))) := by
  rcases he with rfl | rfl <;> simp only [defect, step, near] <;> grind

private theorem neighbor (B ε : Int) (he : ε = 1 ∨ ε = -1) (n : Nat) (hn : 0 < n) :
    defect (step B ε (seq B (4 * n))) ≠ 0 := by
  obtain ⟨k, w, hk, hw, h⟩ := mult_four B n hn
  rw [hw, defect_step B k ε w he]
  apply Int.mul_ne_zero (by omega)
  rcases he with rfl | rfl <;> omega

private theorem index_one (B : Int) (n : Nat) (hd : (seq B n).d % 4 = 2)
    (hz : defect (seq B n) = 0) : n = 1 := by
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · obtain ⟨w, hw⟩ := seq_even B (n / 2)
    rw [show 2 * (n / 2) = n by omega] at hw
    rw [hw] at hd
    simp only [near] at hd
    omega
  by_cases h : n = 1
  · exact h
  rcases (by omega : n = 4 * (n / 4) + 1 ∨ n + 1 = 4 * ((n + 1) / 4)) with h₁ | h₁
  · have e := neighbor B 1 (Or.inl rfl) (n / 4) (by omega)
    rw [h₁, seq] at hz
    contradiction
  · have e := neighbor B (-1) (Or.inr rfl) ((n + 1) / 4) (by omega)
    rw [← h₁, seq, inv_step] at e
    contradiction

/-- The positive odd coordinates `X,Y` in `(B+1)X² - BY² = 1` cannot
have square product unless `X = Y = 1`. -/
theorem odd_product (B X Y T : Int) (hB : 3 ≤ B) (hx : 0 < X) (hy : 0 < Y)
    (ox : X % 2 = 1) (oy : Y % 2 = 1) (ht : T * T = X * Y)
    (eq : (B + 1) * (X * X) - B * (Y * Y) = 1) : X = 1 ∧ Y = 1 := by
  obtain ⟨t, hp, h⟩ : ∃ t : Int, 0 ≤ t ∧ t * t = X * Y := by
    rcases Int.lt_or_le 0 T with h | h
    · exact ⟨T, by omega, ht⟩
    · exact ⟨-T, by omega, by rw [Int.neg_mul_neg, ht]⟩
  let z : Q := ⟨(B + 1) * (X * X) + B * (Y * Y), 2 * (X * Y), 2 * X * t, 2 * Y * t⟩
  have hu : unitEq B z := by
    simp only [unitEq, z]
    have sq := congrArg (fun a : Int => a * a) eq
    constructor
    · have e : 2 * X * t * (2 * Y * t) = 2 * (X * Y) * (2 * (X * Y)) := by grind
      rw [e]
      grind
    · rw [show 2 * X * t * (2 * X * t) = 4 * (X * X) * (X * Y) by grind,
          show 2 * Y * t * (2 * Y * t) = 4 * (Y * Y) * (X * Y) by grind]
      grind
  have xy := Int.mul_pos hx hy
  have hc : 0 ≤ z.c := Int.add_nonneg (Int.mul_nonneg (by omega) (nn X))
    (Int.mul_nonneg (by omega) (nn Y))
  have hd : 0 ≤ z.d := Int.mul_nonneg (by decide) (by omega)
  have hr : 0 ≤ z.r := Int.mul_nonneg (by omega) hp
  have hs : 0 ≤ z.s := Int.mul_nonneg (by omega) hp
  obtain ⟨n, hn⟩ := complete B hB _ z hu hc hd hr hs rfl
  have hn1 : n = 1 := by
    apply index_one B n
    · have := AutoMath.SquareRootsOfUnityOddM.odd_mul_odd X Y ox oy
      rw [hn]; simp only [z]; omega
    · rw [hn]; simp only [defect, z]; grind
  have d := congrArg Q.d hn
  rw [hn1] at d
  simp only [seq, step, z] at d
  have lx := Int.mul_le_mul_of_nonneg_left (show 1 ≤ Y by omega) (Int.le_of_lt hx)
  have ly := Int.mul_le_mul_of_nonneg_right (show 1 ≤ X by omega) (Int.le_of_lt hy)
  omega

end Quartic

/-! ### The odd product from the chains -/

/-- Pell identity relating a chain term and its companion. -/
theorem companion_norm (n : Nat) (x : Int) :
    V (n + 1) x * V (n + 1) x - (x * x - 4) * (G n x * G n x) = 4 := by
  have aux : V (n + 1) x = 2 * G (n + 1) x - x * G n x ∧
      V (n + 2) x = x * G (n + 1) x - 2 * G n x := by
    induction n with
    | zero => simp only [V, G]; constructor <;> grind
    | succ n ih =>
      obtain ⟨h₁, h₂⟩ := ih
      change V (n + 2) x = 2 * G (n + 2) x - x * G (n + 1) x ∧
        V (n + 1 + 2) x = x * G (n + 2) x - 2 * G (n + 1) x
      rw [G_step, V_step (n + 1) x, show n + 1 + 1 = n + 2 from rfl, h₁, h₂]
      constructor <;> grind
  have inv := (GV_invariant n x).1
  rw [aux.1, aux.2] at inv
  rw [aux.1]
  grind

/-- For `m = 4i+1 > 1`, the quotient forced to be square is a product
of odd integers solving the equation of `Quartic.odd_product`. -/
theorem not_square_one_mod_four (i : Nat) (hi : 0 < i) (t : Int) (ht : 2 ≤ t) (l : Int) :
    G (2 * (4 * i + 1)) (2 * t) + 1 ≠ l * l := by
  intro hl
  rw [show 4 * i + 1 = 2 * (2 * i) + 1 by omega] at hl
  obtain ⟨u, y, hu, hy⟩ := quotient_square (2 * i) (2 * t) (by omega) l hl
  obtain ⟨hg, _, _, X, hx, hx4⟩ := even_base_mod t i
  have hx0 : 0 < X := by
    have hp := (pos (2 * t) (by omega) (2 * i + 1)).2.1
    rw [hx] at hp
    exact Int.pos_of_mul_pos_right (by omega : 0 < 2 * t * X) (by omega)
  have hgt : ∀ j : Nat, 1 < G (j + 1) (2 * t) := by
    intro j
    induction j with
    | zero => change 1 < 2 * t; omega
    | succ j ih =>
      have := (pos (2 * t) (by omega) (j + 1)).1.2
      omega
  have hy1 : 1 < G (2 * i) (2 * t) := by
    rw [show 2 * i = 2 * i - 1 + 1 by omega]
    exact hgt _
  have hodd : G (2 * i) (2 * t) % 2 = 1 := by split at hg <;> omega
  have hp : y * y = X * G (2 * i) (2 * t) := by
    apply Int.eq_of_mul_eq_mul_left (by omega : 2 * t ≠ 0)
    rw [← hy, ← hu, (G_double (2 * i) (2 * t)).2, hx]
    grind
  have hn := companion_norm (2 * i) (2 * t)
  rw [hx] at hn
  have ht4 := Int.mul_le_mul ht ht (by omega) (by omega)
  have eq : ((t * t - 1) + 1) * (X * X) - (t * t - 1) * (G (2 * i) (2 * t) * G (2 * i) (2 * t)) = 1 := by grind
  have := (Quartic.odd_product (t * t - 1) X _ y (by omega) hx0 (by omega) (by omega) hodd hp eq).2
  omega

/-! ### All pairs `(2m, 2)` -/

/-- At every index `2m ≥ 4` and every base `k ≥ 3`, adding one does
not give a perfect square. -/
theorem index_add_one_not_square (m : Nat) (hm : 2 ≤ m) (k : Int) (hk : 3 ≤ k) (l : Int) :
    G (2 * m) k + 1 ≠ l * l := by
  by_cases easy : m % 2 = 0 ∨ k % 2 = 1
  · exact even_index_add_one_not_square m hm k hk easy l
  obtain ⟨t, rfl⟩ : ∃ t, k = 2 * t := ⟨k / 2, by omega⟩
  rcases (by omega : m % 4 = 1 ∨ m % 8 = 3 ∨ m % 8 = 7) with h | h | h
  · have := not_square_one_mod_four (m / 4) (by omega) t (by omega) l
    rwa [show 4 * (m / 4) + 1 = m by omega] at this
  · exact AutoMath.SquareRootsOfUnityOddM.not_square_even_valuation 0 (m / 8) m
      (by change m + 1 = 4 * (2 * (m / 8) + 1); omega) t (by omega) l
  · have := not_square_seven_mod_eight (m / 8) t (by omega) l
    rwa [show 8 * (m / 8) + 7 = m by omega] at this

/-- No even index above two meets the second term of any chain. -/
theorem chain_index_ne_index_two (m : Nat) (hm : 2 ≤ m) (k l : Int) (hk : 3 ≤ k) :
    G (2 * m) k ≠ G 2 l := by
  intro e
  apply index_add_one_not_square m hm k hk l
  rw [e]
  simp only [G]
  omega

end AutoMath.SquareRootsOfUnityEvenResidual
