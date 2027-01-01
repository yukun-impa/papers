import AutoMath.Statements.GyarmatiRuzsaSigns

/-!
# Reducing avoidance through 2368 to unscaled progressions

The integer classification allows arbitrary parameter signs and either order of
the legs. Keep every pair in the resulting bounds, even if its parameters have
the same parity or share a factor. Multiplicativity is needed only to descend
from the scaled roots to the unscaled ones.
-/

namespace AutoMath.GyarmatiRuzsaSigns

/-- The outer roots have the same parity, so their half-sum and half-difference
are integral legs of a Pythagorean triple. -/
private theorem halfLegs {x z y : ℕ} (hxy : x < y)
    (he : x ^ 2 + y ^ 2 = 2 * z ^ 2) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ x = Nat.dist a b ∧ y = a + b ∧
      PythagoreanTriple a b z := by
  have parity : Even (x ^ 2 + y ^ 2) := ⟨z ^ 2, by rw [he, two_mul]⟩
  rw [Nat.even_add, Nat.even_pow' (by decide), Nat.even_pow' (by decide),
    Nat.even_iff, Nat.even_iff] at parity
  let a := (y + x) / 2
  let b := (y - x) / 2
  have ha : a = x + b := by omega
  have hy : y = a + b := by omega
  refine ⟨a, b, by omega, by omega, by unfold Nat.dist; omega, hy, ?_⟩
  rw [hy, ha] at he
  rw [ha]
  unfold PythagoreanTriple
  exact_mod_cast (show (x + b) * (x + b) + b * b = z * z by linarith only [he])

/-- Sorting magnitudes removes the signs without prescribing which leg is larger. -/
private theorem magnitudes (p q : ℤ) :
    let m := max p.natAbs q.natAbs
    let n := min p.natAbs q.natAbs
    (p ^ 2 - q ^ 2).natAbs = m ^ 2 - n ^ 2 ∧
    (2 * p * q).natAbs = 2 * m * n ∧
    (p ^ 2 + q ^ 2).natAbs = m ^ 2 + n ^ 2 := by
  have diff (r s : ℤ) (h : s.natAbs ≤ r.natAbs) :
      (r ^ 2 - s ^ 2).natAbs = r.natAbs ^ 2 - s.natAbs ^ 2 := by
    have hsq : s ^ 2 ≤ r ^ 2 := by
      rw [← Int.natAbs_sq s, ← Int.natAbs_sq r]
      exact_mod_cast Nat.pow_le_pow_left h 2
    rw [Int.natAbs_sub_of_nonneg_of_le (sq_nonneg s) hsq, Int.natAbs_pow, Int.natAbs_pow]
  dsimp only
  rw [Int.natAbs_add_of_nonneg (sq_nonneg p) (sq_nonneg q), Int.natAbs_pow, Int.natAbs_pow,
    Int.natAbs_mul, Int.natAbs_mul, show (2 : ℤ).natAbs = 2 from rfl]
  rcases le_total q.natAbs p.natAbs with h | h
  · rw [max_eq_left h, min_eq_right h]
    exact ⟨diff p q h, rfl, rfl⟩
  · rw [max_eq_right h, min_eq_left h, ← neg_sub (q ^ 2) (p ^ 2), Int.natAbs_neg]
    exact ⟨diff q p h, mul_right_comm .., add_comm ..⟩

/-- Every progression is a positive multiple of one parameter triple. Neither
primitivity nor any sign or order conditions on the integer parameters enter. -/
theorem scaledParameters {x z y : ℕ} (hxy : x < y)
    (he : x ^ 2 + y ^ 2 = 2 * z ^ 2) :
    ∃ d m n : ℕ, 0 < d ∧ 0 < n ∧ n < m ∧
      x = d * Nat.dist (m ^ 2 - n ^ 2) (2 * m * n) ∧
      z = d * (m ^ 2 + n ^ 2) ∧
      y = d * (m ^ 2 - n ^ 2 + 2 * m * n) := by
  obtain ⟨a, b, ha, hb, hx, hy, ht⟩ := halfLegs hxy he
  obtain ⟨k, p, q, legs, hyp⟩ := PythagoreanTriple.classification.mp ht
  let d := k.natAbs
  let m := max p.natAbs q.natAbs
  let n := min p.natAbs q.natAbs
  let u := m ^ 2 - n ^ 2
  let v := 2 * m * n
  obtain ⟨hu, hv, hw⟩ := magnitudes p q
  have scale {c : ℕ} {w : ℤ} (hc : (c : ℤ) = k * w) : c = d * w.natAbs := by
    rw [← Int.natAbs_natCast c, hc, Int.natAbs_mul]
  have hz : z = d * (m ^ 2 + n ^ 2) := by
    rw [← hw]
    rcases hyp with h | h
    · exact scale h
    · rw [← Int.natAbs_natCast z, h, Int.natAbs_mul, Int.natAbs_neg]
  have order : (a = d * u ∧ b = d * v) ∨ (a = d * v ∧ b = d * u) := by
    unfold u v
    rw [← hu, ← hv]
    exact legs.imp (fun h => ⟨scale h.1, scale h.2⟩) (fun h => ⟨scale h.1, scale h.2⟩)
  have sorted : 0 < d * u ∧ 0 < d * v ∧
      Nat.dist a b = Nat.dist (d * u) (d * v) ∧ a + b = d * u + d * v := by
    rcases order with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ha, hb, rfl, rfl⟩
    · exact ⟨hb, ha, Nat.dist_comm .., add_comm ..⟩
  obtain ⟨hdu, hdv, hdist, hsum⟩ := sorted
  have hd := Nat.pos_of_mul_pos_right hdu
  have hn : 0 < n := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left hdv)
  have hnm : n < m := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    (Nat.lt_of_sub_pos (Nat.pos_of_mul_pos_left hdu))
  rw [hdist, Nat.dist_mul_left] at hx
  rw [hsum, ← mul_add] at hy
  exact ⟨d, m, n, hd, hn, hnm, hx, hz, hy⟩

/-- The sign law in the frozen statement. -/
abbrev SignLaw (f : ℕ → Bool) : Prop :=
  f 1 = false ∧ ∀ a b : ℕ, 0 < a → 0 < b → f (a * b) = Bool.xor (f a) (f b)

abbrev HitAt (f : ℕ → Bool) (N x z y : ℕ) : Prop :=
  1 ≤ x ∧ x < z ∧ z < y ∧ y ≤ N ∧
    x ^ 2 + y ^ 2 = 2 * z ^ 2 ∧ f x = f z ∧ f z = f y

/-- The hit predicate in the frozen statement. -/
abbrev Hit (f : ℕ → Bool) (N : ℕ) : Prop :=
  ∃ x z y : ℕ, HitAt f N x z y

private theorem dropScale {f : ℕ → Bool} (hf : SignLaw f) {d N x z y : ℕ}
    (hd : 0 < d) (h : HitAt f N (d * x) (d * z) (d * y)) : HitAt f N x z y := by
  obtain ⟨hx, hxz, hzy, hy, he, hfxz, hfzy⟩ := h
  have px : 0 < x := Nat.pos_of_mul_pos_left hx
  have xz := Nat.lt_of_mul_lt_mul_left hxz
  have zy := Nat.lt_of_mul_lt_mul_left hzy
  have pz := px.trans xz
  have py := pz.trans zy
  rw [mul_pow, mul_pow, ← mul_add, mul_pow, mul_left_comm 2] at he
  rw [hf.2 d x hd px, hf.2 d z hd pz, Bool.xor_right_inj] at hfxz
  rw [hf.2 d z hd pz, hf.2 d y hd py, Bool.xor_right_inj] at hfzy
  exact ⟨px, xz, zy, (Nat.le_mul_of_pos_left y hd).trans hy,
    Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hd) he, hfxz, hfzy⟩

/-- A hit descends to an unscaled hit with bounded parameters. -/
theorem hitParameters {f : ℕ → Bool} (hf : SignLaw f) (hit : Hit f 2368) :
    ∃ m n : ℕ, 0 < n ∧ n < m ∧ m ≤ 48 ∧
      let u := m ^ 2 - n ^ 2
      let v := 2 * m * n
      HitAt f 2368 (Nat.dist u v) (m ^ 2 + n ^ 2) (u + v) := by
  obtain ⟨x, z, y, h⟩ := hit
  obtain ⟨d, m, n, hd, hn, hnm, rfl, rfl, rfl⟩ :=
    scaledParameters (h.2.1.trans h.2.2.1) h.2.2.2.2.1
  have small := dropScale hf hd h
  have hz : m ^ 2 + n ^ 2 < 2368 := small.2.2.1.trans_le small.2.2.2.1
  have hs : m ^ 2 < 49 ^ 2 := (Nat.le_add_right _ _).trans_lt (hz.trans (by decide))
  have hm : m < 49 := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hs
  exact ⟨m, n, hn, hnm, Nat.le_of_lt_succ hm, small⟩

/-- For a fixed m, keep precisely the positive n below m with largest root ≤ 2368. -/
def rowParams (m : ℕ) : List ℕ :=
  (List.range' 1 (m - 1)).filter fun n => decide (m ^ 2 - n ^ 2 + 2 * m * n ≤ 2368)

def rowIndices : List ℕ := List.range' 2 47

theorem pairCount : (rowIndices.map fun m => (rowParams m).length).sum = 696 := by
  decide +kernel

/-- A separate Boolean check per m, for splitting the concrete computation. -/
def checkRow (f : ℕ → Bool) (m : ℕ) : Bool :=
  (rowParams m).all fun n =>
    let u := m ^ 2 - n ^ 2
    let v := 2 * m * n
    let w := m ^ 2 + n ^ 2
    !(f (Nat.dist u v) == f w && f w == f (u + v))

def lowerTest (f : ℕ → Bool) : Bool := rowIndices.all (checkRow f)

theorem lowerTest_iff (f : ℕ → Bool) :
    lowerTest f = true ↔ ∀ m : ℕ, 2 ≤ m → m ≤ 48 → checkRow f m = true := by
  simp only [lowerTest, rowIndices, List.all_eq_true, List.mem_range'_1, and_imp]
  exact forall_congr' fun m => imp_congr_right fun _ => imp_congr_left (by omega)

/-- Success rules out the hit predicate used in the second conjunct. -/
theorem noHit_of_test {f : ℕ → Bool} (hf : SignLaw f) (ok : lowerTest f = true) :
    ¬ Hit f 2368 := by
  intro hit
  obtain ⟨m, n, hn, hnm, hm, -, -, -, hy, -, hxz, hzy⟩ := hitParameters hf hit
  have mem : n ∈ rowParams m := by
    simp only [rowParams, List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
    exact ⟨⟨hn, by omega⟩, hy⟩
  have row := (lowerTest_iff f).mp ok m (by omega) hm
  have test := List.all_eq_true.mp row n mem
  simp [hxz, hzy] at test

/-- Check once, independently of the colouring, that every tested triple is
genuine. In particular the test never depends on the value at zero. -/
private theorem rowsValid : ∀ m ∈ rowIndices, ∀ n ∈ rowParams m,
    let u := m ^ 2 - n ^ 2
    let v := 2 * m * n
    let x := Nat.dist u v
    let z := m ^ 2 + n ^ 2
    let y := u + v
    1 ≤ x ∧ x < z ∧ z < y ∧ y ≤ 2368 ∧ x ^ 2 + y ^ 2 = 2 * z ^ 2 := by
  decide +kernel

/-- Conversely, a failed test gives a hit even without the sign law. -/
theorem test_of_noHit {f : ℕ → Bool} (avoid : ¬ Hit f 2368) : lowerTest f = true := by
  refine List.all_eq_true.mpr fun m hm => List.all_eq_true.mpr fun n hn => ?_
  obtain ⟨hx, hxz, hzy, hy, he⟩ := rowsValid m hm n hn
  apply Decidable.byContradiction
  intro bad
  simp at bad
  exact avoid ⟨_, _, _, hx, hxz, hzy, hy, he, bad⟩

end AutoMath.GyarmatiRuzsaSigns
