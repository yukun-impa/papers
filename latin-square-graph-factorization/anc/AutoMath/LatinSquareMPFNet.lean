import Init
import AutoMath.LatinSquareMPFCount

/-! # Three-class nets (Init only)

A `Net3 N m` is a point set `Fin N` with three parallel classes of lines, class `k` given by
the map `P k : Fin N → Fin m` (a point lies on line `u` of class `k` iff `P k x = u`), such
that two lines of different classes meet in exactly one point. The Latin square graph of a
Latin square of order `m` is the collinearity graph of such a net with `N = m * m`.
This file proves the local counting facts for Latin square graphs. -/

namespace AutoMath.LatinSquareMPF
open AutoMath.QuadrangleMPF

structure Net3 (N m : Nat) where
  P : Fin 3 → Fin N → Fin m
  inj : ∀ (k k' : Fin 3) (x y : Fin N), k ≠ k' → P k x = P k y → P k' x = P k' y → x = y
  surj : ∀ (k k' : Fin 3) (u v : Fin m), k ≠ k' → ∃ x, P k x = u ∧ P k' x = v

theorem fin3_cases {k k1 k2 : Fin 3} (d1 : k ≠ k1) (d2 : k ≠ k2) (d12 : k1 ≠ k2) (j : Fin 3) :
    j = k ∨ j = k1 ∨ j = k2 := by
  have a := k.isLt; have b := k1.isLt; have c := k2.isLt; have d := j.isLt
  have e1 : k.val ≠ k1.val := fun e => d1 (Fin.ext e)
  have e2 : k.val ≠ k2.val := fun e => d2 (Fin.ext e)
  have e3 : k1.val ≠ k2.val := fun e => d12 (Fin.ext e)
  have : j.val = k.val ∨ j.val = k1.val ∨ j.val = k2.val := by omega
  rcases this with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

theorem others (k : Fin 3) : ∃ k1 k2 : Fin 3, k ≠ k1 ∧ k ≠ k2 ∧ k1 ≠ k2 := by
  have : ∀ k : Fin 3, ∃ k1 k2 : Fin 3, k ≠ k1 ∧ k ≠ k2 ∧ k1 ≠ k2 := by decide
  exact this k

namespace Net3
variable {N m : Nat} (S : Net3 N m)

/-- Collinearity graph: distinct points on a common line. -/
def adj (x y : Fin N) : Bool :=
  decide (x ≠ y) && (decide (S.P 0 x = S.P 0 y) || decide (S.P 1 x = S.P 1 y) ||
    decide (S.P 2 x = S.P 2 y))

theorem adj_iff {x y : Fin N} : S.adj x y = true ↔ x ≠ y ∧ ∃ k, S.P k x = S.P k y := by
  have f3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  constructor
  · intro h
    simp only [adj, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨h1, (h2 | h2) | h2⟩
    · exact ⟨h1, 0, h2⟩
    · exact ⟨h1, 1, h2⟩
    · exact ⟨h1, 2, h2⟩
  · rintro ⟨h1, k, h2⟩
    simp only [adj, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    rcases f3 k with rfl | rfl | rfl
    · exact ⟨h1, Or.inl (Or.inl h2)⟩
    · exact ⟨h1, Or.inl (Or.inr h2)⟩
    · exact ⟨h1, Or.inr h2⟩

theorem adj_of {x y : Fin N} (k : Fin 3) (h : x ≠ y) (hk : S.P k x = S.P k y) :
    S.adj x y = true := S.adj_iff.2 ⟨h, k, hk⟩

theorem simple : Simple S.adj := by
  constructor
  · intro x y
    cases h : S.adj x y
    · cases h' : S.adj y x
      · rfl
      · obtain ⟨a, k, b⟩ := S.adj_iff.1 h'
        rw [S.adj_of k (fun e => a e.symm) b.symm] at h; cases h
    · obtain ⟨a, k, b⟩ := S.adj_iff.1 h
      exact (S.adj_of k (fun e => a e.symm) b.symm).symm
  · intro x
    cases h : S.adj x x
    · rfl
    · exact absurd rfl (S.adj_iff.1 h).1

/-- A line has `m` points. -/
theorem line_cnt (k : Fin 3) (u : Fin m) : cnt (fun y => decide (S.P k y = u)) = m := by
  obtain ⟨k1, _, d1, _, _⟩ := others k
  rw [cnt_fiber (S.P k1)]
  have : ∀ v : Fin m, cnt (fun y => decide (S.P k y = u) && decide (S.P k1 y = v)) = 1 := by
    intro v
    obtain ⟨x, hx1, hx2⟩ := S.surj k k1 u v d1
    exact cnt_unique (c := x) (by simp [hx1, hx2]) (fun y hy => by
      simp at hy; exact S.inj k k1 y x d1 (hy.1.trans hx1.symm) (hy.2.trans hx2.symm))
  rw [fsum_congr this, fsum_const, Nat.mul_one]

theorem line_ne_cnt (k : Fin 3) (x : Fin N) :
    cnt (fun y => decide (S.P k y = S.P k x) && !decide (y = x)) = m - 1 := by
  have := cnt_remove_mem (p := fun y => decide (S.P k y = S.P k x)) (c := x) (by simp)
  rw [S.line_cnt] at this
  omega

/-- Every point has degree `3(m-1)`. -/
theorem deg (x : Fin N) : cnt (S.adj x) = 3 * (m - 1) := by
  let A : Fin 3 → Fin N → Bool := fun i y => decide (S.P i y = S.P i x) && !decide (y = x)
  have e : ∀ y, S.adj x y = ((A 0 y || A 1 y) || A 2 y) := by
    intro y
    by_cases hy : y = x
    · subst hy; simp [adj, A]
    · have hy' : x ≠ y := fun e => hy e.symm
      simp only [adj, A, hy, hy', decide_false, decide_true, Bool.not_false, Bool.and_true,
        Bool.true_and, ne_eq, not_false_eq_true]
      simp only [eq_comm]
  rw [cnt_congr e]
  have d01 : ∀ y, A 0 y = true → A 1 y = false := by
    intro y h; simp only [A, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    cases h1 : A 1 y
    · rfl
    · simp only [A, Bool.and_eq_true, decide_eq_true_eq] at h1
      exact absurd (S.inj 0 1 y x (by decide) h.1 h1.1) (by simpa using h.2)
  have d2 : ∀ y, (A 0 y || A 1 y) = true → A 2 y = false := by
    intro y h
    cases h2 : A 2 y
    · rfl
    · simp only [A, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h2
      simp only [A, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with h | h
      · exact absurd (S.inj 0 2 y x (by decide) h.1 h2.1) (by simpa using h2.2)
      · exact absurd (S.inj 1 2 y x (by decide) h.1 h2.1) (by simpa using h2.2)
  rw [cnt_or_eq _ _ d2, cnt_or_eq _ _ d01]
  have l : ∀ i, cnt (A i) = m - 1 := fun i => S.line_ne_cnt i x
  rw [l, l, l]; omega

/-- A point off a line has at most two neighbours on it. -/
theorem off_line_nbrs (k : Fin 3) (u : Fin m) {z : Fin N} (hz : S.P k z ≠ u) :
    cnt (fun y => decide (S.P k y = u) && S.adj z y) ≤ 2 := by
  obtain ⟨k1, k2, d1, d2, d12⟩ := others k
  refine cnt_le_two (q := fun y => decide (S.P k y = u) && decide (S.P k1 y = S.P k1 z))
    (r := fun y => decide (S.P k y = u) && decide (S.P k2 y = S.P k2 z)) ?_ ?_ ?_
  · intro i j hi hj; simp at hi hj
    exact S.inj k k1 i j d1 (hi.1.trans hj.1.symm) (hi.2.trans hj.2.symm)
  · intro i j hi hj; simp at hi hj
    exact S.inj k k2 i j d2 (hi.1.trans hj.1.symm) (hi.2.trans hj.2.symm)
  · intro y hy
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hy
    obtain ⟨hyu, hadj⟩ := hy
    obtain ⟨_, j, hj⟩ := S.adj_iff.1 hadj
    rcases fin3_cases d1 d2 d12 j with rfl | rfl | rfl
    · exact absurd (hj.trans hyu) hz
    · left; simp [hyu, hj]
    · right; simp [hyu, hj]

/-- Two distinct nonadjacent points have at most six common neighbours. -/
theorem nonadj_cn {x y : Fin N} (hne : x ≠ y) (hxy : S.adj x y = false) :
    cnt (fun z => S.adj x z && S.adj y z) ≤ 6 := by
  let C : Fin 3 → Fin N → Bool := fun i z => decide (S.P i z = S.P i x) && S.adj y z
  have hC : ∀ i, cnt (C i) ≤ 2 := by
    intro i
    refine S.off_line_nbrs i (S.P i x) (z := y) (fun e => ?_)
    rw [S.adj_of i hne e.symm] at hxy; cases hxy
  have sub : cnt (fun z => S.adj x z && S.adj y z) ≤ cnt (fun z => (C 0 z || C 1 z) || C 2 z) := by
    refine cnt_le (fun z hz => ?_)
    simp only [Bool.and_eq_true] at hz
    obtain ⟨_, j, hj⟩ := S.adj_iff.1 hz.1
    have f3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
    rcases f3 j with rfl | rfl | rfl <;> simp [C, hz.2, hj]
  have := cnt_or_le (fun z => C 0 z || C 1 z) (C 2)
  have := cnt_or_le (C 0) (C 1)
  have := hC 0; have := hC 1; have := hC 2
  omega

/-- Two adjacent points on line class `k` have at most two common neighbours off their line. -/
theorem adj_cn_off {v v' : Fin N} (k : Fin 3) (hne : v ≠ v') (hk : S.P k v = S.P k v') :
    cnt (fun z => (S.adj v z && S.adj v' z) && !decide (S.P k z = S.P k v)) ≤ 2 := by
  obtain ⟨k1, k2, d1, d2, d12⟩ := others k
  refine cnt_le_two (q := fun z => decide (S.P k1 z = S.P k1 v) && decide (S.P k2 z = S.P k2 v'))
    (r := fun z => decide (S.P k2 z = S.P k2 v) && decide (S.P k1 z = S.P k1 v')) ?_ ?_ ?_
  · intro i j hi hj; simp at hi hj
    exact S.inj k1 k2 i j d12 (hi.1.trans hj.1.symm) (hi.2.trans hj.2.symm)
  · intro i j hi hj; simp at hi hj
    exact S.inj k2 k1 i j (Ne.symm d12) (hi.1.trans hj.1.symm) (hi.2.trans hj.2.symm)
  · intro z hz
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hz
    obtain ⟨⟨h1, h2⟩, hoff⟩ := hz
    obtain ⟨_, j1, e1⟩ := S.adj_iff.1 h1
    obtain ⟨_, j2, e2⟩ := S.adj_iff.1 h2
    rcases fin3_cases d1 d2 d12 j1 with rfl | rfl | rfl <;>
      rcases fin3_cases d1 d2 d12 j2 with rfl | rfl | rfl
    all_goals first
      | exact absurd e1.symm hoff
      | exact absurd (e2.symm.trans hk.symm) hoff
      | exact absurd (S.inj _ _ v v' (by assumption) hk (e1.trans e2.symm)) hne
      | exact absurd (S.inj _ _ v v' (Ne.symm (by assumption)) hk (e1.trans e2.symm)) hne
      | (refine Or.inl ?_; simp [e1, e2]; done)
      | (refine Or.inr ?_; simp [e1, e2]; done)

/-- A collinear triple of distinct points has at least `m - 3` common neighbours. -/
theorem col_cn {x y z : Fin N} (k : Fin 3) (_hxy : x ≠ y) (_hxz : x ≠ z) (_hyz : y ≠ z)
    (hy : S.P k y = S.P k x) (hz : S.P k z = S.P k x) :
    m ≤ cnt (fun w => (S.adj x w && S.adj y w) && S.adj z w) + 3 := by
  let L0 : Fin N → Bool := fun w => decide (S.P k w = S.P k x)
  let L1 : Fin N → Bool := fun w => L0 w && !decide (w = x)
  let L2 : Fin N → Bool := fun w => L1 w && !decide (w = y)
  let L3 : Fin N → Bool := fun w => L2 w && !decide (w = z)
  have c0 : cnt L0 = m := S.line_cnt k _
  have c1 : cnt L0 ≤ cnt L1 + 1 := cnt_remove L0 x
  have c2 : cnt L1 ≤ cnt L2 + 1 := cnt_remove L1 y
  have c3 : cnt L2 ≤ cnt L3 + 1 := cnt_remove L2 z
  have sub : cnt L3 ≤ cnt (fun w => (S.adj x w && S.adj y w) && S.adj z w) := by
    refine cnt_le (fun w hw => ?_)
    simp only [L3, L2, L1, L0, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not] at hw
    obtain ⟨⟨⟨hw0, hwx⟩, hwy⟩, hwz⟩ := hw
    simp only [Bool.and_eq_true]
    exact ⟨⟨S.adj_of k (fun e => hwx e.symm) hw0.symm,
      S.adj_of k (fun e => hwy e.symm) (hy.trans hw0.symm)⟩,
      S.adj_of k (fun e => hwz e.symm) (hz.trans hw0.symm)⟩
  omega

/-- A triangle that is not collinear has at most one common neighbour. -/
theorem noncol_cn {x y z : Fin N} (hxy : S.adj x y = true) (hyz : S.adj y z = true)
    (hxz : S.adj x z = true) (hnc : ∀ k, S.P k x = S.P k y → S.P k y = S.P k z → False) :
    cnt (fun w => (S.adj x w && S.adj y w) && S.adj z w) ≤ 1 := by
  obtain ⟨nxy, k, hk⟩ := S.adj_iff.1 hxy
  obtain ⟨nxz, k1, hk1⟩ := S.adj_iff.1 hxz
  obtain ⟨nyz, k2, hk2⟩ := S.adj_iff.1 hyz
  have d1 : k ≠ k1 := fun e => by subst e; exact hnc k hk (hk.symm.trans hk1)
  have d2 : k ≠ k2 := fun e => by subst e; exact hnc k hk hk2
  have d12 : k1 ≠ k2 := fun e => by
    subst e; exact nxy (S.inj k k1 x y d1 hk (hk1.trans hk2.symm))
  have key : ∀ w, ((S.adj x w && S.adj y w) && S.adj z w) = true →
      S.P k2 w = S.P k2 x ∧ S.P k1 w = S.P k1 y := by
    intro w hw
    simp only [Bool.and_eq_true] at hw
    obtain ⟨⟨a1, a2⟩, a3⟩ := hw
    obtain ⟨nw1, j1, e1⟩ := S.adj_iff.1 a1
    obtain ⟨nw2, j2, e2⟩ := S.adj_iff.1 a2
    obtain ⟨nw3, j3, e3⟩ := S.adj_iff.1 a3
    have inj := S.inj
    rcases fin3_cases d1 d2 d12 j1 with rfl | rfl | rfl <;>
      rcases fin3_cases d1 d2 d12 j2 with rfl | rfl | rfl <;>
      rcases fin3_cases d1 d2 d12 j3 with rfl | rfl | rfl
    all_goals first
      | exact ⟨e1.symm, e2.symm⟩
      | (exfalso; grind)
  apply cnt_le_one
  intro w w' hw hw'
  obtain ⟨a1, a2⟩ := key w hw
  obtain ⟨b1, b2⟩ := key w' hw'
  exact S.inj k2 k1 w w' (Ne.symm d12) (a1.trans b1.symm) (a2.trans b2.symm)

/-- Two distinct nonadjacent points have a common neighbour. -/
theorem nonadj_common {x y : Fin N} (hne : x ≠ y) (hxy : S.adj x y = false) :
    ∃ z, S.adj x z = true ∧ S.adj y z = true := by
  obtain ⟨z, h0, h1⟩ := S.surj 0 1 (S.P 0 x) (S.P 1 y) (by decide)
  have n1 : ∀ k, S.P k x = S.P k y → False := fun k e => by
    rw [S.adj_of k hne e] at hxy; cases hxy
  refine ⟨z, S.adj_of 0 (fun e => ?_) h0.symm, S.adj_of 1 (fun e => ?_) h1.symm⟩
  · subst e; exact n1 1 h1
  · subst e; exact n1 0 h0.symm

end Net3
end AutoMath.LatinSquareMPF
