import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Find
import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Set
import Mathlib.Tactic.SplitIfs

/-! The line `S(3;4,7,u) = 20 u - 1` for every `u ≥ 7` (Ahmed–Schaal
Conjecture 2.1 on the `(4,7,u)` line). NOT A RESULT until `LineStatement` itself
is Lean-checked on main: this module only reduces it to five finite inputs.

Color 0 avoids `x₁ + x₂ + x₃ = x₄`, color 1 avoids `x₁ + ⋯ + x₆ = x₇`, and
color 2 (green) avoids `x₁ + ⋯ + x_{u-1} = x_u`; summands may repeat. With
`M = u - 1` the board is `[1, 20 M + 19] = [1, 20 u - 1]`. Conventions are
exactly those of `AutoMath.Schur46U` with `(3, 5, M)` summands replaced by
`(3, 6, M)`.

This module proves, unconditionally:
* `lower_bound`: an explicit coloring of `[1, 20 M + 18]` avoids all three
  equations for every `M ≥ 6` (Lemma B, `search/lower_t.py 7 u`);
* `exact_of_upper`: the upper bound on every board gives `LineStatement`;
* `green_le_twenty`: Lemma A (`S(2;4,7) = 20`), from eleven equations on the
  eight integers `1, 2, 3, 4, 6, 9, 18, 20`;
* `upper_of_cases` / `line_of_cases`: the case reduction. The remaining
  finite inputs are the named propositions `SmallCases`, `WindowCases`,
  `BridgeCases`, `SymbolicOneCases` and `SymbolicLowCases` (ranges from
  `research/notes/1d8b11fd0b6a.md` section 2). -/

namespace AutoMath.Schur47U

abbrev Coloring := ℕ → Fin 3

/-- `total` is a sum of `k` positive summands of color `color`, repetitions allowed. -/
def SumOf (f : Coloring) (color : Fin 3) (k total : ℕ) : Prop :=
  ∃ xs : List ℕ, xs.length = k ∧ xs.sum = total ∧ ∀ x ∈ xs, 0 < x ∧ f x = color

/-- Number of summands of each color: 3 for color 0, 6 for color 1, and `M`
for green. -/
def summands (M : ℕ) (c : Fin 3) : ℕ := if c = 2 then M else if c = 1 then 6 else 3

def HasSolution (M N : ℕ) (f : Coloring) : Prop :=
  ∃ c t, 0 < t ∧ t ≤ N ∧ f t = c ∧ SumOf f c (summands M c) t

def Forces (M N : ℕ) : Prop := ∀ f, HasSolution M N f

def Board (M : ℕ) : ℕ := 20 * M + 19

def LeastGreen (f : Coloring) (a : ℕ) : Prop :=
  0 < a ∧ f a = 2 ∧ ∀ i, 0 < i → i < a → f i ≠ 2

/-- The quantified exact-value statement, with u counting all equation variables. -/
def LineStatement : Prop :=
  ∀ u : ℕ, 7 ≤ u → IsLeast {n : ℕ | Forces (u - 1) n} (20 * u - 1)

/-! ### Lower bound (Lemma B) -/

/-- Color 0 is `{1,2,18,19} ∪ {20M, 20M+1, 20M+17, 20M+18}`, color 1 is
`[3,17] ∪ [20M+2, 20M+16]`, and green is `[20, 20M-1]`. -/
def lowerColor (M n : ℕ) : Fin 3 :=
  if n ≤ 2 then 0 else if n ≤ 17 then 1 else if n ≤ 19 then 0
  else if n < 20 * M then 2 else if n ≤ 20 * M + 1 then 0
  else if n ≤ 20 * M + 16 then 1 else 0

theorem lower_zero {M n : ℕ} (h : lowerColor M n = 0) :
    n ≤ 2 ∨ (18 ≤ n ∧ n ≤ 19) ∨ (20 * M ≤ n ∧ n ≤ 20 * M + 1) ∨ 20 * M + 17 ≤ n := by
  unfold lowerColor at h
  split_ifs at h <;> first | omega | exact absurd h (by decide)

theorem lower_one {M n : ℕ} (h : lowerColor M n = 1) :
    (3 ≤ n ∧ n ≤ 17) ∨ (20 * M + 2 ≤ n ∧ n ≤ 20 * M + 16) := by
  unfold lowerColor at h
  split_ifs at h <;> first | omega | exact absurd h (by decide)

theorem lower_two {M n : ℕ} (h : lowerColor M n = 2) : 20 ≤ n ∧ n < 20 * M := by
  unfold lowerColor at h
  split_ifs at h <;> first | omega | exact absurd h (by decide)

private theorem length_mul_le_sum (xs : List ℕ) (b : ℕ)
    (h : ∀ x ∈ xs, b ≤ x) : xs.length * b ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.length_cons, List.sum_cons, Nat.succ_mul]
    omega

private theorem list_three {xs : List ℕ} (h : xs.length = 3) : ∃ x y z, xs = [x, y, z] := by
  rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, xs⟩⟩⟩⟩
  · simp only [List.length_nil] at h <;> omega
  · simp only [List.length_cons, List.length_nil] at h <;> omega
  · simp only [List.length_cons, List.length_nil] at h <;> omega
  · exact ⟨x, y, z, rfl⟩
  · simp only [List.length_cons] at h <;> omega

private theorem list_six {xs : List ℕ} (h : xs.length = 6) :
    ∃ a b c d e g, xs = [a, b, c, d, e, g] := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨g, _ | ⟨k, xs⟩⟩⟩⟩⟩⟩⟩
  · simp only [List.length_nil] at h <;> omega
  · simp only [List.length_cons, List.length_nil] at h <;> omega
  · simp only [List.length_cons, List.length_nil] at h <;> omega
  · simp only [List.length_cons, List.length_nil] at h <;> omega
  · simp only [List.length_cons, List.length_nil] at h <;> omega
  · simp only [List.length_cons, List.length_nil] at h <;> omega
  · exact ⟨a, b, c, d, e, g, rfl⟩
  · simp only [List.length_cons] at h <;> omega

private theorem fin3_cases : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide

theorem summands_zero (M : ℕ) : summands M 0 = 3 := by first | rfl | simp [summands]
theorem summands_one (M : ℕ) : summands M 1 = 6 := by first | rfl | simp [summands]
theorem summands_two (M : ℕ) : summands M 2 = M := by first | rfl | simp [summands]

/-- The explicit coloring avoids all three equations on `[1, 20 M + 18]`. -/
theorem lower_bound {M N : ℕ} (hM : 6 ≤ M) (hN : N < Board M) : ¬ Forces M N := by
  intro h
  obtain ⟨c, t, tpos, ht, ct, xs, len, total, mono⟩ := h (lowerColor M)
  unfold Board at hN
  rcases fin3_cases c with rfl | rfl | rfl
  · -- color 0: three summands
    obtain ⟨x, y, z, rfl⟩ := list_three (len.trans (summands_zero M))
    have px := mono x (by simp)
    have py := mono y (by simp)
    have pz := mono z (by simp)
    simp only [List.sum_cons, List.sum_nil] at total
    have ax := lower_zero px.2
    have ay := lower_zero py.2
    have az := lower_zero pz.2
    have at' := lower_zero ct
    have := px.1
    have := py.1
    have := pz.1
    omega
  · -- color 1: six summands
    obtain ⟨x1, x2, x3, x4, x5, x6, rfl⟩ := list_six (len.trans (summands_one M))
    have p1 := mono x1 (by simp)
    have p2 := mono x2 (by simp)
    have p3 := mono x3 (by simp)
    have p4 := mono x4 (by simp)
    have p5 := mono x5 (by simp)
    have p6 := mono x6 (by simp)
    simp only [List.sum_cons, List.sum_nil] at total
    have a1 := lower_one p1.2
    have a2 := lower_one p2.2
    have a3 := lower_one p3.2
    have a4 := lower_one p4.2
    have a5 := lower_one p5.2
    have a6 := lower_one p6.2
    have at' := lower_one ct
    -- six summands are at least 18 > 17, so the target is in the top block;
    -- then no summand is in the top block, and six bottom summands are at most 102.
    have big : 20 * M + 2 ≤ t := by omega
    have b1 : x1 ≤ 17 := by omega
    have b2 : x2 ≤ 17 := by omega
    have b3 : x3 ≤ 17 := by omega
    have b4 : x4 ≤ 17 := by omega
    have b5 : x5 ≤ 17 := by omega
    have b6 : x6 ≤ 17 := by omega
    omega
  · -- green: M summands, each at least 20, target below 20 M
    have upper := (lower_two ct).2
    have lower := length_mul_le_sum xs 20 (fun x hx => (lower_two (mono x hx).2).1)
    rw [len.trans (summands_two M), total] at lower
    omega

/-- The exact value follows from the upper bound and the uniform construction. -/
theorem exact_of_upper (upper : ∀ M, 6 ≤ M → Forces M (Board M)) : LineStatement := by
  intro u hu
  have hM : 6 ≤ u - 1 := by omega
  have board_eq : Board (u - 1) = 20 * u - 1 := by unfold Board; omega
  rw [← board_eq]
  refine ⟨upper _ hM, ?_⟩
  intro N force
  by_contra! small
  exact lower_bound hM small force

/-! ### Lemma A: `S(2;4,7) = 20` -/

theorem short_solution {M N : ℕ} {f : Coloring} {xs : List ℕ} {c : Fin 3} {t : ℕ}
    (len : xs.length = summands M c) (total : xs.sum = t) (tpos : 0 < t) (ht : t ≤ N)
    (mono : ∀ x ∈ xs, 0 < x ∧ f x = c) (ct : f t = c) : HasSolution M N f :=
  ⟨c, t, tpos, ht, ct, xs, len, total, mono⟩

/-- The eleven equations on `1, 2, 3, 4, 6, 9, 18, 20` have no 2-coloring
(`b = true` is color 1) avoiding them. -/
private theorem two_color_cases : ∀ b1 b2 b3 b4 b6 b9 b18 b20 : Bool,
    (b1 = false ∧ b3 = false) ∨ (b1 = false ∧ b2 = false ∧ b4 = false) ∨
      (b1 = false ∧ b18 = false ∧ b20 = false) ∨ (b2 = false ∧ b6 = false) ∨
      (b3 = false ∧ b9 = false) ∨ (b6 = false ∧ b18 = false) ∨
      (b1 = true ∧ b6 = true) ∨ (b1 = true ∧ b2 = true ∧ b9 = true ∧ b18 = true) ∨
      (b2 = true ∧ b3 = true ∧ b6 = true ∧ b20 = true) ∨ (b3 = true ∧ b18 = true) ∨
      (b3 = true ∧ b4 = true ∧ b20 = true) := by
  intro b1 b2 b3 b4 b6 b9 b18 b20
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b6 <;> cases b9 <;>
    cases b18 <;> cases b20 <;> simp

/-- The two short colors cannot avoid their equations on `[1, 20]`, so an
avoiding coloring of a board containing `[1, 20]` has a green integer there. -/
theorem green_le_twenty {M N : ℕ} (hN : 20 ≤ N) {f : Coloring}
    (avoids : ¬ HasSolution M N f) : ∃ g, 0 < g ∧ g ≤ 20 ∧ f g = 2 := by
  by_contra none
  have two : ∀ i, 0 < i → i ≤ 20 → f i = 0 ∨ f i = 1 := by
    intro i hi hle
    have ne : f i ≠ 2 := fun e => none ⟨i, hi, hle, e⟩
    revert ne; generalize f i = c; fin_cases c <;> simp
  have zero : ∀ i, 0 < i → i ≤ 20 → decide (f i = 1) = false → f i = 0 := by
    intro i hi hle h
    rcases two i hi hle with e | e <;> simp_all
  have one : ∀ i, decide (f i = 1) = true → f i = 1 := by intro i h; simpa using h
  have s3 : ∀ x y z, 0 < x → 0 < y → 0 < z → x + y + z ≤ 20 →
      f x = 0 → f y = 0 → f z = 0 → f (x + y + z) = 0 → False := by
    intro x y z hx hy hz hs cx cy cz ct
    refine avoids (short_solution (xs := [x, y, z]) (c := 0) (by simp [summands])
      (by simp; omega) (by omega) (by omega) ?_ ct)
    intro v hv; simp at hv; rcases hv with rfl | rfl | rfl <;> simp_all
  have s6 : ∀ xs : List ℕ, xs.length = 6 → (∀ x ∈ xs, 0 < x ∧ f x = 1) →
      0 < xs.sum → xs.sum ≤ 20 → f xs.sum = 1 → False := fun xs len mono hp hs ct =>
    avoids (short_solution (c := 1) (by simp [summands, len]) rfl hp (by omega) mono ct)
  rcases two_color_cases (decide (f 1 = 1)) (decide (f 2 = 1)) (decide (f 3 = 1))
      (decide (f 4 = 1)) (decide (f 6 = 1)) (decide (f 9 = 1)) (decide (f 18 = 1))
      (decide (f 20 = 1)) with
    ⟨k1, k3⟩ | ⟨k1, k2, k4⟩ | ⟨k1, k18, k20⟩ | ⟨k2, k6⟩ | ⟨k3, k9⟩ | ⟨k6, k18⟩ |
      ⟨k1, k6⟩ | ⟨k1, k2, k9, k18⟩ | ⟨k2, k3, k6, k20⟩ | ⟨k3, k18⟩ | ⟨k3, k4, k20⟩
  · -- 1 + 1 + 1 = 3 in color 0
    have c1 := zero 1 (by omega) (by omega) k1; have c3 := zero 3 (by omega) (by omega) k3
    exact s3 1 1 1 (by omega) (by omega) (by omega) (by omega) c1 c1 c1 c3
  · -- 1 + 1 + 2 = 4 in color 0
    have c1 := zero 1 (by omega) (by omega) k1; have c2 := zero 2 (by omega) (by omega) k2
    have c4 := zero 4 (by omega) (by omega) k4
    exact s3 1 1 2 (by omega) (by omega) (by omega) (by omega) c1 c1 c2 c4
  · -- 1 + 1 + 18 = 20 in color 0
    have c1 := zero 1 (by omega) (by omega) k1; have c18 := zero 18 (by omega) (by omega) k18
    have c20 := zero 20 (by omega) (by omega) k20
    exact s3 1 1 18 (by omega) (by omega) (by omega) (by omega) c1 c1 c18 c20
  · -- 2 + 2 + 2 = 6 in color 0
    have c2 := zero 2 (by omega) (by omega) k2; have c6 := zero 6 (by omega) (by omega) k6
    exact s3 2 2 2 (by omega) (by omega) (by omega) (by omega) c2 c2 c2 c6
  · -- 3 + 3 + 3 = 9 in color 0
    have c3 := zero 3 (by omega) (by omega) k3; have c9 := zero 9 (by omega) (by omega) k9
    exact s3 3 3 3 (by omega) (by omega) (by omega) (by omega) c3 c3 c3 c9
  · -- 6 + 6 + 6 = 18 in color 0
    have c6 := zero 6 (by omega) (by omega) k6; have c18 := zero 18 (by omega) (by omega) k18
    exact s3 6 6 6 (by omega) (by omega) (by omega) (by omega) c6 c6 c6 c18
  · -- 1 + 1 + 1 + 1 + 1 + 1 = 6 in color 1
    have c1 := one 1 k1; have c6 := one 6 k6
    exact s6 [1, 1, 1, 1, 1, 1] rfl (by simp [c1]) (by decide) (by decide) c6
  · -- 1 + 2 + 2 + 2 + 2 + 9 = 18 in color 1
    have c1 := one 1 k1; have c2 := one 2 k2; have c9 := one 9 k9; have c18 := one 18 k18
    exact s6 [1, 2, 2, 2, 2, 9] rfl (by simp [c1, c2, c9]) (by decide) (by decide) c18
  · -- 2 + 3 + 3 + 3 + 3 + 6 = 20 in color 1
    have c2 := one 2 k2; have c3 := one 3 k3; have c6 := one 6 k6; have c20 := one 20 k20
    exact s6 [2, 3, 3, 3, 3, 6] rfl (by simp [c2, c3, c6]) (by decide) (by decide) c20
  · -- 3 + 3 + 3 + 3 + 3 + 3 = 18 in color 1
    have c3 := one 3 k3; have c18 := one 18 k18
    exact s6 [3, 3, 3, 3, 3, 3] rfl (by simp [c3]) (by decide) (by decide) c18
  · -- 3 + 3 + 3 + 3 + 4 + 4 = 20 in color 1
    have c3 := one 3 k3; have c4 := one 4 k4; have c20 := one 20 k20
    exact s6 [3, 3, 3, 3, 4, 4] rfl (by simp [c3, c4]) (by decide) (by decide) c20

/-- Lemma A in least-green form: an avoiding coloring of a board containing
`[1, 20]` has least green integer at most 20. -/
theorem least_green_le {M N : ℕ} (hN : 20 ≤ N) {f : Coloring}
    (avoids : ¬ HasSolution M N f) : ∃ a, a ≤ 20 ∧ LeastGreen f a := by
  classical
  obtain ⟨g, hg, hle, e⟩ := green_le_twenty hN avoids
  have ex : ∃ g, 0 < g ∧ f g = 2 := ⟨g, hg, e⟩
  have spec := Nat.find_spec ex
  exact ⟨Nat.find ex, (Nat.find_min' ex ⟨hg, e⟩).trans hle,
    spec.1, spec.2, fun i hi hlt ei => Nat.find_min ex hlt ⟨hi, ei⟩⟩

/-! ### The case reduction (ranges of `research/notes/1d8b11fd0b6a.md`, section 2) -/

/-- Full boards `u = 7..32` (`M = 6..31`): `sweep47_partial.tsv` and the
`line-47` run. -/
def SmallCases : Prop := ∀ M, 6 ≤ M → M ≤ 31 → Forces M (Board M)

/-- Windows `Φ₇(a, 55, W_a)`, `a = 7..20`, `W_a ≤ 32`: `window47_manifest.tsv`. -/
def WindowCases : Prop := ∀ M, 32 ≤ M → ∀ f a, 7 ≤ a → a ≤ 20 →
  LeastGreen f a → HasSolution M (Board M) f

/-- Finite affine bridge for least green 1, `M = 32..399` (`bridge_47.py`,
the `line-47` harvest covers `32..400`). -/
def BridgeCases : Prop := ∀ M, 32 ≤ M → M ≤ 399 → ∀ f,
  LeastGreen f 1 → HasSolution M (Board M) f

/-- Symbolic affine case `a = 1`, `M ≥ 400` (`t7-a1-w5-c40-i-x-m0400.lrat.gz`). -/
def SymbolicOneCases : Prop := ∀ M, 400 ≤ M → ∀ f,
  LeastGreen f 1 → HasSolution M (Board M) f

/-- Symbolic affine cases `a = 2..6`, `M ≥ 32` (`t7-a{2..6}-w12-c28-i-m032.lrat.gz`). -/
def SymbolicLowCases : Prop := ∀ M, 32 ≤ M → ∀ f a, 2 ≤ a → a ≤ 6 →
  LeastGreen f a → HasSolution M (Board M) f

/-- Lemma A plus the five finite inputs give the upper bound on every board. -/
theorem upper_of_cases (small : SmallCases) (window : WindowCases)
    (bridge : BridgeCases) (symbolicOne : SymbolicOneCases)
    (symbolicLow : SymbolicLowCases) :
    ∀ M, 6 ≤ M → Forces M (Board M) := by
  intro M hm f
  by_cases hsmall : M ≤ 31
  · exact small M hm hsmall f
  by_contra bad
  obtain ⟨a, ha, least⟩ := least_green_le (by unfold Board; omega) bad
  have apos := least.1
  by_cases high : 7 ≤ a
  · exact bad (window M (by omega) f a high ha least)
  by_cases first : a = 1
  · subst a
    by_cases finite : M ≤ 399
    · exact bad (bridge M (by omega) finite f least)
    · exact bad (symbolicOne M (by omega) f least)
  · exact bad (symbolicLow M (by omega) f a (by omega) (by omega) least)

theorem line_of_cases (small : SmallCases) (window : WindowCases)
    (bridge : BridgeCases) (symbolicOne : SymbolicOneCases)
    (symbolicLow : SymbolicLowCases) : LineStatement :=
  exact_of_upper (upper_of_cases small window bridge symbolicOne symbolicLow)

end AutoMath.Schur47U
