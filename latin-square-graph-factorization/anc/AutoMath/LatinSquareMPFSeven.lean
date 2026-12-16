import AutoMath.LatinSquareMPF

/-! # The Latin square graph factorization criterion from order seven (Init only)

For m ≥ 7, `latin_mpf_iff` leaves orders 7, 9, 11 and 13. Each has an odd
number of cells. Edge parity rules out a matching and the degree pair (6,3).
For (6,b) with b ≥ 4, two neighbours on one of three lines replace the strict
common-neighbour bound in `Net3.nbr_line`. The resulting exclusion
`latin_no_mpf_four_orders` completes `latin_mpf_iff_seven`. -/

namespace AutoMath.LatinSquareMPF
open AutoMath.QuadrangleMPF

/-- Count each edge once in the strict upper triangle, then once in reverse. -/
private theorem even_degree {N d : Nat} {H : Fin N → Fin N → Bool}
    (odd : N % 2 = 1) (hH : Simple H) (hd : ∀ i, cnt (H i) = d) : d % 2 = 0 := by
  let edge (i j : Fin N) := if i < j then ind (H i j) else 0
  have split (i j : Fin N) : ind (H i j) = edge i j + edge j i := by
    rcases Nat.lt_trichotomy i.val j.val with lt | eq | gt
    · simp [edge, Fin.lt_def, lt, Nat.not_lt_of_ge (Nat.le_of_lt lt)]
    · have : i = j := Fin.ext eq
      subst j
      simp [edge, hH.irrefl]
    · simp [edge, Fin.lt_def, gt, Nat.not_lt_of_ge (Nat.le_of_lt gt), hH.symm j i]
  have rowSum (i : Fin N) : d = fsum (edge i) + fsum (fun j => edge j i) := by
    rw [← hd i, ← fsum_add]
    exact fsum_congr (split i)
  have total := fsum_congr rowSum
  rw [fsum_const, fsum_add, fsum_comm edge] at total
  have even : (N * d) % 2 = 0 := by omega
  rwa [Nat.mul_mod, odd, Nat.one_mul, Nat.mod_mod] at even

namespace Net3
variable {N m : Nat} (S : Net3 N m)

/-- Four neighbours of x cannot occupy the three lines through x singly. -/
private theorem pair_on_line (x : Fin N) (W : Fin N → Bool) (hw : 4 ≤ cnt W)
    (sees : ∀ z, W z = true → S.adj x z = true) :
    ∃ k v w, v ≠ w ∧ W v = true ∧ W w = true ∧ S.P k v = S.P k w := by
  let T (k : Fin 3) (z : Fin N) := W z && decide (S.P k z = S.P k x)
  have cover : cnt W ≤ cnt (fun z => (T 0 z || T 1 z) || T 2 z) := by
    refine cnt_le (fun z hz => ?_)
    obtain ⟨_, k, hk⟩ := S.adj_iff.mp (sees z hz)
    rcases fin3 k with rfl | rfl | rfl <;> simp [T, hz, hk]
  obtain ⟨k, hk⟩ : ∃ k, 2 ≤ cnt (T k) := by
    apply Classical.byContradiction
    intro hn
    have bound (k) : cnt (T k) < 2 := Nat.lt_of_not_ge (fun h => hn ⟨k, h⟩)
    have := cnt_or_le (fun z => T 0 z || T 1 z) (T 2)
    have := cnt_or_le (T 0) (T 1)
    have := bound 0
    have := bound 1
    have := bound 2
    omega
  obtain ⟨v, w, ne, hv, hw'⟩ := exists_two hk
  simp only [T, Bool.and_eq_true, decide_eq_true_eq] at hv hw'
  exact ⟨k, v, w, ne, hv.1, hw'.1, hv.2.trans hw'.2.symm⟩

/-- Seeing at least three points of a line forces membership. -/
private theorem on_line_of_three (k : Fin 3) (u : Fin m) {Q : Fin N → Bool}
    (many : 3 ≤ cnt Q) (onLine : ∀ y, Q y = true → S.P k y = u)
    {z : Fin N} (sees : ∀ y, Q y = true → S.adj z y = true) : S.P k z = u := by
  apply Classical.byContradiction
  intro off
  have : cnt Q ≤ 2 := Nat.le_trans
    (cnt_le (fun y hy => by simp [onLine y hy, sees y hy])) (S.off_line_nbrs k u off)
  omega

/-- A complete rectangle with sides of sizes six and at least four lies on one line. -/
private theorem six_four_line (U W : Fin N → Bool) (hu : cnt U = 6) (hw : 4 ≤ cnt W)
    (adjacent : ∀ y z, U y = true → W z = true → S.adj y z = true) :
    ∃ k u, (∀ y, U y = true → S.P k y = u) ∧ (∀ z, W z = true → S.P k z = u) := by
  have back (z y) (hz : W z = true) (hy : U y = true) : S.adj z y = true :=
    (S.simple.symm z y).trans (adjacent y z hy hz)
  obtain ⟨x, hx⟩ := exists_of_cnt_pos (p := U) (by omega)
  obtain ⟨k, v, w, ne, hv, hw', hk⟩ := S.pair_on_line x W hw (fun z => adjacent x z hx)
  let line (y : Fin N) := decide (S.P k y = S.P k v)
  have off : cnt (fun y => U y && !line y) ≤ 2 := by
    refine Nat.le_trans (cnt_le (fun y hy => ?_)) (S.adj_cn_off k ne hk)
    simp only [Bool.and_eq_true] at hy ⊢
    exact ⟨⟨back v y hv hy.1, back w y hw' hy.1⟩, hy.2⟩
  have four : 4 ≤ cnt (fun y => U y && line y) := by
    have := cnt_split U line
    omega
  have allW (z) (hz : W z = true) : S.P k z = S.P k v := by
    refine S.on_line_of_three k _ (Nat.le_trans (by decide) four) ?_ ?_
    · intro y hy
      exact of_decide_eq_true ((Bool.and_eq_true _ _).mp hy).2
    · intro y hy
      exact back z y hz ((Bool.and_eq_true _ _).mp hy).1
  exact ⟨k, S.P k v, fun y hy =>
    S.on_line_of_three k _ (Nat.le_trans (by decide) hw) allW (fun z => adjacent y z hy), allW⟩

variable {H K : Fin N → Fin N → Bool}

/-- Once the rectangles lie on lines, the two cell counts and the row count
give the same incompatible divisibilities as in `no_both_ge_two`. -/
private theorem no_six_four {b : Nat} (hm : 2 ≤ m) (x₀ : Fin N)
    (hH : Simple H) (hK : Simple K) (hP : IsProd S.adj H K)
    (ha : ∀ h, cnt (H h) = 6) (hb : ∀ h, cnt (K h) = b)
    (hab : 6 * b = 3 * (m - 1)) (hb4 : 4 ≤ b) : False := by
  have lines (h : Fin N) := S.six_four_line (H h) (K h) (ha h) (by rw [hb]; exact hb4)
    (fun y _ hy hz => path_adj hP (by rw [hH.symm y h]; exact hy) hz)
  have forward (x : Fin N) := S.cell_count hH hP hb lines 0 (x := x)
  have reverse := S.cell_count hK (prod_swap S.simple hH hK hP) ha (fun h => by
    obtain ⟨k, u, rH, rK⟩ := lines h
    exact ⟨k, u, rK, rH⟩) 0 (x := x₀)
  let u := S.P 0 x₀
  let p (x : Fin N) := cnt (fun h => H x h && S.inR H K 0 u h)
  -- On row u, b * p(x) = m - 1 determines p(x) independently of x.
  have uniform (x) : ind (decide (S.P 0 x = u)) * p x = ind (decide (S.P 0 x = u)) * p x₀ := by
    by_cases hx : S.P 0 x = u
    · have c := forward x
      rw [hx] at c
      have eq : p x = p x₀ := Nat.eq_of_mul_eq_mul_left (by omega) (c.symm.trans (forward x₀))
      rw [eq]
    · simp [hx]
  have row := S.row_count (K := K) hH ha 0 u
  have size : fsum (fun x => ind (decide (S.P 0 x = u))) = m := S.line_cnt 0 u
  rw [fsum_congr uniform, fsum_mul_right, size] at row
  exact arith hm (forward x₀).symm reverse.symm hab row

/-- Order the two regular degrees as a ≥ b. On an odd number of vertices
both are even, so b cannot be one or three. -/
private theorem no_ordered {a b : Nat} (hm : 7 ≤ m) (odd : N % 2 = 1) (x₀ : Fin N)
    (hH : Simple H) (hK : Simple K) (hP : IsProd S.adj H K)
    (ha : ∀ h, cnt (H h) = a) (hb : ∀ h, cnt (K h) = b)
    (hab : a * b = 3 * (m - 1)) (le : b ≤ a) : False := by
  have eb := even_degree odd hK hb
  have nz : b ≠ 0 := fun h => by rw [h, Nat.mul_zero] at hab; omega
  by_cases ha7 : 7 ≤ a
  · exact S.no_both_ge_two (by omega) x₀ hH hK hP ha hb hab ha7 (by omega)
  have ea := even_degree odd hH ha
  have a6 : a = 6 := by
    apply Classical.byContradiction
    intro ne
    have : a * b ≤ 4 * 4 := Nat.mul_le_mul (by omega) (by omega)
    omega
  subst a
  -- Now 2b = m - 1. At order seven this would be a cubic graph on 49 vertices.
  have hb4 : 4 ≤ b := by omega
  exact S.no_six_four (by omega) x₀ hH hK hP ha hb hab hb4

end Net3

/-- The four previously excluded odd orders have no simple matrix product. -/
theorem latin_no_mpf_four_orders {m : Nat} {L : Fin m → Fin m → Fin m} (hL : IsLatin L)
    (hm : m = 7 ∨ m = 9 ∨ m = 11 ∨ m = 13) : ¬ HasMPF (latinGraph L) := by
  let S := latinNet L hL
  rw [latinGraph_eq L hL]
  rintro ⟨H, K, hH, hK, hP⟩
  have odd : (m * m) % 2 = 1 := by
    rw [Nat.mul_mod, show m % 2 = 1 by omega]
  let x₀ : Fin (m * m) := ⟨0, Nat.mul_pos (by omega) (by omega)⟩
  have reg := S.regular_net (by omega) hH hK hP
  have ha := fun x => (reg x x₀).1
  have hb := fun x => (reg x x₀).2
  have hab : cnt (H x₀) * cnt (K x₀) = 3 * (m - 1) := by
    rw [← deg_mul S.simple hH hK hP, S.deg]
  rcases Nat.le_total (cnt (K x₀)) (cnt (H x₀)) with le | le
  · exact S.no_ordered (by omega) odd x₀ hH hK hP ha hb hab le
  · rw [Nat.mul_comm] at hab
    exact S.no_ordered (by omega) odd x₀ hK hH (prod_swap S.simple hH hK hP) hb ha hab le

/-- The criterion for arbitrary simple factors of any Latin square graph of order m ≥ 7. -/
theorem latin_mpf_iff_seven {m : Nat} {L : Fin m → Fin m → Fin m} (hL : IsLatin L)
    (hm : 7 ≤ m) :
    HasMPF (latinGraph L) ↔ ∃ f g e, FpfInvolAutotopism L f g e := by
  by_cases old : 14 ≤ m ∨ m = 8 ∨ m = 10 ∨ m = 12
  · exact latin_mpf_iff hL old
  · exact ⟨fun hM => (latin_no_mpf_four_orders hL (by omega) hM).elim,
      fun ⟨_, _, _, hA⟩ => mpf_of_autotopism hL hA⟩

end AutoMath.LatinSquareMPF
