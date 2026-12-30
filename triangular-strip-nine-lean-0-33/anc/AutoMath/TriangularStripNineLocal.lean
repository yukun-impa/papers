import AutoMath.TriangularStripChain

/-!
# Local form of `redB` and `uncovB` at the end cells of a valid strip

Step 3 (decoder) of research/notes/c9b530d6482c.md needs, for an end cell `s`
of a valid strip, that Lean's `factor` depends only on the cells near `s`.

* `adj_cell`: adjacency in cell coordinates.  An even-column cell `(x,k)` is
  adjacent to `(x±1,k)`, `(x±1,k+1)`; an odd-column cell to `(x±1,k)`,
  `(x±1,k-1)`; every cell to `(x,k±1)`.
* `uncovB_iff`: `uncovB` is "vacant and no occupied neighbour" (any `j`, `d`).
* `redB_iff`: for an occupied end cell of a valid strip, `redB` holds iff every
  interior neighbour of `s` has an occupied neighbour other than `s`.
* `left_int_nbr`, `right_int_nbr` (d = 8, j = 0): the interior neighbours of
  `(0,k)` are `(1,k)`, `(1,k+1)`, those of `(8,k)` are `(7,k)`, `(7,k+1)`.
* `redB_left8`, `redB_right8`: the resulting local criterion,
  `(2,k) ∨ [((1,k-1) ∨ (2,k-1)) ∧ (row k+1 missing ∨ (2,k+1) ∨ (1,k+2))]`
  (mirrored on the right), with rows `< 0` absent.

Init only.  See research/notes/f0e65164b56e.md.
-/

namespace AutoMath.TriangularStripNine

open AutoMath.TriangularStripChain
open AutoMath.TriangularWeightedCompletion

theorem adj_cell (x k y l : Nat) : adj (x, k) (y, l) ↔
    (y = x ∧ (l = k + 1 ∨ k = l + 1)) ∨
    ((y = x + 1 ∨ x = y + 1) ∧
      ((x % 2 = 0 ∧ (l = k ∨ l = k + 1)) ∨ (x % 2 = 1 ∧ (l = k ∨ l + 1 = k)))) := by
  unfold adj toSite adjacent
  constructor <;> intro h <;> omega

theorem uncovB_iff {d n j : Nat} {S : Cell → Bool} (hV : StripValid d n j S) (s : Cell) :
    uncovB d n j S s = true ↔ S s = false ∧ ∀ u, S u = true → ¬ adj u s := by
  unfold uncovB
  rw [Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa using h1, fun u hu hus => ?_⟩
    have := h2 u (mem_stripCells.mpr (hV.supp u hu))
    simp [hu, hus] at this
  · rintro ⟨h1, h2⟩
    refine ⟨by simp [h1], fun u _ => ?_⟩
    cases hu : S u
    · simp
    · simp [h2 u hu]

theorem redB_iff {d n j : Nat} {S : Cell → Bool} {s : Cell} (hV : StripValid d n j S)
    (hs : S s = true) (hsc : s.1 = j * d ∨ s.1 = j * d + d) :
    redB d n j S s = true ↔
      ∀ v ∈ interiorCells d n j, adj s v → ∃ u, S u = true ∧ u ≠ s ∧ adj u v := by
  unfold redB
  rw [List.all_eq_true]
  constructor
  · intro h v hv hsv
    have := h v hv
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at this
    rcases this with ⟨hSv, _⟩ | ⟨u, _, ⟨hu, hus⟩, huv⟩
    · exact absurd hsv (hV.indep s v hs hSv)
    · exact ⟨u, hu, hus, huv⟩
  · intro h v hv
    have hvi := mem_interiorCells hv
    have hvs : v ≠ s := by
      intro e
      subst e
      omega
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
    by_cases hsv : adj s v
    · obtain ⟨u, hu, hus, huv⟩ := h v hv hsv
      exact Or.inr ⟨u, mem_stripCells.mpr (hV.supp u hu), ⟨hu, hus⟩, huv⟩
    · rcases hV.dom v hvi.1 hvi.2.1 hvi.2.2 with hSv | ⟨u, hu, huv⟩
      · exact Or.inl ⟨hSv, hvs⟩
      · refine Or.inr ⟨u, mem_stripCells.mpr (hV.supp u hu), ⟨hu, ?_⟩, huv⟩
        intro e
        subst e
        exact hsv huv

/-! ### Width 9 (`d = 8`, `j = 0`) -/

theorem left_int_nbr {k : Nat} {v : Cell} (hv1 : 0 < v.1) (h : adj (0, k) v) :
    v = (1, k) ∨ v = (1, k + 1) := by
  rcases v with ⟨y, l⟩
  rw [adj_cell] at h
  have hy : 0 < y := hv1
  have : y = 1 ∧ (l = k ∨ l = k + 1) := by omega
  rcases this with ⟨rfl, h' | h'⟩
  · exact Or.inl (by rw [h'])
  · exact Or.inr (by rw [h'])

theorem right_int_nbr {k : Nat} {v : Cell} (hv1 : v.1 < 8) (h : adj (8, k) v) :
    v = (7, k) ∨ v = (7, k + 1) := by
  rcases v with ⟨y, l⟩
  rw [adj_cell] at h
  have hy : y < 8 := hv1
  have : y = 7 ∧ (l = k ∨ l = k + 1) := by omega
  rcases this with ⟨rfl, h' | h'⟩
  · exact Or.inl (by rw [h'])
  · exact Or.inr (by rw [h'])

theorem mem_interiorCells_iff {n : Nat} {v : Cell} :
    v ∈ interiorCells 8 n 0 ↔ 0 < v.1 ∧ v.1 < 8 ∧ v.2 < n := by
  constructor
  · intro h
    have := mem_interiorCells h
    omega
  · rintro ⟨h1, h2, h3⟩
    unfold interiorCells
    exact List.mem_flatMap.mpr
      ⟨v.1 - 1, List.mem_range.mpr (by omega), mem_colCells.mpr ⟨by omega, h3⟩⟩

/-- Occupied neighbours of `(1,k)` other than an occupied `(0,k)`. -/
theorem dom_at_k {n : Nat} {S : Cell → Bool} (hV : StripValid 8 n 0 S) {k : Nat}
    (hs : S (0, k) = true) :
    (∃ u, S u = true ∧ u ≠ (0, k) ∧ adj u (1, k)) ↔
      (S (2, k) = true ∨ (0 < k ∧ (S (1, k - 1) = true ∨ S (2, k - 1) = true))) := by
  constructor
  · rintro ⟨⟨y, m⟩, hu, hne, ha⟩
    rw [adj_cell] at ha
    have hy0 := (hV.supp _ hu).2.1
    have hy : y = 0 ∨ y = 1 ∨ y = 2 := by
      have : y ≤ 8 := hy0
      omega
    rcases hy with rfl | rfl | rfl <;>
    · have hm : m = k ∨ m = k + 1 ∨ m + 1 = k := by omega
      rcases hm with rfl | rfl | rfl <;>
      first
        | exact absurd ((adj_cell _ _ _ _).mpr (by omega)) (hV.indep _ _ hs hu)
        | exact absurd rfl hne
        | exact Or.inl hu
        | exact Or.inr ⟨by omega, Or.inl (by simpa using hu)⟩
        | exact Or.inr ⟨by omega, Or.inr (by simpa using hu)⟩
        | (exfalso; omega)
  · rintro (h | ⟨hk, h | h⟩)
    · exact ⟨(2, k), h, by simp, (adj_cell _ _ _ _).mpr (by omega)⟩
    · exact ⟨(1, k - 1), h, by simp, (adj_cell _ _ _ _).mpr (by omega)⟩
    · exact ⟨(2, k - 1), h, by simp, (adj_cell _ _ _ _).mpr (by omega)⟩

/-- Occupied neighbours of `(1,k+1)` other than an occupied `(0,k)`. -/
theorem dom_at_k1 {n : Nat} {S : Cell → Bool} (hV : StripValid 8 n 0 S) {k : Nat}
    (hs : S (0, k) = true) :
    (∃ u, S u = true ∧ u ≠ (0, k) ∧ adj u (1, k + 1)) ↔
      (S (2, k) = true ∨ S (2, k + 1) = true ∨ S (1, k + 2) = true) := by
  constructor
  · rintro ⟨⟨y, m⟩, hu, hne, ha⟩
    rw [adj_cell] at ha
    have hy0 := (hV.supp _ hu).2.1
    have hy : y = 0 ∨ y = 1 ∨ y = 2 := by
      have : y ≤ 8 := hy0
      omega
    rcases hy with rfl | rfl | rfl <;>
    · have hm : m = k ∨ m = k + 1 ∨ m = k + 2 := by omega
      rcases hm with rfl | rfl | rfl <;>
      first
        | exact absurd ((adj_cell _ _ _ _).mpr (by omega)) (hV.indep _ _ hs hu)
        | exact absurd rfl hne
        | exact Or.inl hu
        | exact Or.inr (Or.inl hu)
        | exact Or.inr (Or.inr hu)
        | (exfalso; omega)
  · rintro (h | h | h)
    · exact ⟨(2, k), h, by simp, (adj_cell _ _ _ _).mpr (by omega)⟩
    · exact ⟨(2, k + 1), h, by simp, (adj_cell _ _ _ _).mpr (by omega)⟩
    · exact ⟨(1, k + 2), h, by simp, (adj_cell _ _ _ _).mpr (by omega)⟩

/-- **Local redundancy criterion at a left end cell** (`d = 8`, `j = 0`):
`(0,k)` is redundant iff `(1,k)` and (if it exists) `(1,k+1)` keep a dominator. -/
theorem redB_left8 {n : Nat} {S : Cell → Bool} (hV : StripValid 8 n 0 S) {k : Nat}
    (hk : k < n) (hs : S (0, k) = true) :
    redB 8 n 0 S (0, k) = true ↔
      (S (2, k) = true ∨ (0 < k ∧ (S (1, k - 1) = true ∨ S (2, k - 1) = true))) ∧
      (n ≤ k + 1 ∨ S (2, k) = true ∨ S (2, k + 1) = true ∨ S (1, k + 2) = true) := by
  rw [redB_iff hV hs (Or.inl rfl)]
  constructor
  · intro h
    refine ⟨(dom_at_k hV hs).mp
      (h (1, k) (mem_interiorCells_iff.mpr ⟨Nat.zero_lt_one, (by show 1 < 8; decide), hk⟩)
        ((adj_cell _ _ _ _).mpr (by omega))), ?_⟩
    by_cases hk1 : n ≤ k + 1
    · exact Or.inl hk1
    · exact Or.inr ((dom_at_k1 hV hs).mp
        (h (1, k + 1) (mem_interiorCells_iff.mpr ⟨Nat.zero_lt_one, (by show 1 < 8; decide), by show k + 1 < n; omega⟩)
          ((adj_cell _ _ _ _).mpr (by omega))))
  · rintro ⟨h1, h2⟩ v hv hsv
    have hvi := mem_interiorCells_iff.mp hv
    rcases left_int_nbr hvi.1 hsv with rfl | rfl
    · exact (dom_at_k hV hs).mpr h1
    · rcases h2 with h2 | h2
      · exact absurd hvi.2.2 (by show ¬ (k + 1 < n); omega)
      · exact (dom_at_k1 hV hs).mpr h2

/-- **Local uncovered criterion at a left end cell** (`d = 8`, `j = 0`). -/
theorem uncovB_left8 {n : Nat} {S : Cell → Bool} (hV : StripValid 8 n 0 S) (k : Nat) :
    uncovB 8 n 0 S (0, k) = true ↔
      S (0, k) = false ∧ S (0, k + 1) = false ∧ (0 < k → S (0, k - 1) = false) ∧
        S (1, k) = false ∧ S (1, k + 1) = false := by
  rw [uncovB_iff hV]
  constructor
  · rintro ⟨h0, h⟩
    have nb : ∀ u, adj u (0, k) → S u = false := fun u hu => by
      cases e : S u
      · rfl
      · exact absurd hu (h u e)
    refine ⟨h0, nb _ ((adj_cell _ _ _ _).mpr (by omega)), fun hk => nb _
      ((adj_cell _ _ _ _).mpr (by omega)), nb _ ((adj_cell _ _ _ _).mpr (by omega)),
      nb _ ((adj_cell _ _ _ _).mpr (by omega))⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩
    refine ⟨h0, fun ⟨y, m⟩ hu ha => ?_⟩
    rw [adj_cell] at ha
    have hc : (y = 0 ∧ m = k + 1) ∨ (y = 0 ∧ m + 1 = k) ∨ (y = 1 ∧ m = k) ∨
        (y = 1 ∧ m = k + 1) := by omega
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hu] at h1; exact Bool.noConfusion h1
    · have := h2 (by omega)
      simp only [Nat.add_sub_cancel] at this
      rw [hu] at this; exact Bool.noConfusion this
    · rw [hu] at h3; exact Bool.noConfusion h3
    · rw [hu] at h4; exact Bool.noConfusion h4

end AutoMath.TriangularStripNine
