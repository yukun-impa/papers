import AutoMath.TriangularStripChain

/-!
Boundary confinement for greedy outputs of strip chains (item 7 of
research/notes/b437bf1b97c3.md, boundary half).

Setting of `AutoMath.TriangularStripChain`: patch columns `0..m*d`, rows
`k < n`; `G = greedy adj (seamSites d n (m-1)) (union m c)` is the greedy
completion of a valid chain over the internal seam cells.

Main theorem `undominated_in_boundary` (the statement asked for): a patch cell
that is vacant in `G` and has no occupied neighbour in `G` lies in a cut row
(`k = 0` or `k = n - 1`) or an outer column (`0` or `m*d`).

It is a corollary of the stronger `undominated_outer_column`: such a cell lies
in an outer column, for every `d ≥ 1`, `n`, `m` (no row condition is needed on
a plain patch). Reason: interior cells are dominated by the union
(`union_dominates`), the union survives greedy (`greedy_mono`), and every
scanned seam cell is occupied or covered once scanned and stays so.

Init-only. No entropy bound, no limit, no transfer matrix.
-/

namespace AutoMath.TriangularStripBoundary

open AutoMath.TriangularWeightedCompletion
open AutoMath.TriangularCompletionFibre
open AutoMath.TriangularStripChain

/-- After a greedy scan, every scanned site is occupied or has an occupied neighbour. -/
theorem greedy_scanned_dominated {V : Type} {adj : V → V → Prop} (ss : List V)
    {occ : V → Prop} {s : V} (hs : s ∈ ss) :
    greedy adj ss occ s ∨ ∃ u, greedy adj ss occ u ∧ adj u s := by
  induction ss generalizing occ with
  | nil => cases hs
  | cons t ss ih =>
      rcases List.mem_cons.mp hs with rfl | hs
      · -- after the step at `s`, `s` is occupied or covered; greedy is monotone
        show greedy adj ss (step adj occ s) s ∨ ∃ u, greedy adj ss (step adj occ s) u ∧ adj u s
        by_cases hu : uncovered adj occ s
        · left
          apply greedy_mono
          rw [step_of_uncovered hu]; exact Or.inr rfl
        · have hstep : step adj occ s = occ := step_of_covered hu
          have : occ s ∨ ∃ u, occ u ∧ adj u s := by
            apply Classical.byContradiction
            intro hn
            apply hu
            refine ⟨fun h => hn (Or.inl h), fun u hu' ha => hn (Or.inr ⟨u, hu', ha⟩)⟩
          rw [hstep]
          rcases this with h | ⟨u, h1, h2⟩
          · exact Or.inl (greedy_mono ss h)
          · exact Or.inr ⟨u, greedy_mono ss h1, h2⟩
      · exact ih hs

theorem mem_seamSites_of {d n k i : Nat} {p : Cell} (hi : i < k) (h1 : p.1 = i * d + d)
    (h2 : p.2 < n) : p ∈ seamSites d n k := by
  induction k with
  | zero => omega
  | succ k ih =>
      unfold seamSites
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact List.mem_append_left _ (ih h)
      · exact List.mem_append_right _ (mem_colCells.mpr ⟨h1, h2⟩)

/-- Greedy output of a chain on the patch. -/
noncomputable def output (d n m : Nat) (c : Nat → Cell → Bool) : Cell → Prop :=
  greedy adj (seamSites d n (m - 1)) (union m c)

/-- Stronger form: an undominated patch cell of the greedy output lies in an
outer column. -/
theorem undominated_outer_column {d n m : Nat} (hd : 0 < d) {c : Nat → Cell → Bool}
    (hc : ChainValid d n m c) {p : Cell} (hcol : p.1 ≤ m * d) (hrow : p.2 < n)
    (hvac : ¬ output d n m c p) (hfree : ∀ u, output d n m c u → ¬ adj u p) :
    p.1 = 0 ∨ p.1 = m * d := by
  apply Classical.byContradiction
  intro hout
  have h0 : 0 < p.1 := by omega
  have hlt : p.1 < m * d := by omega
  by_cases hmod : p.1 % d = 0
  · -- internal seam cell: scanned by greedy
    have hq := Nat.div_add_mod p.1 d
    rw [hmod, Nat.add_zero] at hq
    obtain ⟨q, hqdef⟩ : ∃ q, p.1 / d = q := ⟨_, rfl⟩
    rw [hqdef] at hq
    have hq1 : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with h | h
      · rw [h, Nat.mul_zero] at hq; omega
      · exact h
    have hq2 : q < m := by
      apply Classical.byContradiction
      intro h
      have := Nat.mul_le_mul_left d (show m ≤ q by omega)
      rw [Nat.mul_comm d m] at this
      omega
    have hmem : p ∈ seamSites d n (m - 1) := by
      refine mem_seamSites_of (i := q - 1) (by omega) ?_ hrow
      have e : (q - 1) * d + d = (q - 1 + 1) * d := (Nat.succ_mul _ _).symm
      rw [e, show q - 1 + 1 = q by omega, Nat.mul_comm]
      exact hq.symm
    rcases greedy_scanned_dominated (adj := adj) _ (occ := union m c) hmem with h | ⟨u, hu, ha⟩
    · exact hvac h
    · exact hfree u hu ha
  · -- interior cell: dominated by the union, which greedy keeps
    rcases union_dominates hd hc p ⟨hmod, hlt, hrow⟩ with h | ⟨u, hu, ha⟩
    · exact hvac (greedy_mono _ h)
    · exact hfree u (greedy_mono _ hu) ha

/-- The requested confinement: for `d ≥ 3`, `n ≥ 1`, `m ≥ 1`, every patch cell
vacant in the greedy output with no occupied neighbour in it lies in a cut row
or an outer column. (`n ≥ 1`, `m ≥ 1` are not needed and not assumed.) -/
theorem undominated_in_boundary {d n m : Nat} (hd : 3 ≤ d) {c : Nat → Cell → Bool}
    (hc : ChainValid d n m c) {p : Cell} (hcol : p.1 ≤ m * d) (hrow : p.2 < n)
    (hunc : uncovered adj (output d n m c) p) :
    (p.2 = 0 ∨ p.2 = n - 1) ∨ (p.1 = 0 ∨ p.1 = m * d) :=
  Or.inr (undominated_outer_column (by omega) hc hcol hrow hunc.1 hunc.2)

end AutoMath.TriangularStripBoundary
