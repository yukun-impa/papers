import AutoMath.TriangularStripBoundary

/-!
From weighted strip chains to maximal independent sets of the finite patch.

Setting of `AutoMath.TriangularStripChain`: cells `(x, k)`, patch columns
`0..m*d`, rows `k < n`. A chain's greedy output
`output d n m c = greedy adj (seamSites d n (m-1)) (union m c)` leaves
undominated patch cells only in the outer columns `0` and `m*d`
(`TriangularStripBoundary.undominated_outer_column`).

Here a second greedy pass over the `2n` outer cells (column `0`, then column
`m*d`, rows ascending) completes each output to a set `complete d n m O` that

* lies inside the patch,
* is independent,
* dominates every patch cell,

so it is a maximal independent set of the patch graph (`PatchMIS`). The second
pass only adds outer cells, so an output is determined by its completion and
its bit vector on the `2n` outer cells: at most `2^(2n) = 4^n` outputs share a
completion.

Main theorem `chain_mass_le_patch`: for `d ≥ 3`, `m ≥ 1` and every
duplicate-free list of valid chains there is a duplicate-free list `Cs` of
patch maximal independent sets with

  Σ chainWeight ≤ 17^(2n) · 289^((m-1)n) · 4^n · Cs.length.

No fibre or boundary hypothesis. Init-only. Not an entropy bound.
-/

namespace AutoMath.TriangularStripPatch

open AutoMath.TriangularWeightedCompletion
open AutoMath.TriangularCompletionFibre
open AutoMath.TriangularStripChain
open AutoMath.TriangularStripBoundary

/-! ### Generic list tools -/

open Classical in
/-- Classical duplicate removal. -/
noncomputable def dedupC {α : Type} : List α → List α
  | [] => []
  | a :: l => if a ∈ dedupC l then dedupC l else a :: dedupC l

theorem mem_dedupC {α : Type} {a : α} : ∀ {l : List α}, a ∈ dedupC l ↔ a ∈ l
  | [] => by simp [dedupC]
  | b :: l => by
      classical
      have ih := @mem_dedupC α a l
      unfold dedupC
      by_cases hb : b ∈ dedupC l
      · rw [ifPos hb, ih]
        constructor
        · exact List.mem_cons_of_mem _
        · intro h
          rcases List.mem_cons.mp h with rfl | h
          · exact ih.mp hb
          · exact h
      · rw [ifNeg hb, List.mem_cons, List.mem_cons, ih]

theorem nodup_dedupC {α : Type} : ∀ (l : List α), (dedupC l).Nodup
  | [] => List.nodup_nil
  | b :: l => by
      classical
      unfold dedupC
      by_cases hb : b ∈ dedupC l
      · rw [ifPos hb]; exact nodup_dedupC l
      · rw [ifNeg hb]; exact List.nodup_cons.mpr ⟨hb, nodup_dedupC l⟩

theorem sumOver_one {α : Type} : ∀ (l : List α), sumOver (fun _ => 1) l = l.length
  | [] => rfl
  | _ :: l => by simp only [sumOver, sumOver_one l, List.length_cons]; omega

theorem tailsWith_length_add :
    ∀ (L : List (List Bool)), (∀ b, b ∈ L → b ≠ []) →
      L.length ≤ (tailsWith false L).length + (tailsWith true L).length
  | [], _ => Nat.zero_le _
  | [] :: _, h => (h [] List.mem_cons_self rfl).elim
  | (b :: t) :: L, h => by
      have ih := tailsWith_length_add L fun c hc => h c (List.mem_cons_of_mem _ hc)
      cases b <;> simp [tailsWith] <;> omega

/-- A duplicate-free list of boolean vectors of length `k` has at most `2^k` entries. -/
theorem nodup_vectors_length_le :
    ∀ (k : Nat) (L : List (List Bool)), L.Nodup → (∀ b, b ∈ L → b.length = k) →
      L.length ≤ 2 ^ k
  | 0, [], _, _ => Nat.zero_le _
  | 0, b :: L, hL, hb => by
      have hb0 : b = [] := List.eq_nil_of_length_eq_zero (hb b List.mem_cons_self)
      cases L with
      | nil => simp
      | cons c L =>
          have hc0 : c = [] :=
            List.eq_nil_of_length_eq_zero (hb c (List.mem_cons_of_mem _ List.mem_cons_self))
          exact ((List.nodup_cons.mp hL).1 (by rw [hb0, ← hc0]; exact List.mem_cons_self)).elim
  | k + 1, L, hL, hb => by
      have hne : ∀ b, b ∈ L → b ≠ [] := by
        intro b hbL h0
        have := hb b hbL
        rw [h0] at this
        cases this
      have hsub : ∀ h : Bool, ∀ t, t ∈ tailsWith h L → t.length = k := by
        intro h t ht
        have := hb _ (mem_tailsWith h L ht)
        simpa using this
      have h0 := nodup_vectors_length_le k _ (tailsWith_nodup false L hL) (hsub false)
      have h1 := nodup_vectors_length_le k _ (tailsWith_nodup true L hL) (hsub true)
      have := tailsWith_length_add L hne
      rw [Nat.pow_succ]
      omega

theorem map_eq_pointwise {α β : Type} {f g : α → β} :
    ∀ {l : List α}, l.map f = l.map g → ∀ x, x ∈ l → f x = g x :=
  fun h => List.map_inj_left.mp h

/-! ### Patch, outer cells and completion -/

/-- Cell of the patch: column `≤ m*d`, row `< n`. -/
def inPatch (d n m : Nat) (p : Cell) : Prop := p.1 ≤ m * d ∧ p.2 < n

/-- A maximal independent set of the patch graph: supported in the patch,
independent, and every patch cell is occupied or has an occupied neighbour. -/
structure PatchMIS (d n m : Nat) (C : Cell → Prop) : Prop where
  supp : ∀ p, C p → inPatch d n m p
  indep : independent adj C
  dom : ∀ p, inPatch d n m p → C p ∨ ∃ u, C u ∧ adj u p

/-- PatchMIS is exactly maximality among independent sets supported in the patch. -/
theorem PatchMIS.maximal {d n m : Nat} {C : Cell → Prop} (h : PatchMIS d n m C)
    {p : Cell} (hp : inPatch d n m p) (hnot : ¬ C p) :
    ¬ independent adj (fun v => C v ∨ v = p) := by
  intro hind
  rcases h.dom p hp with h1 | ⟨u, hu, ha⟩
  · exact hnot h1
  · exact hind u p (Or.inl hu) (Or.inr rfl) ha

/-- The `2n` outer cells: column `0` then column `m*d`, rows ascending. -/
def outerSites (d n m : Nat) : List Cell := colCells n 0 ++ colCells n (m * d)

theorem outerSites_length (d n m : Nat) : (outerSites d n m).length = 2 * n := by
  simp [outerSites, length_colCells]; omega

theorem mem_outerSites {d n m : Nat} {p : Cell} :
    p ∈ outerSites d n m ↔ (p.1 = 0 ∨ p.1 = m * d) ∧ p.2 < n := by
  unfold outerSites
  rw [List.mem_append, mem_colCells, mem_colCells]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨Or.inl h1, h2⟩
    · exact ⟨Or.inr h1, h2⟩
  · rintro ⟨h1 | h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩

/-- Second greedy pass over the outer cells. -/
noncomputable def complete (d n m : Nat) (O : Cell → Prop) : Cell → Prop :=
  greedy adj (outerSites d n m) O

open Classical in
/-- The outer bit vector of a set. -/
noncomputable def outerMask (d n m : Nat) (O : Cell → Prop) : List Bool :=
  (outerSites d n m).map fun s => decide (O s)

theorem outerMask_length (d n m : Nat) (O : Cell → Prop) :
    (outerMask d n m O).length = 2 * n := by
  simp [outerMask, outerSites_length]

open Classical in
/-- An input is determined by its outer completion and its outer bit vector. -/
theorem eq_of_complete_mask {d n m : Nat} {O O' : Cell → Prop}
    (hC : complete d n m O = complete d n m O') (hM : outerMask d n m O = outerMask d n m O') :
    O = O' := by
  funext p
  apply propext
  by_cases hp : p ∈ outerSites d n m
  · have := map_eq_pointwise hM p hp
    simpa using this
  · have key : ∀ {X Y : Cell → Prop}, complete d n m X = complete d n m Y → X p → Y p := by
      intro X Y hXY hX
      have h1 : complete d n m Y p := hXY ▸ (greedy_mono (adj := adj) _ hX)
      rcases greedy_new (adj := adj) _ h1 with h | ⟨hm, _⟩
      · exact h
      · exact (hp hm).elim
    exact ⟨key hC, key hC.symm⟩

/-! ### Chain outputs complete to patch maximal independent sets -/

theorem output_supp {d n m : Nat} {c : Nat → Cell → Bool}
    (hc : ChainValid d n m c) {p : Cell} (hp : output d n m c p) : inPatch d n m p := by
  rcases greedy_new (adj := adj) _ hp with h | ⟨hm, _⟩
  · have := union_supp hc h
    exact ⟨this.2, this.1⟩
  · rcases mem_seamSites hm with ⟨i, hi, h1, h2⟩
    have := mul_step (d := d) (show i < m by omega)
    exact ⟨by omega, h2⟩

theorem complete_patchMIS {d n m : Nat} (hd : 0 < d) {c : Nat → Cell → Bool}
    (hc : ChainValid d n m c) : PatchMIS d n m (complete d n m (output d n m c)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rcases greedy_new (adj := adj) _ hp with h | ⟨hm, _⟩
    · exact output_supp hc h
    · have := mem_outerSites.mp hm
      exact ⟨by omega, this.2⟩
  · exact greedy_independent adj_symm adj_irrefl _
      (greedy_independent adj_symm adj_irrefl _ (union_independent hd hc))
  · intro p hp
    by_cases hout : p.1 = 0 ∨ p.1 = m * d
    · exact greedy_dominates_sites _ _ p (mem_outerSites.mpr ⟨hout, hp.2⟩)
    · by_cases hdom : output d n m c p ∨ ∃ u, output d n m c u ∧ adj u p
      · rcases hdom with h | ⟨u, hu, ha⟩
        · exact Or.inl (greedy_mono _ h)
        · exact Or.inr ⟨u, greedy_mono _ hu, ha⟩
      · exact (hout (undominated_outer_column hd hc hp.1 hp.2 (fun h => hdom (Or.inl h))
          (fun u hu ha => hdom (Or.inr ⟨u, hu, ha⟩)))).elim

/-! ### Counting outputs per completion -/

open Classical in
/-- At most `4^n` distinct inputs share an outer completion. -/
theorem fibre_length_le (d n m : Nat) (F : Cell → Prop) (L : List (Cell → Prop))
    (hL : L.Nodup) (hF : ∀ O, O ∈ L → complete d n m O = F) : L.length ≤ 4 ^ n := by
  have hmnd : (L.map (outerMask d n m)).Nodup :=
    map_nodup_of_injOn _ L hL fun a ha b hb h =>
      eq_of_complete_mask ((hF a ha).trans (hF b hb).symm) h
  have := nodup_vectors_length_le (2 * n) _ hmnd fun b hb => by
    rcases List.mem_map.mp hb with ⟨O, _, rfl⟩
    exact outerMask_length d n m O
  rw [List.length_map, Nat.pow_mul] at this
  exact this

open Classical in
/-- Duplicate-free outputs are at most `4^n` times their distinct completions. -/
theorem outputs_le_completions (d n m : Nat) (outs : List (Cell → Prop)) (hnd : outs.Nodup) :
    outs.length ≤ 4 ^ n * (dedupC (outs.map (complete d n m))).length := by
  let Cs := dedupC (outs.map (complete d n m))
  have hmem : ∀ O, O ∈ outs → complete d n m O ∈ Cs := fun O hO =>
    mem_dedupC.mpr (List.mem_map.mpr ⟨O, hO, rfl⟩)
  have hg := sum_le_grouped (fun _ => 1) (complete d n m) Cs outs hmem
  rw [sumOver_one] at hg
  have hfib : ∀ F, F ∈ Cs →
      sumOver (fun _ => 1) (outs.filter fun O => decide (complete d n m O = F)) ≤ 4 ^ n := by
    intro F _
    rw [sumOver_one]
    exact fibre_length_le d n m F _ (List.Nodup.sublist List.filter_sublist hnd)
      fun O hO => of_decide_eq_true (List.mem_filter.mp hO).2
  have := sumOver_le_const _ _ Cs hfib
  rw [Nat.mul_comm] at this
  exact Nat.le_trans hg this

/-! ### Main theorem -/

/-- **Strip chains versus maximal independent sets of the finite patch.**
For `d ≥ 3` and `m ≥ 1`, every duplicate-free list of valid chains admits a
duplicate-free list `Cs` of maximal independent sets of the patch
(columns `0..m*d`, rows `0..n-1`) with
`Σ chainWeight ≤ 17^(2n) · 289^((m-1)n) · 4^n · Cs.length`. -/
theorem chain_mass_le_patch {d n m : Nat} (hd : 3 ≤ d) (hm : 1 ≤ m)
    (chains : List (Nat → Cell → Bool)) (hnd : chains.Nodup)
    (hval : ∀ c, c ∈ chains → ChainValid d n m c) :
    ∃ Cs : List (Cell → Prop), Cs.Nodup ∧ (∀ C, C ∈ Cs → PatchMIS d n m C) ∧
      sumOver (chainWeight d n m) chains ≤
        17 ^ (2 * n) * 289 ^ ((m - 1) * n) * 4 ^ n * Cs.length := by
  have hd0 : 0 < d := by omega
  let outs := dedupC (chains.map (output d n m))
  have houts : ∀ c, c ∈ chains → greedy adj (seamSites d n (m - 1)) (union m c) ∈ outs :=
    fun c hc => mem_dedupC.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩)
  have h1 := chain_mass_le hd hm chains hnd hval outs houts
  have h2 := outputs_le_completions d n m outs (nodup_dedupC _)
  refine ⟨dedupC (outs.map (complete d n m)), nodup_dedupC _, ?_, ?_⟩
  · intro C hC
    rcases List.mem_map.mp (mem_dedupC.mp hC) with ⟨O, hO, rfl⟩
    rcases List.mem_map.mp (mem_dedupC.mp hO) with ⟨c, hc, rfl⟩
    exact complete_patchMIS hd0 (hval c hc)
  · refine Nat.le_trans h1 ?_
    rw [Nat.mul_assoc _ (4 ^ n)]
    exact Nat.mul_le_mul_left _ h2

end AutoMath.TriangularStripPatch
