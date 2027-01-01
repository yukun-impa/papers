import AutoMath.Cwc2066DeletedBlock

/-!
# Deletions used at one tail point

At a fixed tail point, count the five-point heads contained in deleted
blocks. For each full incident class separately, these heads and the
lines of nonzero sum require distinct deleted blocks. With two disjoint
classes at least one of the two counts must include six changed lines.
-/

namespace AutoMath.Cwc2066DeletionBound

open Finset AutoMath.Cwc2066SixLines AutoMath.Cwc2066DeletedBlock

def changed (D : Finset Line) := D.filter fun L => (∑ x ∈ L, x) ≠ 0

structure Heads (F X : Finset Line) : Prop where
  size : ∀ A ∈ X, A.card = 5
  meet : ∀ A ∈ X, ∀ C ∈ X, A ≠ C → (A ∩ C).card ≤ 3
  covered : ∀ A ∈ X, ∃ B ∈ F, A ⊆ B

/-- A full class on a pair of tail points including the specified point. -/
structure FullClass (F X D : Finset Line) : Prop where
  design : IsDesign D
  avoids : ∀ L ∈ D, ∀ A ∈ X, (L ∩ A).card ≤ 2
  covered : ∀ L ∈ changed D, ∃ B ∈ F, L ⊆ B

variable {F X D E : Finset Line}

-- Inside B the minimum intersection sizes are 4 for two heads, 3 for
-- a head and a line, and 2 for two lines of the same design.
private lemma eq_of_common_block (hx : Heads F X) (hd : FullClass F X D)
    {A C B : Line} (ha : A ∈ X ∪ changed D) (hc : C ∈ X ∪ changed D)
    (hb : B.card = 6) (hab : A ⊆ B) (hcb : C ⊆ B) : A = C := by
  have hu := card_le_card (union_subset hab hcb)
  rw [hb] at hu
  have hi := card_union_add_card_inter A C
  by_contra hne
  rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hc with hc | hc
  · rw [hx.size A ha, hx.size C hc] at hi
    have := hx.meet A ha C hc hne
    omega
  · have hC := (mem_filter.mp hc).1
    rw [hx.size A ha, hd.design.size C hC, inter_comm] at hi
    have := hd.avoids C hC A ha
    omega
  · have hA := (mem_filter.mp ha).1
    rw [hd.design.size A hA, hx.size C hc] at hi
    have := hd.avoids A hA C hc
    omega
  · have hA := (mem_filter.mp ha).1
    have hC := (mem_filter.mp hc).1
    rw [hd.design.size A hA, hd.design.size C hC] at hi
    have hmeet : (A ∩ C).card ≤ 1 := card_le_one.mpr fun _ hp _ hq =>
      hd.design.meet_unique hA hC (Ne.symm hne) (mem_inter.mp hp) (mem_inter.mp hq)
    omega

/-- Choose a containing block for every head and every changed line of D.
Any such choice is jointly injective. No zero-sum property of F is needed here. -/
theorem heads_add_changed_le (hf : ∀ B ∈ F, B.card = 6)
    (hx : Heads F X) (hd : FullClass F X D) :
    X.card + (changed D).card ≤ F.card := by
  have disj : Disjoint X (changed D) := by
    refine disjoint_left.mpr fun A ha hc => ?_
    have h := hx.size A ha
    rw [hd.design.size A (mem_filter.mp hc).1] at h
    contradiction
  rw [← card_union_of_disjoint disj]
  have cover (A : ↥(X ∪ changed D)) : ∃ B : ↥F, A.val ⊆ B.val := by
    have h : ∃ B ∈ F, A.val ⊆ B :=
      (mem_union.mp A.property).elim (hx.covered A.val) (hd.covered A.val)
    obtain ⟨B, hb, hs⟩ := h
    exact ⟨⟨B, hb⟩, hs⟩
  choose f hsub using cover
  apply card_le_card_of_injective (f := f)
  intro A C heq
  exact Subtype.ext (eq_of_common_block hx hd A.property C.property
    (hf _ (f C).property) (heq ▸ hsub A) (hsub C))

/-- Each occupied tail point with two disjoint full classes costs at
least six deletions beyond the number of covered five-point heads. -/
theorem deletion_bound (hf : ∀ B ∈ F, B.card = 6 ∧ (∑ x ∈ B, x) = 0)
    (hx : Heads F X) (hne : X.Nonempty)
    (hd : FullClass F X D) (he : FullClass F X E) (hde : Disjoint D E) :
    X.card + 6 ≤ F.card := by
  by_contra h
  have cap {G : Finset Line} (hg : FullClass F X G) : (changed G).card ≤ 5 := by
    have := heads_add_changed_le (fun B hb => (hf B hb).1) hx hg
    omega
  obtain ⟨A, ha⟩ := hne
  obtain ⟨B, hb, hs⟩ := hx.covered A ha
  obtain ⟨hb6, hz⟩ := hf B hb
  exact no_disjoint_classes hb6 hz (hx.size A ha) hs
    hd.design (cap hd) (fun L hl => hd.avoids L hl A ha)
    he.design (cap he) (fun L hl => he.avoids L hl A ha) hde

/-- Empty families contribute zero even when there are fewer than six deletions. -/
theorem four_point_bound {d : ℕ} (q : Fin 4 → ℕ) (h : ∀ i, 0 < q i → q i + 6 ≤ d) :
    (∑ i, q i) ≤ 4 * (d - 6) := by
  calc
    _ ≤ ∑ _i : Fin 4, (d - 6) := by
      apply sum_le_sum
      intro i _
      have := h i
      omega
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]

/-- Only occupied points need two full classes. The choices may vary with i. -/
theorem four_point_exclusion (hf : ∀ B ∈ F, B.card = 6 ∧ (∑ x ∈ B, x) = 0)
    (Y : Fin 4 → Finset Line)
    (occ : ∀ i, (Y i).Nonempty → Heads F (Y i) ∧
      ∃ D E, FullClass F (Y i) D ∧ FullClass F (Y i) E ∧ Disjoint D E)
    (lo : 2 ≤ F.card) (hi : F.card ≤ 7) :
    (∑ i, (Y i).card) < F.card - 1 := by
  have h := four_point_bound (d := F.card) (fun i => (Y i).card) (by
    intro i hp
    obtain ⟨hx, D, E, hd, he, hde⟩ := occ i (card_pos.mp hp)
    exact deletion_bound hf hx (card_pos.mp hp) hd he hde)
  omega

/-- Arithmetic only. This gives no blocks, heads or designs for d = 8. -/
theorem boundary_eight :
    let q : Fin 4 → ℕ := fun _ => 2
    (∀ i, q i + 6 = 8) ∧ (∑ i, q i) = 8 ∧ 8 - 1 ≤ ∑ i, q i := by
  simp

end AutoMath.Cwc2066DeletionBound
