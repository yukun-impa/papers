import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.Pi
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic

/-!
# Nonzero line sums in a 2-(16,4,1) design

The points carry four-bit labels. No compatibility between the labels and the
design is assumed. Count the lines through a point and those parallel to a
given line, then sum the labels over each of these two families.
-/

namespace AutoMath.Cwc2066SixLines

open Finset

abbrev Point := Fin 4 → ZMod 2
abbrev Line := Finset Point

structure IsDesign (D : Finset Line) : Prop where
  size : ∀ L ∈ D, L.card = 4
  pair : ∀ x y : Point, x ≠ y → ∃! L, L ∈ D ∧ x ∈ L ∧ y ∈ L

def through (D : Finset Line) (x : Point) := D.filter fun L => x ∈ L

def parallelClass (D : Finset Line) (L : Line) :=
  D.filter fun M => M = L ∨ Disjoint L M

variable {D : Finset Line} {L M : Line} {x y : Point}

lemma IsDesign.card_pair (h : IsDesign D) (hxy : x ≠ y) :
    (through (through D x) y).card = 1 := by
  rw [card_eq_one_iff_existsUnique]
  simpa only [through, mem_filter, and_assoc] using h.pair x y hxy

lemma IsDesign.meet_unique (h : IsDesign D) (hL : L ∈ D) (hM : M ∈ D) (hne : M ≠ L) :
    {x | x ∈ L ∧ x ∈ M}.Subsingleton := by
  intro x hx y hy
  by_contra hxy
  exact hne ((h.pair x y hxy).unique ⟨hM, hx.2, hy.2⟩ ⟨hL, hx.1, hy.1⟩)

/-- Count incidences between the other fifteen points and the lines through x. -/
theorem IsDesign.five_through (h : IsDesign D) (x : Point) :
    (through D x).card = 5 := by
  have count : (univ.erase x).card * 1 = (through D x).card * 3 := by
    apply card_mul_eq_card_mul (fun y M => y ∈ M)
    · intro y hy
      exact h.card_pair (mem_erase.mp hy).1.symm
    · intro M hM
      obtain ⟨hm, hx⟩ := mem_filter.mp hM
      have e : ((univ.erase x).filter fun y => y ∈ M) = M.erase x := by
        ext y
        simp
      change ((univ.erase x).filter fun y => y ∈ M).card = 3
      rw [e, card_erase_of_mem hx, h.size M hm]
  rw [card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fun, ZMod.card,
    Fintype.card_fin] at count
  omega

/-- Each point outside L lies on exactly one disjoint line. The four points
of L account for four different lines through the exterior point. -/
theorem IsDesign.one_parallel (h : IsDesign D) (hL : L ∈ D) (x : Point) :
    (through (parallelClass D L) x).card = 1 := by
  by_cases hx : x ∈ L
  · rw [card_eq_one_iff_existsUnique]
    refine ⟨L, mem_filter.mpr ⟨mem_filter.mpr ⟨hL, Or.inl rfl⟩, hx⟩, ?_⟩
    intro M hM
    obtain ⟨hm, hxm⟩ := mem_filter.mp hM
    exact (mem_filter.mp hm).2.resolve_right fun hd => disjoint_left.mp hd hx hxm
  let T := (through D x).filter fun M => ¬ Disjoint L M
  have count : L.card * 1 = T.card * 1 := by
    apply card_mul_eq_card_mul (fun y M => y ∈ M)
    · intro y hy
      have e : through T y = through (through D x) y := by
        ext M
        simp only [through, T, mem_filter]
        exact ⟨fun ⟨⟨hm, _⟩, hym⟩ => ⟨hm, hym⟩,
          fun ⟨hm, hym⟩ => ⟨⟨hm, not_disjoint_iff.mpr ⟨y, hy, hym⟩⟩, hym⟩⟩
      change (through T y).card = 1
      rw [e, h.card_pair (show x ≠ y from fun he => hx (he ▸ hy))]
    · intro M hM
      obtain ⟨hm, hmeet⟩ := mem_filter.mp hM
      obtain ⟨hmD, hxm⟩ := mem_filter.mp hm
      have hne : M ≠ L := fun he => hx (he ▸ hxm)
      obtain ⟨y, hy, hym⟩ := not_disjoint_iff.mp hmeet
      rw [card_eq_one_iff_existsUnique]
      refine ⟨y, mem_filter.mpr ⟨hy, hym⟩, fun z hz => ?_⟩
      exact h.meet_unique hL hmD hne (mem_filter.mp hz) ⟨hy, hym⟩
  have e : through (parallelClass D L) x = (through D x).filter (Disjoint L) := by
    ext M
    simp only [through, parallelClass, mem_filter]
    exact ⟨fun ⟨⟨hm, hp⟩, hxm⟩ => ⟨⟨hm, hxm⟩, hp.resolve_left fun he => hx (he ▸ hxm)⟩,
      fun ⟨⟨hm, hxm⟩, hd⟩ => ⟨⟨hm, Or.inr hd⟩, hxm⟩⟩
  have split := card_filter_add_card_filter_not (s := through D x) (Disjoint L)
  rw [← e, h.five_through x] at split
  rw [h.size L hL] at count
  change (through (parallelClass D L) x).card + T.card = 5 at split
  omega

/-- Each bit takes each value eight times among the sixteen points. -/
lemma sum_points : (∑ x : Point, x) = 0 := by
  funext i
  rw [Finset.sum_apply]
  refine (sum_fiberwise' univ (fun x : Point => x i) id).symm.trans ?_
  apply sum_eq_zero
  intro b _
  have count : (univ.filter fun x : Point => x i = b).card = 8 := by
    refine (Fintype.card_filter_piFinset_const_eq_of_mem univ i (mem_univ b)).trans ?_
    rw [card_univ, ZMod.card, Fintype.card_fin]
    decide
  rw [sum_const, count, show 8 = 4 * 2 by decide, mul_smul,
    ZModModule.char_nsmul_eq_zero 2, smul_zero]

/-- In a pencil or a parallel class each label occurs once or five times,
so the line sums add to zero. A nonzero sum cannot occur alone. -/
lemma another_nonzero {S : Finset Line} (degrees : ∀ x, (through S x).card = 1 ∨
    (through S x).card = 5) (hL : L ∈ S) (hn : (∑ x ∈ L, x) ≠ 0) :
    ∃ M ∈ S, M ≠ L ∧ (∑ x ∈ M, x) ≠ 0 := by
  have total : (∑ M ∈ S, ∑ x ∈ M, x) = 0 := calc
    _ = ∑ x : Point, ∑ _M ∈ through S x, x := by
      apply sum_comm' (f := fun _ x => x)
      intro M x
      simp [through]
    _ = ∑ x : Point, x := by
      refine sum_congr rfl fun x _ => ?_
      rw [sum_const]
      rcases degrees x with hx | hx
      · rw [hx, one_smul]
      · rw [hx, show 5 = 2 * 2 + 1 by decide, add_smul, mul_smul,
          ZModModule.char_nsmul_eq_zero 2 x, smul_zero, zero_add, one_smul]
    _ = 0 := sum_points
  by_contra h
  apply hn
  rw [← total]
  exact (sum_eq_single_of_mem L hL fun M hm hne =>
    by_contra fun hsum => h ⟨M, hm, hne, hsum⟩).symm

/-- One nonzero four-bit sum forces at least six nonzero sums in any
2-(16,4,1) design on the four-bit vectors. -/
theorem six_nonzero (h : IsDesign D) (hL : L ∈ D) (hn : (∑ x ∈ L, x) ≠ 0) :
    6 ≤ (D.filter fun M => (∑ x ∈ M, x) ≠ 0).card := by
  let changed := D.filter fun M => (∑ x ∈ M, x) ≠ 0
  have hp : L ∈ parallelClass D L := mem_filter.mpr ⟨hL, Or.inl rfl⟩
  obtain ⟨M, hm, hne, hsum⟩ := another_nonzero (fun x => Or.inl (h.one_parallel hL x)) hp hn
  obtain ⟨hmD, hor⟩ := mem_filter.mp hm
  have hd := hor.resolve_left hne
  -- After removing L and the disjoint witness M, each point on L still
  -- needs a witness. Pair uniqueness prevents any sharing of witnesses.
  have four : L.card ≤ ((changed.erase L).erase M).card := by
    apply card_le_card_of_forall_subsingleton (fun x N => x ∈ N)
    · intro x hx
      have ht : L ∈ through D x := mem_filter.mpr ⟨hL, hx⟩
      have deg : ∀ y, (through (through D x) y).card = 1 ∨
          (through (through D x) y).card = 5 := by
        intro y
        by_cases he : x = y
        · subst y
          right
          simpa [through, filter_filter] using h.five_through x
        exact Or.inl (h.card_pair he)
      obtain ⟨N, htN, hNL, hnN⟩ := another_nonzero deg ht hn
      obtain ⟨hN, hxN⟩ := mem_filter.mp htN
      have hNM : N ≠ M := fun he => disjoint_left.mp hd hx (he ▸ hxN)
      exact ⟨N, mem_erase.mpr ⟨hNM, mem_erase.mpr ⟨hNL, mem_filter.mpr ⟨hN, hnN⟩⟩⟩, hxN⟩
    · intro N hN
      obtain ⟨hneL, hnC⟩ := mem_erase.mp (mem_erase.mp hN).2
      exact h.meet_unique hL (mem_filter.mp hnC).1 hneL
  have h1 := card_erase_add_one (show L ∈ changed from mem_filter.mpr ⟨hL, hn⟩)
  have h2 := card_erase_add_one (show M ∈ changed.erase L from
    mem_erase.mpr ⟨hne, mem_filter.mpr ⟨hmD, hsum⟩⟩)
  rw [h.size L hL] at four
  change 6 ≤ changed.card
  omega

end AutoMath.Cwc2066SixLines
