import AutoMath.Cwc2066SixLines
import Mathlib.Algebra.CharP.Pi
import Mathlib.Algebra.CharP.Two

/-!
# Translations in a zero-sum 2-(16,4,1) design

Use the four-bit labels only through their sums. A line and a disjoint
translate form an affine hyperplane. Parity of intersections forces the
contained design lines to partition this hyperplane.
-/

namespace AutoMath.Cwc2066Translations

open Finset AutoMath.Cwc2066SixLines

variable {D E : Finset Line} {L M H : Line} {x a t : Point}

def translate (t : Point) (L : Line) : Line := L.image (t + ·)

private lemma mem_translate : x ∈ translate t L ↔ t + x ∈ L := by
  constructor
  · intro h
    obtain ⟨y, hy, rfl⟩ := mem_image.mp h
    rwa [CharTwo.add_cancel_left]
  · exact fun h => mem_image.mpr ⟨t + x, h, CharTwo.add_cancel_left t x⟩

private lemma card_translate (t : Point) (L : Line) : (translate t L).card = L.card :=
  card_image_of_injective L (fun _ _ h => add_left_cancel h)

-- Over F₂, nonempty affine subspaces are exactly the sets closed under triple sums.
private def TripleClosed (S : Line) : Prop :=
  ∀ ⦃u v w : Point⦄, u ∈ S → v ∈ S → w ∈ S → u + v + w ∈ S

private lemma line_closed (hc : L.card = 4) (hz : (∑ y ∈ L, y) = 0) :
    TripleClosed L := by
  intro u v w hu hv hw
  by_cases huv : u = v
  · rwa [huv, CharTwo.add_self_eq_zero, zero_add]
  by_cases huw : u = w
  · rwa [huw, add_comm w v, CharTwo.add_cancel_right]
  by_cases hvw : v = w
  · rwa [hvw, CharTwo.add_cancel_right]
  have sub : {u, v, w} ⊆ L := by simp [insert_subset_iff, singleton_subset_iff, hu, hv, hw]
  obtain ⟨z, hz'⟩ := card_eq_one.mp (show (L \ {u, v, w}).card = 1 by
    rw [card_sdiff_of_subset sub, hc]
    simp [huv, huw, hvw])
  rw [← sum_sdiff sub, hz', sum_singleton, CharTwo.add_eq_zero] at hz
  have hm : z ∈ L := (mem_sdiff.mp (show z ∈ L \ {u, v, w} by simp [hz'])).1
  simpa [hz, huv, huw, hvw, add_assoc] using hm

private lemma TripleClosed.disjoint (h : TripleClosed L) (ha : a ∈ L) (hx : x ∉ L) :
    Disjoint L (translate (x + a) L) := by
  apply disjoint_left.mpr
  intro y hy hty
  apply hx
  have he := h (mem_translate.mp hty) hy ha
  rwa [CharTwo.add_cancel_right, CharTwo.add_cancel_right] at he

private lemma TripleClosed.union_translate (h : TripleClosed L) (t : Point) :
    TripleClosed (L ∪ translate t L) := by
  let S := L ∪ translate t L
  have toggle {y : Point} (hy : y ∈ S) : t + y ∈ S := by
    simp only [S, mem_union, mem_translate, CharTwo.add_cancel_left] at hy ⊢
    exact hy.symm
  -- Each argument of a triple sum can independently be shifted by t.
  have step (s : Point) (hs : ∀ y ∈ L, s + y ∈ S) : ∀ y ∈ S, s + y ∈ S := by
    intro y hy
    rcases mem_union.mp hy with hy | hy
    · exact hs y hy
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    rw [add_left_comm]
    exact toggle (hs z hz)
  intro u v w hu hv hw
  refine step (u + v) ?_ w hw
  intro z hz
  rw [add_right_comm]
  refine step (u + z) ?_ v hv
  intro y hy
  rw [add_comm u z, add_right_comm]
  refine step (z + y) ?_ u hu
  exact fun b hb => mem_union_left _ (h hz hy hb)

-- An eight-point affine set has just one other coset.
private lemma TripleClosed.compl (h : TripleClosed H) (hc : H.card = 8) :
    TripleClosed Hᶜ := by
  have hc' : Hᶜ.card = 8 := by
    rw [card_compl, hc, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    decide
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < H.card by omega)
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < Hᶜ.card by omega)
  have hd := h.disjoint ha (mem_compl.mp hx)
  have he : translate (x + a) H = Hᶜ := by
    apply eq_of_subset_of_card_le
    · exact fun y hy => mem_compl.mpr (fun hmem => disjoint_left.mp hd hmem hy)
    · rw [card_translate, hc, hc']
  rw [← he]
  intro u v w hu hv hw
  rw [mem_translate] at hu hv hw ⊢
  have ht := h hu hv hw
  rwa [add_add_add_comm (x + a) u (x + a) v, CharTwo.add_self_eq_zero,
    zero_add, add_left_comm] at ht

-- Three distinct common points force their fourth point in both sets.
private lemma TripleClosed.inter_ne_three (h : TripleClosed H) (g : TripleClosed M) :
    (H ∩ M).card ≠ 3 := by
  intro hc
  obtain ⟨u, v, w, huv, huw, hvw, he⟩ := card_eq_three.mp hc
  have hu := mem_inter.mp (show u ∈ H ∩ M by simp [he])
  have hv := mem_inter.mp (show v ∈ H ∩ M by simp [he])
  have hw := mem_inter.mp (show w ∈ H ∩ M by simp [he])
  have hs : u + v + w ∈ H ∩ M := mem_inter.mpr ⟨h hu.1 hv.1 hw.1, g hu.2 hv.2 hw.2⟩
  rw [he, mem_insert, mem_insert, mem_singleton] at hs
  rcases hs with e | e | e
  · rw [add_assoc, add_eq_left, CharTwo.add_eq_zero] at e
    exact hvw e
  · rw [add_comm u v, add_assoc, add_eq_left, CharTwo.add_eq_zero] at e
    exact huw e
  · rw [add_eq_right, CharTwo.add_eq_zero] at e
    exact huv e

private lemma even_inter (h : TripleClosed H) (hc : H.card = 8) (g : TripleClosed M)
    (hm : M.card = 4) : (H ∩ M).card = 0 ∨ (H ∩ M).card = 2 ∨ (H ∩ M).card = 4 := by
  have ht := card_inter_add_card_sdiff M H
  rw [sdiff_eq_inter_compl, inter_comm M H, inter_comm M Hᶜ, hm] at ht
  have h₁ := h.inter_ne_three g
  have h₂ := (h.compl hc).inter_ne_three g
  omega

-- The seven other points of H contribute one per incident line and
-- two more for each line contained in H. Thus 7 = 5 + 2k.
private lemma unique_inside (hd : IsDesign D) (hz : ∀ M ∈ D, (∑ y ∈ M, y) = 0)
    (h : TripleClosed H) (hc : H.card = 8) (hx : x ∈ H) :
    ∃! M, M ∈ through D x ∧ M ⊆ H := by
  have count : (∑ M ∈ through D x, ((if M ⊆ H then 2 else 0) + 1 : ℕ)) = 7 := calc
    _ = ∑ M ∈ through D x, ((H.erase x).filter fun y => y ∈ M).card := by
      refine sum_congr rfl fun M hM => ?_
      obtain ⟨hm, hxm⟩ := mem_filter.mp hM
      have h4 := hd.size M hm
      have hi : x ∈ H ∩ M := mem_inter.mpr ⟨hx, hxm⟩
      rw [filter_erase, filter_mem_eq_inter, card_erase_of_mem hi]
      by_cases hs : M ⊆ H
      · rw [ite_eq_left hs, inter_eq_right.mpr hs, h4]
      have hp := card_pos.mpr ⟨x, hi⟩
      have hn : (H ∩ M).card ≠ 4 := fun e =>
        hs (inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right (by omega)))
      have he := even_inter h hc (line_closed h4 (hz M hm)) h4
      rw [ite_eq_right hs]
      omega
    _ = ∑ y ∈ H.erase x, (through (through D x) y).card :=
      (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := H.erase x) (t := through D x) (fun y M => y ∈ M)).symm
    _ = ∑ _y ∈ H.erase x, 1 :=
      sum_congr rfl fun _ hy => hd.card_pair (mem_erase.mp hy).1.symm
    _ = 7 := by rw [sum_const, card_erase_of_mem hx, hc]; decide
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, hd.five_through,
    Nat.nsmul_eq_mul, Nat.nsmul_eq_mul] at count
  have one : ((through D x).filter fun M => M ⊆ H).card = 1 := by omega
  simpa only [mem_filter] using card_eq_one_iff_existsUnique.mp one

-- For x outside L, L and its translate through x are the two halves of H.
-- The contained line at x cannot touch L, by uniqueness at every point of L.
private lemma translate_through (hd : IsDesign D) (hz : ∀ M ∈ D, (∑ y ∈ M, y) = 0)
    (hL : L ∈ D) (ha : a ∈ L) (x : Point) :
    translate (x + a) L ∈ through (parallelClass D L) x := by
  have h := line_closed (hd.size L hL) (hz L hL)
  have hxt : x ∈ translate (x + a) L := by
    rwa [mem_translate, add_comm x a, CharTwo.add_cancel_right]
  refine mem_filter.mpr ⟨?_, hxt⟩
  by_cases hx : x ∈ L
  · have he : translate (x + a) L = L := by
      apply eq_of_subset_of_card_le _ (card_translate _ _).ge
      intro y hy
      obtain ⟨z, hz', rfl⟩ := mem_image.mp hy
      exact h hx ha hz'
    rw [he]
    exact mem_filter.mpr ⟨hL, Or.inl rfl⟩
  let H := L ∪ translate (x + a) L
  have hdj := h.disjoint ha hx
  have hc : H.card = 8 := by
    rw [card_union_of_disjoint hdj, card_translate, hd.size L hL]
  have inside := fun {y : Point} (hy : y ∈ H) =>
    unique_inside hd hz (h.union_translate (x + a)) hc hy
  obtain ⟨M, ⟨hM, hMH⟩, _⟩ := inside (mem_union_right L hxt)
  obtain ⟨hm, hxm⟩ := mem_filter.mp hM
  have sub : M ⊆ translate (x + a) L := by
    intro y hy
    apply (mem_union.mp (hMH hy)).resolve_left
    intro hyL
    have he : M = L := (inside (hMH hy)).unique
      ⟨mem_filter.mpr ⟨hm, hy⟩, hMH⟩ ⟨mem_filter.mpr ⟨hL, hyL⟩, subset_union_left⟩
    exact hx (he ▸ hxm)
  have he := eq_of_subset_of_card_le sub (by rw [card_translate, hd.size L hL, hd.size M hm])
  exact mem_filter.mpr ⟨he ▸ hm, Or.inr hdj⟩

/-- The parallel class of any line is exactly its set of additive translates. -/
theorem parallelClass_eq_translates (hd : IsDesign D) (hz : ∀ M ∈ D, (∑ y ∈ M, y) = 0)
    (hL : L ∈ D) :
    parallelClass D L = univ.image (fun t : Point => translate t L) := by
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < L.card by rw [hd.size L hL]; decide)
  ext M
  constructor
  · intro hp
    have hm := (mem_filter.mp hp).1
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < M.card by rw [hd.size M hm]; decide)
    have one := card_eq_one_iff_existsUnique.mp (hd.one_parallel hL x)
    exact mem_image.mpr ⟨x + a, mem_univ _, one.unique (translate_through hd hz hL ha x)
      (mem_filter.mpr ⟨hp, hx⟩)⟩
  · intro ht
    obtain ⟨t, _, rfl⟩ := mem_image.mp ht
    have hp := (mem_filter.mp (translate_through hd hz hL ha (t + a))).1
    rwa [CharTwo.add_cancel_right] at hp

/-- There are exactly four distinct translates, since the class partitions 16 points. -/
theorem four_translates (hd : IsDesign D) (hz : ∀ M ∈ D, (∑ y ∈ M, y) = 0) (hL : L ∈ D) :
    (univ.image (fun t : Point => translate t L)).card = 4 := by
  rw [← parallelClass_eq_translates hd hz hL]
  have count : (univ : Finset Point).card * 1 = (parallelClass D L).card * 4 := by
    apply card_mul_eq_card_mul (fun y M => y ∈ M)
    · exact fun y _ => hd.one_parallel hL y
    · intro M hM
      change (univ.filter fun y => y ∈ M).card = 4
      rw [filter_mem_eq_inter, univ_inter, hd.size M (mem_filter.mp hM).1]
  rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at count
  omega

private lemma from_pencil (hd : IsDesign D) (hz : ∀ M ∈ D, (∑ y ∈ M, y) = 0) :
    D = (through D 0).biUnion fun L => univ.image (fun t : Point => translate t L) := by
  ext M
  rw [mem_biUnion]
  constructor
  · intro hm
    obtain ⟨L, hL, _⟩ := card_eq_one_iff_existsUnique.mp (hd.one_parallel hm 0)
    obtain ⟨hp, h0⟩ := mem_filter.mp hL
    obtain ⟨hl, hor⟩ := mem_filter.mp hp
    refine ⟨L, mem_filter.mpr ⟨hl, h0⟩, ?_⟩
    rw [← parallelClass_eq_translates hd hz hl]
    exact mem_filter.mpr ⟨hm, hor.imp Eq.symm (fun h => h.symm)⟩
  · rintro ⟨L, hL, hp⟩
    rw [← parallelClass_eq_translates hd hz (mem_filter.mp hL).1] at hp
    exact (mem_filter.mp hp).1

/-- For two zero-sum designs the five lines through zero determine the whole design. -/
theorem eq_of_same_pencil (hd : IsDesign D) (hz : ∀ M ∈ D, (∑ y ∈ M, y) = 0)
    (he : IsDesign E) (hw : ∀ M ∈ E, (∑ y ∈ M, y) = 0)
    (hp : through D 0 = through E 0) : D = E := by
  exact (from_pencil hd hz).trans (by rw [hp, ← from_pencil he hw])

end AutoMath.Cwc2066Translations
