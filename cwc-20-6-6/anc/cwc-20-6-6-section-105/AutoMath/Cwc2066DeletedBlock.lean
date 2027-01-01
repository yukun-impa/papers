import AutoMath.Cwc2066CommonLine

/-!
# Two full tail-pair classes and a five-point head

Take any five points X of a zero-sum six-set B in F₂⁴. Equal sums on
different pairs would leave a zero-sum pair in B. Translating X by its
sum preserves these pair sums and centers X. The designs are closed
under this same translation as soon as at most five lines per design
have nonzero sum.
-/

namespace AutoMath.Cwc2066DeletedBlock

open Finset AutoMath.Cwc2066SixLines AutoMath.Cwc2066Translations AutoMath.Cwc2066CommonLine

variable {B X P : Line} {D E : Finset Line}

private lemma pair_from_endpoint (hp : P.card = 2) {a : Point} (ha : a ∈ P) :
    P = {a, a + ∑ x ∈ P, x} := by
  obtain ⟨b, hb⟩ := card_eq_one.mp (show (P.erase a).card = 1 by
    rw [card_erase_of_mem ha, hp])
  have h : (∑ x ∈ P, x) = a + b := by
    rw [← add_sum_erase P (fun x => x) ha, hb, sum_singleton]
  rw [h, CharTwo.add_cancel_left, ← hb, insert_erase ha]

/-- All pairs in the entire six-set have different sums. -/
theorem pair_sum_injective (hb : B.card = 6) (hz : (∑ x ∈ B, x) = 0) :
    Set.InjOn (fun P : Line => ∑ x ∈ P, x) (B.powersetCard 2) := by
  intro P hP Q hQ h
  obtain ⟨hp, cp⟩ := mem_powersetCard.mp hP
  obtain ⟨hq, cq⟩ := mem_powersetCard.mp hQ
  change (∑ x ∈ P, x) = ∑ x ∈ Q, x at h
  by_contra hne
  have hd : Disjoint P Q := by
    apply disjoint_left.mpr
    intro a ha ha'
    apply hne
    exact (pair_from_endpoint cp ha).trans (by rw [h]; exact (pair_from_endpoint cq ha').symm)
  have sub : P ∪ Q ⊆ B := union_subset hp hq
  obtain ⟨u, v, huv, he⟩ := card_eq_two.mp (show (B \ (P ∪ Q)).card = 2 by
    rw [card_sdiff_of_subset sub, hb, card_union_of_disjoint hd, cp, cq])
  rw [← sum_sdiff sub, he, sum_pair huv, sum_union hd, h, CharTwo.add_self_eq_zero,
    add_zero, CharTwo.add_eq_zero] at hz
  exact huv hz

def pairSums (X : Line) : Line := (X.powersetCard 2).image (fun P => ∑ x ∈ P, x)

lemma ten_pair_sums (hb : B.card = 6) (hz : (∑ x ∈ B, x) = 0)
    (hx : X.card = 5) (hs : X ⊆ B) : (pairSums X).card = 10 := by
  have hinj := (pair_sum_injective hb hz).mono (coe_subset.mpr (powersetCard_mono hs))
  rw [pairSums, card_image_iff.mpr hinj, card_powersetCard, hx]
  decide

private lemma shift_injective (t : Point) : Function.Injective (t + ·) :=
  fun _ _ h => add_left_cancel h

lemma translate_card (t : Point) (X : Line) : (translate t X).card = X.card :=
  card_image_of_injective X (shift_injective t)

lemma translate_twice (t : Point) (X : Line) : translate t (translate t X) = X := by
  simp only [translate, image_image, Function.comp_def, CharTwo.add_cancel_left, image_id']

lemma sum_translate (t : Point) (X : Line) :
    (∑ x ∈ translate t X, x) = X.card • t + ∑ x ∈ X, x := by
  rw [translate, sum_image (shift_injective t).injOn, sum_add_distrib, sum_const]

lemma centered_sum (hx : X.card = 5) : (∑ x ∈ translate (∑ y ∈ X, y) X, x) = 0 := by
  rw [sum_translate, hx, show 5 = 2 * 2 + 1 by decide, add_smul, mul_smul,
    ZModModule.char_nsmul_eq_zero 2 (∑ y ∈ X, y), smul_zero, zero_add, one_smul,
    CharTwo.add_self_eq_zero]

private lemma pairSums_subset (t : Point) (X : Line) :
    pairSums X ⊆ pairSums (translate t X) := by
  intro u hu
  obtain ⟨P, hp, rfl⟩ := mem_image.mp hu
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp hp
  refine mem_image.mpr ⟨translate t P, mem_powersetCard.mpr
    ⟨image_subset_image hs, (translate_card t P).trans hc⟩, ?_⟩
  rw [sum_translate, hc, two_nsmul, CharTwo.add_self_eq_zero, zero_add]

/-- A shift contributes twice to every pair, so it preserves the set of sums. -/
theorem pairSums_translate (t : Point) (X : Line) :
    pairSums (translate t X) = pairSums X := by
  apply Subset.antisymm _ (pairSums_subset t X)
  simpa only [translate_twice] using pairSums_subset t (translate t X)

lemma all_zero (hd : IsDesign D) (hc : (D.filter fun M => (∑ x ∈ M, x) ≠ 0).card ≤ 5) :
    ∀ M ∈ D, (∑ x ∈ M, x) = 0 := by
  intro M hm
  by_contra hn
  exact (by decide : ¬ 6 ≤ 5) ((six_nonzero hd hm hn).trans hc)

/-- Translate the intersection back to X. The shifted line belongs to
the same design by the description of its parallel class. -/
lemma avoids_translate (hd : IsDesign D) (hz : ∀ M ∈ D, (∑ y ∈ M, y) = 0)
    (hs : ∀ M ∈ D, (M ∩ X).card ≤ 2) (t : Point) :
    ∀ M ∈ D, (M ∩ translate t X).card ≤ 2 := by
  intro M hm
  have ht : translate t M ∈ parallelClass D M := by
    rw [parallelClass_eq_translates hd hz hm]
    exact mem_image.mpr ⟨t, mem_univ _, rfl⟩
  have hi : translate t (M ∩ translate t X) = translate t M ∩ translate t (translate t X) :=
    image_inter _ _ (shift_injective t)
  rw [← translate_card t (M ∩ translate t X), hi, translate_twice]
  exact hs _ (mem_filter.mp ht).1

/-- Two disjoint full classes cannot both avoid triples of a five-subset
of a zero-sum six-set if each class has at most five nonzero line sums. -/
theorem no_disjoint_classes (hb : B.card = 6) (hz : (∑ x ∈ B, x) = 0)
    (hx : X.card = 5) (hs : X ⊆ B)
    (hd : IsDesign D) (hc : (D.filter fun M => (∑ x ∈ M, x) ≠ 0).card ≤ 5)
    (ha : ∀ M ∈ D, (M ∩ X).card ≤ 2)
    (he : IsDesign E) (hf : (E.filter fun M => (∑ x ∈ M, x) ≠ 0).card ≤ 5)
    (hg : ∀ M ∈ E, (M ∩ X).card ≤ 2) : ¬ Disjoint D E := by
  let t := ∑ x ∈ X, x
  have hp : (pairSums (translate t X)).card = 10 := by
    rw [pairSums_translate, ten_pair_sums hb hz hx hs]
  have hD := all_zero hd hc
  have hE := all_zero he hf
  obtain ⟨L, hL, hL', _⟩ := common_line ((translate_card t X).trans hx) (centered_sum hx) hp
    hd hD (avoids_translate hd hD ha t) he hE (avoids_translate he hE hg t)
  exact not_disjoint_iff.mpr ⟨L, hL, hL'⟩

end AutoMath.Cwc2066DeletedBlock
