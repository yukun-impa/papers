import AutoMath.ZarankiewiczK44SimpleSixtySeven
import AutoMath.ZarankiewiczK44DefectProfile
import AutoMath.ZarankiewiczK44ThirtyFive

/-!
# Eight rows and 65 distinct columns

At weight 295 the five-columns give 35 distinct complementary triples.
The four-columns need 30 different quartets of load below three, one
more than the upper bound for such a family. At width 64 the same map
at weight 291 gives exactly the threshold for the residual cases.
-/

namespace AutoMath.ZarankiewiczK44Eight

open Finset
open K44Simple (R Family level Legal)
open K44Simple.ThirtyFive (room upper29 reduce29 Residual)

variable {n : ℕ}

/-- Above this bound the Roman profile would require too many fours
and fives for the unmarked incidence inequality. -/
theorem simple_upper_ge_63 (M : BMat 8 n) (lo : 63 ≤ n)
    (hf : K44Free M) (hs : Function.Injective (col M)) : ones M ≤ 4 * n + 35 := by
  have ub := (tail_upper M hf).1
  by_contra! h
  have hw : ones M = tailValue n := by unfold tailValue; split <;> omega
  have hm := (DefectProfile.incidence_bounds M hf hs).1
  rcases (roman_profile M hf (by omega) hw).alternatives with h | h <;> omega

namespace SimpleSixtyFive

private def zeros (M : BMat 8 n) (j : Fin n) : R := (col M j)ᶜ

private theorem zeros_size (M : BMat 8 n) (j : Fin n) :
    (zeros M j).card = 8 - colSize M j := by
  rw [zeros, card_compl, Fintype.card_fin]
  rfl

/-- Even with other sizes present, the fives give a legal family of
triples and the fours inject into its unsaturated quartets. -/
theorem family_bounds (M : BMat 8 n) (hf : K44Free M) (hs : Function.Injective (col M)) :
    ∃ F : Family, F ⊆ level 3 ∧ Legal F ∧ F.card = tailCount M 5 ∧ tailCount M 4 ≤ room F := by
  have inj : Function.Injective (zeros M) := by
    intro j k h
    exact hs (by simpa [zeros] using congrArg (fun X : R => Xᶜ) h)
  let J := univ.filter fun j => colSize M j = 5
  let F := J.image (zeros M)
  -- Count all columns whose zero set lies in Q, including any four
  -- with zero set exactly Q. They are all one on its complement.
  let covers (Q : R) := univ.filter fun j => zeros M j ⊆ Q
  have cap (Q : R) (hQ : Q ∈ level 4) : (covers Q).card ≤ 3 := by
    have hq : Qᶜ ∈ quads := mem_powersetCard.mpr ⟨subset_univ _, by
      rw [card_compl, Fintype.card_fin, (mem_powersetCard.mp hQ).2]⟩
    refine le_trans (card_le_card ?_) (cov_le M univ hf Qᶜ hq)
    intro j hj
    have sub : zeros M j ⊆ Q := (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_univ _, by simpa [zeros] using Finset.compl_subset_compl.mpr sub⟩
  have loads (Q : R) : K44Simple.load F Q = (J.filter fun j => zeros M j ⊆ Q).card := by
    rw [K44Simple.load, show F = J.image (zeros M) from rfl, filter_image,
      card_image_of_injective _ inj]
  refine ⟨F, ?_, ?_, card_image_of_injective J inj, ?_⟩
  · intro t ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    have h5 : colSize M j = 5 := (mem_filter.mp hj).2
    exact mem_powersetCard.mpr ⟨subset_univ _, by rw [zeros_size, h5]⟩
  · intro Q hQ
    rw [loads]
    exact (card_le_card (filter_subset_filter _ (subset_univ J))).trans (cap Q hQ)
  · refine card_le_card_of_injOn (zeros M) ?_ inj.injOn
    intro j hj
    have h4 : colSize M j = 4 := (mem_filter.mp hj).2
    have hq : zeros M j ∈ level 4 := mem_powersetCard.mpr
      ⟨subset_univ _, by rw [zeros_size, h4]⟩
    refine mem_filter.mpr ⟨hq, lt_of_lt_of_le ?_ (cap _ hq)⟩
    rw [loads]
    apply card_lt_card
    refine ⟨filter_subset_filter _ (subset_univ J), fun sub => ?_⟩
    have hm : j ∈ covers (zeros M j) := mem_filter.mpr ⟨mem_univ _, Subset.rfl⟩
    have h5 : colSize M j = 5 := (mem_filter.mp (mem_filter.mp (sub hm)).1).2
    omega

theorem defect_room (M : BMat 8 n) (lo : 64 ≤ n) (hf : K44Free M)
    (hs : Function.Injective (col M)) (hw : ones M = 4 * n + 35) :
    ∃ F : Family, F ⊆ level 3 ∧ Legal F ∧ F.card = 35 ∧ n - 35 ≤ room F := by
  obtain ⟨_,h5,h4,_⟩ := simple_defect_profile M lo hf hs hw
  obtain ⟨F,ht,hl,hc,hr⟩ := family_bounds M hf hs
  exact ⟨F, ht, hl, hc.trans h5, h4.ge.trans hr⟩

end SimpleSixtyFive

/-- No injective free matrix at width 65 can have 295 or more ones. -/
theorem simple_upper_65 (M : BMat 8 65) (hf : K44Free M) (hs : Function.Injective (col M)) :
    ones M ≤ 294 := by
  have ub := simple_upper_ge_63 M (by decide) hf hs
  by_contra! h
  obtain ⟨F,ht,hl,hc,hr⟩ := SimpleSixtyFive.defect_room M (by decide) hf hs (by omega)
  have := upper29 F ht hl hc
  omega

/-- The exact maximum with pairwise distinct column supports at width 65. -/
theorem simple_exact_65 :
    (∃ M : BMat 8 65, K44Free M ∧ Function.Injective (col M) ∧ ones M = 294) ∧
      ∀ M : BMat 8 65, K44Free M → Function.Injective (col M) → ones M ≤ 294 :=
  ⟨simple_lower_64_67 65 (by decide) (by decide), simple_upper_65⟩

/-- At width 64 the same obstruction leaves three normalized cases. -/
theorem simple_64_residual (M : BMat 8 64) (hf : K44Free M)
    (hs : Function.Injective (col M)) (hw : ones M = 291) :
    ∃ k ∈ [15,113,23], ∃ G, Residual k G := by
  obtain ⟨F,ht,hl,hc,hr⟩ := SimpleSixtyFive.defect_room M (by decide) hf hs hw
  exact reduce29 F ht hl hc hr

/-- Excluding just these cases would settle the adjacent width. -/
theorem simple_exact_64_of_no_residual (exclude : ∀ k ∈ [15,113,23], ∀ G, ¬ Residual k G) :
    (∃ M : BMat 8 64, K44Free M ∧ Function.Injective (col M) ∧ ones M = 290) ∧
      ∀ M : BMat 8 64, K44Free M → Function.Injective (col M) → ones M ≤ 290 := by
  refine ⟨simple_lower_64_67 64 (by decide) (by decide), fun M hf hs => ?_⟩
  have ub := simple_upper_ge_63 M (by decide) hf hs
  by_contra! h
  obtain ⟨k,hk,G,hG⟩ := simple_64_residual M hf hs (by omega)
  exact exclude k hk G hG

end AutoMath.ZarankiewiczK44Eight
