import AutoMath.ZarankiewiczK44DefectProfile
import AutoMath.ZarankiewiczK44FaceExchanges

/-!
# A marked pair excludes the six at width 74

Omit the marked pair B. On each of the other 27 pairs charge five per
incidence, plus one more on the 15 pairs disjoint from B. The latter
correction combines exactly with the coincidences between B and triples.
-/

namespace AutoMath.ZarankiewiczK44Eight.MarkedCross

open Finset DefectProfile FaceExchanges

/-- Pair degrees restricted to the points of X. -/
private theorem degrees (F : Family) (X : R) :
    ∑ A ∈ X.powersetCard 2, deg F A = ∑ t ∈ F, (t ∩ X).card.choose 2 := by
  simp only [deg, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← card_filter, ← card_powersetCard]
  congr 1
  ext A
  simp only [mem_filter, mem_powersetCard, subset_inter_iff]
  tauto

/-- Twice the pair moment pays 5d − 9 on crossing pairs and 6d − 12
on pairs disjoint from the mark. -/
private theorem slopes (d : ℕ) (off : Prop) [Decidable off] :
    5 * d + (if off then d else 0) ≤ 2 * d.choose 2 + 9 + (if off then 3 else 0) := by
  induction d with
  | zero => simp
  | succ d ih =>
    by_cases h : d < 3
    · by_cases ho : off <;> simp only [ho, ↓reduceIte] <;> interval_cases d <;> decide
    have step : (d+1).choose 2 = d + d.choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
    rw [step]
    split_ifs at * <;> omega

private theorem pair_bound (F : Family) (ht : F ⊆ level 3) (B : R) (hb : B.card = 2) :
    15 * F.card + (∑ A ∈ Bᶜ.powersetCard 2, deg F A) ≤
      2 * (∑ Q ∈ level 4, (DefectProfile.load F Q).choose 2) + 5 * deg F B + 288 := by
  have mem : B ∈ level 2 := mem_powersetCard.mpr ⟨subset_univ _, hb⟩
  have off : ((level 2).erase B).filter (· ⊆ Bᶜ) = Bᶜ.powersetCard 2 := by
    ext A
    simp only [mem_filter, mem_erase, mem_powersetCard, subset_univ, true_and]
    refine ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨?_, h.2⟩, h.1⟩⟩
    rintro rfl
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < A.card by omega)
    exact mem_compl.mp (h.1 hi) hi
  have h := sum_le_sum (s := (level 2).erase B) fun A _ => slopes (deg F A) (A ⊆ Bᶜ)
  rw [sum_add_distrib, ← mul_sum, ← sum_filter, sum_add_distrib, sum_add_distrib,
    ← mul_sum, sum_const, smul_eq_mul, ← sum_filter, off, sum_const, smul_eq_mul,
    card_erase_of_mem mem, show (level 2).card = 28 by decide,
    card_powersetCard, card_compl, Fintype.card_fin, hb, show Nat.choose (8-2) 2 = 15 by decide] at h
  have hd := sum_erase_add (level 2) (deg F) mem
  have total : ∑ A ∈ level 2, deg F A = F.card * 3 := by
    rw [degrees, sum_const_nat (m := 3)]
    intro t h
    rw [inter_univ, (mem_powersetCard.mp (ht h)).2]
    decide
  rw [total] at hd
  have hm := sum_erase_add (level 2) (fun A => (deg F A).choose 2) mem
  rw [moment F ht] at hm
  omega

/-- According as t meets B in zero, one or two points, its disjoint
pair count is 3, 1, 0 and its number of common quartets is 0, 1, 5. -/
private theorem contribution (B t : R) (hb : B.card = 2) (ht : t.card = 3) :
    (t ∩ Bᶜ).card.choose 2 + 2 * ((level 4).filter (B ∪ t ⊆ ·)).card =
      3 + 7 * (if B ⊆ t then 1 else 0) := by
  have hd := card_sdiff_add_card_inter t B
  rw [sdiff_eq_inter_compl, inter_comm t B] at hd
  have hu := card_inter_add_card_union B t
  have hsize : (t ∩ Bᶜ).card + 2 = (B ∪ t).card := by omega
  have count (S : R) (hs : S.card ≤ 4) :
      ((level 4).filter (S ⊆ ·)).card = (8-S.card).choose (4-S.card) := by
    simpa using card_filter_powersetCard_subset S (univ : R) 4 (subset_univ _) hs
  by_cases h : B ⊆ t
  · rw [Finset.union_eq_right.mpr h] at hsize ⊢
    rw [count _ (by omega), ht, show (t ∩ Bᶜ).card = 1 by omega, ite_eq_left h]
    decide
  rw [ite_eq_right h]
  have lt : t.card < (B ∪ t).card :=
    card_lt_card ⟨subset_union_right, fun hs => h (subset_union_left.trans hs)⟩
  by_cases small : (B ∪ t).card ≤ 4
  · rw [count _ small, show (B ∪ t).card = 4 by omega, show (t ∩ Bᶜ).card = 2 by omega]
    decide
  have empty : (level 4).filter (B ∪ t ⊆ ·) = ∅ :=
    filter_eq_empty_iff.mpr fun Q hq sub =>
      small ((card_le_card sub).trans_eq (mem_powersetCard.mp hq).2)
  rw [empty, show (t ∩ Bᶜ).card = 3 by omega]
  decide

private theorem correction (F : Family) (ht : F ⊆ level 3) (B : R) (hb : B.card = 2) :
    (∑ A ∈ Bᶜ.powersetCard 2, deg F A) +
      2 * (∑ Q ∈ level 4, if B ⊆ Q then DefectProfile.load F Q else 0) =
      F.card * 3 + 7 * deg F B := by
  have eq : (∑ t ∈ F, ((level 4).filter (B ∪ t ⊆ ·)).card) =
      ∑ Q ∈ level 4, if B ⊆ Q then DefectProfile.load F Q else 0 := by
    simp only [DefectProfile.load, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun Q _ => ?_
    by_cases h : B ⊆ Q <;> simp [union_subset_iff, h]
  have h := sum_congr (s₁ := F) rfl fun t h => contribution B t hb (mem_powersetCard.mp (ht h)).2
  rw [sum_add_distrib, ← mul_sum, eq, sum_add_distrib, sum_const, smul_eq_mul,
    ← mul_sum, ← card_filter] at h
  rw [degrees]
  exact h

/-- A pair B and any family of distinct triples on eight points.
Each quartet of marked load below three costs two in the moment bound. -/
theorem marked_bound (F : Family) (ht : F ⊆ level 3) (B : R) (hb : B.card = 2)
    (hf : ∀ Q ∈ level 4, marked F B Q ≤ 3) :
    2 * ((level 4).filter fun Q => marked F B Q < 3).card + 9 * F.card + deg F B ≤ 354 := by
  have point (l : ℕ) (r : Prop) [Decidable r] (h : l + (if r then 1 else 0) ≤ 3) :
      l.choose 2 + (if r then l else 0) + 2 * (if l + (if r then 1 else 0) < 3 then 1 else 0) ≤ 3 := by
    have hu : l ≤ 3 := by omega
    by_cases hr : r <;> simp [hr] at h ⊢ <;> interval_cases l <;> decide
  have h := sum_le_sum (s := level 4) fun Q hQ => point (DefectProfile.load F Q) (B ⊆ Q) (hf Q hQ)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← card_filter, sum_const, smul_eq_mul,
    show (level 4).card = 70 by decide] at h
  unfold marked
  linarith only [h, pair_bound F ht B hb, correction F ht B hb]

/-! ## From the marked bound to exchanges -/

/-- Keep all the fives and one six S. Each four in H needs its own
unsaturated quartet, indexed by the complement of that four. -/
theorem four_bound {H : Family} (cap : SimpleWidth.Capped H) {S : R}
    (hs : S ∈ layer H 6) :
    2 * (layer H 4).card + 9 * (layer H 5).card +
      deg ((layer H 5).image (·ᶜ)) Sᶜ ≤ 354 := by
  let F := (layer H 5).image (·ᶜ)
  let K := insert S (layer H 5)
  obtain ⟨mem, six⟩ := mem_filter.mp hs
  have sub : K ⊆ H := insert_subset mem (filter_subset _ _)
  have hb : Sᶜ.card = 2 := by rw [card_compl, Fintype.card_fin, six]
  have ht : F ⊆ level 3 := by
    intro t h
    obtain ⟨T, hT, rfl⟩ := mem_image.mp h
    exact mem_powersetCard.mpr ⟨subset_univ _, by
      rw [card_compl, Fintype.card_fin, (mem_filter.mp hT).2]⟩
  have eq (Q : R) : marked F Sᶜ Q = (K.filter (Qᶜ ⊆ ·)).card := by
    have back : F.image (·ᶜ) = layer H 5 := by simp [F, image_image]
    have fresh : S ∉ (layer H 5).filter (Qᶜ ⊆ ·) := by simp [layer, six]
    have flip : Sᶜ ⊆ Q ↔ Qᶜ ⊆ S := by
      simpa only [compl_compl] using (compl_subset_compl (s := S) (t := Qᶜ))
    rw [marked, DefectProfile.load, ← SimpleWidth.compl_count F Q, back]
    unfold K
    rw [filter_insert]
    by_cases h : Qᶜ ⊆ S <;> simp [flip, h, fresh]
  have legal (Q : R) (hq : Q ∈ level 4) : marked F Sᶜ Q ≤ 3 := by
    rw [eq]
    exact (card_le_card (filter_subset_filter _ sub)).trans (cap _ (SimpleWidth.quad_compl hq))
  have need : (layer H 4).card ≤ ((level 4).filter fun Q => marked F Sᶜ Q < 3).card := by
    refine card_le_card_of_injOn (·ᶜ) ?_ compl_injective.injOn
    intro T hT
    obtain ⟨inH, four⟩ := mem_filter.mp hT
    have quad : T ∈ quads := mem_powersetCard.mpr ⟨subset_univ _, four⟩
    refine mem_filter.mpr ⟨SimpleWidth.quad_compl quad, ?_⟩
    rw [eq, compl_compl]
    refine lt_of_lt_of_le (card_lt_card ⟨filter_subset_filter _ sub, ?_⟩) (cap T quad)
    intro rev
    have impossible : T ∈ K :=
      (mem_filter.mp (rev (mem_filter.mpr ⟨inH, Subset.rfl⟩))).1
    rcases mem_insert.mp impossible with rfl | h
    · omega
    · have := (mem_filter.mp h).2
      omega
  have bound := marked_bound F ht Sᶜ hb legal
  have size : F.card = (layer H 5).card := card_image_of_injective _ compl_injective
  rw [size] at bound
  refine le_trans ?_ bound
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 need) le_rfl) le_rfl

/-- The putative profile with a six would need 356 even at degree zero. -/
theorem no_six {H : Family} (cap : SimpleWidth.Capped H) (hn : H.card = 74)
    (hw : ∑ S ∈ H, S.card = 328) (hm : ∀ S ∈ H, 4 ≤ S.card) :
    (layer H 6).card = 0 := by
  rcases (FaceExchanges.profile cap hn hw hm).2 with h | ⟨h4, h5, h6, _⟩
  · exact h.2.2.1
  obtain ⟨S, hs⟩ := card_pos.mp (show 0 < (layer H 6).card by omega)
  have h := four_bound cap hs
  rw [h4, h5] at h
  exact absurd ((Nat.le_add_right 356 _).trans h) (by decide)

variable (M : BMat 8 74) (hf : K44Free M) (hi : Function.Injective (col M))
    (hw : ones M = 328) (hm : ∀ j, 4 ≤ colSize M j)

include hf hi hw hm

private theorem supports :
    let H := univ.image (col M)
    SimpleWidth.Capped H ∧ H.card = 74 ∧ (∑ S ∈ H, S.card) = 328 ∧ ∀ S ∈ H, 4 ≤ S.card := by
  intro H
  refine ⟨(SimpleWidth.capped_image M hi).mpr hf, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ hi]
    simp
  · rw [sum_image hi.injOn]
    exact (ones_eq_sum M).symm.trans hw
  · intro S hS
    obtain ⟨j, _, rfl⟩ := mem_image.mp hS
    exact hm j

/-- Every predecessor has zero six-columns, counting actual column labels. -/
theorem no_six_74 : tailCount M 6 = 0 := by
  obtain ⟨cap, hn, weight, lower⟩ := supports M hf hi hw hm
  have h := no_six cap hn weight lower
  rw [layer, filter_image, card_image_of_injective _ hi] at h
  exact h

/-- Count different support sets with the row labels fixed. Each is
realized by a simple free matrix with minimum column size exactly four. -/
theorem face_exchanges_74 :
    let H := univ.image (col M)
    56 ≤ (outputs H).card ∧
      ∀ G ∈ outputs H, ∃ N : BMat 8 75, univ.image (col N) = G ∧ K44Free N ∧
        Function.Injective (col N) ∧ ones N = 331 ∧
        (∀ j, 4 ≤ colSize N j) ∧ ∃ j, colSize N j = 4 := by
  obtain ⟨cap, hn, weight, lower⟩ := supports M hf hi hw hm
  exact ⟨(FaceExchanges.many cap hn weight lower).2 (no_six cap hn weight lower),
    (FaceExchanges.face_exchanges_74 M hf hi hw hm).2⟩

end AutoMath.ZarankiewiczK44Eight.MarkedCross
