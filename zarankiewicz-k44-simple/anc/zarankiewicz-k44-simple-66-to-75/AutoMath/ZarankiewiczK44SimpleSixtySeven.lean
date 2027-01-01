import AutoMath.ZarankiewiczK44Leave

/-!
# Eight rows and distinct columns at widths 64–67

A packing of 34 fives has 33 distinct quartets with room for another
column. At widths 66 and 67, a second moment on the complementary
triples rules out any simple free matrix of weight at least 4n + 35.
-/

namespace AutoMath.ZarankiewiczK44Eight

open Finset

namespace SimpleSixtySeven

/-- Bit i represents row i. Take the first 36 entries of `simpleMasks`,
drop 188, 155 and 122, and append 248. The second array lists each
quartet of load below three once, in increasing order. -/
def masks : Array ℕ :=
  #[244, 241, 229, 220, 218, 214, 206, 205, 203, 199, 186, 185, 182, 179, 174, 173,
    171, 167, 157, 151, 124, 121, 118, 115, 110, 109, 107, 103, 93, 91, 87, 62,
    31, 248] ++
  #[15, 27, 30, 39, 43, 45, 51, 53, 57, 58, 60, 78, 85, 90, 106, 114, 139, 142,
    147, 149, 153, 154, 156, 172, 180, 195, 201, 209, 210, 225, 226, 228, 232]

private theorem masks_size : masks.size = 67 := by decide

def witness (n : ℕ) (hi : n ≤ 67) : BMat 8 n :=
  fun i j => (masks[j.val]'(by rw [masks_size]; exact lt_of_lt_of_le j.isLt hi)).testBit i.val

theorem core_histogram :
    (∀ j, colSize (witness 34 (by decide)) j = 5) ∧
    ∀ k : Fin 4, (quads.filter fun Q => common (witness 34 (by decide)) Q = k.val).card =
      ![2, 3, 28, 37] k := by decide +kernel

/-- Check the exact increase as well as the final capacity on every quartet. -/
theorem loads :
    ∀ Q ∈ quads, common (witness 67 le_rfl) Q ≤ 3 ∧
      common (witness 67 le_rfl) Q = common (witness 34 (by decide)) Q +
        if common (witness 34 (by decide)) Q < 3 then 1 else 0 := by decide +kernel

theorem checked67 :
    K44Free (witness 67 le_rfl) ∧ Function.Injective (col (witness 67 le_rfl)) := by
  have h : (univ.image (col (witness 67 le_rfl))).card = (univ : Finset (Fin 67)).card := by
    decide +kernel
  exact ⟨(k44Free_iff _).mpr (fun Q hQ => (loads Q hQ).1),
    fun j k e => card_image_iff.mp h (mem_univ j) (mem_univ k) e⟩

private theorem fours :
    ∀ j : Fin 67, 34 ≤ j.val → colSize (witness 67 le_rfl) j = 4 := by decide +kernel

private theorem weight (n : ℕ) (lo : 34 ≤ n) (hi : n ≤ 67) :
    ones (witness n hi) = 4 * n + 34 := by
  induction n, lo using Nat.le_induction with
  | base =>
    have h5 : ∀ j ∈ univ, colSize (witness 34 (by decide)) j = 5 := fun j _ => core_histogram.1 j
    rw [ones_eq_sum, sum_const_nat h5, card_univ, Fintype.card_fin]
  | succ k hk ih =>
    have prev : k ≤ 67 := by omega
    rw [ones_eq_sum, Fin.sum_univ_castSucc]
    change (∑ j, colSize (witness k prev) j) + colSize (witness 67 le_rfl) ⟨k, hi⟩ = _
    rw [← ones_eq_sum, ih prev, fours _ hk]
    omega

/-- Every prefix retaining the 34 fives has the same excess over 4n. -/
theorem witness_spec (n : ℕ) (lo : 34 ≤ n) (hi : n ≤ 67) :
    K44Free (witness n hi) ∧ Function.Injective (col (witness n hi)) ∧
      ones (witness n hi) = 4 * n + 34 := by
  refine ⟨?_, checked67.2.comp (Fin.castLEEmb hi).injective, weight n lo hi⟩
  rintro ⟨R, C, hR, hC, hall⟩
  apply checked67.1
  refine ⟨R, C.map (Fin.castLEEmb hi), hR, by rw [card_map, hC], ?_⟩
  intro i hi' j hj
  obtain ⟨k, hk, rfl⟩ := mem_map.mp hj
  exact hall i hi' k hk

/-! ### Moments for any number of distinct fives

Use the label-pair count of `ZarankiewiczK44Simple` directly on the
light matrix definitions. No unrestricted extremal theorem is needed.
-/

variable {n : ℕ}

private abbrev Rows8 := Finset (Fin 8)
private abbrev level (k : ℕ) := (univ : Rows8).powersetCard k

/-- How often a row set occurs inside the supports B indexed by H. -/
private def hits (B : Fin n → Rows8) (H : Finset (Fin n)) (X : Rows8) :=
  (H.filter fun j => X ⊆ B j).card

private theorem total_hits (B : Fin n → Rows8) (H : Finset (Fin n)) (k : ℕ) :
    ∑ X ∈ level k, hits B H X = ∑ j ∈ H, (B j).card.choose k := by
  simp only [hits, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← card_filter, ← card_powersetCard]
  congr 1
  ext X
  simp only [level, mem_filter, mem_powersetCard, subset_univ, true_and, and_comm]

/-- Sum over pairs of labels instead of row sets. -/
private theorem pair_hits (B : Fin n → Rows8) (H : Finset (Fin n)) (k : ℕ) :
    ∑ X ∈ level k, (hits B H X).choose 2 =
      ∑ P ∈ H.powersetCard 2, ((level k).filter fun X => ∀ j ∈ P, X ⊆ B j).card := by
  have h (X : Rows8) : (hits B H X).choose 2 =
      ((H.powersetCard 2).filter fun P => ∀ j ∈ P, X ⊆ B j).card := by
    rw [hits, ← card_powersetCard]
    congr 1
    ext P
    simp only [mem_filter, mem_powersetCard, subset_iff]
    constructor
    · rintro ⟨hp, hc⟩
      exact ⟨⟨fun j hj => (hp hj).1, hc⟩, fun j hj => (hp hj).2⟩
    · rintro ⟨⟨hp, hc⟩, hB⟩
      exact ⟨fun j hj => ⟨hp hj, hB j hj⟩, hc⟩
  simp only [h, card_filter]
  rw [sum_comm]

private theorem pair_term (B : Fin n → Rows8) (i j : Fin n) (k : ℕ) :
    ((level k).filter fun X => ∀ t ∈ ({i, j} : Finset (Fin n)), X ⊆ B t).card =
      (B i ∩ B j).card.choose k := by
  rw [← card_powersetCard]
  congr 1
  ext X
  simp [level, subset_inter_iff, and_comm]

private theorem shared_pair (A B : Rows8) (hA : A.card = 5) (hB : B.card = 5) (hne : A ≠ B) :
    (Aᶜ ∩ Bᶜ).card.choose 2 = (A ∩ B).card.choose 4 := by
  have hi : (A ∩ B).card < 5 := by
    by_contra! h
    exact hne ((eq_of_subset_of_card_le inter_subset_left (hA.le.trans h)).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (hB.le.trans h)))
  have hu := card_inter_add_card_union A B
  have hb : (A ∪ B).card ≤ 8 := by simpa using card_le_univ (A ∪ B)
  rw [← Finset.compl_union, card_compl, Fintype.card_fin]
  have hc : 8 - (A ∪ B).card = (A ∩ B).card - 2 := by omega
  rw [hc]
  interval_cases (A ∩ B).card <;> decide

/-- Degree of a row pair in the family of complementary triples. -/
private def degree (M : BMat 8 n) (H : Finset (Fin n)) :=
  hits (fun j => (col M j)ᶜ) H

/-- Quartet loads are indexed by the original quartet Q. Equivalently
these count complementary triples contained in Qᶜ. -/
private theorem moment_eq (M : BMat 8 n) (H : Finset (Fin n))
    (h5 : ∀ j ∈ H, colSize M j = 5) (hs : Set.InjOn (col M) H) :
    ∑ X ∈ level 2, (degree M H X).choose 2 =
      ∑ Q ∈ quads, (cov M H Q).choose 2 := by
  change ∑ X ∈ level 2, (hits (fun j => (col M j)ᶜ) H X).choose 2 =
    ∑ Q ∈ level 4, (hits (col M) H Q).choose 2
  rw [pair_hits, pair_hits]
  refine sum_congr rfl fun P hp => ?_
  obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hp
  obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp hc
  rw [pair_term, pair_term]
  have hi : i ∈ H := hsub (by simp)
  have hj : j ∈ H := hsub (by simp)
  exact shared_pair _ _ (h5 i hi) (h5 j hj) (fun h => hij (hs hi hj h))

private theorem slope (d : ℕ) : 3 * d ≤ d.choose 2 + 6 := by
  induction d with
  | zero => decide
  | succ d ih =>
    by_cases h : d < 3
    · interval_cases d <;> decide
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    change 3 * (d + 1) ≤ d + d.choose 2 + 6
    omega

/-- The 28 pair degrees of the missing triples sum to three per five.
Each pair costs at most six units in the slope-three inequality. -/
theorem moment_lower (M : BMat 8 n) (H : Finset (Fin n))
    (h5 : ∀ j ∈ H, colSize M j = 5) (hs : Set.InjOn (col M) H) :
    9 * H.card ≤ (∑ Q ∈ quads, (cov M H Q).choose 2) + 168 := by
  have hd : ∑ X ∈ level 2, degree M H X = H.card * 3 := by
    unfold degree
    rw [total_hits]
    refine sum_const_nat fun j hj => ?_
    rw [card_compl, Fintype.card_fin, show (col M j).card = 5 from h5 j hj]
    decide
  have h := sum_le_sum (s := level 2) fun X _ => slope (degree M H X)
  rw [← mul_sum, hd, sum_add_distrib, moment_eq M H h5 hs, sum_const, smul_eq_mul,
    show (level 2).card = 28 by decide] at h
  omega

/-- Each four uses a different support of load less than three among
the fives. The other columns need not belong to either class. -/
private theorem distinct_fours (M : BMat 8 n) (H G : Finset (Fin n))
    (hM : K44Free M) (hs : Function.Injective (col M))
    (h5 : ∀ j ∈ H, colSize M j = 5) (h4 : ∀ j ∈ G, colSize M j = 4) :
    G.card ≤ (quads.filter fun Q => cov M H Q < 3).card := by
  refine card_le_card_of_injOn (col M) ?_ hs.injOn
  intro j hj
  have hQ : col M j ∈ quads := mem_powersetCard.mpr ⟨subset_univ _, h4 j hj⟩
  refine mem_filter.mpr ⟨hQ, ?_⟩
  apply lt_of_lt_of_le _ (cov_le M univ hM (col M j) hQ)
  apply card_lt_card
  refine ⟨filter_subset_filter _ (subset_univ H), fun h => ?_⟩
  have hjH := h (show j ∈ univ.filter (fun t => col M j ⊆ col M t) from
    mem_filter.mpr ⟨mem_univ _, Subset.rfl⟩)
  exact (by decide : (4 : ℕ) ≠ 5) ((h4 j hj).symm.trans (h5 j (mem_filter.mp hjH).1))

/-- Sum the load inequality over all 70 quartets. -/
theorem moment_upper (M : BMat 8 n) (H G : Finset (Fin n))
    (hM : K44Free M) (hs : Function.Injective (col M))
    (h5 : ∀ j ∈ H, colSize M j = 5) (h4 : ∀ j ∈ G, colSize M j = 4) :
    2 * (∑ Q ∈ quads, (cov M H Q).choose 2) + 3 * G.card ≤ 5 * H.card + 210 := by
  have ht : ∑ Q ∈ quads, cov M H Q = H.card * 5 := by
    change ∑ Q ∈ level 4, hits (col M) H Q = H.card * 5
    rw [total_hits]
    refine sum_const_nat fun j hj => ?_
    rw [show (col M j).card = 5 from h5 j hj]
    decide
  have point (l : ℕ) (hl : l ≤ 3) :
      2 * l.choose 2 + 3 * (if l < 3 then 1 else 0) ≤ l + 3 := by
    interval_cases l <;> decide
  have h := sum_le_sum fun Q hQ => point (cov M H Q) (cov_le M H hM Q hQ)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← card_filter, sum_add_distrib, ht,
    sum_const, smul_eq_mul, show quads.card = 70 by decide] at h
  have := distinct_fours M H G hM hs h5 h4
  omega

/-! ### Excluding weight 4n + 35 -/

/-- The total column error is at most 70 − n. In particular every
individual error is at most four, which excludes sizes 0–2 and 6–8. -/
private theorem sizes (M : BMat 8 n) (hM : K44Free M)
    (hn : 66 ≤ n) (hw : 4 * n + 35 ≤ ones M) :
    ∀ j, colSize M j = 3 ∨ colSize M j = 4 ∨ colSize M j = 5 := by
  have cap : (∑ Q ∈ quads, (3 - cov M univ Q)) + ∑ j, (colSize M j).choose 4 = 210 := by
    have h := leave M univ hM ∅ (by simp)
    simp only [empty_subset, filter_true, ite_true, card_empty, Nat.sub_zero] at h
    exact h
  have h8 (j) : colSize M j ≤ 8 := by simpa [col, colSize] using card_le_univ (col M j)
  let err (k : ℕ) := k.choose 4 + 15 - 4 * k
  have he (k : ℕ) (hk : k ≤ 8) :
      err k + 4 * k = k.choose 4 + 15 ∧ (err k ≤ 4 → k = 3 ∨ k = 4 ∨ k = 5) := by
    unfold err
    interval_cases k <;> decide
  have ht := sum_congr (s₁ := univ) rfl fun j _ => (he _ (h8 j)).1
  rw [sum_add_distrib, ← mul_sum, ← ones_eq_sum, sum_add_distrib, sum_const,
    smul_eq_mul, card_univ, Fintype.card_fin] at ht
  have budget : (∑ j, err (colSize M j)) ≤ 4 := by omega
  intro j
  exact (he _ (h8 j)).2 ((single_le_sum (f := fun i => err (colSize M i))
    (fun _ _ => Nat.zero_le _) (mem_univ j)).trans budget)

private def labels (M : BMat 8 n) (k : ℕ) := univ.filter fun j => colSize M j = k

private theorem profile (M : BMat 8 n)
    (h : ∀ j, colSize M j = 3 ∨ colSize M j = 4 ∨ colSize M j = 5) :
    (labels M 3).card + (labels M 4).card + (labels M 5).card = n ∧
    ones M + (labels M 3).card = 4 * n + (labels M 5).card := by
  have group (f : ℕ → ℕ) : ∑ j, f (colSize M j) =
      (labels M 3).card * f 3 + (labels M 4).card * f 4 + (labels M 5).card * f 5 := by
    simp only [labels, card_filter, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rcases h j with hj | hj | hj <;> simp [hj]
  have ht := group (fun _ => 1)
  have hw := group id
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at ht
  simp only [id_eq, ← ones_eq_sum] at hw
  omega

end SimpleSixtySeven

open SimpleSixtySeven in
/-- With t threes, g fours and f fives the moment bounds imply
13f + 3g ≤ 546. Weight at least 4n + 35 would force f ≥ 35 + t,
hence 3n + 350 + 7t ≤ 546. -/
theorem simple_upper_66_67 (n : ℕ) (hn : n = 66 ∨ n = 67) (M : BMat 8 n)
    (hM : K44Free M) (hs : Function.Injective (col M)) : ones M ≤ 4 * n + 34 := by
  by_contra! hw
  obtain ⟨hc, hw'⟩ := profile M (sizes M hM (by omega) hw)
  have hk (k : ℕ) : ∀ j ∈ labels M k, colSize M j = k := fun _ hj => (mem_filter.mp hj).2
  have hl := moment_lower M _ (hk 5) hs.injOn
  have hu := moment_upper M _ _ hM hs (hk 5) (hk 4)
  have bound : 13 * (labels M 5).card + 3 * (labels M 4).card ≤ 546 := by omega
  omega

theorem simple_lower_64_67 (n : ℕ) (lo : 64 ≤ n) (hi : n ≤ 67) :
    ∃ M : BMat 8 n, K44Free M ∧ Function.Injective (col M) ∧ ones M = 4 * n + 34 :=
  ⟨SimpleSixtySeven.witness n hi, SimpleSixtySeven.witness_spec n (by omega) hi⟩

/-- For eight rows with pairwise distinct columns the exact maxima
at widths 66 and 67 are 298 and 302, respectively. -/
theorem simple_exact_66_67 (n : ℕ) (lo : 66 ≤ n) (hi : n ≤ 67) :
    (∃ M : BMat 8 n, K44Free M ∧ Function.Injective (col M) ∧ ones M = 4 * n + 34) ∧
      ∀ M : BMat 8 n, K44Free M → Function.Injective (col M) → ones M ≤ 4 * n + 34 :=
  ⟨simple_lower_64_67 n (by omega) hi, simple_upper_66_67 n (by omega)⟩

end AutoMath.ZarankiewiczK44Eight
