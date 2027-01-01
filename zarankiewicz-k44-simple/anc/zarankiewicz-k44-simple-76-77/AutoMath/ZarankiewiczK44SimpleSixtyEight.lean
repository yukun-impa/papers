import AutoMath.ZarankiewiczK44SimpleSixtyFive
import Batteries.Tactic.OpenPrivate

/-!
# The threshold of 306 ones at 68 distinct columns

The column cost allows a six, but the marked incidence bound rules it
out. The 34 fives then give complementary triples. Their pair degrees
force one of two quartet load histograms if there is room for 34 fours.
Conversely each such family supplies all 68 columns by complementation.
This reduction does not decide whether either histogram is realizable.
-/

namespace AutoMath.ZarankiewiczK44Eight

open Finset
open K44Simple (R Family level Legal)
open K44Simple.ThirtyFive (room)

namespace SimpleSixtyEight

open DefectProfile (cost deg)
open private slack_add size_le_eight from AutoMath.ZarankiewiczK44TailRigidity
open private degree_sum slope cofaces from AutoMath.ZarankiewiczK44DefectProfile

/-- Group column sizes (3 to 6) or quartet loads (0 to 3). -/
private theorem group_four {ι : Type} (s : Finset ι) (d : ι → ℕ) (a : ℕ)
    (hd : ∀ i ∈ s, a ≤ d i ∧ d i ≤ a + 3) (f : ℕ → ℕ) :
    ∑ i ∈ s, f (d i) =
      (s.filter fun i => d i = a).card * f a +
      (s.filter fun i => d i = a + 1).card * f (a + 1) +
      (s.filter fun i => d i = a + 2).card * f (a + 2) +
      (s.filter fun i => d i = a + 3).card * f (a + 3) := by
  simp only [card_filter, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have := hd i hi
  have h : d i = a ∨ d i = a + 1 ∨ d i = a + 2 ∨ d i = a + 3 := by omega
  rcases h with e | e | e | e <;> simp [e]

/-- At the threshold the entire matrix consists of 34 fours and 34 fives. -/
theorem profile (M : BMat 8 68) (hf : K44Free M) (hs : Function.Injective (col M))
    (hw : 306 ≤ ones M) :
    ones M = 306 ∧ tailCount M 4 = 34 ∧ tailCount M 5 = 34 ∧
      ∀ j, colSize M j = 4 ∨ colSize M j = 5 := by
  have budget : ∑ j, cost (colSize M j) ≤ 6 := by
    have h := slack_add M hf 4 15 (fun k hk => by
      have := (tail_column_bounds k hk).1
      omega)
    unfold cost
    omega
  have sizes (j : Fin 68) : 3 ≤ colSize M j ∧ colSize M j ≤ 6 := by
    have h := single_le_sum (f := fun i => cost (colSize M i))
      (fun _ _ => Nat.zero_le _) (mem_univ j)
    have check (k : ℕ) (hk : k ≤ 8) : cost k ≤ 6 → 3 ≤ k ∧ k ≤ 6 := by
      interval_cases k <;> decide
    exact check _ (size_le_eight M j) (h.trans budget)
  have group (f : ℕ → ℕ) : ∑ j, f (colSize M j) =
      tailCount M 3 * f 3 + tailCount M 4 * f 4 + tailCount M 5 * f 5 + tailCount M 6 * f 6 :=
    group_four univ (colSize M) 3 (fun j _ => sizes j) f
  have ht := group (fun _ => 1)
  have hk := group id
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at ht
  simp only [id_eq, ← ones_eq_sum] at hk
  rw [group cost, show cost 3 = 3 by decide, show cost 4 = 0 by decide,
      show cost 5 = 0 by decide, show cost 6 = 6 by decide] at budget
  obtain ⟨plain, marked⟩ := DefectProfile.incidence_bounds M hf hs
  -- A six spends all six units and forces at least 32 fives, giving 390 > 386.
  have h6 : tailCount M 6 = 0 := by
    by_contra h
    have := marked (Nat.pos_of_ne_zero h)
    omega
  -- With t threes and no sixes, the plain incidence count is at least 544 + 7t.
  have h3 : tailCount M 3 = 0 := by omega
  refine ⟨by omega, by omega, by omega, fun j => ?_⟩
  have pos : 0 < tailCount M (colSize M j) :=
    card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have := sizes j
  have ne3 : colSize M j ≠ 3 := by intro e; rw [e, h3] at pos; omega
  have ne6 : colSize M j ≠ 6 := by intro e; rw [e, h6] at pos; omega
  omega

/-- Counts of the 70 quartets in load order 0, 1, 2, 3. -/
def histogram (L : R → ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let c := fun k => ((level 4).filter fun Q => L Q = k).card
  (c 0, c 1, c 2, c 3)

private theorem open_count (L : R → ℕ) (hl : ∀ Q ∈ level 4, L Q ≤ 3) :
    ((level 4).filter fun Q => L Q < 3).card =
      (histogram L).1 + (histogram L).2.1 + (histogram L).2.2.1 := by
  rw [card_filter, group_four _ L 0 (fun Q h => ⟨Nat.zero_le _, hl Q h⟩)
    (fun k => if k < 3 then 1 else 0)]
  simp [histogram]

/-- The 102 incidences with pairs give at least 138 coincidences.
Counting the same pairs of triples inside quartets gives the second sum. -/
theorem moments {F : Family} (ht : F ⊆ level 3) (hc : F.card = 34) :
    (∑ Q ∈ level 4, K44Simple.load F Q) = 170 ∧
    138 ≤ ∑ Q ∈ level 4, (K44Simple.load F Q).choose 2 := by
  constructor
  · simp only [K44Simple.load, card_filter]
    rw [sum_comm]
    have point (t : R) (h : t ∈ F) : (∑ Q ∈ level 4, if t ⊆ Q then 1 else 0) = 5 := by
      have he := (mem_powersetCard.mp (ht h)).2
      rw [← card_filter, cofaces _ (by omega), he]
      decide
    rw [sum_const_nat point, hc]
  · have h := sum_le_sum (s := level 2) fun A _ => slope (deg F A)
    rw [← mul_sum, degree_sum F ht, hc, sum_add_distrib, DefectProfile.moment F ht,
        sum_const, smul_eq_mul, show (level 2).card = 28 by decide] at h
    change 3 * (34 * 3) ≤ (∑ Q ∈ level 4, (K44Simple.load F Q).choose 2) + 28 * 6 at h
    omega

/-- At most 36 quartets are saturated. The two moments force exactly
36, leaving either 30 or 31 quartets of load two. -/
theorem histogram_of_room {F : Family} (ht : F ⊆ level 3) (hl : Legal F)
    (hc : F.card = 34) (hr : 34 ≤ room F) :
    histogram (K44Simple.load F) = (2, 2, 30, 36) ∨
    histogram (K44Simple.load F) = (3, 0, 31, 36) := by
  let c := histogram (K44Simple.load F)
  have group (f : ℕ → ℕ) : (∑ Q ∈ level 4, f (K44Simple.load F Q)) =
      c.1 * f 0 + c.2.1 * f 1 + c.2.2.1 * f 2 + c.2.2.2 * f 3 :=
    group_four _ _ 0 (fun Q h => ⟨Nat.zero_le _, hl Q h⟩) f
  have number := group (fun _ => 1)
  have total := group id
  have pairs := group (fun k => k.choose 2)
  simp only [sum_const, smul_eq_mul, mul_one, show (level 4).card = 70 by decide] at number
  simp only [id_eq] at total
  rw [show (0 : ℕ).choose 2 = 0 by decide, show (1 : ℕ).choose 2 = 0 by decide,
      show (2 : ℕ).choose 2 = 1 by decide, show (3 : ℕ).choose 2 = 3 by decide] at pairs
  obtain ⟨first, second⟩ := moments ht hc
  unfold room at hr
  rw [open_count _ hl] at hr
  simp only [c, histogram, Prod.mk.injEq] at number total pairs hr ⊢
  omega

theorem room_of_histogram {F : Family} (hl : Legal F)
    (h : histogram (K44Simple.load F) = (2, 2, 30, 36) ∨
         histogram (K44Simple.load F) = (3, 0, 31, 36)) : room F = 34 := by
  rw [room, open_count _ hl]
  rcases h with h | h <;> rw [h] <;> decide

/-- The core used at width 67 has one too few open positions. -/
theorem near_miss :
    let L := common (SimpleSixtySeven.witness 34 (by decide))
    histogram L = (2, 3, 28, 37) ∧ ((level 4).filter fun Q => L Q < 3).card = 33 := by
  let L := common (SimpleSixtySeven.witness 34 (by decide))
  have h := SimpleSixtySeven.core_histogram.2
  have he : histogram L = (2, 3, 28, 37) := by
    simp only [histogram, Prod.mk.injEq]
    exact ⟨h 0, h 1, h 2, h 3⟩
  have hl : ∀ Q ∈ level 4, L Q ≤ 3 :=
    (k44Free_iff _).mp (SimpleSixtySeven.witness_spec 34 le_rfl (by decide)).1
  refine ⟨he, ?_⟩
  rw [open_count _ hl, he]
  decide

/-- Label a family of distinct zero sets, taking their complements as
the actual column supports. -/
private theorem realize_zeros (Z : Family) (hl : Legal Z) (hn : Z.card = 68)
    (hw : (∑ S ∈ Z, Sᶜ.card) = 306) :
    ∃ M : BMat 8 68, K44Free M ∧ Function.Injective (col M) ∧ ones M = 306 := by
  let e : Fin 68 ≃ ↥Z := (finCongr hn.symm).trans Z.equivFin.symm
  let z : Fin 68 → R := fun j => (e j).val
  have hi : Function.Injective z := Subtype.val_injective.comp e.injective
  have he : univ.image z = Z := by
    apply eq_of_subset_of_card_le
    · intro S hs
      obtain ⟨j, _, rfl⟩ := mem_image.mp hs
      exact (e j).property
    · rw [card_image_of_injective _ hi, hn, card_univ, Fintype.card_fin]
  let M : BMat 8 68 := fun i j => decide (i ∈ (z j)ᶜ)
  have cols (j : Fin 68) : col M j = (z j)ᶜ := by ext; simp [col, M]
  refine ⟨M, (k44Free_iff _).mpr ?_, ?_, ?_⟩
  · intro Q hQ
    have h := hl Qᶜ (mem_powersetCard.mpr ⟨subset_univ _, by
      rw [card_compl, Fintype.card_fin, (mem_powersetCard.mp hQ).2]⟩)
    rw [K44Simple.load, ← he, filter_image, card_image_of_injective _ hi] at h
    refine le_trans (card_le_card ?_) h
    intro j hj
    refine mem_filter.mpr ⟨mem_univ _, Finset.subset_compl_comm.mp ?_⟩
    intro i hiQ
    exact of_decide_eq_true ((mem_filter.mp hj).2 i hiQ)
  · intro i j h
    rw [cols, cols] at h
    exact hi (compl_injective h)
  · rw [← he, sum_image hi.injOn] at hw
    rw [ones_eq_sum]
    change (∑ j, (col M j).card) = 306
    simp_rw [cols]
    exact hw

/-- Add every unsaturated quartet once. Among the new zero sets, only
Q itself can be contained in a given quartet Q. -/
theorem realize {F : Family} (ht : F ⊆ level 3) (hl : Legal F)
    (hc : F.card = 34) (hr : room F = 34) :
    ∃ M : BMat 8 68, K44Free M ∧ Function.Injective (col M) ∧ ones M = 306 := by
  let U := (level 4).filter fun Q => K44Simple.load F Q < 3
  have hu : U.card = 34 := hr
  have three (S : R) (h : S ∈ F) : S.card = 3 := (mem_powersetCard.mp (ht h)).2
  have four (S : R) (h : S ∈ U) : S.card = 4 :=
    (mem_powersetCard.mp (mem_filter.mp h).1).2
  have disj : Disjoint F U := disjoint_left.mpr fun S h k => by
    have h3 := three S h
    have h4 := four S k
    omega
  apply realize_zeros (F ∪ U)
  · intro Q hQ
    have eq : U.filter (· ⊆ Q) = U.filter (· = Q) := by
      refine filter_congr fun S hS => ⟨fun h => eq_of_subset_of_card_le h ?_, ?_⟩
      · rw [four S hS, (mem_powersetCard.mp hQ).2]
      · rintro rfl
        exact Subset.rfl
    have hd := disj.mono (filter_subset (· ⊆ Q) F) (filter_subset (· ⊆ Q) U)
    rw [K44Simple.load, filter_union, card_union_of_disjoint hd, eq, filter_eq']
    split
    · next h =>
        rw [card_singleton]
        exact (mem_filter.mp h).2
    · rw [card_empty, add_zero]
      exact hl Q hQ
  · rw [card_union_of_disjoint disj, hc, hu]
  · have fives (S : R) (h : S ∈ F) : Sᶜ.card = 5 := by
      rw [card_compl, Fintype.card_fin, three S h]
    have fours (S : R) (h : S ∈ U) : Sᶜ.card = 4 := by
      rw [card_compl, Fintype.card_fin, four S h]
    rw [sum_union disj, sum_const_nat fives, sum_const_nat fours, hc, hu]

end SimpleSixtyEight

open SimpleSixtyEight (histogram)

/-- The weight-306 threshold at width 68 is equivalent to a realization
problem for 34 distinct triples on eight rows. -/
theorem simple_68_iff :
    (∃ M : BMat 8 68, K44Free M ∧ Function.Injective (col M) ∧ 306 ≤ ones M) ↔
    ∃ F : Family, F ⊆ level 3 ∧ F.card = 34 ∧ Legal F ∧
      (histogram (K44Simple.load F) = (2, 2, 30, 36) ∨
       histogram (K44Simple.load F) = (3, 0, 31, 36)) := by
  constructor
  · rintro ⟨M, hf, hs, hw⟩
    obtain ⟨_, h4, h5, _⟩ := SimpleSixtyEight.profile M hf hs hw
    obtain ⟨F, ht, hl, hc, hr⟩ := SimpleSixtyFive.family_bounds M hf hs
    exact ⟨F, ht, hc.trans h5, hl,
      SimpleSixtyEight.histogram_of_room ht hl (hc.trans h5) (h4.ge.trans hr)⟩
  · rintro ⟨F, ht, hc, hl, h⟩
    obtain ⟨M, hf, hs, hw⟩ := SimpleSixtyEight.realize ht hl hc
      (SimpleSixtyEight.room_of_histogram hl h)
    exact ⟨M, hf, hs, hw.ge⟩

end AutoMath.ZarankiewiczK44Eight
