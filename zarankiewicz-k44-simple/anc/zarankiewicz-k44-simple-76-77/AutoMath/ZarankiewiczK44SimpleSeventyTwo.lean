import AutoMath.ZarankiewiczK44ThreeHoleBridge
import AutoMath.ZarankiewiczK44SimpleSeventy
import Batteries.Tactic.OpenPrivate

/-!
# Distinct columns on eight rows from width 72

At excess 33 the cost and incidence bounds leave only 39 fours and
33 fives. The complementary triples would have three empty quartets
and none of load one, which the three-hole rule excludes. Deleting
one five from the width-70 core gives both sharp endpoints.
-/

namespace AutoMath.ZarankiewiczK44Eight

open Finset
open K44Simple (R Family level Legal)
open K44Simple.ThirtyFive (holes room)
open SimpleSixtyEight (histogram)

namespace SimpleSeventyTwo

open DefectProfile (cost deg)
open private slack_add size_le_eight from AutoMath.ZarankiewiczK44TailRigidity
open private degree_sum slope cofaces from AutoMath.ZarankiewiczK44DefectProfile
open private group_four open_count from AutoMath.ZarankiewiczK44SimpleSixtyEight

/-- Even one six exhausts the cost budget and violates the marked bound.
Without a six, each three raises the required unmarked count by seven. -/
theorem profile {n : ℕ} (M : BMat 8 n) (hn : 72 ≤ n) (hf : K44Free M)
    (hs : Function.Injective (col M)) (hw : 4 * n + 33 ≤ ones M) :
    n = 72 ∧ tailCount M 4 = 39 ∧ tailCount M 5 = 33 := by
  have budget : (∑ j, cost (colSize M j)) + n ≤ 78 := by
    have h := slack_add M hf 4 15 (fun k hk => by
      have := (tail_column_bounds k hk).1
      omega)
    unfold cost
    omega
  have sizes (j : Fin n) : 3 ≤ colSize M j ∧ colSize M j ≤ 6 := by
    have h := single_le_sum (f := fun i => cost (colSize M i))
      (fun _ _ => Nat.zero_le _) (mem_univ j)
    have check (k : ℕ) (hk : k ≤ 8) : cost k ≤ 6 → 3 ≤ k ∧ k ≤ 6 := by
      interval_cases k <;> decide
    exact check _ (size_le_eight M j) (by omega)
  have group (f : ℕ → ℕ) : ∑ j, f (colSize M j) =
      tailCount M 3 * f 3 + tailCount M 4 * f 4 + tailCount M 5 * f 5 + tailCount M 6 * f 6 :=
    group_four univ (colSize M) 3 (fun j _ => sizes j) f
  have count := group (fun _ => 1)
  have weight := group id
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at count
  simp only [id_eq, ← ones_eq_sum] at weight
  rw [group cost, show cost 3 = 3 by decide, show cost 4 = 0 by decide,
      show cost 5 = 0 by decide, show cost 6 = 6 by decide] at budget
  obtain ⟨plain, marked⟩ := DefectProfile.incidence_bounds M hf hs
  have h6 : tailCount M 6 = 0 := by
    by_contra h
    have need : 390 ≤ 2 * tailCount M 4 + 10 * tailCount M 5 := by omega
    have := marked (Nat.pos_of_ne_zero h)
    omega
  have need : 3 * n + 330 + 7 * tailCount M 3 ≤
      3 * tailCount M 4 + 13 * tailCount M 5 := by omega
  omega

variable {F : Family}

/-- Each triple contributes to five quartet loads and three pair degrees.
The slope-three bound on the 28 pair degrees transfers to the quartet moment. -/
theorem moments (ht : F ⊆ level 3) :
    (∑ Q ∈ level 4, K44Simple.load F Q) = F.card * 5 ∧
    9 * F.card ≤ (∑ Q ∈ level 4, (K44Simple.load F Q).choose 2) + 168 := by
  constructor
  · simp only [K44Simple.load, card_filter]
    rw [sum_comm]
    have point (t : R) (h : t ∈ F) : (∑ Q ∈ level 4, if t ⊆ Q then 1 else 0) = 5 := by
      have he := (mem_powersetCard.mp (ht h)).2
      rw [← card_filter, cofaces _ (by omega), he]
      decide
    exact sum_const_nat point
  · have h := sum_le_sum (s := level 2) fun A _ => slope (deg F A)
    rw [← mul_sum, degree_sum F ht, sum_add_distrib, DefectProfile.moment F ht,
        sum_const, smul_eq_mul, show (level 2).card = 28 by decide] at h
    change 3 * (F.card * 3) ≤ (∑ Q ∈ level 4, (K44Simple.load F Q).choose 2) + 28 * 6 at h
    omega

/-- At least 39 available quartets means at most 31 saturated ones.
With total load 165 and moment at least 129, both bounds are tight. -/
theorem histogram_of_room (ht : F ⊆ level 3) (hl : Legal F)
    (hc : F.card = 33) (hr : 39 ≤ room F) :
    histogram (K44Simple.load F) = (3, 0, 36, 31) := by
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
  obtain ⟨first, second⟩ := moments ht
  rw [room, open_count _ hl] at hr
  simp only [c, histogram, Prod.mk.injEq] at number total pairs hr ⊢
  omega

open ThreeHoleBridge in
/-- Only the counts at loads zero and one matter for the pinned row rule.
The numbers of quartets at loads two and three are arbitrary. -/
theorem exclude_three (ht : F ⊆ level 3) (hl : Legal F) {c d : ℕ} :
    histogram (K44Simple.load F) ≠ (3, 0, c, d) := by
  intro hh
  have h0 : (holes F).card = 3 := congrArg Prod.fst hh
  have h1 : ((level 4).filter fun Q => K44Simple.load F Q = 1).card = 0 :=
    congrArg (fun t => t.2.1) hh
  obtain ⟨A,B,C,ab,ac,bc,he⟩ := card_eq_three.mp h0
  have four (Q : R) (h : Q ∈ holes F) : Q.card = 4 :=
    (mem_powersetCard.mp (mem_filter.mp h).1).2
  have ha := four A (by simp [he])
  have hb := four B (by simp [he])
  have hc := four C (by simp [he])
  refine ThreeHoles.no_three_holes ((count_bits A).trans ha) ((count_bits B).trans hb)
    ((count_bits C).trans hc) (bits_injective.ne ab) (bits_injective.ne ac)
    (bits_injective.ne bc) (E F) ?_
  intro i j k l nd
  have hq : {i,j,k,l} ∈ level 4 := mem_powersetCard.mpr ⟨subset_univ _,
    by simpa using List.toFinset_card_of_nodup nd⟩
  have hz : {i,j,k,l} ∈ holes F ↔ K44Simple.load F {i,j,k,l} = 0 := by simp [holes, hq]
  rw [he, mem_insert, mem_insert, mem_singleton] at hz
  have pin := (pin_iff ha hb hc nd).trans hz
  have ne1 := filter_eq_empty_iff.mp (card_eq_zero.mp h1) hq
  have bound := hl _ hq
  simp only [ThreeHoles.Rule, face_sum ht nd, pin]
  split <;> omega

/-- Any 33 distinct triples with at most three per quartet leave at most
38 quartets below capacity. -/
theorem room_le_38 (ht : F ⊆ level 3) (hl : Legal F) (hc : F.card = 33) :
    room F ≤ 38 := by
  by_contra! hr
  exact exclude_three ht hl (histogram_of_room ht hl hc hr)

end SimpleSeventyTwo

/-- Uniform upper bound for distinct column supports at every width from 72. -/
theorem simple_upper_ge_72 {n : ℕ} (M : BMat 8 n) (hn : 72 ≤ n)
    (hf : K44Free M) (hs : Function.Injective (col M)) : ones M ≤ 4 * n + 32 := by
  by_contra! hw
  obtain ⟨_,h4,h5⟩ := SimpleSeventyTwo.profile M hn hf hs hw
  obtain ⟨F,ht,hl,hc,hr⟩ := SimpleSixtyFive.family_bounds M hf hs
  have := SimpleSeventyTwo.room_le_38 ht hl (hc.trans h5)
  omega

namespace SimpleSeventyTwo

open private certify from AutoMath.ZarankiewiczK44SimpleSeventy

/-- Delete 214 from the first 33 fives, then use each unsaturated quartet
once in increasing mask order. Bit i represents row i. -/
def masks : Array ℕ :=
  (SimpleSeventy.masks.extract 0 33).erase 214 ++
  #[15, 27, 30, 39, 43, 45, 51, 53, 57, 58, 60, 78, 85, 86, 90, 106, 114, 120, 139,
    142, 147, 149, 150, 153, 154, 156, 172, 180, 184, 195, 198, 201, 209, 210, 212, 216,
    225, 226, 228, 232, 240]

private theorem masks_size : masks.size = 73 := by decide +kernel

def witness (n : ℕ) (hi : n ≤ 73) : BMat 8 n :=
  fun i j => (masks[j.val]'(by rw [masks_size]; exact lt_of_lt_of_le j.isLt hi)).testBit i.val

theorem core_histogram :
    (∀ j, colSize (witness 32 (by decide)) j = 5) ∧
    histogram (common (witness 32 (by decide))) = (3, 3, 35, 29) := by decide +kernel

theorem checked72 :
    K44Free (witness 72 (by decide)) ∧ Function.Injective (col (witness 72 (by decide))) ∧
      ones (witness 72 (by decide)) = 320 := by
  apply certify
  decide +kernel

theorem checked73 :
    K44Free (witness 73 le_rfl) ∧ Function.Injective (col (witness 73 le_rfl)) ∧
      ones (witness 73 le_rfl) = 324 := by
  apply certify
  decide +kernel

end SimpleSeventyTwo

/-- The sharp bound for 72 distinct columns. -/
theorem simple_exact_72 :
    (∃ M : BMat 8 72, K44Free M ∧ Function.Injective (col M) ∧ ones M = 320) ∧
      ∀ M : BMat 8 72, K44Free M → Function.Injective (col M) → ones M ≤ 320 :=
  ⟨⟨_, SimpleSeventyTwo.checked72⟩, fun M => simple_upper_ge_72 M le_rfl⟩

/-- The sharp bound for 73 distinct columns. -/
theorem simple_exact_73 :
    (∃ M : BMat 8 73, K44Free M ∧ Function.Injective (col M) ∧ ones M = 324) ∧
      ∀ M : BMat 8 73, K44Free M → Function.Injective (col M) → ones M ≤ 324 :=
  ⟨⟨_, SimpleSeventyTwo.checked73⟩, fun M => simple_upper_ge_72 M (by decide)⟩

end AutoMath.ZarankiewiczK44Eight
