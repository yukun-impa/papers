import AutoMath.ZarankiewiczK44SimpleSeventyOne
import AutoMath.ZarankiewiczK44SimpleSeventyTwo
import Batteries.Tactic.OpenPrivate

/-!
# Distinct columns on eight rows at and beyond width 74

Deleting one five from the first width-71 core opens four more quartets.
At width at least 75, excess 32 forces exactly 43 fours and 32 fives.
Their complementary triples would have three empty quartets and one
of load one. The three-hole exclusion for zero such exceptions does
not apply.
-/

namespace AutoMath.ZarankiewiczK44Eight

open Finset
open K44Simple (Family level Legal)
open K44Simple.ThirtyFive (room)
open SimpleSixtyEight (histogram)

namespace SimpleSeventyFour

/-- Add the omission of triple 131 (bit 35) to the word for witnessA. -/
def masks := SimpleSeventyOne.masks 16028735615107407

theorem masks_size : masks.size = 74 := by decide +kernel

def witness : BMat 8 74 :=
  fun i j => (masks[j.val]'(by rw [masks_size]; exact j.isLt)).testBit i.val

theorem sizes :
    (∀ j, colSize witness j = if j.val < 32 then 5 else 4) ∧
    tailCount witness 5 = 32 ∧ tailCount witness 4 = 42 := by decide +kernel

open private certify from AutoMath.ZarankiewiczK44SimpleSeventy

theorem checked74 :
    K44Free witness ∧ Function.Injective (col witness) ∧ ones witness = 328 := by
  apply certify
  decide +kernel

/-- Replacing the last four by rows 0 through 3 overfills that quartet. -/
theorem overload :
    (∀ i, witness i 73 = (240 : ℕ).testBit i.val) ∧
    common (fun i j => if j = 73 then (15 : ℕ).testBit i.val else witness i j)
      {0, 1, 2, 3} = 4 := by decide +kernel

def extended : BMat 8 75 :=
  fun i => Fin.snoc (α := fun _ => Bool) (witness i) ((7 : ℕ).testBit i.val)

theorem checked75 :
    K44Free extended ∧ Function.Injective (col extended) ∧ ones extended = 331 := by
  apply certify
  decide +kernel

end SimpleSeventyFour

/-- The sharp bound for 74 distinct columns. -/
theorem simple_exact_74 :
    (∃ M : BMat 8 74, K44Free M ∧ Function.Injective (col M) ∧ ones M = 328) ∧
      ∀ M : BMat 8 74, K44Free M → Function.Injective (col M) → ones M ≤ 328 :=
  ⟨⟨_, SimpleSeventyFour.checked74⟩, fun M => simple_upper_ge_72 M (by decide)⟩

/-- One extra support of size three gives a lower bound at 75. -/
theorem simple_lower_75 :
    ∃ M : BMat 8 75, K44Free M ∧ Function.Injective (col M) ∧ ones M = 331 :=
  ⟨_, SimpleSeventyFour.checked75⟩

variable {n : ℕ}

namespace SimpleSeventyFour

open DefectProfile (cost)
open private slack_add size_le_eight from AutoMath.ZarankiewiczK44TailRigidity

/-- Retain n on the left to bound the width as well as the cost. -/
theorem cost_bound (M : BMat 8 n) (hf : K44Free M) (hw : 4 * n + 32 ≤ ones M) :
    (∑ j, cost (colSize M j)) + n ≤ 82 := by
  have h := slack_add M hf 4 15 (fun k hk => by
    have := (tail_column_bounds k hk).1
    omega)
  unfold cost
  omega

/-- A pair costs seven, so it is still possible at the budget step.
A six forces the marked count to at least 388. With no sixes, a pair
or a triple would consume more than the one unit of unmarked slack. -/
theorem profile (M : BMat 8 n) (hn : 75 ≤ n) (hf : K44Free M)
    (hs : Function.Injective (col M)) (hw : 4 * n + 32 ≤ ones M) :
    n = 75 ∧ tailCount M 4 = 43 ∧ tailCount M 5 = 32 := by
  have budget := cost_bound M hf hw
  have sizes (j : Fin n) : colSize M j = 2 ∨ colSize M j = 3 ∨
      colSize M j = 4 ∨ colSize M j = 5 ∨ colSize M j = 6 := by
    have h := single_le_sum (f := fun i => cost (colSize M i))
      (fun _ _ => Nat.zero_le _) (mem_univ j)
    have check (k : ℕ) (hk : k ≤ 8) :
        cost k ≤ 7 → k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by
      interval_cases k <;> decide
    exact check _ (size_le_eight M j) (by omega)
  have group (f : ℕ → ℕ) : ∑ j, f (colSize M j) =
      tailCount M 2 * f 2 + tailCount M 3 * f 3 + tailCount M 4 * f 4 +
      tailCount M 5 * f 5 + tailCount M 6 * f 6 := by
    simp only [tailCount, card_filter, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rcases sizes j with h | h | h | h | h <;> simp [h]
  have count := group (fun _ => 1)
  have weight := group id
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at count
  simp only [id_eq, ← ones_eq_sum] at weight
  rw [group cost, show cost 2 = 7 by decide, show cost 3 = 3 by decide,
      show cost 4 = 0 by decide, show cost 5 = 0 by decide, show cost 6 = 6 by decide] at budget
  obtain ⟨plain, marked⟩ := DefectProfile.incidence_bounds M hf hs
  have h6 : tailCount M 6 = 0 := by
    by_contra h
    have need : 388 ≤ 2 * tailCount M 4 + 10 * tailCount M 5 := by omega
    have := marked (Nat.pos_of_ne_zero h)
    omega
  have need : 3 * n + 320 + 17 * tailCount M 2 + 7 * tailCount M 3 ≤
      3 * tailCount M 4 + 13 * tailCount M 5 := by omega
  omega

open private group_four open_count from AutoMath.ZarankiewiczK44SimpleSixtyEight

/-- Total load 160 and binomial moment at least 120 force 3d − b ≥ 80
for b single and d saturated quartets. Room for 43 gives d ≤ 27, and
the total load then forces b odd. -/
theorem histogram_of_room {F : Family} (ht : F ⊆ level 3) (hl : Legal F)
    (hc : F.card = 32) (hr : 43 ≤ room F) :
    histogram (K44Simple.load F) = (3, 1, 39, 27) := by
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
  obtain ⟨first, second⟩ := SimpleSeventyTwo.moments ht
  rw [room, open_count _ hl] at hr
  simp only [c, histogram, Prod.mk.injEq] at number total pairs hr ⊢
  omega

/-- The zero sets of the actual size-five columns. -/
def triples (M : BMat 8 n) : Family :=
  (univ.filter fun j => colSize M j = 5).image fun j => (col M j)ᶜ

open private zeros zeros_size zeros_injective countIn countIn_le need
  from AutoMath.ZarankiewiczK44DefectProfile

/-- Keep the family explicit in the conclusion of the incidence argument. -/
theorem triples_bounds (M : BMat 8 n) (hf : K44Free M) (hs : Function.Injective (col M)) :
    triples M ⊆ level 3 ∧ Legal (triples M) ∧ (triples M).card = tailCount M 5 ∧
      tailCount M 4 ≤ room (triples M) := by
  let J := univ.filter fun j => colSize M j = 5
  have hj : ∀ j ∈ J, colSize M j = 5 := fun _ h => (mem_filter.mp h).2
  have he : triples M = J.image (zeros M) := rfl
  have loads (Q) : K44Simple.load (triples M) Q = countIn M J Q := by
    rw [K44Simple.load, he, filter_image, card_image_of_injective _ (zeros_injective hs)]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [he] at ht
    obtain ⟨j,hj',rfl⟩ := mem_image.mp ht
    exact mem_powersetCard.mpr ⟨subset_univ _, by rw [zeros_size, hj j hj']⟩
  · exact fun Q hQ => (loads Q).le.trans (countIn_le hf J Q hQ)
  · rw [he]
    exact card_image_of_injective J (zeros_injective hs)
  · simp only [room, loads]
    exact need hf hs J (fun j h => by rw [hj j h]; decide)

end SimpleSeventyFour

open SimpleSeventyFour (triples)

/-- Equality from width 75 forces the exceptional histogram on the given
matrix's complementary triples. -/
theorem simple_equality_ge_75 (M : BMat 8 n) (hn : 75 ≤ n) (hf : K44Free M)
    (hs : Function.Injective (col M)) (hw : 4 * n + 32 ≤ ones M) :
    n = 75 ∧ ones M = 332 ∧ tailCount M 4 = 43 ∧ tailCount M 5 = 32 ∧
    histogram (K44Simple.load (triples M)) = (3, 1, 39, 27) := by
  obtain ⟨h75,h4,h5⟩ := SimpleSeventyFour.profile M hn hf hs hw
  have upper := simple_upper_ge_72 M (by omega) hf hs
  obtain ⟨ht,hl,hc,hr⟩ := SimpleSeventyFour.triples_bounds M hf hs
  exact ⟨h75, by omega, h4, h5,
    SimpleSeventyFour.histogram_of_room ht hl (hc.trans h5) (h4.ge.trans hr)⟩

/-- A matrix-free necessary condition for attaining 332 at width 75. -/
theorem simple_75_residual (M : BMat 8 75) (hf : K44Free M)
    (hs : Function.Injective (col M)) (hw : 332 ≤ ones M) :
    ∃ F : Family, F ⊆ level 3 ∧ Legal F ∧ F.card = 32 ∧
      histogram (K44Simple.load F) = (3, 1, 39, 27) := by
  obtain ⟨_,h4,h5⟩ := SimpleSeventyFour.profile M le_rfl hf hs hw
  obtain ⟨F,ht,hl,hc,hr⟩ := SimpleSixtyFive.family_bounds M hf hs
  exact ⟨F, ht, hl, hc.trans h5,
    SimpleSeventyFour.histogram_of_room ht hl (hc.trans h5) (h4.ge.trans hr)⟩

/-- At all larger widths the previous upper bound drops by at least one. -/
theorem simple_upper_ge_76 (M : BMat 8 n) (hn : 76 ≤ n)
    (hf : K44Free M) (hs : Function.Injective (col M)) : ones M ≤ 4 * n + 31 := by
  by_contra! hw
  have := (simple_equality_ge_75 M (by omega) hf hs hw).1
  omega

end AutoMath.ZarankiewiczK44Eight
