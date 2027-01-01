import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Range
import Lean.Elab.Tactic.Omega

namespace AutoMath.Cwc2066RadiusEight

/-- Integer encoding of a binary word, with bit zero the rightmost coordinate. -/
abbrev Word := Fin (2 ^ 20)

def support (w : Word) : Finset Nat :=
  (Finset.range 20).filter fun i => w.val.testBit i

def Compatible (u v : Word) : Prop :=
  ((support u) ∩ (support v)).card ≤ 3

instance (u v : Word) : Decidable (Compatible u v) :=
  inferInstanceAs (Decidable (((support u) ∩ (support v)).card ≤ 3))

def IsCode (C : Finset Word) : Prop :=
  (∀ w ∈ C, (support w).card = 6) ∧
  ∀ u ∈ C, ∀ v ∈ C, u ≠ v → Compatible u v

def blockers (B : Finset Word) (w : Word) : Finset Word :=
  B.filter fun v => ¬ Compatible w v

def blockerUnion (B S : Finset Word) : Finset Word :=
  S.biUnion (blockers B)

def MinimumBlockers (B : Finset Word) : Prop :=
  ∀ w, (support w).card = 6 → w ∉ B → 4 ≤ (blockers B w).card

def NoFourInsertions (B : Finset Word) : Prop :=
  ∀ S, S.card = 4 → IsCode S → (∀ w ∈ S, w ∉ B) → 8 < (blockerUnion B S).card

theorem blockerUnion_subset_deleted {B C S : Finset Word} (hc : IsCode C)
    (hsub : S ⊆ C) (hout : ∀ w ∈ S, w ∉ B) :
    blockerUnion B S ⊆ B \ C := by
  intro v hv
  obtain ⟨w, hw, hvw⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨hvB, hconflict⟩ := Finset.mem_filter.mp hvw
  apply Finset.mem_sdiff.mpr
  refine ⟨hvB, fun hvC => hconflict (hc.2 w (hsub hw) v hvC ?_)⟩
  intro e
  exact hout w hw (e.symm ▸ hvB)

theorem blockers_subset_deleted {B C : Finset Word} {w : Word}
    (hc : IsCode C) (hwC : w ∈ C) (hwB : w ∉ B) :
    blockers B w ⊆ B \ C := by
  intro v hv
  apply blockerUnion_subset_deleted hc (S := {w})
    (Finset.singleton_subset_iff.mpr hwC) (by simpa using hwB)
  exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_singleton_self w, hv⟩

/-- The two finite census premises suffice for exclusion throughout the deletion ball. -/
theorem exclude_of_census {B C : Finset Word} (hminimum : MinimumBlockers B)
    (hfour : NoFourInsertions B) (hc : IsCode C) (hnear : (B \ C).card ≤ 8) :
    C.card ≤ B.card := by
  by_contra hbig
  have hC := Finset.card_sdiff_add_card_inter C B
  have hB := Finset.card_sdiff_add_card_inter B C
  rw [Finset.inter_comm C B] at hC
  have hgain : (B \ C).card < (C \ B).card := by omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < (C \ B).card by omega)
  obtain ⟨hwC, hwB⟩ := Finset.mem_sdiff.mp hw
  have hblocked := Finset.card_le_card (blockers_subset_deleted hc hwC hwB)
  have hmin := hminimum w (hc.1 w hwC) hwB
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq
    (s := C \ B) (n := 4) (show 4 ≤ (C \ B).card by omega)
  have hsub : S ⊆ C := fun _ h => (Finset.mem_sdiff.mp (hS h)).1
  have hout : ∀ w ∈ S, w ∉ B := fun _ h => (Finset.mem_sdiff.mp (hS h)).2
  have hcode : IsCode S :=
    ⟨fun w hw => hc.1 w (hsub hw),
     fun u hu v hv hne => hc.2 u (hsub hu) v (hsub hv) hne⟩
  have hupper := Finset.card_le_card (blockerUnion_subset_deleted hc hsub hout)
  have hlower := hfour S hcard hcode hout
  omega

/-- Every compatible outside triple within the ball uses all eight deletions. -/
def TripleSaturation (B : Finset Word) : Prop :=
  ∀ T, T.card = 3 → IsCode T → (∀ w ∈ T, w ∉ B) →
    (blockerUnion B T).card ≤ 8 → (blockerUnion B T).card = 8

/-- Each saturated triple's blocker set determines an infeasible four-insertion case. -/
def ProjectedObstruction (B : Finset Word) : Prop :=
  ∀ T, T.card = 3 → IsCode T → (∀ w ∈ T, w ∉ B) →
    (blockerUnion B T).card = 8 →
      ∀ S, S.card = 4 → IsCode S → (∀ w ∈ S, w ∉ B) →
        blockerUnion B S ⊆ blockerUnion B T → False

theorem noFour_of_projection {B : Finset Word} (htight : TripleSaturation B)
    (hcases : ProjectedObstruction B) : NoFourInsertions B := by
  intro S hS hc hout
  by_contra hnot
  have hnear : (blockerUnion B S).card ≤ 8 := by omega
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq
    (s := S) (n := 3) (show 3 ≤ S.card by omega)
  have hsubset : blockerUnion B T ⊆ blockerUnion B S := by
    intro v hv
    obtain ⟨w, hwT, hvw⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_biUnion.mpr ⟨w, hTS hwT, hvw⟩
  have hTc : IsCode T :=
    ⟨fun w hw => hc.1 w (hTS hw),
     fun u hu v hv hne => hc.2 u (hTS hu) v (hTS hv) hne⟩
  have hTout : ∀ w ∈ T, w ∉ B := fun w hw => hout w (hTS hw)
  have hsmall := Finset.card_le_card hsubset
  have ht := htight T hT hTc hTout (by omega)
  have heq := Finset.eq_of_subset_of_card_le hsubset (by omega)
  exact hcases T hT hTc hTout ht S hS hc hout heq.symm.subset

/-- The supplied Brouwer fixture, in its source line order. -/
def fixtureRows : List Word :=
  [190, 365, 858, 1429, 1649, 1954, 2443, 2589, 2792, 3111, 3282, 3384,
   3908, 4323, 4820, 4871, 5147, 5576, 5676, 6222, 6481, 6564, 6706, 7809,
   8409, 8499, 8646, 8869, 9322, 9750, 9993, 10356, 10819, 11152, 11404, 12572,
   12938, 13152, 13381, 13488, 14377, 15618, 16880, 16998, 17043, 17292, 17500, 17577,
   17731, 18629, 18710, 19233, 19978, 20533, 20778, 21065, 21638, 22288, 22680, 23648,
   24591, 25144, 25892, 26304, 26786, 26952, 27665, 28754, 29057, 31236, 32855, 33323,
   33588, 33729, 34020, 34062, 34456, 34993, 35170, 35462, 35913, 36984, 37005, 37266,
   38177, 38466, 39688, 39956, 41384, 41548, 42115, 42320, 43034, 43269, 44576, 45094,
   45585, 47296, 49354, 49433, 50226, 50693, 51244, 51792, 52608, 53572, 53920, 55299,
   57441, 57492, 58114, 62472, 196722, 197134, 197393, 197825, 198804, 200872, 201988, 203328,
   205848, 207136, 208899, 213378, 214560, 215049, 221252, 229413, 229704, 232450, 238208, 249872,
   327974, 328088, 328386, 328717, 329747, 330912, 332321, 332880, 336193, 338440, 340100, 344168,
   344596, 350464, 353282, 362240, 362564, 364554, 368688, 376961, 393865, 394310, 395361, 395532,
   396816, 397616, 399490, 401429, 401954, 402816, 405576, 409626, 409764, 410432, 414721, 426192,
   426243, 427048, 430596, 452608, 590405, 590512, 590986, 591200, 591960, 592642, 593942, 594185,
   598060, 600193, 603648, 606243, 609284, 610496, 614672, 622980, 623633, 628768, 630850, 639496,
   655435, 656168, 656658, 657028, 657856, 659556, 659601, 662536, 664144, 664609, 665606, 672005,
   673840, 676354, 680072, 688156, 688290, 690689, 700672, 705600, 786489, 786567, 786772, 788040,
   789028, 789761, 791424, 791586, 794848, 794890, 800784, 803984, 804930, 806924, 811521, 819730,
   821384, 823361, 828420, 835872]

def fixture : Finset Word := fixtureRows.toFinset

theorem fixture_card_le : fixture.card ≤ 232 := by
  exact List.toFinset_card_le fixtureRows

/-- The precise local exclusion statement for the 232-word fixture. -/
def RadiusEightExclusion : Prop :=
  ∀ C : Finset Word, IsCode C → (fixture \ C).card ≤ 8 → C.card ≤ 232

/-- The census is replayed externally. This theorem checks its mathematical use. -/
theorem fixture_exclusion_of_census
    (hminimum : MinimumBlockers fixture) (htight : TripleSaturation fixture)
    (hcases : ProjectedObstruction fixture) : RadiusEightExclusion := by
  intro C hc hnear
  exact (exclude_of_census hminimum (noFour_of_projection htight hcases) hc hnear).trans
    fixture_card_le

end AutoMath.Cwc2066RadiusEight
