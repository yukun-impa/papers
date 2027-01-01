import AutoMath.SignedPaleyDisksTables

namespace AutoMath.SignedPaleyDisks

namespace Annulus

/-- The first entry at the all-positive word joins (0,2,0,2) to
(4,18,4,18) in doubled codes. Flip just the first inner switch.
Alternatively change both copies of base 2 to base 0. The latter
keeps the perimeter and both diagonals, but the first link is absent. -/
theorem bad_label_rejected :
    let d : Diagonals := (none, none)
    let x := representative false d
    let n := entry (table0 false false) false false d d
    let flipped := n ^^^ (1 <<< (128 * 4))
    let collision := n ^^^ (1 <<< (128 * 3)) ^^^ (1 <<< (128 * 13))
    let good := fun z => (valid (shape 0) false x d z).testBit 0
    let meets := fun z => AnnulusWitness (shape 0) false (cross 0) 111 x (decode z 0)
    good n = true ∧ meets n ∧
    state (x 0) (decode flipped 0 0) = some true ∧
    good flipped = false ∧ ¬ meets flipped ∧
    Normalized false (decode collision 0) ∧ diagonals (decode collision 0) = d ∧
    state (x 0) (decode collision 0 0) = none ∧
    good collision = false ∧ ¬ meets collision := by
  decide +kernel

/-- Remove every witness for the first outer type without changing the
other eight rows. Even allowing another mask cannot cover word zero. -/
theorem missing_representative_rejected :
    let t := table0 false false
    let lost := [] :: t.tail
    let hits := fun u => (cover (shape 0) false false u 111).testBit 0
    111 ∈ masks false ∧ 335 ∈ masks false ∧ Selected false 335 (none, none) ∧
    hits t = true ∧ hits lost = false := by
  decide +kernel

end Annulus

theorem all_shapes : SevenAnnulusStep := by
  intro i
  fin_cases i
  · exact Annulus.shape0
  · exact Annulus.shape1
  · exact Annulus.shape2
  · exact Annulus.shape3
  · exact Annulus.shape4
  · exact Annulus.shape5
  · exact Annulus.shape6

theorem all_rows : ∀ r : AnnulusIndex (Fin 7), indexedRow shape r :=
  (indexed_iff shape).mpr all_shapes

/-- Every signing of the union of two recursively filled quadrilaterals
along their whole rim admits a switching homomorphism to Paley plus. -/
theorem solution : AutoMath.Statements.SignedPaleyDisks :=
  of_annulus_step (annulusStep_iff_indexed.mpr all_rows)

end AutoMath.SignedPaleyDisks
