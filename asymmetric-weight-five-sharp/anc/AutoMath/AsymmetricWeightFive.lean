import AutoMath.Statements.AsymmetricWeightFive
import AutoMath.AsymmetricWeightFiveLower

/-!
# Sharp redundancy for Hamming weight under five asymmetric errors

For weights up to five use the scout's 11-bit rows. For arbitrary weights
use the 12-bit periodic construction of Hareesh K. and B. Sundar Rajan,
arXiv:2612.37558v1, §V.A, Construction 3 and Example 7.
-/

namespace AutoMath.AsymmetricWeightFive

open Finset

/-- All 15 increasing pairs of weights in the short table. -/
private theorem short_pairs : ∀ i j : Fin 6, i < j →
    6 ≤ max (scoutRow i \ scoutRow j).card
            (j.val - i.val + (scoutRow j \ scoutRow i).card) := by
  decide +kernel

/-- Example 7 at t = 5, with bit zero at the right end of each word. -/
private def periodMask : Fin 6 → ℕ :=
  ![0b111111011101, 0b100000000010, 0b010100100111,
    0b000011011000, 0b110111110010, 0b001001101101]

private def periodRow (a : Fin 6) : Finset (Fin 12) :=
  univ.filter fun b => (periodMask a).testBit b.val

/-- Least positive forward distance, including a full turn for equal residues. -/
private def gap (a b : Fin 6) : ℕ :=
  if a.val < b.val then b.val - a.val else b.val + 6 - a.val

/-- Equation (14) for all 30 ordered pairs of distinct residues. -/
private theorem period_pairs : ∀ a b : Fin 6, a ≠ b →
    6 ≤ max (periodRow a \ periodRow b).card
            (gap a b + (periodRow b \ periodRow a).card) := by
  decide +kernel

private def residue (i : ℕ) : Fin 6 := ⟨i % 6, Nat.mod_lt i (by decide)⟩

private theorem periodic_bound (i j : ℕ) (hij : i < j) :
    6 ≤ max (periodRow (residue i) \ periodRow (residue j)).card
            (j - i + (periodRow (residue j) \ periodRow (residue i)).card) := by
  have hgap : gap (residue i) (residue j) ≤ j - i := by
    by_cases h : i % 6 < j % 6 <;> simp [gap, residue, h] <;> omega
  by_cases h : residue i = residue j
  · rw [h] at hgap
    have : 6 ≤ j - i := by simpa [gap] using hgap
    exact le_max_of_le_right (this.trans (Nat.le_add_right ..))
  · exact (period_pairs _ _ h).trans (max_le_max le_rfl (Nat.add_le_add_right hgap _))

/-- A table passing the nested-pair tests works on arbitrary messages of the
same weights. Embedding the parity coordinates pads each row with zeros. -/
private theorem from_rows {k n r : ℕ} (hr : n ≤ r)
    (P : Fin (k + 1) → Finset (Fin n))
    (hp : ∀ i j, i < j →
      6 ≤ max (P i \ P j).card (j.val - i.val + (P j \ P i).card)) :
    ∃ p : Finset (Fin k) → Finset (Fin r),
      ∀ x y : Finset (Fin k), x.card ≠ y.card →
        6 ≤ max ((x \ y).card + (p x \ p y).card)
                ((y \ x).card + (p y \ p x).card) := by
  let idx (x : Finset (Fin k)) : Fin (k + 1) :=
    ⟨x.card, Nat.lt_succ_of_le (card_finset_fin_le x)⟩
  have ordered (u v : Finset (Fin k)) (huv : u.card < v.card) :
      6 ≤ max ((u \ v).card + (P (idx u) \ P (idx v)).card)
              ((v \ u).card + (P (idx v) \ P (idx u)).card) :=
    (hp (idx u) (idx v) huv).trans
      (max_le_max (Nat.le_add_left ..) (Nat.add_le_add_right (le_card_sdiff u v) _))
  refine ⟨fun x => (P (idx x)).map (Fin.castLEEmb hr), ?_⟩
  intro x y h
  simp only [← Finset.map_sdiff, card_map]
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact ordered x y hlt
  · rw [max_comm]
    exact ordered y x hgt

/-- The exact threshold for all message lengths at least four. -/
theorem solution : AutoMath.Statements.AsymmetricWeightFive := by
  intro k r hk
  refine ⟨lower_bound k r hk, ?_⟩
  intro hr
  split at hr
  · rename_i h
    refine from_rows hr (fun i => scoutRow (Fin.castLE (Nat.succ_le_succ h) i)) ?_
    intro i j hij
    exact short_pairs _ _ hij
  · exact from_rows hr (fun i => periodRow (residue i.val))
      (fun i j hij => periodic_bound i.val j.val hij)

end AutoMath.AsymmetricWeightFive
