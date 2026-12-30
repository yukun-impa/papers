import AutoMath.TriangularStripSymmetry

/-!
# Column weight and column normaliser for the width-9 row transfer

The column weight is `xw σ = 2 ^ (number of false entries)` when `σ` has no two
consecutive `true` entries, and `0` otherwise.  This file proves

* `xw_le_pow` (T3): `xw σ ≤ 2 ^ n` on `pats n`;
* `norm_bound` (T2): `100 ^ n * dotVec (pats n) xw xw ≤ 2 * 483 ^ n`,

through the exact recurrence `a (n+2) = 4 a (n+1) + 4 a n`, `a 0 = 1`, `a 1 = 5`
for `a n = dotVec (pats n) xw xw`.  See research/notes/a8c2f920f6ee.md.  Init only.
-/

namespace AutoMath.TriangularStripNine

open AutoMath.TriangularCompletionFibre
open AutoMath.TriangularStripTransfer
open AutoMath.TriangularStripSymmetry

/-- No two consecutive `true` entries. -/
def noTT : Pat → Bool
  | a :: b :: l => !(a && b) && noTT (b :: l)
  | _ => true

/-- Number of `false` entries. -/
def numF : Pat → Nat
  | [] => 0
  | false :: l => numF l + 1
  | true :: l => numF l

/-- Column weight. -/
def xw (p : Pat) : Nat := if noTT p = true then 2 ^ numF p else 0

theorem noTT_false (p : Pat) : noTT (false :: p) = noTT p := by
  cases p with
  | nil => rfl
  | cons b l => simp [noTT]

theorem xw_false (p : Pat) : xw (false :: p) = 2 * xw p := by
  unfold xw
  rw [noTT_false]
  by_cases h : noTT p = true
  · rw [if_pos h, if_pos h]; simp only [numF, Nat.pow_succ]; exact Nat.mul_comm _ _
  · rw [if_neg h, if_neg h]

theorem xw_true_false (p : Pat) : xw (true :: false :: p) = xw (false :: p) := by
  unfold xw
  simp [noTT, numF]

theorem xw_true_true (p : Pat) : xw (true :: true :: p) = 0 := by
  simp [xw, noTT]

theorem xw_true_nil : xw [true] = 1 := by decide

theorem nF_le : ∀ p : Pat, numF p ≤ p.length
  | [] => Nat.le_refl _
  | false :: l => by simp only [numF, List.length_cons]; exact Nat.succ_le_succ (nF_le l)
  | true :: l => by simp only [numF, List.length_cons]; exact Nat.le_succ_of_le (nF_le l)

/-- (T3) -/
theorem xw_le_pow (n : Nat) (σ : Pat) (h : σ ∈ pats n) : xw σ ≤ 2 ^ n := by
  have hl := (mem_pats n σ).mp h
  unfold xw
  split
  · rw [← hl]; exact Nat.pow_le_pow_right (by decide) (nF_le σ)
  · exact Nat.zero_le _

theorem xw_le_pow_length (σ : Pat) : xw σ ≤ 2 ^ σ.length :=
  xw_le_pow σ.length σ ((mem_pats _ _).mpr rfl)

/-! ### The normaliser recurrence -/

def sq (p : Pat) : Nat := xw p * xw p

theorem sumOver_pats_succ (f : Pat → Nat) (k : Nat) :
    sumOver f (pats (k + 1)) = sumOver (fun p => f (false :: p) + f (true :: p)) (pats k) := by
  simp only [pats, sumOver_flatMap, sumOver, Nat.add_zero]

def aN (n : Nat) : Nat := dotVec (pats n) xw xw

theorem aN_eq (n : Nat) : aN n = sumOver sq (pats n) := rfl

theorem sq_false (p : Pat) : sq (false :: p) = 4 * sq p := by
  unfold sq
  rw [xw_false, Nat.mul_mul_mul_comm] <;> rfl

theorem aN_zero : aN 0 = 1 := by decide
theorem aN_one : aN 1 = 5 := by decide

theorem sumOver_sq_succ (j : Nat) :
    sumOver sq (pats (j + 1)) =
      4 * sumOver sq (pats j) + sumOver (fun p => sq (true :: p)) (pats j) := by
  rw [sumOver_pats_succ, sumOver_add']
  congr 1
  rw [← sumOver_const_mul]
  exact sumOver_congr _ (fun p _ => sq_false p)

theorem sumOver_sq_true_succ (k : Nat) :
    sumOver (fun p => sq (true :: p)) (pats (k + 1)) = 4 * sumOver sq (pats k) := by
  rw [sumOver_pats_succ, ← sumOver_const_mul]
  apply sumOver_congr
  intro p _
  show sq (true :: false :: p) + sq (true :: true :: p) = 4 * sq p
  have e1 : sq (true :: false :: p) = sq (false :: p) := by
    unfold sq; rw [xw_true_false]
  have e2 : sq (true :: true :: p) = 0 := by
    unfold sq; rw [xw_true_true]
  rw [e1, e2, Nat.add_zero, sq_false]

theorem aN_rec (k : Nat) : aN (k + 1 + 1) = 4 * aN (k + 1) + 4 * aN k := by
  rw [aN_eq, aN_eq, aN_eq, sumOver_sq_succ (k + 1), sumOver_sq_true_succ]

theorem norm_pair : ∀ k : Nat,
    100 ^ k * aN k ≤ 2 * 483 ^ k ∧ 100 ^ (k + 1) * aN (k + 1) ≤ 2 * 483 ^ (k + 1)
  | 0 => by decide
  | k + 1 => by
    obtain ⟨h0, h1⟩ := norm_pair k
    refine ⟨h1, ?_⟩
    rw [aN_rec]
    have p1 : 100 ^ (k + 1) = 100 ^ k * 100 := by rw [Nat.pow_succ]
    have p2 : 100 ^ (k + 1 + 1) = 100 ^ k * 100 * 100 := by rw [Nat.pow_succ, p1]
    have q1 : 483 ^ (k + 1) = 483 ^ k * 483 := by rw [Nat.pow_succ]
    have q2 : 483 ^ (k + 1 + 1) = 483 ^ k * 483 * 483 := by rw [Nat.pow_succ, q1]
    rw [p1, q1] at h1
    rw [p2, q2]
    revert h0 h1
    generalize 100 ^ k = X
    generalize 483 ^ k = Y
    generalize aN k = a0
    generalize aN (k + 1) = a1
    intro h0 h1
    have g : X * 100 * 100 * (4 * a1 + 4 * a0) =
        (100 * 4) * (X * 100 * a1) + (100 * 100 * 4) * (X * a0) := by
      rw [Nat.mul_add]
      congr 1 <;> ac_rfl
    rw [g]
    omega

/-- (T2) -/
theorem norm_bound (n : Nat) : 100 ^ n * dotVec (pats n) xw xw ≤ 2 * 483 ^ n :=
  (norm_pair n).1

end AutoMath.TriangularStripNine
