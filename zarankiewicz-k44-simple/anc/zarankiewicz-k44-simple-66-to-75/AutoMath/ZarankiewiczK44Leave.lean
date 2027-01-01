import AutoMath.ZarankiewiczK44Basic

/-!
# The core bound for z(8,n;4,4), reduced to the leave census (light part)

Moved verbatim (task 35e699994b05) from `ZarankiewiczK44EightCore.lean`, which now imports
this file and keeps only `exact_of_census` (it needs the witnesses of
`ZarankiewiczK44Eight.lean`). This file depends only on `ZarankiewiczK44Basic.lean`.

`core_of_census : Census → CoreBound`, where `Census` says that there is no leave:
no assignment of multiplicities `≤ 3` to the 70 quadruples of an 8-set with total
`≤ 10` and divisible by 5, every point degree odd and every pair load divisible by 3.
`Census` is NOT proved in this file (task 80d6ef1b1d8c); everything else is.
-/

namespace AutoMath.ZarankiewiczK44Eight

open Finset

/-- The 70 quadruples of rows. -/
abbrev quads : Finset (Finset (Fin 8)) := (univ : Finset (Fin 8)).powersetCard 4

/-- The leave census (totals 0, 5 and 10): no multiset of quadruples on 8 points with
multiplicities at most 3, total at most 10 and divisible by 5, all point degrees odd
and all pair loads divisible by 3. -/
def Census : Prop :=
  ∀ N : Finset (Fin 8) → ℕ, (∀ Q ∈ quads, N Q ≤ 3) →
    (∀ r : Fin 8, (∑ Q ∈ quads.filter (fun Q => {r} ⊆ Q), N Q) % 2 = 1) →
    (∀ r x : Fin 8, r ≠ x → (∑ Q ∈ quads.filter (fun Q => {r, x} ⊆ Q), N Q) % 3 = 0) →
    (∑ Q ∈ quads, N Q) ≤ 10 → (∑ Q ∈ quads, N Q) % 5 = 0 → False

/-- Column `j` as a set of rows. -/
def col {n : ℕ} (M : BMat 8 n) (j : Fin n) : Finset (Fin 8) := univ.filter fun i => M i j = true

/-- Number of columns of `H` containing the row set `Q`. -/
def cov {n : ℕ} (M : BMat 8 n) (H : Finset (Fin n)) (Q : Finset (Fin 8)) : ℕ :=
  (H.filter fun j => Q ⊆ col M j).card

theorem cov_le {n : ℕ} (M : BMat 8 n) (H : Finset (Fin n)) (hM : K44Free M)
    (Q : Finset (Fin 8)) (hQ : Q ∈ quads) : cov M H Q ≤ 3 := by
  have h := (k44Free_iff M).mp hM Q hQ
  unfold common at h
  refine (card_le_card ?_).trans h
  intro j hj
  rw [mem_filter] at hj ⊢
  exact ⟨mem_univ _, fun i hi => (mem_filter.mp (hj.2 hi)).2⟩

/-- Double counting of the covered quadruples through a fixed set `T` of rows. -/
theorem load {n : ℕ} (M : BMat 8 n) (H : Finset (Fin n)) (T : Finset (Fin 8)) (hT : T.card ≤ 4) :
    ∑ Q ∈ quads.filter (fun Q => T ⊆ Q), cov M H Q =
      ∑ j ∈ H, if T ⊆ col M j then ((col M j).card - T.card).choose (4 - T.card) else 0 := by
  simp only [cov, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← card_filter, filter_filter]
  have hset : (quads.filter fun Q => T ⊆ Q ∧ Q ⊆ col M j) =
      ((col M j).powersetCard 4).filter fun Q => T ⊆ Q := by
    ext Q
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    tauto
  rw [hset]
  split_ifs with h
  · exact card_filter_powersetCard_subset T (col M j) 4 h hT
  · apply card_eq_zero.mpr
    exact filter_eq_empty_iff.mpr fun Q hQ hTQ => h (hTQ.trans (mem_powersetCard.mp hQ).1)

/-- The leave identity: leave through `T` plus covered quadruples through `T` is
`3 · C(8 − |T|, 4 − |T|)`. -/
theorem leave {n : ℕ} (M : BMat 8 n) (H : Finset (Fin n)) (hM : K44Free M)
    (T : Finset (Fin 8)) (hT : T.card ≤ 4) :
    (∑ Q ∈ quads.filter (fun Q => T ⊆ Q), (3 - cov M H Q)) +
      (∑ j ∈ H, if T ⊆ col M j then ((col M j).card - T.card).choose (4 - T.card) else 0) =
      3 * (8 - T.card).choose (4 - T.card) := by
  rw [← load M H T hT, ← sum_add_distrib]
  have hc : (quads.filter fun Q => T ⊆ Q).card = (8 - T.card).choose (4 - T.card) := by
    have := card_filter_powersetCard_subset T (univ : Finset (Fin 8)) 4 (subset_univ _) hT
    simpa using this
  rw [← hc, mul_comm, ← smul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro Q hQ
  have := cov_le M H hM Q (mem_filter.mp hQ).1
  omega

private def gf (d : ℕ) : ℕ := d.choose 4 + 45 - 10 * d

private theorem colfacts (d : ℕ) (h5 : 5 ≤ d) (h8 : d ≤ 8) :
    10 * d + gf d = d.choose 4 + 45 ∧ (gf d ≤ 10 → 2 ∣ (d - 1).choose 3) ∧
      (gf d = 0 → 5 ∣ d.choose 4 ∧ 3 ∣ (d - 2).choose 2) ∧ (gf d = 0 ∨ 10 ≤ gf d) := by
  interval_cases d <;> decide

/-- The core bound follows from the leave census. -/
theorem core_of_census (hC : Census) : CoreBound := by
  intro n M H hM h5
  by_contra hlt
  rw [not_le] at hlt
  have hd8 : ∀ j, (col M j).card ≤ 8 := fun j => by
    simpa using card_le_univ (col M j)
  have hd5 : ∀ j ∈ H, 5 ≤ (col M j).card := h5
  have hV : 9 * H.card + 40 ≤ 2 * ∑ j ∈ H, (col M j).card := by
    rw [mul_sum]; exact hlt
  -- total
  have I0 := leave M H hM ∅ (by simp)
  simp only [empty_subset, filter_true, if_true, card_empty, Nat.sub_zero] at I0
  have hG : 10 * (∑ j ∈ H, (col M j).card) + ∑ j ∈ H, gf (col M j).card =
      (∑ j ∈ H, (col M j).card.choose 4) + 45 * H.card := by
    rw [mul_sum, ← sum_add_distrib]
    have : (∑ j ∈ H, ((col M j).card.choose 4 + 45)) =
        (∑ j ∈ H, (col M j).card.choose 4) + 45 * H.card := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
    rw [← this]
    exact sum_congr rfl fun j hj => (colfacts _ (hd5 j hj) (hd8 j)).1
  have hc84 : (8 : ℕ).choose 4 = 70 := by decide
  rw [hc84] at I0
  have hGle : ∀ j ∈ H, gf (col M j).card ≤ ∑ j ∈ H, gf (col M j).card := fun j hj =>
    single_le_sum (f := fun j => gf (col M j).card) (fun _ _ => Nat.zero_le _) hj
  -- point degrees are odd
  have hodd : ∀ r : Fin 8, (∑ Q ∈ quads.filter (fun Q => {r} ⊆ Q), (3 - cov M H Q)) % 2 = 1 := by
    intro r
    have I1 := leave M H hM {r} (by simp)
    simp only [card_singleton] at I1
    have hc73 : (7 : ℕ).choose 3 = 35 := by decide
    rw [show (8 - 1 : ℕ) = 7 from rfl, show (4 - 1 : ℕ) = 3 from rfl, hc73] at I1
    have hev : 2 ∣ ∑ j ∈ H, if {r} ⊆ col M j then ((col M j).card - 1).choose 3 else 0 := by
      apply dvd_sum
      intro j hj
      split_ifs
      · exact (colfacts _ (hd5 j hj) (hd8 j)).2.1 (by have := hGle j hj; omega)
      · exact dvd_zero _
    omega
  have hD0 : (∑ Q ∈ quads.filter (fun Q => {(0 : Fin 8)} ⊆ Q), (3 - cov M H Q)) ≤
      ∑ Q ∈ quads, (3 - cov M H Q) :=
    sum_le_sum_of_subset (filter_subset _ _)
  have h0 := hodd 0
  have hg0 : ∀ j ∈ H, gf (col M j).card = 0 := fun j hj => by
    have h1 := hGle j hj
    have h2 := (colfacts _ (hd5 j hj) (hd8 j)).2.2.2
    omega
  have h5dvd : 5 ∣ ∑ j ∈ H, (col M j).card.choose 4 :=
    dvd_sum fun j hj => ((colfacts _ (hd5 j hj) (hd8 j)).2.2.1 (hg0 j hj)).1
  refine hC (fun Q => 3 - cov M H Q) (fun Q _ => Nat.sub_le _ _) hodd ?_ (by omega) (by omega)
  intro r x hrx
  have I2 := leave M H hM {r, x} (by rw [card_pair hrx]; decide)
  rw [card_pair hrx] at I2
  have hc62 : (6 : ℕ).choose 2 = 15 := by decide
  rw [show (8 - 2 : ℕ) = 6 from rfl, show (4 - 2 : ℕ) = 2 from rfl, hc62] at I2
  have h3 : 3 ∣ ∑ j ∈ H, if {r, x} ⊆ col M j then ((col M j).card - 2).choose 2 else 0 := by
    apply dvd_sum
    intro j hj
    split_ifs
    · exact ((colfacts _ (hd5 j hj) (hd8 j)).2.2.1 (hg0 j hj)).2
    · exact dvd_zero _
  omega

/-- Unconditional given the census: `2·z(8,n;4,4) ≤ 9n + 39` for every `n`. -/
theorem upper_of_census (hC : Census) {n : ℕ} (M : BMat 8 n) (hM : K44Free M) :
    ones M ≤ 9 * n / 2 + 19 + n % 2 :=
  upper_of_core (core_of_census hC) M hM

end AutoMath.ZarankiewiczK44Eight
