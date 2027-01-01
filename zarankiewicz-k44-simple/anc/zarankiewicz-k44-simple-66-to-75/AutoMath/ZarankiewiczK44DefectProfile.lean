import AutoMath.ZarankiewiczK44TailRigidity

/-!
# Distinct columns one below the unrestricted maximum at widths 64 and 65

The column costs leave at most six units. A short column would leave a
simple unrestricted maximizer on deletion. With a six, the remaining
heavy columns give 33 distinct complementary triples. Count coincidences
of pairs of triples, then coincidences with the pair marking the six.

The two moment estimates below work for any number of distinct triples.
In particular the unmarked estimate suffices to rule out equality after
deletion, without importing the width-59 census.
-/

namespace AutoMath.ZarankiewiczK44Eight

open Finset

namespace DefectProfile

abbrev R := Finset (Fin 8)
abbrev Family := Finset R
abbrev level (k : ℕ) := (univ : R).powersetCard k

def load (F : Family) (X : R) := (F.filter (· ⊆ X)).card
def Legal (F : Family) := ∀ Q ∈ quads, load F Q ≤ 3

def marked (F : Family) (B Q : R) := load F Q + if B ⊆ Q then 1 else 0

def deg (F : Family) (A : R) := (F.filter (A ⊆ ·)).card

private theorem degree_sum (F : Family) (ht : F ⊆ level 3) :
    ∑ A ∈ level 2, deg F A = F.card * 3 := by
  simp only [deg, card_filter]
  rw [sum_comm]
  have h (t : R) (h : t ∈ F) :
      (∑ A ∈ level 2, if A ⊆ t then 1 else 0) = 3 := by
    rw [← card_filter, show ((level 2).filter (· ⊆ t)) = t.powersetCard 2 by
      ext; simp [level, and_comm]]
    rw [card_powersetCard, (mem_powersetCard.mp (ht h)).2]
    decide
  rw [sum_const_nat h]

/-- Count unordered pairs of distinct triples at a common pair or quartet. -/
private theorem pairs (F L : Family) (p : R → R → Prop) [DecidableRel p] :
    ∑ X ∈ L, ((F.filter (p X)).card.choose 2) =
      ∑ S ∈ F.powersetCard 2, (L.filter fun X => ∀ t ∈ S, p X t).card := by
  have eq (X : R) : (F.filter (p X)).powersetCard 2 =
      (F.powersetCard 2).filter (fun S => ∀ t ∈ S, p X t) := by
    ext S
    simp only [mem_powersetCard, mem_filter, subset_iff]
    exact ⟨fun h => ⟨⟨fun _ ht => (h.1 ht).1, h.2⟩, fun _ ht => (h.1 ht).2⟩,
      fun h => ⟨fun t ht => ⟨h.1.1 ht, h.2 t ht⟩, h.1.2⟩⟩
  simp only [← card_powersetCard, eq]
  simp only [card_filter]
  rw [sum_comm]

private theorem cofaces (S : R) (hs : S.card ≤ 4) :
    ((level 4).filter (S ⊆ ·)).card = (8-S.card).choose (4-S.card) := by
  simpa using card_filter_powersetCard_subset S (univ : R) 4 (subset_univ _) hs

theorem moment (F : Family) (ht : F ⊆ level 3) :
    ∑ A ∈ level 2, (deg F A).choose 2 = ∑ Q ∈ level 4, (load F Q).choose 2 := by
  unfold deg load
  rw [pairs F _ (fun A t => A ⊆ t), pairs F _ (fun Q t => t ⊆ Q)]
  refine sum_congr rfl fun S hs => ?_
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hs
  obtain ⟨u,v,huv,rfl⟩ := card_eq_two.mp hc
  have hu := (mem_powersetCard.mp (ht (hs (show u ∈ ({u,v} : Family) by simp)))).2
  have hv := (mem_powersetCard.mp (ht (hs (show v ∈ ({u,v} : Family) by simp)))).2
  have hi := card_inter_add_card_union u v
  have hlt : u.card < (u ∪ v).card := card_lt_card ⟨subset_union_left, fun h =>
    huv (eq_of_subset_of_card_le (subset_union_right.trans h) (by omega)).symm⟩
  rw [show ((level 2).filter fun A => ∀ t ∈ ({u,v} : Family), A ⊆ t) =
        (u ∩ v).powersetCard 2 by ext; simp [level, subset_inter_iff, and_comm],
      show ((level 4).filter fun Q => ∀ t ∈ ({u,v} : Family), t ⊆ Q) =
        (level 4).filter (u ∪ v ⊆ ·) by ext; simp [union_subset_iff], card_powersetCard]
  by_cases h : (u ∪ v).card ≤ 4
  · rw [cofaces _ h, show (u ∩ v).card = 2 by omega, show (u ∪ v).card = 4 by omega]
    decide
  · have he : (level 4).filter (u ∪ v ⊆ ·) = ∅ := filter_eq_empty_iff.mpr fun Q hq hsub =>
      h ((card_le_card hsub).trans_eq (mem_powersetCard.mp hq).2)
    rw [he, card_empty, Nat.choose_eq_zero_of_lt (by omega)]

private theorem slope (d : ℕ) : 3*d ≤ d.choose 2 + 6 := by
  induction d with
  | zero => decide
  | succ d ih =>
    by_cases h : d < 3
    · interval_cases d <;> decide
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    change 3 * (d + 1) ≤ d + d.choose 2 + 6
    omega

/-- Three per pair incidence, paying six per pair. Unlike the marked
case, all 28 pairs count. Each triple also lies in five quartets. -/
theorem unmarked_bound (F : Family) (ht : F ⊆ level 3) (hf : Legal F) :
    3 * (quads.filter fun Q => load F Q < 3).card + 13 * F.card ≤ 546 := by
  have lo := sum_le_sum (s := level 2) fun A _ => slope (deg F A)
  rw [← mul_sum, degree_sum F ht, sum_add_distrib, moment F ht,
    sum_const, smul_eq_mul, show (level 2).card = 28 by decide] at lo
  have total : ∑ Q ∈ quads, load F Q = F.card * 5 := by
    simp only [load, card_filter]
    rw [sum_comm]
    have h (t : R) (h : t ∈ F) :
        (∑ Q ∈ quads, if t ⊆ Q then 1 else 0) = 5 := by
      have hc := (mem_powersetCard.mp (ht h)).2
      rw [← card_filter, cofaces _ (by omega), hc]
      decide
    rw [sum_const_nat h]
  have point (k : ℕ) (hk : k ≤ 3) :
      2 * k.choose 2 + 3 * (if k < 3 then 1 else 0) ≤ k + 3 := by
    interval_cases k <;> decide
  have hi := sum_le_sum (s := quads) fun Q hQ => point _ (hf Q hQ)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← card_filter, sum_add_distrib, total,
    sum_const, smul_eq_mul, show quads.card = 70 by decide] at hi
  change 3 * (F.card * 3) ≤ (∑ Q ∈ quads, (load F Q).choose 2) + 28 * 6 at lo
  linarith only [lo, hi]

/-- Omit the marked pair from the slope bound. For 33 triples this
gives at least 135 − 3 deg(B) coincidences. -/
private theorem lower (F : Family) (ht : F ⊆ level 3)
    (B : R) (hb : B.card = 2) :
    9 * F.card ≤ (∑ Q ∈ level 4, (load F Q).choose 2) + 3 * deg F B + 162 := by
  have hB : B ∈ level 2 := mem_powersetCard.mpr ⟨subset_univ _, hb⟩
  have h := sum_le_sum (s := (level 2).erase B) fun A _ => slope (deg F A)
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, card_erase_of_mem hB,
    show (level 2).card = 28 by decide] at h
  have hd := sum_erase_add (level 2) (deg F) hB
  have hm := sum_erase_add (level 2) (fun A => (deg F A).choose 2) hB
  rw [degree_sum F ht] at hd
  rw [moment F ht] at hm
  omega

/-- A triple survives exactly |X| - 3 of the one-point deletions. -/
private theorem deletion_sum {F : Family} (ht : F ⊆ level 3) (X : R) :
    ∑ i ∈ X, load F (X.erase i) = (X.card - 3) * load F X := by
  unfold load
  rw [card_filter, mul_sum]
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun t h => ?_
  rw [← card_filter]
  by_cases he : t ⊆ X
  · have eq : X.filter (fun i => t ⊆ X.erase i) = X \ t := by
      ext i
      simp [subset_erase, he]
    rw [eq, card_sdiff_of_subset he, (mem_powersetCard.mp (ht h)).2, ite_eq_left he, mul_one]
  · have eq : X.filter (fun i => t ⊆ X.erase i) = ∅ := by
      exact filter_eq_empty_iff.mpr fun i _ h => he (h.trans (erase_subset _ _))
    rw [eq, card_empty, ite_eq_right he, mul_zero]

/-- Five points have at most seven triples, so six have at most fourteen. -/
private theorem six_bound {F : Family} (ht : F ⊆ level 3) (hf : Legal F)
    (X : R) (hx : X.card = 6) : load F X ≤ 14 := by
  have five (Y : R) (hy : Y.card = 5) : load F Y ≤ 7 := by
    have h := sum_le_sum (s := Y) fun i hi => hf (Y.erase i)
      (mem_powersetCard.mpr ⟨subset_univ _, by rw [card_erase_of_mem hi, hy]⟩)
    rw [deletion_sum ht, sum_const, smul_eq_mul, hy] at h
    omega
  have h := sum_le_sum (s := X) fun i hi => five (X.erase i) (by rw [card_erase_of_mem hi, hx])
  rw [deletion_sum ht, sum_const, smul_eq_mul, hx] at h
  omega

/-- A triple meeting B in one point yields one common quartet.
A triple containing B yields five. Charge a miss to the six points off B. -/
private theorem contribution (B t : R) (hb : B.card = 2) (ht : t.card = 3) :
    1 + 4 * (if B ⊆ t then 1 else 0) ≤
      ((level 4).filter (B ∪ t ⊆ ·)).card + (if t ⊆ Bᶜ then 1 else 0) := by
  by_cases h : B ⊆ t
  · rw [Finset.union_eq_right.mpr h, cofaces _ (by omega), ht, ite_eq_left h]
    exact Nat.le_add_right 5 _
  rw [ite_eq_right h]
  by_cases hd : t ⊆ Bᶜ
  · rw [ite_eq_left hd]; omega
  have hi : 0 < (B ∩ t).card := by
    rw [card_pos, ← not_disjoint_iff_nonempty_inter]
    exact fun hh => hd (subset_compl_iff_disjoint_left.mpr hh)
  have := card_inter_add_card_union B t
  have hlt : t.card < (B ∪ t).card :=
    card_lt_card ⟨subset_union_right, fun hs => h (subset_union_left.trans hs)⟩
  rw [cofaces _ (by omega), show (B ∪ t).card = 4 by omega]
  simp

private theorem extra (F : Family) (ht : F ⊆ level 3) (hf : Legal F)
    (B : R) (hb : B.card = 2) :
    F.card + 4 * deg F B ≤ (∑ Q ∈ level 4, if B ⊆ Q then load F Q else 0) + 14 := by
  have h := sum_le_sum (s := F) fun t h => contribution B t hb (mem_powersetCard.mp (ht h)).2
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, ← card_filter,
    sum_add_distrib, ← card_filter] at h
  have eq : ∑ t ∈ F, ((level 4).filter (B ∪ t ⊆ ·)).card =
      ∑ Q ∈ level 4, if B ⊆ Q then load F Q else 0 := by
    simp only [load, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun Q _ => ?_
    by_cases hq : B ⊆ Q <;> simp [union_subset_iff, hq]
  rw [eq] at h
  have h6 := six_bound ht hf Bᶜ (by rw [card_compl, Fintype.card_fin, hb])
  unfold load at h6
  unfold deg
  omega

/-- At 33 triples the marked moment is at least 154 + deg(B).
If U quartets are unsaturated, the moment is at most 210 − 2U. -/
theorem marked_bound (F : Family) (ht : F ⊆ level 3)
    (B : R) (hb : B.card = 2) (hf : ∀ Q ∈ level 4, marked F B Q ≤ 3) :
    2 * ((level 4).filter fun Q => marked F B Q < 3).card + 10 * F.card + deg F B ≤ 386 := by
  have hl : Legal F := fun Q hQ => (Nat.le_add_right _ _).trans (hf Q hQ)
  have point (l : ℕ) (r : Prop) [Decidable r] (h : l + (if r then 1 else 0) ≤ 3) :
      l.choose 2 + (if r then l else 0) + 2 * (if l + (if r then 1 else 0) < 3 then 1 else 0) ≤ 3 := by
    have hu : l ≤ 3 := by omega
    by_cases hr : r <;> simp [hr] at h ⊢ <;> interval_cases l <;> decide
  have h := sum_le_sum (s := level 4) fun Q hQ => point (load F Q) (B ⊆ Q) (hf Q hQ)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← card_filter, sum_const, smul_eq_mul,
    show (level 4).card = 70 by decide] at h
  unfold marked
  linarith only [h, lower F ht B hb, extra F ht hl B hb]

variable {n : ℕ}

private def zeros (M : BMat 8 n) (j : Fin n) := (col M j)ᶜ

private theorem zeros_size (M : BMat 8 n) (j : Fin n) :
    (zeros M j).card = 8 - colSize M j := by
  rw [zeros, card_compl, Fintype.card_fin]
  rfl

private theorem zeros_injective {M : BMat 8 n} (hs : Function.Injective (col M)) :
    Function.Injective (zeros M) := by
  intro j k h
  exact hs (by simpa [zeros] using congrArg (fun X : R => Xᶜ) h)

/-- A count of columns by their zero sets, still with labelled indices. -/
private def countIn (M : BMat 8 n) (J : Finset (Fin n)) (Q : R) :=
  (J.filter fun j => zeros M j ⊆ Q).card

private theorem countIn_le {M : BMat 8 n} (hf : K44Free M) (J : Finset (Fin n))
    (Q : R) (h : Q ∈ quads) : countIn M J Q ≤ 3 := by
  have hq : Qᶜ ∈ quads := mem_powersetCard.mpr ⟨subset_univ _, by
    rw [card_compl, Fintype.card_fin, (mem_powersetCard.mp h).2]⟩
  refine le_trans (card_le_card ?_) (cov_le M J hf Qᶜ hq)
  intro j hj
  obtain ⟨hJ,hsub⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hJ, by simpa [zeros] using Finset.compl_subset_compl.mpr hsub⟩

/-- The four-columns inject into the unsaturated loads of any chosen heavy core. -/
private theorem need {M : BMat 8 n} (hf : K44Free M) (hs : Function.Injective (col M))
    (J : Finset (Fin n)) (hj : ∀ j ∈ J, colSize M j ≠ 4) :
    tailCount M 4 ≤ (quads.filter fun Q => countIn M J Q < 3).card := by
  refine card_le_card_of_injOn (zeros M) ?_ (zeros_injective hs).injOn
  intro j h
  have h4 : colSize M j = 4 := (mem_filter.mp h).2
  have hq : zeros M j ∈ quads := mem_powersetCard.mpr
    ⟨subset_univ _, by rw [zeros_size, h4]⟩
  refine mem_filter.mpr ⟨hq, lt_of_lt_of_le ?_ (countIn_le hf univ _ hq)⟩
  apply card_lt_card
  refine ⟨filter_subset_filter _ (subset_univ J), fun sub => ?_⟩
  have hm : j ∈ univ.filter (fun i => zeros M i ⊆ zeros M j) :=
    mem_filter.mpr ⟨mem_univ _, Subset.rfl⟩
  exact hj j (mem_filter.mp (sub hm)).1 h4

/-- Transfer both estimates to column indices. Any one six can
serve as the mark, even if more heavy columns are present. -/
theorem incidence_bounds (M : BMat 8 n) (hf : K44Free M) (hs : Function.Injective (col M)) :
    3 * tailCount M 4 + 13 * tailCount M 5 ≤ 546 ∧
    (0 < tailCount M 6 → 2 * tailCount M 4 + 10 * tailCount M 5 ≤ 386) := by
  let J := univ.filter fun j => colSize M j = 5
  let F := J.image (zeros M)
  have hj : ∀ j ∈ J, colSize M j = 5 := fun _ h => (mem_filter.mp h).2
  have hc : F.card = tailCount M 5 := card_image_of_injective J (zeros_injective hs)
  have ht : F ⊆ level 3 := by
    intro t h
    obtain ⟨j,hj',rfl⟩ := mem_image.mp h
    exact mem_powersetCard.mpr ⟨subset_univ _, by rw [zeros_size, hj j hj']⟩
  have he (Q : R) : load F Q = countIn M J Q := by
    rw [load, show F = J.image (zeros M) from rfl, filter_image,
        card_image_of_injective _ (zeros_injective hs)]
    rfl
  constructor
  · have leg : Legal F := fun Q hQ => (he Q).le.trans (countIn_le hf J Q hQ)
    have ub := unmarked_bound F ht leg
    have lb := need hf hs J (fun j h => by rw [hj j h]; decide)
    simp only [he, hc] at ub
    omega
  · intro hr
    obtain ⟨k,hk⟩ := card_pos.mp hr
    have hk6 : colSize M k = 6 := (mem_filter.mp hk).2
    have hkJ : k ∉ J := fun h => by have := hj k h; omega
    let B := zeros M k
    have hb : B.card = 2 := by rw [show B = zeros M k from rfl, zeros_size, hk6]
    have eq (Q : R) : marked F B Q = countIn M (insert k J) Q := by
      rw [marked, he, countIn, countIn, filter_insert]
      have hnot : k ∉ J.filter (fun j => zeros M j ⊆ Q) := by simp [hkJ]
      by_cases h : zeros M k ⊆ Q <;> simp [B, h, hnot]
    have ub := marked_bound F ht B hb
      (fun Q hQ => (eq Q).le.trans (countIn_le hf _ Q hQ))
    have lb := need hf hs (insert k J) (by
      intro j h
      rcases mem_insert.mp h with rfl | h
      · omega
      · rw [hj j h]; decide)
    simp only [eq, hc] at ub
    calc
      _ ≤ 2 * (quads.filter fun Q => countIn M (insert k J) Q < 3).card + 10 * tailCount M 5 :=
        Nat.add_le_add (Nat.mul_le_mul_left _ lb) le_rfl
      _ ≤ 386 := (Nat.le_add_right _ (deg F B)).trans ub

/-- The deletion only needs the simple upper bound from width 63 on.
The Roman bound gives 4n + 36. At equality, either 36 fives need at
least 27 fours or 37 fives need at least 25. Both violate the unmarked
moment inequality. -/
private theorem upper (N : BMat 8 n) (lo : 63 ≤ n)
    (hf : K44Free N) (hs : Function.Injective (col N)) : ones N ≤ 4 * n + 35 := by
  have ub := (tail_upper N hf).1
  by_contra! h
  have hw : ones N = tailValue n := by unfold tailValue; split <;> omega
  have hm := (incidence_bounds N hf hs).1
  rcases (roman_profile N hf (by omega) hw).alternatives with h | h <;> omega

/-- Remove a column by its index. Its size is exactly the lost weight. -/
private theorem min_size (M : BMat 8 n) (lo : 64 ≤ n) (hf : K44Free M)
    (hs : Function.Injective (col M)) (hw : ones M = 4 * n + 35) (k : Fin n) :
    4 ≤ colSize M k := by
  cases n with
  | zero => omega
  | succ m =>
    let N : BMat 8 m := fun i j => M i (k.succAbove j)
    have hN : K44Free N := by
      refine (k44Free_iff _).mpr fun Q hQ => le_trans ?_ ((k44Free_iff _).mp hf Q hQ)
      refine card_le_card_of_injOn k.succAbove ?_ Fin.succAbove_right_injective.injOn
      intro j h
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩
    have ub := upper N (by omega) hN (hs.comp Fin.succAbove_right_injective)
    rw [ones_eq_sum, Fin.sum_univ_succAbove _ k] at hw
    change colSize M k + ∑ j, colSize N j = _ at hw
    rw [← ones_eq_sum] at hw
    omega

/-- The cost relative to the line through sizes four and five. -/
def cost (k : ℕ) := k.choose 4 + 15 - 4 * k

theorem cost_table : (List.range 9).map cost = [15,11,7,3,0,0,6,22,53] := by decide

theorem slack (M : BMat 8 n) (hf : K44Free M) (hw : ones M = 4 * n + 35) :
    n + (∑ j, cost (colSize M j)) + (fourSlots M univ).card = 70 := by
  have he (j : Fin n) : cost (colSize M j) + 4 * colSize M j =
      (colSize M j).choose 4 + 15 := by
    apply Nat.sub_add_cancel
    have := (tail_column_bounds (colSize M j)
      (by unfold colSize; exact (card_filter_le _ _).trans (by simp))).1
    omega
  have h := sum_congr (s₁ := univ) rfl fun j _ => he j
  rw [sum_add_distrib, ← mul_sum, ← ones_eq_sum, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul] at h
  have := fourSlots_card_add M hf univ
  omega

/-- With a six the weight and cost equations force width 64, 33 fives
and 30 fours. The marked bound then reads 390 ≤ 386. -/
theorem counts (M : BMat 8 n) (lo : 64 ≤ n) (hf : K44Free M)
    (hs : Function.Injective (col M)) (hw : ones M = 4 * n + 35) :
    tailCount M 4 = n - 35 ∧ tailCount M 5 = 35 ∧ tailCount M 6 = 0 ∧
    ∀ j, colSize M j = 4 ∨ colSize M j = 5 ∨ colSize M j = 6 := by
  have budget := slack M hf hw
  have sizes (j : Fin n) : colSize M j = 4 ∨ colSize M j = 5 ∨ colSize M j = 6 := by
    have h := single_le_sum (f := fun i => cost (colSize M i))
      (fun _ _ => Nat.zero_le _) (mem_univ j)
    have check (k : ℕ) (hl : 4 ≤ k) (hh : k ≤ 8) :
        cost k ≤ 6 → k = 4 ∨ k = 5 ∨ k = 6 := by interval_cases k <;> decide
    exact check _ (min_size M lo hf hs hw j)
      (by unfold colSize; exact (card_filter_le _ _).trans (by simp)) (by omega)
  have group (f : ℕ → ℕ) : ∑ j, f (colSize M j) =
      tailCount M 4 * f 4 + tailCount M 5 * f 5 + tailCount M 6 * f 6 := by
    simp only [tailCount, card_filter, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rcases sizes j with h | h | h <;> simp [h]
  have ht := group (fun _ => 1)
  have hk := group id
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at ht
  simp only [id_eq, ← ones_eq_sum] at hk
  rw [group cost, show cost 4 = 0 by decide, show cost 5 = 0 by decide,
    show cost 6 = 6 by decide] at budget
  have h6 : tailCount M 6 = 0 := by
    by_contra h
    have := (incidence_bounds M hf hs).2 (Nat.pos_of_ne_zero h)
    omega
  exact ⟨by omega, by omega, h6, sizes⟩

end DefectProfile

/-- In particular at widths 64 and 65, a free matrix with distinct
column supports and 4n + 35 ones must have 35 fives and otherwise fours.
The same estimates exclude larger widths at this weight. -/
theorem simple_defect_profile {n : ℕ} (M : BMat 8 n) (lo : 64 ≤ n) (hf : K44Free M)
    (hs : Function.Injective (col M)) (hw : ones M = 4 * n + 35) :
    n ≤ 65 ∧ tailCount M 5 = 35 ∧ tailCount M 4 = n - 35 ∧
    ∀ j, colSize M j = 4 ∨ colSize M j = 5 := by
  obtain ⟨h4,h5,h6,sizes⟩ := DefectProfile.counts M lo hf hs hw
  have bound := (DefectProfile.incidence_bounds M hf hs).1
  refine ⟨by omega, h5, h4, fun j => ?_⟩
  rcases sizes j with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · have : 0 < tailCount M 6 := card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, h⟩⟩
    omega

end AutoMath.ZarankiewiczK44Eight
