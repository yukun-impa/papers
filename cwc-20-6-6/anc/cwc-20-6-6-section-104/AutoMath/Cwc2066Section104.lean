import AutoMath.Cwc2066TwoShort
import Mathlib.Data.Finset.Max

/-!
# Retaining at least 104 blocks of a 112-block section

At eight deletions a gain would require 118 words using at least
two tail points and eight covered singleton words. After excluding
larger tails there are two units of deficit among the six pairs.
Both must occur at a point carrying at least four covered heads.
-/

namespace AutoMath.Cwc2066Section104

open Finset AutoMath.Cwc2066SixLines AutoMath.Cwc2066TailPairs
  AutoMath.Cwc2066Projection AutoMath.Cwc2066SectionBound
open AutoMath.Cwc2066HeadBlockers (Section)
open AutoMath.Cwc2066NineBlockers (exceptional_eight section_bound_eight)
open AutoMath.Cwc2066ThreeTailBound (occupied_spokes section_bound_three_tail)
open AutoMath.Cwc2066TwoShort (covered_le_three)

variable {C : Finset Block} {H : Finset Line} {e f g : Finset (Fin 4)} {w i j k : Fin 4}

/-- A four-tail word uses two of the eighty incidences at every pair,
in addition to the four used by each exact pair word. -/
lemma short_of_four_tail (hc : Packing C) (pos : 0 < n C 4) (he : e ∈ tailPairs) :
    (exactClass C e).card ≤ 19 := by
  obtain ⟨U, hu⟩ := card_pos.mp pos
  obtain ⟨hu, four⟩ := mem_filter.mp hu
  have allTail : U.toRight = univ := eq_of_subset_of_card_le (subset_univ _) (by simp [four])
  have head : U.toLeft.card + U.toRight.card = 6 :=
    card_toLeft_add_card_toRight.trans (hc.size U hu)
  have two := (mem_powersetCard.mp he).2
  have out : U ∉ exactClass C e := by
    intro h
    rw [(mem_filter.mp h).2, two] at four
    contradiction
  have sub : insert U (exactClass C e) ⊆ containing C e := by
    refine insert_subset (mem_filter.mpr ⟨hu, by rw [allTail]; exact subset_univ _⟩) ?_
    intro B hb
    obtain ⟨hb, eq⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hb, eq.symm.subset⟩
  have size (B : Block) (hb : B ∈ exactClass C e) : B.toLeft.card = 4 :=
    line_size hc he (mem_image_of_mem _ hb)
  have count := (sum_le_sum_of_subset (f := fun B => B.toLeft.card) sub).trans
    (pair_incidence_bound hc he)
  rw [sum_insert out, sum_const_nat size] at count
  omega

theorem no_four_tail (hc : Packing C) (many : 118 ≤ n C 2 + n C 3 + n C 4) :
    n C 4 = 0 := by
  by_contra! pos
  have cap : n C 2 ≤ 114 := by
    rw [← sum_classes]
    exact (sum_le_sum (fun _ he => short_of_four_tail hc (by omega) he)).trans
      (by rw [sum_const, card_pairs]; decide)
  have := weighted_bound hc
  omega

/-- At least four pairs are full and only three avoid w. -/
private lemma full_through (hc : Packing C) (count : n C 2 = 118) (w : Fin 4) :
    ∃ i, w ≠ i ∧ {w, i} ∈ fullPairs C := by
  have notSub : ¬ fullPairs C ⊆ (univ.erase w).powersetCard 2 := by
    intro sub
    have cap := card_le_card sub
    rw [card_powersetCard, card_erase_of_mem (mem_univ w), card_univ, Fintype.card_fin,
      show Nat.choose (4 - 1) 2 = 3 by decide] at cap
    have := full_pairs_bound hc
    omega
  obtain ⟨e, he, out⟩ := not_subset.mp notSub
  obtain ⟨sub, two⟩ := mem_powersetCard.mp (mem_filter.mp he).1
  have hw : w ∈ e := by
    by_contra h
    exact out (mem_powersetCard.mpr ⟨subset_erase.mpr ⟨sub, h⟩, two⟩)
  obtain ⟨a, b, ab, rfl⟩ := card_eq_two.mp two
  simp only [mem_insert, mem_singleton] at hw
  rcases hw with rfl | rfl
  · exact ⟨b, ab, he⟩
  · exact ⟨a, ab.symm, by rwa [pair_comm]⟩

/-- Two distinct short pairs exhaust the two units of deficit. -/
private lemma exhaust_deficit (hc : Packing C) (count : n C 2 = 118)
    (hf : f ∈ tailPairs) (hg : g ∈ tailPairs) (fg : f ≠ g)
    (sf : f ∉ fullPairs C) (sg : g ∉ fullPairs C) :
    (projected C f).card = 19 ∧ (projected C g).card = 19 ∧
      ∀ e ∈ tailPairs, e ≠ f → e ≠ g → e ∈ fullPairs C := by
  have nf : (exactClass C f).card ≠ 20 := fun h => sf (mem_filter.mpr ⟨hf, h⟩)
  have ng : (exactClass C g).card ≠ 20 := fun h => sg (mem_filter.mpr ⟨hg, h⟩)
  have cf := class_bound hc hf
  have cg := class_bound hc hg
  have sub : ({f, g} : Finset _) ⊆ tailPairs := insert_subset hf (singleton_subset_iff.mpr hg)
  have total := deficit_sum hc
  rw [← sum_sdiff sub, sum_pair fg] at total
  rw [card_projected, card_projected]
  refine ⟨by omega, by omega, ?_⟩
  intro e he ef eg
  have rem : e ∈ tailPairs \ {f, g} := mem_sdiff.mpr ⟨he, by simp [ef, eg]⟩
  have le := single_le_sum (f := fun s => 20 - (exactClass C s).card)
    (fun _ _ => Nat.zero_le _) rem
  have ce := class_bound hc he
  exact mem_filter.mpr ⟨he, by omega⟩

private lemma pair_mem (ne : i ≠ j) : {i, j} ∈ tailPairs :=
  mem_powersetCard.mpr ⟨subset_univ _, card_eq_two.mpr ⟨i, j, ne, rfl⟩⟩

/-- On a full triangle each weight is at most two. A total of five
or more would give a two with both neighbors positive. -/
private lemma full_triangle (q : Fin 4 → ℕ)
    (spokes : ∀ a b c, 0 < q a → b ≠ c → {a, b} ∈ fullPairs C → {a, c} ∈ fullPairs C →
      q a + q b ≤ 2 ∨ q a + q c ≤ 2)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hij : {i, j} ∈ fullPairs C) (hik : {i, k} ∈ fullPairs C)
    (hjk : {j, k} ∈ fullPairs C) : q i + q j + q k ≤ 4 := by
  have small {a b c : Fin 4} (bc : b ≠ c) (hab : {a, b} ∈ fullPairs C)
      (hac : {a, c} ∈ fullPairs C) : q a = 0 ∨ q a + q b ≤ 2 ∨ q a + q c ≤ 2 :=
    or_iff_not_imp_left.mpr fun h => spokes a b c (Nat.pos_of_ne_zero h) bc hab hac
  have a := small jk hij hik
  rw [pair_comm] at hij
  have b := small ik hij hjk
  rw [pair_comm] at hik hjk
  have c := small ij hik hjk
  omega

/-- A maximum weight has endpoint sum above two with every neighbor,
even if all four weights are two. Its sole full spoke leaves the two
short pairs there, and the opposite full triangle has weight at most four. -/
theorem forced_two_short (hc : Packing C) (count : n C 2 = 118)
    (q : Fin 4 → ℕ) (total : (∑ a, q a) = 8)
    (spokes : ∀ a b c, 0 < q a → b ≠ c → {a, b} ∈ fullPairs C → {a, c} ∈ fullPairs C →
      q a + q b ≤ 2 ∨ q a + q c ≤ 2) :
    ∃ w, 4 ≤ q w ∧ ∃ e ∈ tailPairs, ∃ f ∈ tailPairs, ∃ g ∈ tailPairs,
      f ≠ g ∧ w ∈ e ∧ w ∈ f ∧ w ∈ g ∧ (projected C e).card = 20 ∧
        (projected C f).card = 19 ∧ (projected C g).card = 19 := by
  obtain ⟨w, _, top⟩ := exists_max_image univ q univ_nonempty
  obtain ⟨i, wi, full⟩ := full_through hc count w
  have pair := pair_mem wi
  have two : (univ \ ({w, i} : Finset _)).card = 2 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      (mem_powersetCard.mp pair).2]
  obtain ⟨j, k, jk, rest⟩ := card_eq_two.mp two
  have outside (x : Fin 4) (hx : x ∈ ({j, k} : Finset _)) : w ≠ x ∧ i ≠ x := by
    rw [← rest] at hx
    have out := (mem_sdiff.mp hx).2
    exact ⟨fun h => out (by simp [h]), fun h => out (by simp [h])⟩
  obtain ⟨wj, ij⟩ := outside j (by simp)
  obtain ⟨wk, ik⟩ := outside k (by simp)
  rw [← sum_sdiff (subset_univ ({w, i} : Finset _)), rest, sum_pair jk, sum_pair wi] at total
  have ti := top i (mem_univ _)
  have tj := top j (mem_univ _)
  have tk := top k (mem_univ _)
  have pos : 0 < q w := by omega
  have sj : {w, j} ∉ fullPairs C := by
    intro h
    have := spokes w i j pos ij full h
    omega
  have sk : {w, k} ∉ fullPairs C := by
    intro h
    have := spokes w i k pos ik full h
    omega
  have ne : ({w, j} : Finset _) ≠ {w, k} := by
    intro eq
    have : j ∈ ({w, k} : Finset _) := by rw [← eq]; simp
    simp [wj.symm, jk] at this
  obtain ⟨sizeJ, sizeK, other⟩ :=
    exhaust_deficit hc count (pair_mem wj) (pair_mem wk) ne sj sk
  have opp {a b : Fin 4} (wa : w ≠ a) (wb : w ≠ b) (ab : a ≠ b) :
      {a, b} ∈ fullPairs C := by
    have out : w ∉ ({a, b} : Finset _) := by simp [wa, wb]
    exact other _ (pair_mem ab) (fun h => out (by rw [h]; simp)) (fun h => out (by rw [h]; simp))
  have low := full_triangle q spokes ij ik jk (opp wi wj ij) (opp wi wk ik) (opp wj wk jk)
  exact ⟨w, by omega, _, pair, _, pair_mem wj, _, pair_mem wk, ne, by simp, by simp, by simp,
    (card_projected C _).trans (mem_filter.mp full).2, sizeJ, sizeK⟩

/-- No packing with 118 exact pair words can spend the entire
eight-block budget on covered singleton words. -/
theorem covered_lt_eight (hc : Packing C) (hh : Section H)
    (eight : (missing C H).card = 8) (count : n C 2 = 118) : (covered C H).card < 8 := by
  by_contra! many
  have cap := covered_le_missing hc hh
  have total : (covered C H).card = 8 := by omega
  rw [count_covered] at total
  obtain ⟨w, high, e, he, f, hf, g, hg, fg, we, wf, wg, se, sf, sg⟩ :=
    forced_two_short hc count (fun a => (coveredHeads C H a).card) total
      (fun _ _ _ => occupied_spokes hc hh eight)
  exact (not_lt_of_ge (covered_le_three hc hh eight he hf hg fg we wf wg se sf sg)) high

/-- At most eight section blocks are missing. All other words are free. -/
theorem section_bound_le_eight (hc : Packing C) (hh : Section H) (size : H.card = 112)
    (hd : (missing C H).card ≤ 8) : C.card ≤ 232 := by
  by_cases few : (missing C H).card ≤ 7
  · exact section_bound hc hh size few
  have eight : (missing C H).card = 8 := by omega
  by_cases many : 119 ≤ n C 2 + n C 3 + n C 4
  · exact (section_bound_eight hc hh size eight many).trans (by decide)
  by_cases triple : 0 < n C 3
  · exact section_bound_three_tail hc hh size eight triple
  by_contra! gain
  have total := count_words hc hh (by omega)
  have cap := covered_le_missing hc hh
  have exc := exceptional_eight hc hh hd
  have tight : n C 2 + n C 3 + n C 4 = 118 := by omega
  have four := no_four_tail hc tight.ge
  have low := covered_lt_eight hc hh eight (by omega)
  omega

/-- Any packing retaining at least 104 of the 112 empty-tail section
blocks has size at most 232, with no tail restrictions. -/
theorem section_bound_104 (hc : Packing C) (hh : Section H) (size : H.card = 112)
    (keep : 104 ≤ (H.filter fun B => B.map .inl ∈ C).card) : C.card ≤ 232 := by
  apply section_bound_le_eight hc hh size
  have lost : missing C H = H.filter fun B => B.map .inl ∉ C := by
    ext B
    rw [mem_missing, mem_filter]
  rw [lost]
  have := card_filter_add_card_filter_not (s := H) (fun B => B.map .inl ∈ C)
  omega

end AutoMath.Cwc2066Section104
