import AutoMath.Cwc2066ThreeTail
import AutoMath.Cwc2066NineBlockers

/-!
# Eight deletions with a three-tail word

At m = 118 the three pairs in the word's tail T have size nineteen.
The three pairs through the remaining point w are full. Two edges
in T have small endpoint sums. If w is occupied, at least one of
their complementary pairs also has small endpoint sum.
-/

namespace AutoMath.Cwc2066ThreeTailBound

open Finset AutoMath.Cwc2066SixLines AutoMath.Cwc2066TailPairs
  AutoMath.Cwc2066Projection AutoMath.Cwc2066SectionBound
open AutoMath.Cwc2066HeadBlockers (Section)
open AutoMath.Cwc2066DeletionBound (changed)
open AutoMath.Cwc2066DeletedBlock (no_disjoint_classes)
open AutoMath.Cwc2066JointHeads (disjoint_heads union_heads pair_budget)
open AutoMath.Cwc2066ThreeTail (nineteen_at_118 two_pairs_at_118)
open AutoMath.Cwc2066NineBlockers (exceptional_eight)

variable {C : Finset Block} {H : Finset Line} {X : Line}
  {T e : Finset (Fin 4)} {w i j : Fin 4}

-- Two distinct words supported on a common six-set and a common
-- tail pair would have at least 6 + 6 - 8 = 4 points in common.
private lemma same_parent (hc : Packing C) (he : e ∈ tailPairs)
    {A D B : Line} {s t : Finset (Fin 4)}
    (ha : A ∈ projected C s) (hs : s ⊆ e) (hd : D ∈ projected C t) (ht : t ⊆ e)
    (six : B.card = 6) (ab : A ⊆ B) (db : D ⊆ B) : A = D := by
  by_contra ne
  have heads := (card_le_card (union_subset ab db)).trans_eq six
  have tails := (card_le_card (union_subset hs ht)).trans_eq (mem_powersetCard.mp he).2
  have sizeA := projected_size hc ha
  have sizeD := projected_size hc hd
  have h := card_union_add_card_inter A D
  have k := card_union_add_card_inter s t
  have hit := projected_meet hc ha hd (Or.inl ne)
  omega

/-- The joint budget applies to every pair, regardless of class size.
Only lines already projected from the packing are charged. -/
theorem projected_pair_budget (hc : Packing C) (hh : Section H) (he : e ∈ tailPairs) :
    (∑ i ∈ e, (coveredHeads C H i).card) + (changed (projected C e)).card ≤
      (missing C H).card := by
  obtain ⟨i, j, ne, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp he).2
  have heads := union_heads hc H i j
  have disj : Disjoint (coveredHeads C H i ∪ coveredHeads C H j)
      (changed (projected C {i, j})) := by
    refine disjoint_left.mpr fun A ha hl => ?_
    have five := heads.size A ha
    rw [line_size hc he (mem_filter.mp hl).1] at five
    contradiction
  rw [sum_pair ne, ← card_union_of_disjoint (disjoint_heads hc H ne),
    ← card_union_of_disjoint disj]
  let S := (coveredHeads C H i ∪ coveredHeads C H j) ∪ changed (projected C {i, j})
  have parent (A : ↥S) : ∃ B : ↥(missing C H), A.val ⊆ B.val := by
    obtain ⟨B, hb, sub⟩ := (mem_union.mp A.property).elim (heads.covered A.val)
      (changed_covered hc hh he A.val)
    exact ⟨⟨B, hb⟩, sub⟩
  have tail (A : ↥S) : ∃ s ⊆ ({i, j} : Finset _), A.val ∈ projected C s := by
    rcases mem_union.mp A.property with h | h
    · rcases mem_union.mp h with a | a
      · exact ⟨{i}, by simp, (mem_filter.mp a).1⟩
      · exact ⟨{j}, by simp, (mem_filter.mp a).1⟩
    · exact ⟨{i, j}, Subset.rfl, (mem_filter.mp h).1⟩
  choose f hf using parent
  apply card_le_card_of_injective (f := f)
  intro A D eq
  obtain ⟨s, hs, ha⟩ := tail A
  obtain ⟨t, ht, hd⟩ := tail D
  exact Subtype.ext (same_parent hc he ha hs hd ht
    (hh.size _ (mem_missing.mp (f D).property).1) (eq ▸ hf A) (hf D))

/-- The three deficits inside T exhaust the entire deficit budget. -/
theorem full_spoke (hc : Packing C) (ht : T.card = 3) (hx : X.disjSum T ∈ C)
    (many : 118 ≤ n C 2 + n C 3 + n C 4) (hw : w ∉ T) (hi : i ∈ T) :
    {w, i} ∈ fullPairs C := by
  have ne : w ≠ i := fun eq => hw (eq ▸ hi)
  have pair : {w, i} ∈ tailPairs :=
    mem_powersetCard.mpr ⟨subset_univ _, card_eq_two.mpr ⟨w, i, ne, rfl⟩⟩
  have outside : {w, i} ∉ T.powersetCard 2 :=
    fun h => hw ((mem_powersetCard.mp h).1 (by simp))
  have sub : insert {w, i} (T.powersetCard 2) ⊆ tailPairs :=
    insert_subset pair (powersetCard_mono (subset_univ T))
  have cost (g : Finset (Fin 4)) (hg : g ∈ T.powersetCard 2) :
      20 - (exactClass C g).card = 1 := by
    rw [nineteen_at_118 hc ht hx many hg]
  have lower := sum_le_sum_of_subset (f := fun g => 20 - (exactClass C g).card) sub
  rw [sum_insert outside, sum_const_nat cost, card_powersetCard, ht,
    show Nat.choose 3 2 = 3 by decide] at lower
  have pos : 0 < n C 3 :=
    card_pos.mpr ⟨X.disjSum T, mem_filter.mpr ⟨hx, by rw [toRight_disjSum, ht]⟩⟩
  have weighted := weighted_bound hc
  have total := deficit_sum hc
  have cap := class_bound hc pair
  exact mem_filter.mpr ⟨pair, by omega⟩

/-- At an occupied w, at most one full spoke can have endpoint sum
above two. The head at w would obstruct two disjoint designs. -/
theorem occupied_spokes (hc : Packing C) (hh : Section H) (eight : (missing C H).card = 8)
    (pos : 0 < (coveredHeads C H w).card) (ne : i ≠ j)
    (hi : {w, i} ∈ fullPairs C) (hj : {w, j} ∈ fullPairs C) :
    (coveredHeads C H w).card + (coveredHeads C H i).card ≤ 2 ∨
    (coveredHeads C H w).card + (coveredHeads C H j).card ≤ 2 := by
  by_contra! both
  have cap {k : Fin 4} (hk : {w, k} ∈ fullPairs C)
      (over : 2 < (coveredHeads C H w).card + (coveredHeads C H k).card) :
      (changed (projected C {w, k})).card ≤ 5 := by
    have budget := pair_budget hc hh hk
    omega
  obtain ⟨A, ha⟩ := card_pos.mp pos
  obtain ⟨ha, B, hb, sub⟩ := mem_filter.mp ha
  have pi := (mem_filter.mp hi).1
  have pj := (mem_filter.mp hj).1
  have distinct : ({w, i} : Finset _) ≠ {w, j} := by
    intro eq
    have wi : i ≠ w := by
      have two := (mem_powersetCard.mp pi).2
      intro h
      simp [h] at two
    have : i ∈ ({w, j} : Finset _) := by rw [← eq]; simp
    simp [wi, ne] at this
  exact no_disjoint_classes (hh.size B hb) (hh.zero B hb) (singleton_size hc ha) sub
    (projected_design hc hi) (cap hi both.1) (fun _ hl => avoids_triples hc pi (by simp) hl ha)
    (projected_design hc hj) (cap hj both.2) (fun _ hl => avoids_triples hc pj (by simp) hl ha)
    (projected_disjoint hc pi distinct)

/-- The two edges omit different points i,j. When q w is zero they
cover T at cost at most six. Otherwise one of wi,wj costs at most two,
giving a perfect matching of cost at most five. -/
lemma triangle_bound (q : Fin 4 → ℕ) (ht : T.card = 3) (hw : univ \ T = {w})
    (edges : 2 ≤ ((T.powersetCard 2).filter fun e => (∑ i ∈ e, q i) ≤ 3).card)
    (spokes : 0 < q w → ∀ i ∈ T, ∀ j ∈ T, i ≠ j → q w + q i ≤ 2 ∨ q w + q j ≤ 2) :
    (∑ i, q i) ≤ if q w = 0 then 6 else 5 := by
  obtain ⟨e, he, f, hf, ne⟩ := one_lt_card.mp edges
  obtain ⟨he, smallE⟩ := mem_filter.mp he
  obtain ⟨hf, smallF⟩ := mem_filter.mp hf
  obtain ⟨se, twoE⟩ := mem_powersetCard.mp he
  obtain ⟨sf, twoF⟩ := mem_powersetCard.mp hf
  obtain ⟨i, hi⟩ := card_eq_one.mp (show (T \ e).card = 1 by
    rw [card_sdiff_of_subset se, ht, twoE])
  obtain ⟨j, hj⟩ := card_eq_one.mp (show (T \ f).card = 1 by
    rw [card_sdiff_of_subset sf, ht, twoF])
  have ij : i ≠ j := by
    intro same
    apply ne
    rw [← Finset.sdiff_sdiff_eq_self se, ← Finset.sdiff_sdiff_eq_self sf, hi, hj, same]
  have it : i ∈ T := (mem_sdiff.mp (show i ∈ T \ e by rw [hi]; simp)).1
  have jt : j ∈ T := (mem_sdiff.mp (show j ∈ T \ f by rw [hj]; simp)).1
  have splitE := sum_sdiff se (f := q)
  have splitF := sum_sdiff sf (f := q)
  rw [hi, sum_singleton] at splitE
  rw [hj, sum_singleton] at splitF
  rw [← sum_sdiff (subset_univ T), hw, sum_singleton]
  split
  · have inside : i ∈ f := by
      by_contra out
      have h : i ∈ T \ f := mem_sdiff.mpr ⟨it, out⟩
      rw [hj] at h
      exact ij (mem_singleton.mp h)
    have le : q i ≤ ∑ k ∈ f, q k := single_le_sum (fun _ _ => Nat.zero_le _) inside
    omega
  · have := spokes (by omega) i it j jt ij
    omega

/-- At m = 118 with a three-tail word, at most six covered singleton
words can occur across all four tail points. -/
theorem covered_at_118 (hc : Packing C) (hh : Section H) (eight : (missing C H).card = 8)
    (ht : T.card = 3) (hx : X.disjSum T ∈ C) (many : 118 ≤ n C 2 + n C 3 + n C 4) :
    (covered C H).card ≤ 6 := by
  let q := fun i => (coveredHeads C H i).card
  obtain ⟨w, hw⟩ := card_eq_one.mp (show (univ \ T).card = 1 by
    rw [card_sdiff_of_subset (subset_univ T), card_univ, Fintype.card_fin, ht])
  have out : w ∉ T := (mem_sdiff.mp (show w ∈ univ \ T by rw [hw]; simp)).2
  have edges : 2 ≤ ((T.powersetCard 2).filter fun e => (∑ i ∈ e, q i) ≤ 3).card := by
    apply (two_pairs_at_118 hc ht hx many).trans
    apply card_le_card
    intro e he
    obtain ⟨he, five⟩ := mem_filter.mp he
    have budget := projected_pair_budget hc hh (powersetCard_mono (subset_univ T) he)
    refine mem_filter.mpr ⟨he, ?_⟩
    unfold q
    omega
  have full := fun i (hi : i ∈ T) => full_spoke hc ht hx many out hi
  rw [count_covered]
  refine (triangle_bound q ht hw edges ?_).trans (by split <;> decide)
  exact fun pos i hi j hj ne => occupied_spokes hc hh eight pos ne (full i hi) (full j hj)

/-- For a 112-block section missing exactly eight copies, the presence
of any three-tail word rules out a gain over 232. -/
theorem section_bound_three_tail (hc : Packing C) (hh : Section H) (size : H.card = 112)
    (eight : (missing C H).card = 8) (pos : 0 < n C 3) : C.card ≤ 232 := by
  by_contra! gain
  have total := count_words hc hh (by omega)
  have covered_cap := covered_le_missing hc hh
  have exc_cap := exceptional_eight hc hh eight.le
  have weighted := weighted_bound hc
  have tight : n C 2 + n C 3 + n C 4 = 118 := by omega
  obtain ⟨U, hu⟩ := card_pos.mp pos
  obtain ⟨hu, three⟩ := mem_filter.mp hu
  have hx : U.toLeft.disjSum U.toRight ∈ C := by rwa [toLeft_disjSum_toRight]
  have six := covered_at_118 hc hh eight three hx tight.ge
  omega

end AutoMath.Cwc2066ThreeTailBound
