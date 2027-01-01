import AutoMath.Cwc2066JointHeads

/-!
# One exceptional singleton head with four blockers

Removing the tag leaves a zero-sum four-set Q. In a zero-sum design
either Q is a line or the six lines through its pairs partition the
twelve outside points into pairs. In either case exactly one line
meets the head in at least three points. A full class incident to the
singleton tail must avoid every such triple.
-/

namespace AutoMath.Cwc2066FourBlockerLines

open Finset AutoMath.Cwc2066SixLines AutoMath.Cwc2066TailPairs
  AutoMath.Cwc2066Projection
open AutoMath.Cwc2066HeadBlockers (Section)
open AutoMath.Cwc2066Exceptional (blockers)
open AutoMath.Cwc2066EightBlockers (tag tag_of_four erase_zero_iff)
open AutoMath.Cwc2066DeletionBound (changed)
open AutoMath.Cwc2066JointHeads (pair_budget)

variable {D H : Finset Line} {L M Q X : Line} {p : Point}

-- A prescribed sum fixes the last point, for pairs and for four-sets.
private lemma last_point {n : ℕ} (hl : L.card = n + 1) (hm : M.card = n + 1)
    (same : (∑ x ∈ L, x) = ∑ x ∈ M, x) (meet : n ≤ (L ∩ M).card) : L = M := by
  obtain ⟨S, sub, size⟩ := exists_subset_card_eq meet
  have sl := sub.trans inter_subset_left
  have sm := sub.trans inter_subset_right
  obtain ⟨a, ha⟩ := card_eq_one.mp (show (L \ S).card = 1 by
    rw [card_sdiff_of_subset sl, hl, size, Nat.add_sub_cancel_left])
  obtain ⟨b, hb⟩ := card_eq_one.mp (show (M \ S).card = 1 by
    rw [card_sdiff_of_subset sm, hm, size, Nat.add_sub_cancel_left])
  rw [← sum_sdiff sl, ← sum_sdiff sm, ha, hb, sum_singleton, sum_singleton] at same
  have eq : L \ S = M \ S := by rw [ha, hb, add_right_cancel same]
  exact (sdiff_union_of_subset sl).symm.trans (by rw [eq, sdiff_union_of_subset sm])

private lemma same_line (hd : IsDesign D) (hl : L ∈ D) (hm : M ∈ D)
    (two : 2 ≤ (L ∩ M).card) : L = M := by
  obtain ⟨a, ha, b, hb, ne⟩ := one_lt_card.mp two
  obtain ⟨al, am⟩ := mem_inter.mp ha
  obtain ⟨bl, bm⟩ := mem_inter.mp hb
  exact (hd.pair a b ne).unique ⟨hl, al, bl⟩ ⟨hm, am, bm⟩

private def secants (D : Finset Line) (Q : Line) :=
  D.filter fun L => (L ∩ Q).card = 2

-- When no line meets Q in three points, intersection bijects the
-- secants with the six pairs of Q.
private lemma six_secants (hd : IsDesign D) (hq : Q.card = 4)
    (small : ∀ L ∈ D, (L ∩ Q).card ≤ 2) : (secants D Q).card = 6 := by
  suffices (secants D Q).card = (Q.powersetCard 2).card by
    rw [this, card_powersetCard, hq]
    decide
  apply card_bij (fun L _ => L ∩ Q)
  · intro L hl
    exact mem_powersetCard.mpr ⟨inter_subset_right, (mem_filter.mp hl).2⟩
  · intro L hl M hm eq
    obtain ⟨hl, two⟩ := mem_filter.mp hl
    have sub : L ∩ Q ⊆ L ∩ M :=
      subset_inter inter_subset_left (by rw [eq]; exact inter_subset_left)
    exact same_line hd hl (mem_filter.mp hm).1 (two.ge.trans (card_le_card sub))
  · intro P hp
    obtain ⟨sub, two⟩ := mem_powersetCard.mp hp
    obtain ⟨a, b, ne, rfl⟩ := card_eq_two.mp two
    obtain ⟨L, ⟨hl, ha, hb⟩, _⟩ := hd.pair a b ne
    have both : ({a, b} : Line) ⊆ L := insert_subset ha (singleton_subset_iff.mpr hb)
    have eq := eq_of_subset_of_card_le (subset_inter both sub) ((small L hl).trans_eq two.symm)
    exact ⟨L, mem_filter.mpr ⟨hl, by rwa [← eq]⟩, eq.symm⟩

private lemma outside_size (hd : IsDesign D) (hl : L ∈ secants D Q) :
    (L \ Q).card = 2 := by
  obtain ⟨hl, two⟩ := mem_filter.mp hl
  have h := card_sdiff_add_card_inter L Q
  rw [two, hd.size L hl] at h
  omega

private lemma outside_sum (Q : Line) (hz : (∑ x ∈ L, x) = 0) :
    (∑ x ∈ L \ Q, x) = ∑ x ∈ L ∩ Q, x := by
  rwa [← sum_sdiff (inter_subset_left : L ∩ Q ⊆ L), sdiff_inter_self_left,
    CharTwo.add_eq_zero] at hz

-- If two secants share an exterior point, their traces cannot share
-- an interior point. The traces then partition Q, giving equal sums
-- on the exterior pairs and forcing a second common exterior point.
private lemma outside_disjoint (hd : IsDesign D) (hz : ∀ L ∈ D, (∑ x ∈ L, x) = 0)
    (hq : Q.card = 4) (zero : (∑ x ∈ Q, x) = 0) :
    (secants D Q : Set Line).PairwiseDisjoint (fun L => L \ Q) := by
  intro L hL M hM ne
  obtain ⟨hl, twoL⟩ := mem_filter.mp (show L ∈ secants D Q from hL)
  obtain ⟨hm, twoM⟩ := mem_filter.mp (show M ∈ secants D Q from hM)
  refine disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨xl, xq⟩ := mem_sdiff.mp hx
  have disj : Disjoint (L ∩ Q) (M ∩ Q) := by
    refine disjoint_left.mpr fun y hyl hym => ?_
    obtain ⟨yl, yq⟩ := mem_inter.mp hyl
    have e : y = x := hd.meet_unique hl hm ne.symm
      ⟨yl, (mem_inter.mp hym).1⟩ ⟨xl, (mem_sdiff.mp hy).1⟩
    exact xq (e ▸ yq)
  have cover : (L ∩ Q) ∪ (M ∩ Q) = Q := by
    apply eq_of_subset_of_card_le (union_subset inter_subset_right inter_subset_right)
    rw [card_union_of_disjoint disj, twoL, twoM, hq]
  rw [← cover, sum_union disj, CharTwo.add_eq_zero] at zero
  have eq : L \ Q = M \ Q := by
    apply last_point (n := 1) (outside_size hd hL) (outside_size hd hM)
    · rw [outside_sum Q (hz L hl), outside_sum Q (hz M hm), zero]
    · exact card_pos.mpr ⟨x, mem_inter.mpr ⟨hx, hy⟩⟩
  have sub : L \ Q ⊆ L ∩ M := subset_inter sdiff_subset (by rw [eq]; exact sdiff_subset)
  exact ne (same_line hd hl hm ((outside_size hd hL).ge.trans (card_le_card sub)))

private lemma outside_cover (hd : IsDesign D) (hq : Q.card = 4)
    (small : ∀ L ∈ D, (L ∩ Q).card ≤ 2)
    (disj : (secants D Q : Set Line).PairwiseDisjoint (fun L => L \ Q)) :
    (secants D Q).biUnion (fun L => L \ Q) = univ \ Q := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨L, _, h⟩ := mem_biUnion.mp hx
    exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp h).2⟩
  · rw [card_biUnion disj, sum_const_nat (fun L hl => outside_size hd hl),
      six_secants hd hq small, card_sdiff_of_subset (subset_univ Q), card_heads, hq]

/-- Adjoining any outside point to a zero-sum four-set produces exactly
one intersection of size at least three in a zero-sum design. -/
theorem unique_line (hd : IsDesign D) (hz : ∀ L ∈ D, (∑ x ∈ L, x) = 0)
    (hq : Q.card = 4) (zero : (∑ x ∈ Q, x) = 0) (hp : p ∉ Q) :
    ∃! L, L ∈ D ∧ 3 ≤ (L ∩ insert p Q).card := by
  have count (L : Line) :
      (L ∩ insert p Q).card = (L ∩ Q).card + (if p ∈ L then 1 else 0) := by
    by_cases h : p ∈ L
    · rw [inter_insert_of_mem h, card_insert_of_notMem (by simp [hp]), ite_eq_left h]
    · rw [inter_insert_of_notMem h, ite_eq_right h, Nat.add_zero]
  by_cases line : Q ∈ D
  · refine ⟨Q, ⟨line, ?_⟩, ?_⟩
    · rw [count, inter_self, hq]
      omega
    · rintro L ⟨hl, hit⟩
      rw [count] at hit
      exact same_line hd hl line (by split at hit <;> omega)
  have small (L : Line) (hl : L ∈ D) : (L ∩ Q).card ≤ 2 := by
    by_contra! large
    have eq := last_point (n := 3) (hd.size L hl) hq ((hz L hl).trans zero.symm) large
    exact line (eq ▸ hl)
  have disj := outside_disjoint hd hz hq zero
  have cover := outside_cover hd hq small disj
  have hit (L : Line) :
      L ∈ D ∧ 3 ≤ (L ∩ insert p Q).card ↔ L ∈ secants D Q ∧ p ∈ L \ Q := by
    rw [count, secants, mem_filter, mem_sdiff]
    constructor
    · rintro ⟨hl, three⟩
      have le := small L hl
      split at three
      · exact ⟨⟨hl, by omega⟩, by assumption, hp⟩
      · omega
    · rintro ⟨⟨hl, two⟩, pl, _⟩
      exact ⟨hl, by rw [two, ite_eq_left pl]⟩
  have outside : p ∈ univ \ Q := mem_sdiff.mpr ⟨mem_univ _, hp⟩
  rw [← cover] at outside
  obtain ⟨L, hl, pl⟩ := mem_biUnion.mp outside
  refine ⟨L, (hit L).mpr ⟨hl, pl⟩, fun M hm => ?_⟩
  obtain ⟨hm, pm⟩ := (hit M).mp hm
  by_contra ne
  exact disjoint_left.mp (disj hm hl ne) pm pl

/-- Four blockers put the tag in X. Its deletion is the zero-sum four-set. -/
theorem four_blocker_unique (hh : Section H) (hx : X.card = 5)
    (out : ∀ B ∈ H, ¬ X ⊆ B) (four : (blockers H X).card = 4)
    (hd : IsDesign D) (hz : ∀ L ∈ D, (∑ x ∈ L, x) = 0) :
    ∃! L, L ∈ D ∧ 3 ≤ (L ∩ X).card := by
  have hp := (tag_of_four hh hx out four).1
  have hq : (X.erase (tag X)).card = 4 := by rw [card_erase_of_mem hp, hx]
  have h := unique_line hd hz hq ((erase_zero_iff hp).mpr rfl) (notMem_erase (tag X) X)
  rwa [insert_erase hp] at h

variable {C : Finset Block} {i j : Fin 4} {e : Finset (Fin 4)}

/-- Every full pair through the singleton tail has at least six nonzero
line sums, independently of the number or sizes of the other classes. -/
theorem incident_six (hc : Packing C) (hh : Section H) (hx : X ∈ projected C {i})
    (out : ∀ B ∈ H, ¬ X ⊆ B) (four : (blockers H X).card = 4)
    (he : e ∈ fullPairs C) (hi : i ∈ e) :
    6 ≤ (changed (projected C e)).card := by
  have hd := projected_design hc he
  by_contra few
  have hz (L : Line) (hl : L ∈ projected C e) : (∑ x ∈ L, x) = 0 := by
    by_contra nz
    exact few (six_nonzero hd hl nz)
  obtain ⟨L, ⟨hl, hit⟩, _⟩ := four_blocker_unique hh (singleton_size hc hx) out four hd hz
  have avoid := avoids_triples hc (mem_filter.mp he).1 hi hl hx
  omega

/-- At eight deletions at most two covered singleton heads in total
can occur at the two ends of this full pair. -/
theorem incident_eight (hc : Packing C) (hh : Section H) (hx : X ∈ projected C {i})
    (out : ∀ B ∈ H, ¬ X ⊆ B) (four : (blockers H X).card = 4)
    (he : {i, j} ∈ fullPairs C) (eight : (missing C H).card = 8) :
    (coveredHeads C H i).card + (coveredHeads C H j).card ≤ 2 := by
  have six := incident_six hc hh hx out four he (by simp)
  have budget := pair_budget hc hh he
  omega

end AutoMath.Cwc2066FourBlockerLines
