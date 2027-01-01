import AutoMath.Cwc2066TailPairs
import AutoMath.Cwc2066HeadBlockers
import AutoMath.Cwc2066DeletionBound

/-!
# Full classes projected from the packing

For an exact tail, the head determines the word. Twenty words with the
same tail pair give twenty lines packing all 120 head pairs. At every
tail point we use two such projections to bound the singleton-tail heads
contained in section blocks. The lines may change with the packing.
-/

namespace AutoMath.Cwc2066Projection

open Finset AutoMath.Cwc2066SixLines AutoMath.Cwc2066TailPairs
  AutoMath.Cwc2066DeletionBound
open AutoMath.Cwc2066HeadBlockers (Section)

/-- Heads of words whose entire tail is e. -/
def projected (C : Finset Block) (e : Finset (Fin 4)) :=
  (exactClass C e).image Finset.toLeft

/-- Section blocks whose copies with empty tail are missing. -/
def missing (C : Finset Block) (H : Finset Line) := H \ projected C ∅

/-- Test containment in the original section, before inferring deletion. -/
def coveredHeads (C : Finset Block) (H : Finset Line) (t : Fin 4) :=
  (projected C {t}).filter fun A => ∃ B ∈ H, A ⊆ B

variable {C : Finset Block} {H : Finset Line} {e f : Finset (Fin 4)}
  {A B : Line} {t : Fin 4}

lemma projection_injective (C : Finset Block) (e : Finset (Fin 4)) :
    Set.InjOn (Finset.toLeft : Block → Line) (exactClass C e) := by
  intro U hu V hv eq
  calc
    U = V.toLeft.disjSum V.toRight :=
      eq_disjSum_iff.mpr ⟨eq, (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm⟩
    _ = V := toLeft_disjSum_toRight

lemma card_projected (C : Finset Block) (e : Finset (Fin 4)) :
    (projected C e).card = (exactClass C e).card :=
  card_image_iff.mpr (projection_injective C e)

lemma mem_projected : A ∈ projected C e ↔ A.disjSum e ∈ C := by
  constructor
  · intro ha
    obtain ⟨U, hu, eq⟩ := mem_image.mp ha
    obtain ⟨hc, he⟩ := mem_filter.mp hu
    exact (eq_disjSum_iff.mpr ⟨eq, he⟩ : U = A.disjSum e) ▸ hc
  · intro ha
    exact mem_image.mpr ⟨A.disjSum e, mem_filter.mpr ⟨ha, toRight_disjSum⟩, toLeft_disjSum⟩

lemma mem_missing : B ∈ missing C H ↔ B ∈ H ∧ B.map .inl ∉ C := by
  rw [missing, mem_sdiff, mem_projected, disjSum_empty]

lemma mem_coveredHeads :
    A ∈ coveredHeads C H t ↔ A.disjSum {t} ∈ C ∧ ∃ B ∈ H, A ⊆ B := by
  rw [coveredHeads, mem_filter, mem_projected]

lemma projected_size (hc : Packing C) (ha : A ∈ projected C e) :
    A.card + e.card = 6 := by
  rw [← card_disjSum]
  exact hc.size _ (mem_projected.mp ha)

/-- Common tail points consume part of the intersection allowance. -/
lemma split_meet (hc : Packing C) {U V : Block} (hu : U ∈ C) (hv : V ∈ C) (hne : U ≠ V) :
    (U.toLeft ∩ V.toLeft).card + (U.toRight ∩ V.toRight).card ≤ 3 := by
  rw [← toLeft_inter, ← toRight_inter, card_toLeft_add_card_toRight]
  exact hc.meet U hu V hv hne

lemma projected_meet (hc : Packing C) (ha : A ∈ projected C e) (hb : B ∈ projected C f)
    (hne : A ≠ B ∨ e ≠ f) : (A ∩ B).card + (e ∩ f).card ≤ 3 := by
  have ne : A.disjSum e ≠ B.disjSum f := by
    intro eq
    obtain ⟨ab, ef⟩ := disjSum_inj.mp eq
    exact hne.elim (· ab) (· ef)
  simpa only [toLeft_disjSum, toRight_disjSum] using
    split_meet hc (mem_projected.mp ha) (mem_projected.mp hb) ne

lemma line_size (hc : Packing C) (he : e ∈ tailPairs) (ha : A ∈ projected C e) :
    A.card = 4 := by
  have h := projected_size hc ha
  rw [(mem_powersetCard.mp he).2] at h
  omega

/-- Within an exact pair class, two lines cannot use the same head pair. -/
lemma disjoint_pairs (hc : Packing C) (he : e ∈ tailPairs) :
    (projected C e : Set Line).PairwiseDisjoint (fun L => L.powersetCard 2) := by
  intro L hl M hm ne
  refine disjoint_left.mpr fun P hp hq => ?_
  obtain ⟨pl, two⟩ := mem_powersetCard.mp hp
  have lo := card_le_card (subset_inter pl (mem_powersetCard.mp hq).1)
  have hi := projected_meet hc hl hm (Or.inl ne)
  rw [inter_self, (mem_powersetCard.mp he).2] at hi
  omega

/-- Each line contributes six different pairs. The disjoint union thus
has size 20 · 6 = 120, the whole set of pairs of sixteen points. -/
theorem pair_cover (hc : Packing C) (he : e ∈ fullPairs C) :
    (projected C e).biUnion (fun L => L.powersetCard 2) =
      (univ : Finset Point).powersetCard 2 := by
  obtain ⟨hp, full⟩ := mem_filter.mp he
  have six (L : Line) (hl : L ∈ projected C e) : (L.powersetCard 2).card = 6 := by
    rw [card_powersetCard, line_size hc hp hl]
    decide
  apply eq_of_subset_of_card_le
  · intro P hP
    obtain ⟨L, _, hL⟩ := mem_biUnion.mp hP
    exact powersetCard_mono (subset_univ L) hL
  · rw [card_biUnion (disjoint_pairs hc hp), sum_const_nat six, card_projected,
      full, card_powersetCard, card_heads]
    decide

theorem projected_design (hc : Packing C) (he : e ∈ fullPairs C) :
    IsDesign (projected C e) := by
  have hp := (mem_filter.mp he).1
  refine ⟨fun _ hl => line_size hc hp hl, ?_⟩
  intro x y hxy
  have pair (L : Line) : ({x, y} : Line) ∈ L.powersetCard 2 ↔ x ∈ L ∧ y ∈ L := by
    simp [insert_subset_iff, hxy]
  have used : ({x, y} : Line) ∈ (projected C e).biUnion (fun L => L.powersetCard 2) := by
    rw [pair_cover hc he, pair]
    exact ⟨mem_univ _, mem_univ _⟩
  obtain ⟨L, hl, hL⟩ := mem_biUnion.mp used
  refine ⟨L, ⟨hl, (pair L).mp hL⟩, ?_⟩
  rintro M ⟨hm, hM⟩
  by_contra ne
  exact disjoint_left.mp (disjoint_pairs hc hp hm hl ne) ((pair M).mpr hM) hL

/-- Repeating a line with a different tail already shares four points. -/
theorem projected_disjoint (hc : Packing C) (he : e ∈ tailPairs) (hne : e ≠ f) :
    Disjoint (projected C e) (projected C f) := by
  refine disjoint_left.mpr fun L hl hm => ?_
  have hit := projected_meet hc hl hm (Or.inr hne)
  rw [inter_self, line_size hc he hl] at hit
  omega

/-- A retained section block cannot contain four points of a word with
nonempty tail. This applies to both lines and singleton-tail heads. -/
lemma missing_of_subset (hc : Packing C) (ha : A ∈ projected C e)
    (hne : e.Nonempty) (four : 4 ≤ A.card) (hb : B ∈ H) (hs : A ⊆ B) :
    B ∈ missing C H := by
  refine mem_sdiff.mpr ⟨hb, fun hret => ?_⟩
  have hit := projected_meet hc ha hret (Or.inr hne.ne_empty)
  rw [inter_eq_left.mpr hs] at hit
  omega

lemma singleton_size (hc : Packing C) (ha : A ∈ projected C {t}) : A.card = 5 := by
  have h := projected_size hc ha
  rw [card_singleton] at h
  omega

theorem projected_heads (hc : Packing C) (H : Finset Line) (t : Fin 4) :
    Heads (missing C H) (coveredHeads C H t) := by
  refine ⟨fun _ ha => singleton_size hc (mem_filter.mp ha).1, ?_, ?_⟩
  · intro A ha B hb ne
    have hit := projected_meet hc (mem_filter.mp ha).1 (mem_filter.mp hb).1 (Or.inl ne)
    omega
  · intro A ha
    obtain ⟨hap, B, hb, hs⟩ := mem_filter.mp ha
    have size := singleton_size hc hap
    exact ⟨B, missing_of_subset hc hap (singleton_nonempty t) (by omega) hb hs, hs⟩

/-- The common tail point leaves room for only two common head points. -/
lemma avoids_triples (hc : Packing C) (he : e ∈ tailPairs) (ht : t ∈ e)
    (hl : A ∈ projected C e) (ha : B ∈ projected C {t}) : (A ∩ B).card ≤ 2 := by
  have ne : e ≠ {t} := by
    intro eq
    have two := (mem_powersetCard.mp he).2
    rw [eq, card_singleton] at two
    contradiction
  have hit := projected_meet hc hl ha (Or.inr ne)
  rw [inter_eq_right.mpr (singleton_subset_iff.mpr ht), card_singleton] at hit
  omega

/-- Nonzero lines require deletions even if the class is short. -/
theorem changed_covered (hc : Packing C) (hh : Section H) (he : e ∈ tailPairs)
    (L : Line) (hl : L ∈ changed (projected C e)) : ∃ B ∈ missing C H, L ⊆ B := by
  obtain ⟨hl, nz⟩ := mem_filter.mp hl
  have size := line_size hc he hl
  obtain ⟨B, hb, hs⟩ := hh.cover L size nz
  have pos : e.Nonempty := card_pos.mp (by rw [(mem_powersetCard.mp he).2]; decide)
  exact ⟨B, missing_of_subset hc hl pos size.ge hb hs, hs⟩

theorem projected_full_class (hc : Packing C) (hh : Section H)
    (he : e ∈ fullPairs C) (ht : t ∈ e) :
    FullClass (missing C H) (coveredHeads C H t) (projected C e) := by
  have hp := (mem_filter.mp he).1
  exact ⟨projected_design hc he, fun _ hl _ ha =>
    avoids_triples hc hp ht hl (mem_filter.mp ha).1, changed_covered hc hh hp⟩

/-- Both witnesses at t are projections of actual full pairs through t.
No assumption that the singleton class is occupied is needed. -/
theorem two_projected_classes (hc : Packing C) (hh : Section H)
    (many : 119 ≤ n C 2 + n C 3 + n C 4) (t : Fin 4) :
    Heads (missing C H) (coveredHeads C H t) ∧
    ∃ D E, FullClass (missing C H) (coveredHeads C H t) D ∧
      FullClass (missing C H) (coveredHeads C H t) E ∧ Disjoint D E := by
  obtain ⟨e, he, f, hf, ne, hte, htf⟩ := two_full_through hc many t
  exact ⟨projected_heads hc H t, projected C e, projected C f,
    projected_full_class hc hh he hte, projected_full_class hc hh hf htf,
    projected_disjoint hc (mem_filter.mp he).1 ne⟩

/-- With at most seven and at least two deletions, covered singleton
heads cannot supply all but one of the deletions. -/
theorem covered_heads_lt (hc : Packing C) (hh : Section H)
    (many : 119 ≤ n C 2 + n C 3 + n C 4)
    (lo : 2 ≤ (missing C H).card) (hi : (missing C H).card ≤ 7) :
    (∑ t, (coveredHeads C H t).card) < (missing C H).card - 1 := by
  refine four_point_exclusion ?_ (coveredHeads C H)
    (fun t _ => two_projected_classes hc hh many t) lo hi
  intro B hb
  have h := (mem_sdiff.mp hb).1
  exact ⟨hh.size B h, hh.zero B h⟩

end AutoMath.Cwc2066Projection
