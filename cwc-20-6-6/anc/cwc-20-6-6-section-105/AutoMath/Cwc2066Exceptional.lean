import Mathlib.Data.Finset.Card

/-!
# Three exceptional five-point heads

In a packing of six-sets, the four-point traces on a fixed five-set omit
distinct points. We use this twice, first to cap pairwise sharing, then
to rule out two disjoint pairs of shared blockers at one head if the
other heads also share a blocker. The ground type is arbitrary.
-/

namespace AutoMath.Cwc2066Exceptional

open Finset

variable {α : Type*} [DecidableEq α]

structure Packing (H : Finset (Finset α)) : Prop where
  size : ∀ B ∈ H, B.card = 6
  meet : ∀ B ∈ H, ∀ C ∈ H, B ≠ C → (B ∩ C).card ≤ 3

def blockers (H : Finset (Finset α)) (X : Finset α) :=
  H.filter fun B => (X ∩ B).card = 4

structure Exceptional (H : Finset (Finset α)) (X : Finset α) : Prop where
  size : X.card = 5
  outside : ∀ B ∈ H, ¬ X ⊆ B
  many : 4 ≤ (blockers H X).card

variable {H : Finset (Finset α)} {X Y Z B C : Finset α}

/-- Two four-point traces cover X. The blockers intersect exactly in
the three points of X left after their two distinct omissions. -/
theorem blocker_pair (h : Packing H) (hx : X.card = 5)
    (hb : B ∈ blockers H X) (hc : C ∈ blockers H X) (hne : B ≠ C) :
    X ⊆ B ∪ C ∧ B ∩ C ⊆ X ∧ (B ∩ C).card = 3 := by
  obtain ⟨hbH, hb4⟩ := mem_filter.mp hb
  obtain ⟨hcH, hc4⟩ := mem_filter.mp hc
  have meet := h.meet B hbH C hcH hne
  have count := card_union_add_card_inter (X ∩ B) (X ∩ C)
  rw [← inter_union_distrib_left, ← inter_inter_distrib_left, hb4, hc4] at count
  have hu : X ∩ (B ∪ C) ⊆ X := inter_subset_left
  have hi : X ∩ (B ∩ C) ⊆ B ∩ C := inter_subset_right
  have u := card_le_card hu
  have i := card_le_card hi
  exact ⟨inter_eq_left.mp (eq_of_subset_of_card_le hu (by omega)),
    inter_eq_right.mp (eq_of_subset_of_card_le hi (by omega)), by omega⟩

/-- A third shared blocker would have all four of its X-points in Y. -/
theorem shared_le_two (h : Packing H) (hx : X.card = 5) (hy : Y.card = 5)
    (hxy : (X ∩ Y).card ≤ 3) :
    (blockers H X ∩ blockers H Y).card ≤ 2 := by
  by_contra! ht
  obtain ⟨A, B, C, ha, hb, hc, hab, hac, hbc⟩ := two_lt_card_iff.mp ht
  obtain ⟨hax, hay⟩ := mem_inter.mp ha
  obtain ⟨hbx, hby⟩ := mem_inter.mp hb
  obtain ⟨hcx, hcy⟩ := mem_inter.mp hc
  have cover := (blocker_pair h hx hbx hcx hbc).1
  have ab := (blocker_pair h hy hay hby hab).2.1
  have ac := (blocker_pair h hy hay hcy hac).2.1
  have sub : X ∩ A ⊆ X ∩ Y := by
    intro p hp
    obtain ⟨px, pa⟩ := mem_inter.mp hp
    refine mem_inter.mpr ⟨px, ?_⟩
    rcases mem_union.mp (cover px) with pb | pc
    · exact ab (mem_inter.mpr ⟨pa, pb⟩)
    · exact ac (mem_inter.mpr ⟨pa, pc⟩)
  have bound := card_le_card sub
  rw [(mem_filter.mp hax).2] at bound
  omega

/-- The intersection of two shared blockers is a triple in both heads.
It accounts for the entire intersection of the heads. -/
theorem shared_triple (h : Packing H) (hx : X.card = 5) (hy : Y.card = 5)
    (hxy : (X ∩ Y).card ≤ 3) (xy : 2 ≤ (blockers H X ∩ blockers H Y).card) :
    (X ∩ Y).card = 3 := by
  obtain ⟨B, hb, C, hc, hne⟩ := one_lt_card.mp xy
  obtain ⟨hbx, hby⟩ := mem_inter.mp hb
  obtain ⟨hcx, hcy⟩ := mem_inter.mp hc
  obtain ⟨_, subX, size⟩ := blocker_pair h hx hbx hcx hne
  have subY := (blocker_pair h hy hby hcy hne).2.1
  exact le_antisymm hxy (size.symm.trans_le (card_le_card (subset_inter subX subY)))

/-- At any given point one of the two shared blockers agrees with Y
on membership, since their union covers Y and their intersection lies in Y. -/
private lemma agrees_at (h : Packing H) (hy : Y.card = 5)
    (many : 2 ≤ (blockers H X ∩ blockers H Y).card) (p : α) :
    ∃ B ∈ blockers H X ∩ blockers H Y, p ∈ Y ↔ p ∈ B := by
  obtain ⟨B, hb, C, hc, hne⟩ := one_lt_card.mp many
  obtain ⟨cover, meet, _⟩ :=
    blocker_pair h hy (mem_inter.mp hb).2 (mem_inter.mp hc).2 hne
  by_cases py : p ∈ Y
  · rcases mem_union.mp (cover py) with pb | pc
    · exact ⟨B, hb, iff_of_true py pb⟩
    · exact ⟨C, hc, iff_of_true py pc⟩
  · by_cases pb : p ∈ B
    · exact ⟨C, hc, iff_of_false py fun pc => py (meet (mem_inter.mpr ⟨pb, pc⟩))⟩
    · exact ⟨B, hb, iff_of_false py pb⟩

/-- Two disjoint pairs at X force the triples in X to meet once.
There are no points of Y ∩ Z outside X. -/
theorem disjoint_pairs (h : Packing H) (hx : X.card = 5) (hy : Y.card = 5)
    (hz : Z.card = 5) (hxy : (X ∩ Y).card ≤ 3) (hxz : (X ∩ Z).card ≤ 3)
    (xy : 2 ≤ (blockers H X ∩ blockers H Y).card)
    (xz : 2 ≤ (blockers H X ∩ blockers H Z).card)
    (empty : (blockers H X ∩ blockers H Y ∩ blockers H Z).card = 0) :
    (Y ∩ Z).card = 1 := by
  have point (p : α) : (p ∈ X → p ∈ Y ∪ Z) ∧ (p ∈ Y ∩ Z → p ∈ X) := by
    obtain ⟨B, hb, byp⟩ := agrees_at h hy xy p
    obtain ⟨C, hc, czp⟩ := agrees_at h hz xz p
    have ne : B ≠ C := by
      rintro rfl
      have mem := mem_inter.mpr ⟨hb, (mem_inter.mp hc).2⟩
      exact (card_pos.mpr ⟨B, mem⟩).ne' empty
    obtain ⟨cover, meet, _⟩ :=
      blocker_pair h hx (mem_inter.mp hb).1 (mem_inter.mp hc).1 ne
    rw [mem_union, mem_inter, byp, czp]
    exact ⟨fun px => mem_union.mp (cover px), fun pp => meet (mem_inter.mpr pp)⟩
  have cover : X ⊆ Y ∪ Z := fun ⦃p⦄ => (point p).1
  have meet : Y ∩ Z ⊆ X := fun ⦃p⦄ => (point p).2
  have count := card_union_add_card_inter (X ∩ Y) (X ∩ Z)
  rw [← inter_union_distrib_left, ← inter_inter_distrib_left,
    inter_eq_left.mpr cover, inter_eq_right.mpr meet, hx,
    shared_triple h hx hy hxy xy, shared_triple h hx hz hxz xz] at count
  omega

/-- A shared six-set would require at least two points in common. -/
theorem no_shared_blocker (h : Packing H) (hx : X.card = 5) (hy : Y.card = 5)
    (hz : Z.card = 5) (hxy : (X ∩ Y).card ≤ 3) (hxz : (X ∩ Z).card ≤ 3)
    (xy : 2 ≤ (blockers H X ∩ blockers H Y).card)
    (xz : 2 ≤ (blockers H X ∩ blockers H Z).card)
    (empty : (blockers H X ∩ blockers H Y ∩ blockers H Z).card = 0) :
    (blockers H Y ∩ blockers H Z).card = 0 := by
  have small := disjoint_pairs h hx hy hz hxy hxz xy xz empty
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro B hb
  obtain ⟨hby, hbz⟩ := mem_inter.mp hb
  have count := card_union_add_card_inter (Y ∩ B) (Z ∩ B)
  rw [← union_inter_distrib_right, ← inter_inter_distrib_right,
    (mem_filter.mp hby).2, (mem_filter.mp hbz).2] at count
  have u : ((Y ∪ Z) ∩ B).card ≤ 6 :=
    (card_le_card inter_subset_right).trans_eq (h.size B (mem_filter.mp hby).1)
  have i : ((Y ∩ Z) ∩ B).card ≤ 1 := (card_le_card inter_subset_left).trans_eq small
  omega

/-- With at most seven deletions the three blocker families have exactly
four members each, two per pair, one common to all, and union size seven. -/
theorem exceptional_pattern (h : Packing H)
    (hx : Exceptional H X) (hy : Exceptional H Y) (hz : Exceptional H Z)
    (hxy : (X ∩ Y).card ≤ 3) (hxz : (X ∩ Z).card ≤ 3) (hyz : (Y ∩ Z).card ≤ 3)
    (budget : (blockers H X ∪ blockers H Y ∪ blockers H Z).card ≤ 7) :
    let A := blockers H X
    let B := blockers H Y
    let C := blockers H Z
    A.card = 4 ∧ B.card = 4 ∧ C.card = 4 ∧
    (A ∩ B).card = 2 ∧ (A ∩ C).card = 2 ∧ (B ∩ C).card = 2 ∧
    (A ∩ B ∩ C).card = 1 ∧ (A ∪ B ∪ C).card = 7 := by
  intro A B C
  have a := hx.many
  have b := hy.many
  have c := hz.many
  have ab := shared_le_two h hx.size hy.size hxy
  have ac := shared_le_two h hx.size hz.size hxz
  have bc := shared_le_two h hy.size hz.size hyz
  -- Inclusion-exclusion forces at least two pairs with two shared blockers.
  have i₁ := card_union_add_card_inter A B
  have i₂ := card_union_add_card_inter (A ∪ B) C
  have i₃ := card_union_add_card_inter (A ∩ C) (B ∩ C)
  rw [← union_inter_distrib_right, ← inter_inter_distrib_right] at i₃
  have atX := no_shared_blocker h hx.size hy.size hz.size hxy hxz
  have atY := no_shared_blocker h hy.size hx.size hz.size (by rwa [inter_comm]) hyz
  have atZ := no_shared_blocker h hz.size hx.size hy.size
    (by rwa [inter_comm]) (by rwa [inter_comm])
  rw [inter_comm B A] at atY
  rw [inter_comm C A, inter_comm C B, inter_right_comm A C B] at atZ
  dsimp only [A, B, C] at *
  omega

end AutoMath.Cwc2066Exceptional
