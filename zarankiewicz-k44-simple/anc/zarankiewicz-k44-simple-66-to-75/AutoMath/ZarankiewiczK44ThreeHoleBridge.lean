import AutoMath.ZarankiewiczK44SimpleSixtyEight
import AutoMath.ZarankiewiczK44ThreeHoles

/-!
# From the width-68 histogram to three pinned quartets

The selected triples are the zero sets of the five-columns. A true face
in the three-hole system means that this triple is absent. Deleting each
point of a quartet enumerates its four faces in any order of the points.
-/

namespace AutoMath.ZarankiewiczK44Eight

open Finset
open K44Simple (R Family level Legal)
open SimpleSixtyEight (histogram)

namespace ThreeHoleBridge

open K44Simple.ThirtyFive (holes)
open ThreeHoles (Point Support colors hole Fits)

def bits (A : R) : Support := fun i => decide (i ∈ A)

theorem bits_injective : Function.Injective bits := by
  intro A B h
  ext i
  exact decide_eq_decide.mp (congrFun h i)

theorem count_bits (A : R) : (List.finRange 8).countP (bits A) = A.card := by
  have h := (List.nodup_finRange 8).card_eq_countP (P := fun i => i ∈ A)
  rw [List.toFinset_finRange, filter_mem_eq_inter, univ_inter] at h
  exact h.symm

def E (F : Family) (i j k : Point) : Bool := decide ({i,j,k} ∉ F)

variable {F : Family} {A B C : R} {i j k l : Point}

private theorem quartet_card (nd : [i,j,k,l].Nodup) :
    ({i,j,k,l} : R).card = 4 := by
  simpa using List.toFinset_card_of_nodup nd

/-- Erasure is injective on Q, and its image fills the entire third level of Q. -/
private theorem erase_sum (ht : F ⊆ level 3) {Q : R} (hq : Q.card = 4) :
    (∑ x ∈ Q, (decide (Q.erase x ∉ F)).toNat) = 4 - K44Simple.load F Q := by
  have faces : Q.image Q.erase = Q.powersetCard 3 := by
    apply eq_of_subset_of_card_le
    · intro T hT
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hT
      exact mem_powersetCard.mpr ⟨erase_subset _ _, by rw [card_erase_of_mem hx, hq]⟩
    · rw [card_image_of_injOn Q.erase_injOn, card_powersetCard, hq]
      decide
  have missing : ((Q.powersetCard 3).filter (· ∉ F)).card = 4 - K44Simple.load F Q := by
    have h := card_filter_add_card_filter_not (s := Q.powersetCard 3) (· ∈ F)
    rw [filter_mem_eq_inter, K44Simple.sublevel ht, card_powersetCard, hq,
      show (4 : ℕ).choose 3 = 4 by decide] at h
    exact (Nat.sub_eq_of_eq_add' h.symm).symm
  rw [← missing, ← faces, card_filter, sum_image Q.erase_injOn]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : Q.erase x ∈ F <;> simp [h]

/-- The four arguments of the row rule, in its order. No sorting is needed. -/
theorem face_sum (ht : F ⊆ level 3) (nd : [i,j,k,l].Nodup) :
    (E F i j k).toNat + (E F i j l).toNat + (E F i k l).toNat + (E F j k l).toNat =
      4 - K44Simple.load F {i,j,k,l} := by
  rw [← erase_sum ht (quartet_card nd)]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at nd
  obtain ⟨⟨ij,ik,il⟩,⟨jk,jl⟩,kl⟩ := nd
  have hi : i ∉ ({j,k,l} : R) := by simp [ij,ik,il]
  have hj : j ∉ ({k,l} : R) := by simp [jk,jl]
  have hk : k ∉ ({l} : R) := by simp [kl]
  rw [sum_insert hi, sum_insert hj, sum_insert hk, sum_singleton, erase_insert hi,
    erase_insert_of_ne ij, erase_insert hj, erase_insert_of_ne ik, erase_insert_of_ne jk,
    erase_insert hk, erase_insert_of_ne il, erase_insert_of_ne jl, erase_insert_of_ne kl,
    erase_singleton, insert_empty]
  rw [Nat.add_comm _ (E F j k l).toNat, Nat.add_comm _ (E F i k l).toNat,
    Nat.add_comm _ (E F i j l).toNat]
  rfl

/-- Each common membership bit is an inclusion between sets of equal size. -/
theorem pin_iff (ha : A.card = 4) (hb : B.card = 4) (hc : C.card = 4)
    (nd : [i,j,k,l].Nodup) :
    let p := colors (bits A) (bits B) (bits C)
    hole (p i) (p j) (p k) (p l) = true ↔
      {i,j,k,l} = A ∨ {i,j,k,l} = B ∨ {i,j,k,l} = C := by
  have same (X : R) (hx : X.card = 4) : {i,j,k,l} ⊆ X ↔ {i,j,k,l} = X :=
    ⟨fun s => eq_of_subset_of_card_le s (by rw [hx, quartet_card nd]), fun e => e.le⟩
  dsimp only
  rw [← same A ha, ← same B hb, ← same C hc]
  simp only [hole, colors, bits, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    insert_subset_iff, singleton_subset_iff, and_assoc, or_assoc]

/-- The first two histogram entries suffice. The supports are the membership
functions of exactly the zero-load quartets, and the assignment is fixed by F. -/
theorem translate (ht : F ⊆ level 3) (hl : Legal F)
    (hh : histogram (K44Simple.load F) = (3, 0, 31, 36)) :
    ∃ A B C : R, holes F = {A,B,C} ∧
      ThreeHoles.size (bits A) = 4 ∧ ThreeHoles.size (bits B) = 4 ∧
      ThreeHoles.size (bits C) = 4 ∧
      bits A ≠ bits B ∧ bits A ≠ bits C ∧ bits B ≠ bits C ∧
      Fits (bits A) (bits B) (bits C) (E F) := by
  have h0 : (holes F).card = 3 := congrArg Prod.fst hh
  have h1 : ((level 4).filter fun Q => K44Simple.load F Q = 1).card = 0 :=
    congrArg (fun t => t.2.1) hh
  obtain ⟨A,B,C,ab,ac,bc,he⟩ := card_eq_three.mp h0
  have four (Q : R) (h : Q ∈ holes F) : Q.card = 4 :=
    (mem_powersetCard.mp (mem_filter.mp h).1).2
  have ha := four A (by simp [he])
  have hb := four B (by simp [he])
  have hc := four C (by simp [he])
  refine ⟨A,B,C,he,(count_bits A).trans ha,(count_bits B).trans hb,(count_bits C).trans hc,
    bits_injective.ne ab, bits_injective.ne ac, bits_injective.ne bc, ?_⟩
  intro i j k l nd
  have hq : {i,j,k,l} ∈ level 4 := mem_powersetCard.mpr ⟨subset_univ _, quartet_card nd⟩
  have hz : {i,j,k,l} ∈ holes F ↔ K44Simple.load F {i,j,k,l} = 0 := by simp [holes, hq]
  rw [he, mem_insert, mem_insert, mem_singleton] at hz
  have pin := (pin_iff ha hb hc nd).trans hz
  have ne1 : K44Simple.load F {i,j,k,l} ≠ 1 := by
    intro e
    have pos := card_pos.mpr (show ((level 4).filter fun Q => K44Simple.load F Q = 1).Nonempty from
      ⟨_,mem_filter.mpr ⟨hq,e⟩⟩)
    omega
  have bound := hl _ hq
  simp only [ThreeHoles.Rule, face_sum ht nd, pin]
  split <;> omega

theorem exclude (ht : F ⊆ level 3) (hl : Legal F) :
    histogram (K44Simple.load F) ≠ (3, 0, 31, 36) := by
  intro hh
  obtain ⟨A,B,C,_,ha,hb,hc,ab,ac,bc,hfit⟩ := translate ht hl hh
  exact ThreeHoles.no_three_holes ha hb hc ab ac bc (E F) hfit

end ThreeHoleBridge

/-- Only the two-hole alternative remains at the weight-306 threshold. -/
theorem simple_68_iff_two_holes :
    (∃ M : BMat 8 68, K44Free M ∧ Function.Injective (col M) ∧ 306 ≤ ones M) ↔
    ∃ F : Family, F ⊆ level 3 ∧ F.card = 34 ∧ Legal F ∧
      histogram (K44Simple.load F) = (2, 2, 30, 36) := by
  rw [simple_68_iff]
  constructor
  · rintro ⟨F,ht,hc,hl,h⟩
    exact ⟨F,ht,hc,hl,h.resolve_right (ThreeHoleBridge.exclude ht hl)⟩
  · rintro ⟨F,ht,hc,hl,h⟩
    exact ⟨F,ht,hc,hl,Or.inl h⟩

end AutoMath.ZarankiewiczK44Eight
