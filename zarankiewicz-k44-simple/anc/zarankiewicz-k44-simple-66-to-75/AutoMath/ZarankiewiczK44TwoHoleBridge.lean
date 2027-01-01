import AutoMath.ZarankiewiczK44TwoHoles
import AutoMath.ZarankiewiczK44TwoHoleReduction
import AutoMath.ZarankiewiczK44SimpleSeventy
import AutoMath.ZarankiewiczK44ThreeHoleBridge

/-!
# Width 68, from omitted triples to the two-hole replay

The replay indexes triples by their masks, while the incidence bounds
count sets of rows. Decode masks on the eight rows and transport counts
through a bijection, keeping the direction of each inclusion explicit.
-/

namespace AutoMath.ZarankiewiczK44Eight

open Finset
open K44Simple (R Family level)
open K44Simple.ThirtyFive (mask)
open DefectProfile (deg)

namespace TwoHoleBridge

open TwoHoles (layer triples faces cofaces Fits dimensions)

private theorem mask_inj {a b : ℕ} (ha : a < 256) (hb : b < 256)
    (h : mask a = mask b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 8
  · apply Bool.eq_iff_iff.mpr
    simpa [mask] using (show (⟨i, hi⟩ : Fin 8) ∈ mask a ↔ ⟨i, hi⟩ ∈ mask b by rw [h])
  · have hp : 256 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hi)
    rw [Nat.testBit_lt_two_pow (ha.trans_le hp), Nat.testBit_lt_two_pow (hb.trans_le hp)]

private theorem mask_card (t : ℕ) :
    (mask t).card = (List.range 8).countP t.testBit := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup
    (List.nodup_range.filter t.testBit)]
  refine card_bij (fun i _ => i.val) ?_ (fun _ _ _ _ => Fin.ext) ?_
  · intro i hi
    exact List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_range.mpr i.isLt, (mem_filter.mp hi).2⟩)
  · intro i hi
    obtain ⟨hlt, ht⟩ := List.mem_filter.mp (List.mem_toFinset.mp hi)
    exact ⟨⟨i, List.mem_range.mp hlt⟩, mem_filter.mpr ⟨mem_univ _, ht⟩, rfl⟩

private theorem mem_layer {t k : ℕ} :
    t ∈ layer k ↔ t < 256 ∧ mask t ∈ level k := by
  simp [layer, level, mask_card]

/-- All 256 masks are distinct, hence exhaust the powerset. Restrict
this bijection by cardinality, in particular for k = 2, 3 and 4. -/
theorem mask_bijOn (k : ℕ) :
    Set.BijOn mask {t | t ∈ layer k} ↑(level k) := by
  have onto : Set.SurjOn mask ↑(range 256) ↑((univ : R).powerset) := by
    refine surjOn_of_injOn_of_card_le mask (fun t _ => mem_powerset.mpr (subset_univ _))
      (fun _ ha _ hb => mask_inj (mem_range.mp ha) (mem_range.mp hb)) ?_
    rw [card_powerset, card_univ, Fintype.card_fin, card_range]
    decide
  refine ⟨fun _ ht => (mem_layer.mp ht).2,
    fun _ ha _ hb => mask_inj (mem_layer.mp ha).1 (mem_layer.mp hb).1, ?_⟩
  intro S hS
  obtain ⟨t, ht, rfl⟩ := onto (show S ∈ (univ : R).powerset from mem_powerset.mpr (subset_univ _))
  exact ⟨t, mem_layer.mpr ⟨mem_range.mp ht, hS⟩, rfl⟩

/-- Face test. Only the mask being tested for containment must fit in eight bits. -/
theorem face_iff {t u : ℕ} (ht : t < 256) :
    (t &&& u == t) = true ↔ mask t ⊆ mask u := by
  have meet : mask (t &&& u) = mask t ∩ mask u := by
    ext i
    simp [mask, Nat.testBit_and]
  rw [beq_iff_eq, ← inter_eq_left, ← meet]
  exact ⟨congrArg mask, mask_inj (Nat.and_le_left.trans_lt ht) ht⟩

/-- Coface test. The pair is the smaller set. -/
theorem coface_iff {t p : ℕ} (hp : p < 256) :
    (t &&& p == p) = true ↔ mask p ⊆ mask t := by
  rw [Nat.and_comm]
  exact face_iff hp

def x (E : Family) (t : ℕ) : Bool := decide (mask t ∈ E)

/-- Filtering preserves distinctness of the list from range. Only then
convert to a Finset, and use the level-three bijection on the survivors. -/
private theorem count_selected (b : ℕ → Bool) {S : Family} (hs : S ⊆ level 3)
    (hb : ∀ t ∈ triples, b t = true ↔ mask t ∈ S) :
    triples.countP b = S.card := by
  have nd : triples.Nodup := List.nodup_range.filter _
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (nd.filter b)]
  have mem (t : ℕ) : t ∈ (triples.filter b).toFinset ↔ t ∈ triples ∧ mask t ∈ S := by
    rw [List.mem_toFinset, List.mem_filter]
    exact and_congr_right (hb t)
  have bij := mask_bijOn 3
  refine card_bij (fun t _ => mask t) (fun t ht => ((mem t).mp ht).2)
    (fun a ha c hc => bij.injOn ((mem a).mp ha).1 ((mem c).mp hc).1) ?_
  intro T hT
  obtain ⟨t, ht, rfl⟩ := bij.surjOn (hs hT)
  exact ⟨t, (mem t).mpr ⟨ht, hT⟩, rfl⟩

variable {E : Family}

theorem count_faces (he : E ⊆ level 3) (u : ℕ) :
    (faces u).countP (x E) = K44Simple.load E (mask u) := by
  rw [faces, List.countP_filter, K44Simple.load]
  refine count_selected _ ((filter_subset _ E).trans he) ?_
  intro t ht
  rw [Bool.and_eq_true, x, decide_eq_true_eq, face_iff (mem_layer.mp ht).1, mem_filter]

theorem count_cofaces (he : E ⊆ level 3) {p : ℕ} (hp : p ∈ layer 2) :
    (cofaces p).countP (x E) = deg E (mask p) := by
  rw [cofaces, List.countP_filter, deg]
  refine count_selected _ ((filter_subset _ E).trans he) ?_
  intro t _
  rw [Bool.and_eq_true, x, decide_eq_true_eq, coface_iff (mem_layer.mp hp).1, mem_filter]

/-- Keep the total variable so that the same translation applies to
the relaxed control. A full quartet forces each of its four bits. -/
theorem fits {q n : ℕ} (hq : q ∈ [240, 113, 51, 23])
    (he : E ⊆ level 3) (hc : E.card = n)
    (hp : ∀ P ∈ level 2, 2 ≤ deg E P ∧ deg E P ≤ 3)
    (ha : K44Simple.load E (mask 15) = 4) (hb : K44Simple.load E (mask q) = 4)
    (hr : ∀ Q ∈ level 4, Q ≠ mask 15 → Q ≠ mask q →
      1 ≤ K44Simple.load E Q ∧ K44Simple.load E Q ≤ 3) :
    Fits q n (x E) := by
  obtain ⟨_, _, _, _, _, lengths, hs⟩ := dimensions
  have member (u : ℕ) (h : u ∈ [15, 240, 113, 51, 23]) : u ∈ layer 4 :=
    List.contains_iff_mem.mp (List.all_eq_true.mp hs u h)
  have h15 := member 15 (by decide)
  have hq4 := member q (List.mem_cons.mpr (.inr hq))
  have full {u : ℕ} (hu : u ∈ layer 4) (h : K44Simple.load E (mask u) = 4) :
      ∀ t ∈ faces u, x E t = true := by
    apply List.countP_eq_length.mp
    rw [count_faces he, h, beq_iff_eq.mp (List.all_eq_true.mp lengths u hu)]
  refine ⟨full h15 ha, full hq4 hb, ?_, ?_, ?_⟩
  · intro u hu hn hm
    have bij := mask_bijOn 4
    rw [count_faces he]
    exact hr _ (bij.mapsTo hu) (fun e => hn (bij.injOn hu h15 e))
      (fun e => hm (bij.injOn hu hq4 e))
  · intro p h
    rw [count_cofaces he h]
    exact hp _ ((mask_bijOn 2).mapsTo h)
  · exact (count_selected (x E) he (fun _ _ => by simp [x])).trans hc

/-- The normalized Finset constraints on 22 omissions are inconsistent. -/
theorem exclude {q : ℕ} (hq : q ∈ [240, 113, 51, 23])
    (he : E ⊆ level 3) (hc : E.card = 22)
    (hp : ∀ P ∈ level 2, 2 ≤ deg E P ∧ deg E P ≤ 3)
    (ha : K44Simple.load E (mask 15) = 4) (hb : K44Simple.load E (mask q) = 4)
    (hr : ∀ Q ∈ level 4, Q ≠ mask 15 → Q ≠ mask q →
      1 ≤ K44Simple.load E Q ∧ K44Simple.load E Q ≤ 3) : False :=
  TwoHoles.normalized hq ⟨x E, fits hq he hc hp ha hb hr⟩

/-- Counts over all rows, including the two quartets singled out as holes. -/
theorem incidences :
    ((layer 2).map fun p => (cofaces p).length).sum = 168 ∧
    ((layer 4).map fun u => (faces u).length).sum = 280 := by decide +kernel

end TwoHoleBridge

namespace SimpleSeventy

open private certify from AutoMath.ZarankiewiczK44SimpleSeventy

/-- First 33 fives and 35 fours of the width-70 witness. -/
theorem checked68 :
    K44Free (witness 68 (by decide)) ∧ Function.Injective (col (witness 68 (by decide))) ∧
      ones (witness 68 (by decide)) = 305 := by
  apply certify
  decide +kernel

end SimpleSeventy

/-- The sharp bound for 68 pairwise distinct columns on eight rows. -/
theorem simple_exact_68 :
    (∃ M : BMat 8 68, K44Free M ∧ Function.Injective (col M) ∧ ones M = 305) ∧
      ∀ M : BMat 8 68, K44Free M → Function.Injective (col M) → ones M ≤ 305 := by
  refine ⟨⟨_, SimpleSeventy.checked68⟩, ?_⟩
  intro M hf hs
  by_contra! hw
  obtain ⟨F, ht, hc, hl, hh⟩ := simple_68_iff.mp ⟨M, hf, hs, hw⟩
  have two := hh.resolve_right (ThreeHoleBridge.exclude ht hl)
  obtain ⟨_, q, hq, he, size, pairs, first, second, rest⟩ :=
    SimpleSixtyEight.two_hole_reduction ht hc hl two
  exact TwoHoleBridge.exclude hq he size pairs first second rest

end AutoMath.ZarankiewiczK44Eight
