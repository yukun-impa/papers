import AutoMath.ZarankiewiczK44Leave
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.EquivFin

/-!
# Possible widths of simple K₄,₄-free matrices on eight rows

Minimize the sum of support sizes at fixed width. Downward closure rules
out six-sets and leaves at most two five-sets over any quartet. Their
complements give a triple packing. Conversely every such packing can
be used together with all 163 supports of size at most four.
-/

namespace AutoMath.ZarankiewiczK44Eight.SimpleWidth

open Finset

abbrev Rows := Finset (Fin 8)
abbrev Family := Finset Rows

def Capped (F : Family) : Prop :=
  ∀ Q ∈ quads, (F.filter (Q ⊆ ·)).card ≤ 3

def Down (F : Family) : Prop :=
  ∀ S ∈ F, ∀ T ⊆ S, T ∈ F

/-! ## Passing between columns and their supports -/

theorem capped_image {n : ℕ} (M : BMat 8 n) (hi : Function.Injective (col M)) :
    Capped (univ.image (col M)) ↔ K44Free M := by
  rw [k44Free_iff]
  refine forall_congr' fun Q => forall_congr' fun _ => ?_
  rw [filter_image, card_image_of_injective _ hi]
  simp only [common, subset_iff, col, mem_filter, mem_univ, true_and]

theorem supports_iff (n : ℕ) :
    (∃ M : BMat 8 n, K44Free M ∧ Function.Injective (col M)) ↔
      ∃ F : Family, Capped F ∧ F.card = n := by
  constructor
  · rintro ⟨M,hf,hi⟩
    exact ⟨_, (capped_image M hi).mpr hf, by rw [card_image_of_injective _ hi]; simp⟩
  rintro ⟨F,hf,rfl⟩
  let e : Fin F.card ≃ ↥F := F.equivFin.symm
  let M : BMat 8 F.card := fun i j => decide (i ∈ (e j).val)
  have cols : col M = fun j => (e j).val := by
    funext j
    ext i
    simp [col, M]
  have hi : Function.Injective (col M) := by
    rw [cols]
    exact Subtype.val_injective.comp e.injective
  have he : univ.image (col M) = F := by
    apply eq_of_subset_of_card_le
    · rw [cols]
      intro S h
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact (e j).property
    · rw [card_image_of_injective _ hi]
      simp
  exact ⟨M, (capped_image M hi).mp (he.symm ▸ hf), hi⟩

/-! ## Compression at fixed width -/

theorem replace_subset {F : Family} (hf : Capped F)
    {S T : Rows} (hs : S ∈ F) (ht : T ⊆ S) (miss : T ∉ F) :
    Capped (insert T (F.erase S)) := by
  intro Q hq
  refine le_trans ?_ (hf Q hq)
  rw [filter_insert, filter_erase]
  split
  next h =>
    have fresh : T ∉ (F.filter (Q ⊆ ·)).erase S :=
      fun hm => miss (mem_filter.mp (mem_erase.mp hm).2).1
    rw [card_insert_of_notMem fresh, card_erase_add_one (mem_filter.mpr ⟨hs, h.trans ht⟩)]
  next => exact card_le_card (erase_subset _ _)

private theorem compress {n : ℕ} (h : ∃ F : Family, Capped F ∧ F.card = n) :
    ∃ F : Family, Capped F ∧ F.card = n ∧ Down F := by
  classical
  let P (w : ℕ) := ∃ F : Family, Capped F ∧ F.card = n ∧ ∑ S ∈ F, S.card = w
  obtain ⟨G,hg,cg⟩ := h
  have hex : ∃ w, P w := ⟨_, G, hg, cg, rfl⟩
  obtain ⟨F,hf,cf,wf⟩ := Nat.find_spec hex
  refine ⟨F,hf,cf,?_⟩
  intro S hs T ht
  by_contra miss
  have lt : T.card < S.card := lt_of_not_ge fun le =>
    miss ((eq_of_subset_of_card_le ht le).symm ▸ hs)
  have fresh : T ∉ F.erase S := fun hm => miss (mem_erase.mp hm).2
  have size : (insert T (F.erase S)).card = n := by
    rw [card_insert_of_notMem fresh, card_erase_add_one hs, cf]
  have lb : Nat.find hex ≤ ∑ X ∈ insert T (F.erase S), X.card :=
    Nat.find_min' hex ⟨_, replace_subset hf hs ht miss, size, rfl⟩
  rw [sum_insert fresh] at lb
  rw [← add_sum_erase F card hs] at wf
  omega

/-- The interval from a quartet to a six-set consists of the quartet,
the two intermediate fives and the six-set itself. -/
theorem size_le_five {F : Family} (hf : Capped F) (hd : Down F)
    {S : Rows} (hs : S ∈ F) : S.card ≤ 5 := by
  by_contra! h
  obtain ⟨A,ha,ca⟩ := exists_subset_card_eq (s := S) (n := 6) h
  obtain ⟨Q,hq,cq⟩ := exists_subset_card_eq (s := A) (n := 4) (by omega)
  have sub : Icc Q A ⊆ F.filter (Q ⊆ ·) := by
    intro X hx
    obtain ⟨lo,hi⟩ := mem_Icc.mp hx
    exact mem_filter.mpr ⟨hd S hs X (Subset.trans hi ha), lo⟩
  have le := (card_le_card sub).trans (hf Q (mem_powersetCard.mpr ⟨subset_univ _, cq⟩))
  rw [card_Icc_finset hq, ca, cq] at le
  exact absurd le (by decide)

/-! ## The small supports and the complementary triples -/

def small : Family := (range 5).biUnion fun i => (univ : Rows).powersetCard i

theorem mem_small {S : Rows} : S ∈ small ↔ S.card ≤ 4 := by
  simp [small, mem_powersetCard, Nat.lt_succ_iff]

theorem card_small : small.card = 163 := by
  unfold small
  rw [card_biUnion ((univ : Rows).pairwise_disjoint_powersetCard.set_pairwise _)]
  simp only [card_powersetCard, card_univ, Fintype.card_fin]
  decide

theorem quad_compl {Q : Rows} (hq : Q ∈ quads) : Qᶜ ∈ quads := by
  exact mem_powersetCard.mpr ⟨subset_univ _, by
    rw [card_compl, Fintype.card_fin, (mem_powersetCard.mp hq).2]⟩

theorem compl_count (T : Family) (Q : Rows) :
    ((T.image (·ᶜ)).filter (Qᶜ ⊆ ·)).card = (T.filter (· ⊆ Q)).card := by
  rw [filter_image, card_image_of_injective _ compl_injective]
  exact congrArg card (filter_congr fun _ _ => compl_subset_compl)

/-- Any quartet covered by a large support is itself present. Its own
column uses one of the three places, even if other quartets are absent. -/
private theorem room {F G : Family} (hf : Capped F) (hd : Down F)
    (hg : G ⊆ F \ small) (Q : Rows) (hq : Q ∈ quads) :
    (G.filter (Q ⊆ ·)).card ≤ 2 := by
  by_cases h : Q ∈ F
  · have fresh : Q ∉ G.filter (Q ⊆ ·) := fun hm =>
      (mem_sdiff.mp (hg (mem_filter.mp hm).1)).2
        (mem_small.mpr (mem_powersetCard.mp hq).2.le)
    have sub : insert Q (G.filter (Q ⊆ ·)) ⊆ F.filter (Q ⊆ ·) := by
      refine insert_subset (mem_filter.mpr ⟨h, Subset.rfl⟩) ?_
      intro S hs
      obtain ⟨hs,hqs⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨(mem_sdiff.mp (hg hs)).1, hqs⟩
    have le := (card_le_card sub).trans (hf Q hq)
    rw [card_insert_of_notMem fresh] at le
    omega
  · have e : G.filter (Q ⊆ ·) = ∅ := filter_eq_empty_iff.mpr fun S hs hqs =>
      h (hd S (mem_sdiff.mp (hg hs)).1 Q hqs)
    simp [e]

/-- At width 163 + k there are at least k fives after compression.
Choose exactly k, since not every small support need be present. -/
private theorem extract {k : ℕ} {F : Family} (hf : Capped F) (hc : F.card = 163 + k)
    (hd : Down F) :
    ∃ T : Family, T ⊆ (univ : Rows).powersetCard 3 ∧
      (∀ Q ∈ quads, (T.filter (· ⊆ Q)).card ≤ 2) ∧ T.card = k := by
  have le := le_card_sdiff small F
  rw [card_small, hc] at le
  obtain ⟨G,hg,cg⟩ := exists_subset_card_eq (s := F \ small) (n := k) (by omega)
  let T := G.image (·ᶜ)
  refine ⟨T, ?_, ?_, (card_image_of_injective G compl_injective).trans cg⟩
  · intro t ht
    obtain ⟨S,hs,rfl⟩ := mem_image.mp ht
    obtain ⟨hsf,hbig⟩ := mem_sdiff.mp (hg hs)
    have upper := size_le_five hf hd hsf
    rw [mem_small] at hbig
    exact mem_powersetCard.mpr ⟨subset_univ _, by rw [card_compl, Fintype.card_fin]; omega⟩
  · intro Q hq
    have back : T.image (·ᶜ) = G := by simp [T, image_image]
    rw [← compl_count T Q, back]
    exact room hf hd hg _ (quad_compl hq)

/-- Every triple family gives a realization with all small supports. -/
private theorem build {T : Family} (ht : T ⊆ (univ : Rows).powersetCard 3)
    (hp : ∀ Q ∈ quads, (T.filter (· ⊆ Q)).card ≤ 2) :
    Capped (small ∪ T.image (·ᶜ)) ∧ (small ∪ T.image (·ᶜ)).card = 163 + T.card := by
  constructor
  · intro Q hq
    have cq := (mem_powersetCard.mp hq).2
    have sub : small.filter (Q ⊆ ·) ⊆ {Q} := by
      intro S hs
      obtain ⟨hs,hqs⟩ := mem_filter.mp hs
      exact mem_singleton.mpr (eq_of_subset_of_card_le hqs
        ((mem_small.mp hs).trans cq.ge)).symm
    have le := card_le_card sub
    rw [card_singleton] at le
    have big := (compl_count T Qᶜ).trans_le (hp _ (quad_compl hq))
    rw [compl_compl] at big
    rw [filter_union]
    exact (card_union_le _ _).trans (Nat.add_le_add le big)
  · have disj : Disjoint small (T.image (·ᶜ)) := by
      refine disjoint_left.mpr ?_
      intro S hs h
      obtain ⟨t,hmem,rfl⟩ := mem_image.mp h
      rw [mem_small, card_compl, Fintype.card_fin, (mem_powersetCard.mp (ht hmem)).2] at hs
      exact absurd hs (by decide)
    rw [card_union_of_disjoint disj, card_small, card_image_of_injective _ compl_injective]

/-- Exact feasibility at every width from 163 onwards. -/
theorem width_iff (k : ℕ) :
    (∃ M : BMat 8 (163 + k), K44Free M ∧ Function.Injective (col M)) ↔
    ∃ T : Finset (Finset (Fin 8)), T ⊆ (univ : Finset (Fin 8)).powersetCard 3 ∧
      (∀ Q ∈ (univ : Finset (Fin 8)).powersetCard 4, (T.filter (· ⊆ Q)).card ≤ 2) ∧
      T.card = k := by
  rw [supports_iff]
  constructor
  · intro h
    obtain ⟨F,hf,hc,hd⟩ := compress h
    exact extract hf hc hd
  · rintro ⟨T,ht,hp,rfl⟩
    exact ⟨_, build ht hp⟩

/-- A sharp triple count transfers to the maximum over *all* widths. -/
theorem greatest_width {k : ℕ} (h : IsGreatest {n : ℕ | ∃ T : Finset (Finset (Fin 8)),
    T ⊆ (univ : Finset (Fin 8)).powersetCard 3 ∧
    (∀ Q ∈ (univ : Finset (Fin 8)).powersetCard 4, (T.filter (· ⊆ Q)).card ≤ 2) ∧
    T.card = n} k) :
    IsGreatest {n : ℕ | ∃ M : BMat 8 n, K44Free M ∧ Function.Injective (col M)} (163 + k) := by
  refine ⟨(width_iff k).mpr h.1, ?_⟩
  intro n hn
  by_cases lo : 163 ≤ n
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lo
    have hj : j ≤ k := h.2 ((width_iff j).mp hn)
    omega
  · omega

end AutoMath.ZarankiewiczK44Eight.SimpleWidth
