import AutoMath.ZarankiewiczK44MarkedCross
import AutoMath.ZarankiewiczK44SimpleSeventyFive

/-!
# Three or four new quartet columns from one five

Count families on fixed row labels, forgetting the column order. We first
get twelve three-face exchanges without using any maximum theorem. The
width-75 upper bound forces saturation at every absent quartet, raising
the guarantee to twenty. A second predecessor attains this minimum.
-/

namespace AutoMath.ZarankiewiczK44Eight

open Finset SimpleWidth
open FaceExchanges (Move layer faces exchange)

namespace TripleExchange

/-- Choose an old five and an unordered set of r absent quartet faces. -/
def moves (F : Family) (r : ℕ) : Finset Move :=
  (layer F 5).sigma (α := fun _ => Family) fun S => (faces F S).powersetCard r

def outputs (F : Family) (r : ℕ) : Finset Family :=
  (moves F r).image (exchange F)

def Valid (F : Family) (r : ℕ) (m : Move) : Prop :=
  m.1 ∈ F ∧ m.1.card = 5 ∧ m.2 ⊆ faces F m.1 ∧ m.2.card = r

variable {F : Family} {r : ℕ} {m : Move}

theorem mem_moves : m ∈ moves F r ↔ Valid F r m := by
  simp only [Valid, moves, mem_sigma, layer, mem_filter, mem_powersetCard, and_assoc]

private theorem face (h : m ∈ moves F r) {Q : Rows} (hq : Q ∈ m.2) :
    Q.card = 4 ∧ Q ∉ F ∧ Q ⊆ m.1 := by
  obtain ⟨miss, sub⟩ := mem_filter.mp ((mem_moves.mp h).2.2.1 hq)
  obtain ⟨quad, absent⟩ := mem_sdiff.mp miss
  exact ⟨(mem_powersetCard.mp quad).2, absent, sub⟩

/-- The two set differences recover the removed column and all new columns. -/
theorem recover (h : m ∈ moves F r) :
    F \ exchange F m = {m.1} ∧ exchange F m \ F = m.2 := by
  have old := (mem_moves.mp h).1
  constructor
  · ext S
    simp only [exchange, mem_sdiff, mem_union, mem_erase, mem_singleton]
    constructor
    · rintro ⟨mem, out⟩
      exact Classical.byContradiction fun ne => out (.inl ⟨ne, mem⟩)
    · rintro rfl
      exact ⟨old, fun x => x.elim (fun he => he.1 rfl) (fun hp => (face h hp).2.1 old)⟩
  · ext S
    simp only [exchange, mem_sdiff, mem_union, mem_erase]
    exact ⟨fun ⟨hx, no⟩ => hx.resolve_left (fun he => no he.2),
      fun hp => ⟨.inr hp, (face h hp).2.1⟩⟩

theorem exchange_injective : Set.InjOn (exchange F) (moves F r) := by
  rintro ⟨S, P⟩ hp ⟨T, R⟩ hr eq
  obtain ⟨lost, added⟩ := recover hp
  rw [eq, (recover hr).1, singleton_inj] at lost
  rw [eq, (recover hr).2] at added
  exact congrArg₂ (fun X Y => (⟨X, Y⟩ : Move)) lost.symm added.symm

theorem outputs_card (F : Family) (r : ℕ) :
    (outputs F r).card = ∑ S ∈ layer F 5, (faces F S).card.choose r := by
  rw [outputs, card_image_iff.mpr exchange_injective, moves, card_sigma]
  simp only [card_powersetCard]

/-- Once t reaches two, each new face creates at least one new triple. -/
private theorem triples (t : ℕ) : t ≤ t.choose 3 + 2 := by
  induction t with
  | zero => decide
  | succ t ih =>
    by_cases ht : t < 2
    · omega
    have step : (t + 1).choose 3 = t.choose 2 + t.choose 3 := Nat.choose_succ_succ t 2
    have pos := Nat.choose_pos (show 2 ≤ t by omega)
    omega

private theorem count (F : Family) :
    (∑ S ∈ layer F 5, (faces F S).card) ≤ (outputs F 3).card + (layer F 5).card * 2 := by
  rw [outputs_card, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
  exact sum_le_sum fun S _ => triples _

/-- The elementary bound, independent of saturation and of any witness. -/
theorem twelve (hf : Capped F) (hn : F.card = 74) (hw : ∑ S ∈ F, S.card = 328)
    (hm : ∀ S ∈ F, 4 ≤ S.card) : 12 ≤ (outputs F 3).card := by
  have no := MarkedCross.no_six hf hn hw hm
  have bound := count F
  rcases (FaceExchanges.profile hf hn hw hm).2 with h | h <;> omega

/-- The old five covers every added quartet. The latter can restore at
most one incidence, since a quartet covers only itself among quartets. -/
theorem capped_exchange (hf : Capped F) (h : m ∈ moves F r) :
    Capped (exchange F m) := by
  intro Q hq
  have old := hf Q hq
  have eq (T : Rows) (ht : T ∈ m.2) (sub : Q ⊆ T) : T = Q :=
    (eq_of_subset_of_card_le sub
      ((face h ht).1.trans (mem_powersetCard.mp hq).2.symm).le).symm
  rw [exchange, filter_union, filter_erase]
  apply (card_union_le _ _).trans
  by_cases added : Q ∈ m.2
  · have sub : m.2.filter (Q ⊆ ·) ⊆ {Q} := by
      intro T ht
      obtain ⟨mem, sup⟩ := mem_filter.mp ht
      exact mem_singleton.mpr (eq T mem sup)
    have erased : m.1 ∈ F.filter (Q ⊆ ·) :=
      mem_filter.mpr ⟨(mem_moves.mp h).1, (face h added).2.2⟩
    have le := card_le_card sub
    rw [card_singleton] at le
    exact (Nat.add_le_add_left le _).trans ((card_erase_add_one erased).trans_le old)
  · have empty : m.2.filter (Q ⊆ ·) = ∅ :=
      filter_eq_empty_iff.mpr fun T ht sub => added (eq T ht sub ▸ ht)
    rw [empty, card_empty, add_zero]
    exact (card_le_card (erase_subset _ _)).trans old

/-- Realize a specified family, retaining its image and weight. -/
private theorem realize {n w : ℕ} (hf : Capped F) (hn : F.card = n)
    (hw : ∑ S ∈ F, S.card = w) :
    ∃ M : BMat 8 n, univ.image (col M) = F ∧ K44Free M ∧
      Function.Injective (col M) ∧ ones M = w := by
  let e : Fin n ≃ ↥F := (finCongr hn.symm).trans F.equivFin.symm
  let M : BMat 8 n := fun i j => decide (i ∈ (e j).val)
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
      intro S hS
      obtain ⟨j, _, rfl⟩ := mem_image.mp hS
      exact (e j).property
    · rw [card_image_of_injective _ hi, hn]
      simp
  refine ⟨M, he, (capped_image M hi).mp (he.symm ▸ hf), hi, ?_⟩
  rw [← he, sum_image hi.injOn] at hw
  rw [ones_eq_sum]
  exact hw

theorem output_matrix (hf : Capped F) (hn : F.card = 74) (hw : ∑ S ∈ F, S.card = 328)
    (hm : ∀ S ∈ F, 4 ≤ S.card) (hr : 0 < r) :
    ∀ G ∈ outputs F r, ∃ N : BMat 8 (73 + r), univ.image (col N) = G ∧ K44Free N ∧
      Function.Injective (col N) ∧ ones N = 323 + r * 4 ∧
      (∀ j, 4 ≤ colSize N j) ∧ ∃ j, colSize N j = 4 := by
  intro G hg
  obtain ⟨m, h, rfl⟩ := mem_image.mp hg
  obtain ⟨old, size, _, num⟩ := mem_moves.mp h
  have disj : Disjoint (F.erase m.1) m.2 :=
    disjoint_left.mpr fun _ he hp => (face h hp).2.1 (mem_erase.mp he).2
  have width : (exchange F m).card = 73 + r := by
    rw [exchange, card_union_of_disjoint disj, card_erase_of_mem old, hn, num]
  have weight : ∑ S ∈ exchange F m, S.card = 323 + r * 4 := by
    have add : ∑ S ∈ m.2, S.card = r * 4 := by
      rw [sum_const_nat (m := 4) (fun S hs => (face h hs).1), num]
    rw [← add_sum_erase F card old, size] at hw
    rw [exchange, sum_union disj, add]
    omega
  obtain ⟨N, he, free, inj, total⟩ := realize (capped_exchange hf h) width weight
  refine ⟨N, he, free, inj, total, ?_, ?_⟩
  · intro j
    have mem : col N j ∈ exchange F m := he ▸ mem_image_of_mem _ (mem_univ j)
    rcases mem_union.mp mem with ho | ha
    · exact hm _ (mem_erase.mp ho).2
    · exact (face h ha).1.ge
  · obtain ⟨Q, hq⟩ := card_pos.mp (hr.trans_eq num.symm)
    have mem : Q ∈ univ.image (col N) := he.symm ▸ mem_union_right (F.erase m.1) hq
    obtain ⟨j, _, rfl⟩ := mem_image.mp mem
    exact ⟨j, (face h hq).1⟩

/-! ## Saturation improves twelve to twenty -/

private theorem saturated (hf : Capped F) (hn : F.card = 74)
    (hw : ∑ S ∈ F, S.card = 328)
    (upper : ∀ M : BMat 8 75, K44Free M → Function.Injective (col M) → ones M ≤ 331)
    (Q : Rows) (hq : Q ∈ quads \ F) : (F.filter (Q ⊆ ·)).card = 3 := by
  obtain ⟨quad, miss⟩ := mem_sdiff.mp hq
  have four := (mem_powersetCard.mp quad).2
  refine le_antisymm (hf Q quad) ?_
  by_contra! spare
  have cap : Capped (insert Q F) := by
    intro R hr
    rw [filter_insert]
    split_ifs with sub
    · have eq := eq_of_subset_of_card_le sub (four.trans (mem_powersetCard.mp hr).2.symm).le
      subst R
      rw [card_insert_of_notMem (fun h => miss (mem_filter.mp h).1)]
      exact spare
    · exact hf R hr
  have width : (insert Q F).card = 75 := by rw [card_insert_of_notMem miss, hn]
  have weight : ∑ S ∈ insert Q F, S.card = 332 := by rw [sum_insert miss, four, hw]
  obtain ⟨M, _, free, inj, total⟩ := realize cap width weight
  exact absurd (total.symm.trans_le (upper M free inj)) (by decide)

/-- All 28 absent quartets have load three, entirely from the 32 fives. -/
private theorem sharp_count (hf : Capped F) (hn : F.card = 74) (hw : ∑ S ∈ F, S.card = 328)
    (hm : ∀ S ∈ F, 4 ≤ S.card)
    (upper : ∀ M : BMat 8 75, K44Free M → Function.Injective (col M) → ones M ≤ 331) :
    20 ≤ (outputs F 3).card := by
  have no := MarkedCross.no_six hf hn hw hm
  obtain ⟨sizes, cases⟩ := FaceExchanges.profile hf hn hw hm
  obtain ⟨four, five, _, _⟩ := cases.resolve_right (fun bad => by omega)
  have missing : (quads \ F).card = 28 := by
    have inter : quads ∩ F = layer F 4 := by
      ext Q
      simp [layer, mem_powersetCard, and_comm]
    have h := card_sdiff_add_card_inter quads F
    rw [inter, four, card_powersetCard, card_univ, Fintype.card_fin,
      show Nat.choose 8 4 = 70 by decide] at h
    omega
  have load (Q : Rows) (hq : Q ∈ quads \ F) :
      ((layer F 5).filter (Q ⊆ ·)).card = 3 := by
    have eq : (layer F 5).filter (Q ⊆ ·) = F.filter (Q ⊆ ·) := by
      ext S
      simp only [layer, mem_filter]
      refine ⟨fun h => ⟨h.1.1, h.2⟩, ?_⟩
      rintro ⟨mem, sub⟩
      refine ⟨⟨mem, ?_⟩, sub⟩
      rcases sizes S mem with h | h | h
      · obtain ⟨quad, miss⟩ := mem_sdiff.mp hq
        have eq := eq_of_subset_of_card_le sub (h.trans (mem_powersetCard.mp quad).2.symm).le
        exact (miss (eq.symm ▸ mem)).elim
      · exact h
      · have pos : 0 < (layer F 6).card := card_pos.mpr ⟨S, mem_filter.mpr ⟨mem, h⟩⟩
        omega
    rw [eq, saturated hf hn hw upper Q hq]
  have inc : (∑ S ∈ layer F 5, (faces F S).card) = 84 := by
    have eq : (∑ S ∈ layer F 5, (faces F S).card) =
        ∑ Q ∈ quads \ F, ((layer F 5).filter (Q ⊆ ·)).card := by
      simp only [faces, card_filter]
      rw [sum_comm]
    rw [eq, sum_const_nat load, missing]
  have bound := count F
  rw [inc, five] at bound
  omega

private theorem supports (M : BMat 8 74) (hf : K44Free M) (hi : Function.Injective (col M))
    (hw : ones M = 328) (hm : ∀ j, 4 ≤ colSize M j) :
    let H := univ.image (col M)
    Capped H ∧ H.card = 74 ∧ (∑ S ∈ H, S.card) = 328 ∧ ∀ S ∈ H, 4 ≤ S.card := by
  intro H
  refine ⟨(capped_image M hi).mpr hf, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ hi]
    simp
  · rw [sum_image hi.injOn]
    exact (ones_eq_sum M).symm.trans hw
  · intro S hS
    obtain ⟨j, _, rfl⟩ := mem_image.mp hS
    exact hm j

/-- Transfer from an arbitrary predecessor, with no assumption on its
row degrees or the particular omission word used to find examples. -/
theorem transfer (M : BMat 8 74) (hf : K44Free M) (hi : Function.Injective (col M))
    (hw : ones M = 328) (hm : ∀ j, 4 ≤ colSize M j) :
    let F := univ.image (col M)
    20 ≤ (outputs F 3).card ∧
      ∀ G ∈ outputs F 3, ∃ N : BMat 8 76, univ.image (col N) = G ∧ K44Free N ∧
        Function.Injective (col N) ∧ ones N = 335 ∧
        (∀ j, 4 ≤ colSize N j) ∧ ∃ j, colSize N j = 4 := by
  obtain ⟨cap, width, weight, lower⟩ := supports M hf hi hw hm
  exact ⟨sharp_count cap width weight lower (fun N => simple_upper_ge_75 N le_rfl),
    output_matrix (r := 3) cap width weight lower (by decide)⟩

/-! ## Concrete exchanges on the width-74 witness -/

/-- The old decoder uses increasing triple masks and omission word 16028735615107407. -/
def base : Family := univ.image (col SimpleSeventyFour.witness)

def rowsOf (a : ℕ) : Rows := univ.filter fun i => a.testBit i.val

def three : Move := ⟨rowsOf 107, {rowsOf 75, rowsOf 99, rowsOf 105}⟩
def four : Move := ⟨rowsOf 107, {rowsOf 75, rowsOf 99, rowsOf 105, rowsOf 106}⟩

theorem checked_moves : Valid base 3 three ∧ Valid base 4 four := by
  unfold Valid
  decide +kernel

/-- Reusing 75 in place of 105 cannot give a three-face move. -/
theorem repeated_face :
    ¬ (⟨rowsOf 107, {rowsOf 75, rowsOf 99, rowsOf 75}⟩ : Move) ∈ moves base 3 := by
  rw [mem_moves, Valid]
  decide +kernel

/-- Apply the generic construction using only the local face checks on m.
This avoids enumerating the other moves when verifying a witness. -/
private theorem split_five (hf : Capped F) (hn : F.card = 74) (hw : ∑ S ∈ F, S.card = 328)
    (hm : ∀ S ∈ F, 4 ≤ S.card) (hr : 0 < r) (h : Valid F r m) :
    ∃ N : BMat 8 (73 + r), univ.image (col N) = exchange F m ∧ K44Free N ∧
      Function.Injective (col N) ∧ ones N = 323 + r * 4 ∧
      (∀ j, 4 ≤ colSize N j) ∧ ∃ j, colSize N j = 4 :=
  output_matrix hf hn hw hm hr _ (mem_image_of_mem (exchange F) (mem_moves.mpr h))

private theorem base_spec :
    Capped base ∧ base.card = 74 ∧ (∑ S ∈ base, S.card) = 328 ∧ ∀ S ∈ base, 4 ≤ S.card := by
  obtain ⟨hf, hi, hw⟩ := SimpleSeventyFour.checked74
  apply supports _ hf hi hw
  intro j
  rw [SimpleSeventyFour.sizes.1]
  split <;> decide

theorem witness76 :
    ∃ N : BMat 8 76, univ.image (col N) = exchange base three ∧ K44Free N ∧
      Function.Injective (col N) ∧ ones N = 335 ∧
      (∀ j, 4 ≤ colSize N j) ∧ ∃ j, colSize N j = 4 := by
  obtain ⟨cap, width, weight, lower⟩ := base_spec
  exact split_five (r := 3) (m := three) cap width weight lower (by decide) checked_moves.1

theorem witness77 :
    ∃ N : BMat 8 77, univ.image (col N) = exchange base four ∧ K44Free N ∧
      Function.Injective (col N) ∧ ones N = 339 ∧
      (∀ j, 4 ≤ colSize N j) ∧ ∃ j, colSize N j = 4 := by
  obtain ⟨cap, width, weight, lower⟩ := base_spec
  exact split_five (r := 4) (m := four) cap width weight lower (by decide) checked_moves.2

/-! ## Sharpness of the exchange count -/

private def tightMasks := SimpleSeventyOne.masks 8784139873060922

private theorem tight_size : tightMasks.size = 74 := by decide +kernel

def tight : BMat 8 74 :=
  fun i j => (tightMasks[j.val]'(by rw [tight_size]; exact j.isLt)).testBit i.val

/-- This predecessor has twelve fives with two absent faces each and
twenty with three each. Compute the number of distinct outputs directly
from the proved sum formula, without any catalogue assumption. -/
theorem tight_spec :
    K44Free tight ∧ Function.Injective (col tight) ∧ ones tight = 328 ∧
      (∀ j, 4 ≤ colSize tight j) ∧ (outputs (univ.image (col tight)) 3).card = 20 := by
  have n : (univ.image (col tight)).card = (univ : Finset (Fin 74)).card := by decide +kernel
  have inj : Function.Injective (col tight) :=
    fun _ _ e => card_image_iff.mp n (mem_univ _) (mem_univ _) e
  refine ⟨(k44Free_iff tight).mpr (by decide +kernel), inj, by decide +kernel,
    by decide +kernel, ?_⟩
  rw [outputs_card]
  decide +kernel

end TripleExchange

open TripleExchange

/-- Exact maxima with distinct columns and the sharp minimum number of
three-face outputs per predecessor. Families distinguish row labels
but ignore column order. -/
theorem simple_exact_76_77 :
    ((∃ N : BMat 8 76, K44Free N ∧ Function.Injective (col N) ∧ ones N = 335) ∧
      ∀ N : BMat 8 76, K44Free N → Function.Injective (col N) → ones N ≤ 335) ∧
    ((∃ N : BMat 8 77, K44Free N ∧ Function.Injective (col N) ∧ ones N = 339) ∧
      ∀ N : BMat 8 77, K44Free N → Function.Injective (col N) → ones N ≤ 339) ∧
    (∀ M : BMat 8 74, K44Free M → Function.Injective (col M) → ones M = 328 →
      (∀ j, 4 ≤ colSize M j) →
      let F := univ.image (col M)
      20 ≤ (outputs F 3).card ∧
        ∀ G ∈ outputs F 3, ∃ N : BMat 8 76, univ.image (col N) = G ∧ K44Free N ∧
          Function.Injective (col N) ∧ ones N = 335 ∧
          (∀ j, 4 ≤ colSize N j) ∧ ∃ j, colSize N j = 4) ∧
    (∃ M : BMat 8 74, K44Free M ∧ Function.Injective (col M) ∧ ones M = 328 ∧
      (∀ j, 4 ≤ colSize M j) ∧ (outputs (univ.image (col M)) 3).card = 20) := by
  obtain ⟨A, _, fa, ia, wa, _⟩ := witness76
  obtain ⟨B, _, fb, ib, wb, _⟩ := witness77
  exact ⟨⟨⟨A, fa, ia, wa⟩, fun N => simple_upper_ge_75 N (by decide)⟩,
    ⟨⟨B, fb, ib, wb⟩, fun N => simple_upper_ge_75 N (by decide)⟩,
    transfer, ⟨tight, tight_spec⟩⟩

end AutoMath.ZarankiewiczK44Eight
