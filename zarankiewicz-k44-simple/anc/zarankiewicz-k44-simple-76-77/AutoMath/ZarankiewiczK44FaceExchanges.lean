import AutoMath.ZarankiewiczK44SimpleWidth
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Many replacements of a five by two of its quartet faces

On eight labelled rows keep the supports as a finset, ignoring column order.
Count first the incidences with quartets absent as columns, then the pairs
of these faces in individual fives. The estimates use only quartet capacity,
the width, weight and minimum support size of the predecessor.
-/

namespace AutoMath.ZarankiewiczK44Eight.FaceExchanges

open Finset SimpleWidth

/-- The layer of supports of size k. -/
def layer (F : Family) (k : ℕ) : Family := F.filter (fun S => S.card = k)

/-- Quartet faces of S that are absent as supports in F. -/
def faces (F : Family) (S : Rows) : Family := (quads \ F).filter (· ⊆ S)

def slack (F : Family) (Q : Rows) := 3 - (F.filter (Q ⊆ ·)).card

private theorem quads_card : quads.card = 70 := by
  rw [card_powersetCard, card_univ, Fintype.card_fin]
  decide

private theorem incidences (F X : Family) :
    ∑ Q ∈ X, (F.filter (Q ⊆ ·)).card = ∑ S ∈ F, (X.filter (· ⊆ S)).card := by
  simp only [card_filter]
  rw [sum_comm]

private theorem all_faces (S : Rows) :
    (quads.filter (· ⊆ S)).card = S.card.choose 4 := by
  have eq : quads.filter (· ⊆ S) = S.powersetCard 4 := by
    ext Q
    simp [mem_powersetCard, and_comm]
  rw [eq, card_powersetCard]

variable {F : Family}

/-- Use any subfamily of the 70 quartets to count the occupied and unused slots. -/
private theorem balance (hf : Capped F) {X : Family} (hx : X ⊆ quads) :
    (∑ Q ∈ X, slack F Q) + (∑ S ∈ F, (X.filter (· ⊆ S)).card) = X.card * 3 := by
  rw [← incidences, ← sum_add_distrib, ← smul_eq_mul, ← sum_const]
  exact sum_congr rfl fun Q hq => Nat.sub_add_cancel (hf Q (hx hq))

/-- Extra quartet incidences beyond 1 + 4(d - 4) for a column of size d ≥ 4. -/
private def cost (d : ℕ) := d.choose 4 + 15 - 4 * d

private theorem budget (hf : Capped F) (hn : F.card = 74) (hw : ∑ S ∈ F, S.card = 328)
    (hm : ∀ S ∈ F, 4 ≤ S.card) :
    (∑ Q ∈ quads, slack F Q) + (∑ S ∈ F, cost S.card) = 8 := by
  have full := balance hf (X := quads) Subset.rfl
  simp only [quads_card, all_faces] at full
  have column (d : ℕ) (lo : 4 ≤ d) (hi : d ≤ 8) :
      4 * d + cost d = d.choose 4 + 15 := by
    interval_cases d <;> decide
  have eq : ∑ S ∈ F, (4 * S.card + cost S.card) = ∑ S ∈ F, (S.card.choose 4 + 15) :=
    sum_congr rfl fun S hs => column _ (hm S hs) (by simpa using card_le_univ S)
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, hn, hw] at eq
  linarith only [eq, full]

/-- Group an arbitrary sum once the budget has excluded larger columns. -/
private theorem sum_layers (hs : ∀ S ∈ F, S.card = 4 ∨ S.card = 5 ∨ S.card = 6)
    (f : Rows → ℕ) :
    ∑ S ∈ F, f S = (∑ S ∈ layer F 4, f S) + (∑ S ∈ layer F 5, f S) +
      ∑ S ∈ layer F 6, f S := by
  simp only [layer, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro S hS
  rcases hs S hS with h | h | h <;> simp [h]

private theorem by_size (hs : ∀ S ∈ F, S.card = 4 ∨ S.card = 5 ∨ S.card = 6)
    (f : ℕ → ℕ) :
    ∑ S ∈ F, f S.card = (layer F 4).card * f 4 + (layer F 5).card * f 5 +
      (layer F 6).card * f 6 := by
  have each (k : ℕ) : ∑ S ∈ layer F k, f S.card = (layer F k).card * f k := by
    rw [← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun S hS => congrArg f (mem_filter.mp hS).2
  rw [sum_layers hs, each, each, each]

/-- No four-support contributes over an absent quartet. The six, if present,
can contribute at most fifteen times. -/
private theorem missing_bound (hf : Capped F)
    (hs : ∀ S ∈ F, S.card = 4 ∨ S.card = 5 ∨ S.card = 6) :
    (quads \ F).card * 3 ≤ (∑ Q ∈ quads, slack F Q) +
      (∑ S ∈ layer F 5, (faces F S).card) + (layer F 6).card * 15 := by
  have four : ∑ S ∈ layer F 4, (faces F S).card = 0 := by
    apply sum_eq_zero
    intro S hS
    obtain ⟨mem, size⟩ := mem_filter.mp hS
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro Q hq sub
    obtain ⟨quad, absent⟩ := mem_sdiff.mp hq
    have eq := eq_of_subset_of_card_le sub (size.trans (mem_powersetCard.mp quad).2.symm).le
    exact absent (eq.symm ▸ mem)
  have six : ∑ S ∈ layer F 6, (faces F S).card ≤ (layer F 6).card * 15 := by
    rw [← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro S hS
    have sub : faces F S ⊆ quads.filter (· ⊆ S) :=
      filter_subset_filter _ sdiff_subset
    apply (card_le_card sub).trans
    rw [all_faces, (mem_filter.mp hS).2]
    decide
  have le : (∑ Q ∈ quads \ F, slack F Q) ≤ ∑ Q ∈ quads, slack F Q :=
    sum_le_sum_of_subset sdiff_subset
  have h : (∑ Q ∈ quads \ F, slack F Q) + (∑ S ∈ F, (faces F S).card) =
      (quads \ F).card * 3 := balance hf sdiff_subset
  rw [sum_layers hs, four] at h
  omega

/-- Every predecessor has one of two profiles. Keep the face counts
separate since the allowance for a six affects both slack and incidences. -/
theorem profile (hf : Capped F) (hn : F.card = 74) (hw : ∑ S ∈ F, S.card = 328)
    (hm : ∀ S ∈ F, 4 ≤ S.card) :
    (∀ S ∈ F, S.card = 4 ∨ S.card = 5 ∨ S.card = 6) ∧
    (((layer F 4).card = 42 ∧ (layer F 5).card = 32 ∧ (layer F 6).card = 0 ∧
        76 ≤ ∑ S ∈ layer F 5, (faces F S).card) ∨
     ((layer F 4).card = 43 ∧ (layer F 5).card = 30 ∧ (layer F 6).card = 1 ∧
        64 ≤ ∑ S ∈ layer F 5, (faces F S).card)) := by
  have b := budget hf hn hw hm
  have hs : ∀ S ∈ F, S.card = 4 ∨ S.card = 5 ∨ S.card = 6 := by
    intro S hS
    have le := single_le_sum (f := fun T => cost T.card) (fun _ _ => Nat.zero_le _) hS
    have check (d : ℕ) (lo : 4 ≤ d) (hi : d ≤ 8) :
        cost d ≤ 8 → d = 4 ∨ d = 5 ∨ d = 6 := by
      interval_cases d <;> decide
    exact check _ (hm S hS) (by simpa using card_le_univ S) (by omega)
  have count := by_size hs (fun _ => 1)
  simp only [sum_const, smul_eq_mul, mul_one, hn] at count
  rw [by_size hs (fun d => d)] at hw
  rw [by_size hs cost, show cost 4 = 0 by decide, show cost 5 = 0 by decide,
    show cost 6 = 6 by decide] at b
  have inter : quads ∩ F = layer F 4 := by
    ext Q
    simp [layer, mem_powersetCard, and_comm]
  have miss := card_sdiff_add_card_inter quads F
  rw [inter, quads_card] at miss
  have inc := missing_bound hf hs
  exact ⟨hs, by omega⟩

/-! ## Counting the exchanges -/

/-- A support to remove and an unordered pair of supports to add. -/
abbrev Move := (_ : Rows) × Family

def moves (F : Family) : Finset Move :=
  (layer F 5).sigma (α := fun _ => Family) fun S => (faces F S).powersetCard 2

def exchange (F : Family) (m : Move) : Family := F.erase m.1 ∪ m.2

def outputs (F : Family) : Finset Family := (moves F).image (exchange F)

variable {m : Move}

theorem mem_moves :
    m ∈ moves F ↔ m.1 ∈ F ∧ m.1.card = 5 ∧ m.2 ⊆ faces F m.1 ∧ m.2.card = 2 := by
  simp only [moves, mem_sigma, layer, mem_filter, mem_powersetCard, and_assoc]

/-- With the two proposed faces specified, the cardinality condition
requires them to differ, even if both tests for absence pass. -/
theorem pair_mem_moves (F : Family) (S A B : Rows) :
    (⟨S, {A, B}⟩ : Move) ∈ moves F ↔
      S ∈ F ∧ S.card = 5 ∧ A ∈ faces F S ∧ B ∈ faces F S ∧ A ≠ B := by
  rw [mem_moves]
  simp only [insert_subset_iff, singleton_subset_iff, card_pair_eq_two_iff, and_assoc]

theorem repeated_face (F : Family) (S A : Rows) :
    (⟨S, {A, A}⟩ : Move) ∉ moves F := by
  intro h
  exact ((pair_mem_moves F S A A).mp h).2.2.2.2 rfl

private theorem face_spec (h : m ∈ moves F) {Q : Rows} (hq : Q ∈ m.2) :
    Q.card = 4 ∧ Q ∉ F ∧ Q ⊆ m.1 := by
  obtain ⟨miss, sub⟩ := mem_filter.mp ((mem_moves.mp h).2.2.1 hq)
  obtain ⟨quad, absent⟩ := mem_sdiff.mp miss
  exact ⟨(mem_powersetCard.mp quad).2, absent, sub⟩

/-- Taking differences with the predecessor recovers both parts of the move. -/
theorem recover (h : m ∈ moves F) :
    F \ exchange F m = {m.1} ∧ exchange F m \ F = m.2 := by
  have old := (mem_moves.mp h).1
  constructor
  · ext S
    simp only [exchange, mem_sdiff, mem_union, mem_erase, mem_singleton]
    constructor
    · rintro ⟨mem, out⟩
      exact Classical.byContradiction fun ne => out (.inl ⟨ne, mem⟩)
    · rintro rfl
      exact ⟨old, fun h' => h'.elim (fun he => he.1 rfl)
        (fun hp => (face_spec h hp).2.1 old)⟩
  · ext S
    simp only [exchange, mem_sdiff, mem_union, mem_erase]
    exact ⟨fun ⟨hx, no⟩ => hx.resolve_left (fun he => no he.2),
      fun hp => ⟨.inr hp, (face_spec h hp).2.1⟩⟩

theorem exchange_injective : Set.InjOn (exchange F) (moves F) := by
  rintro ⟨S, P⟩ hp ⟨T, R⟩ hr eq
  obtain ⟨lost, added⟩ := recover hp
  rw [eq, (recover hr).1, singleton_inj] at lost
  rw [eq, (recover hr).2] at added
  exact congrArg₂ (fun X Y => (⟨X, Y⟩ : Move)) lost.symm added.symm

theorem outputs_card (F : Family) :
    (outputs F).card = ∑ S ∈ layer F 5, (faces F S).card.choose 2 := by
  rw [outputs, card_image_iff.mpr exchange_injective, moves, card_sigma]
  simp only [card_powersetCard]

private theorem pairs_bound (F : Family) :
    2 * (∑ S ∈ layer F 5, (faces F S).card) ≤ (outputs F).card + (layer F 5).card * 3 := by
  have c : ∑ _S ∈ layer F 5, (3 : ℕ) = (layer F 5).card * 3 := by rw [sum_const, smul_eq_mul]
  rw [outputs_card, ← c, ← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro S hS
  have le : (faces F S).card ≤ (quads.filter (· ⊆ S)).card :=
    card_le_card (filter_subset_filter _ sdiff_subset)
  rw [all_faces, (mem_filter.mp hS).2, show Nat.choose 5 4 = 5 by decide] at le
  have check (t : ℕ) (ht : t ≤ 5) : 2 * t ≤ t.choose 2 + 3 := by
    interval_cases t <;> decide
  exact check _ le

/-- The two branches give at least 56 and 38 distinct families respectively. -/
theorem many (hf : Capped F) (hn : F.card = 74) (hw : ∑ S ∈ F, S.card = 328)
    (hm : ∀ S ∈ F, 4 ≤ S.card) :
    38 ≤ (outputs F).card ∧ ((layer F 6).card = 0 → 56 ≤ (outputs F).card) := by
  have le := pairs_bound F
  rcases (profile hf hn hw hm).2 with h | h <;> omega

/-! ## Feasibility and transfer to matrices -/

/-- A quartet can only be covered by an added support equal to itself.
In that case it was covered by the removed five. -/
theorem capped_exchange (hf : Capped F) (h : m ∈ moves F) : Capped (exchange F m) := by
  intro Q hq
  have old := hf Q hq
  have eq (T : Rows) (ht : T ∈ m.2) (sub : Q ⊆ T) : T = Q :=
    (eq_of_subset_of_card_le sub
      ((face_spec h ht).1.trans (mem_powersetCard.mp hq).2.symm).le).symm
  rw [exchange, filter_union, filter_erase]
  apply (card_union_le _ _).trans
  by_cases added : Q ∈ m.2
  · have sub : m.2.filter (Q ⊆ ·) ⊆ {Q} := by
      intro T ht
      obtain ⟨mem, sup⟩ := mem_filter.mp ht
      exact mem_singleton.mpr (eq T mem sup)
    have erased : m.1 ∈ F.filter (Q ⊆ ·) :=
      mem_filter.mpr ⟨(mem_moves.mp h).1, (face_spec h added).2.2⟩
    have le := card_le_card sub
    rw [card_singleton] at le
    exact (Nat.add_le_add_left le _).trans ((card_erase_add_one erased).trans_le old)
  · have empty : m.2.filter (Q ⊆ ·) = ∅ :=
      filter_eq_empty_iff.mpr fun T ht sub => added (eq T ht sub ▸ ht)
    rw [empty, card_empty, add_zero]
    exact (card_le_card (erase_subset _ _)).trans old

/-- The pair contributes two fresh columns of total weight eight.
At least one of these witnesses equality in the minimum size bound. -/
theorem output_spec (hf : Capped F) (hn : F.card = 74) (hw : ∑ S ∈ F, S.card = 328)
    (hm : ∀ S ∈ F, 4 ≤ S.card) {G : Family} (hg : G ∈ outputs F) :
    Capped G ∧ G.card = 75 ∧ (∑ S ∈ G, S.card) = 331 ∧
      (∀ S ∈ G, 4 ≤ S.card) ∧ ∃ S ∈ G, S.card = 4 := by
  obtain ⟨m, h, rfl⟩ := mem_image.mp hg
  obtain ⟨old, size, _, pair⟩ := mem_moves.mp h
  have disj : Disjoint (F.erase m.1) m.2 :=
    disjoint_left.mpr fun _ he hp => (face_spec h hp).2.1 (mem_erase.mp he).2
  refine ⟨capped_exchange hf h, ?_, ?_, ?_, ?_⟩
  · rw [exchange, card_union_of_disjoint disj, card_erase_of_mem old, hn, pair]
  · have add : ∑ S ∈ m.2, S.card = 8 := by
      rw [sum_congr rfl (fun S hs => (face_spec h hs).1), sum_const, smul_eq_mul, pair]
    rw [← add_sum_erase F card old, size] at hw
    rw [exchange, sum_union disj, add]
    omega
  · intro S hS
    rcases mem_union.mp hS with he | hp
    · exact hm S (mem_erase.mp he).2
    · exact (face_spec h hp).1.ge
  · obtain ⟨Q, hq⟩ := card_pos.mp (show 0 < m.2.card by omega)
    exact ⟨Q, mem_union_right _ hq, (face_spec h hq).1⟩

private theorem image_weight {n : ℕ} (M : BMat 8 n) (hi : Function.Injective (col M)) :
    ∑ S ∈ univ.image (col M), S.card = ones M := by
  rw [sum_image hi.injOn, ones_eq_sum]
  rfl

/-- Index the supports by the column labels, preserving the entire family. -/
private theorem realize {G : Family} (hn : G.card = 75) :
    ∃ N : BMat 8 75, Function.Injective (col N) ∧ univ.image (col N) = G := by
  let e : Fin 75 ≃ ↥G := (finCongr hn.symm).trans G.equivFin.symm
  let N : BMat 8 75 := fun i j => decide (i ∈ (e j).val)
  have cols : col N = fun j => (e j).val := by
    funext j
    ext i
    simp [col, N]
  have hi : Function.Injective (col N) := by
    rw [cols]
    exact Subtype.val_injective.comp e.injective
  refine ⟨N, hi, eq_of_subset_of_card_le ?_ ?_⟩
  · rw [cols]
    intro S hS
    obtain ⟨j, _, rfl⟩ := mem_image.mp hS
    exact (e j).property
  · rw [card_image_of_injective _ hi, hn]
    simp

private theorem matrix_outputs (hf : Capped F) (hn : F.card = 74)
    (hw : ∑ S ∈ F, S.card = 328) (hm : ∀ S ∈ F, 4 ≤ S.card) :
    ∀ G ∈ outputs F, ∃ N : BMat 8 75, univ.image (col N) = G ∧ K44Free N ∧
      Function.Injective (col N) ∧ ones N = 331 ∧
      (∀ j, 4 ≤ colSize N j) ∧ ∃ j, colSize N j = 4 := by
  intro G hg
  obtain ⟨cg, ng, wg, mg, eq⟩ := output_spec hf hn hw hm hg
  obtain ⟨N, inj, rfl⟩ := realize ng
  refine ⟨N, rfl, (capped_image N inj).mp cg, inj, (image_weight N inj).symm.trans wg,
    fun j => mg _ (mem_image_of_mem _ (mem_univ j)), ?_⟩
  obtain ⟨S, hS, cS⟩ := eq
  obtain ⟨j, _, rfl⟩ := mem_image.mp hS
  exact ⟨j, cS⟩

/-- For every simple free predecessor of the specified width, weight and
minimum size, at least 38 different exchanged support families occur.
Each is realized by a simple free matrix of width 75 and weight 331
with minimum column size exactly four. No optimality assumption is needed. -/
theorem face_exchanges_74 (M : BMat 8 74) (hf : K44Free M)
    (hi : Function.Injective (col M)) (hw : ones M = 328) (hm : ∀ j, 4 ≤ colSize M j) :
    let F := univ.image (col M)
    38 ≤ (outputs F).card ∧
      ∀ G ∈ outputs F, ∃ N : BMat 8 75, univ.image (col N) = G ∧ K44Free N ∧
        Function.Injective (col N) ∧ ones N = 331 ∧
        (∀ j, 4 ≤ colSize N j) ∧ ∃ j, colSize N j = 4 := by
  intro F
  have cap : Capped F := (capped_image M hi).mpr hf
  have size : F.card = 74 := by
    rw [card_image_of_injective _ hi]
    simp
  have weight : ∑ S ∈ F, S.card = 328 := (image_weight M hi).trans hw
  have lower : ∀ S ∈ F, 4 ≤ S.card := by
    intro S hS
    obtain ⟨j, _, rfl⟩ := mem_image.mp hS
    exact hm j
  exact ⟨(many cap size weight lower).1, matrix_outputs cap size weight lower⟩

end AutoMath.ZarankiewiczK44Eight.FaceExchanges
