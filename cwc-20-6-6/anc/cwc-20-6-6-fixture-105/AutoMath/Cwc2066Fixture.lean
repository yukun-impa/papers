import AutoMath.Cwc2066SectionBound
import AutoMath.Cwc2066RadiusEight

/-!
# A concrete overlap bound for the v1 fixture

First derive the cover property of any 112-block zero-sum packing on
the sixteen points. Then use the fixture masks in their printed order.
-/

namespace AutoMath.Cwc2066Fixture

open Finset AutoMath.Cwc2066SixLines AutoMath.Cwc2066HeadBlockers
  AutoMath.Cwc2066SectionBound
open AutoMath.Cwc2066TailPairs (card_heads)
open AutoMath.Cwc2066RadiusEight (Word fixtureRows)

variable {H : Finset Line} {T : Line}

def incident (H : Finset Line) (T : Line) := H.filter fun B => T ⊆ B

def extensions (H : Finset Line) (T : Line) :=
  (incident H T).biUnion fun B => B \ T

/-- The remainders beyond a common triple are disjoint triples. -/
lemma card_extensions (hp : Packing H) (ht : T.card = 3) :
    (extensions H T).card = (incident H T).card * 3 := by
  have disj : (incident H T : Set Line).PairwiseDisjoint (fun B => B \ T) := by
    intro B hb D hd ne
    obtain ⟨hbH, htb⟩ := mem_filter.mp (show B ∈ incident H T from hb)
    obtain ⟨hdH, htd⟩ := mem_filter.mp (show D ∈ incident H T from hd)
    have eq := eq_of_subset_of_card_le (subset_inter htb htd)
      ((hp.meet B hbH D hdH ne).trans_eq ht.symm)
    refine disjoint_left.mpr fun x hx hy => (mem_sdiff.mp hx).2 ?_
    rw [eq]
    exact mem_inter.mpr ⟨(mem_sdiff.mp hx).1, (mem_sdiff.mp hy).1⟩
  rw [extensions, card_biUnion disj]
  apply sum_const_nat
  intro B hb
  obtain ⟨hbH, htb⟩ := mem_filter.mp hb
  rw [card_sdiff_of_subset htb, hp.size B hbH, ht]

lemma extensions_sub (H : Finset Line) (T : Line) : extensions H T ⊆ univ \ T := by
  intro x hx
  obtain ⟨B, _, hb⟩ := mem_biUnion.mp hx
  exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hb).2⟩

lemma triple_cap (hp : Packing H) (ht : T.card = 3) : (incident H T).card ≤ 4 := by
  have c := card_le_card (extensions_sub H T)
  rw [card_extensions hp ht, card_sdiff_of_subset (subset_univ T), card_heads, ht] at c
  omega

/-- All 560 triples attain the cap since 112 · 20 = 560 · 4. -/
theorem four_through (hp : Packing H) (size : H.card = 112) (ht : T.card = 3) :
    (incident H T).card = 4 := by
  let triples := (univ : Line).powersetCard 3
  have bound (U : Line) (hu : U ∈ triples) : (incident H U).card ≤ 4 :=
    triple_cap hp (mem_powersetCard.mp hu).2
  have count (B : Line) (hb : B ∈ H) : (triples.filter fun U => U ⊆ B).card = 20 := by
    have eq : (triples.filter fun U => U ⊆ B) = B.powersetCard 3 := by
      ext U
      simp [triples, and_comm]
    rw [eq, card_powersetCard, hp.size B hb]
    decide
  have total : (∑ U ∈ triples, (incident H U).card) = ∑ _U ∈ triples, 4 := by
    calc
      _ = ∑ B ∈ H, (triples.filter fun U => U ⊆ B).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
          (s := triples) (t := H) (fun U B => U ⊆ B)
      _ = _ := by
        unfold triples
        rw [sum_const_nat count, size, sum_const, card_powersetCard, card_heads]
        decide
  exact (sum_eq_sum_iff_of_le bound).mp total T
    (mem_powersetCard.mpr ⟨subset_univ _, ht⟩)

/-- If a triple contained its sum, the remaining two points would coincide. -/
lemma sum_outside (ht : T.card = 3) : (∑ x ∈ T, x) ∉ T := by
  suffices ∀ a ∈ T, a ≠ ∑ x ∈ T, x from fun h => this _ h rfl
  intro a ha eq
  obtain ⟨b, c, ne, he⟩ := card_eq_two.mp (show (T.erase a).card = 2 by
    rw [card_erase_of_mem ha, ht])
  rw [← add_sum_erase T (fun x => x) ha, he, sum_pair ne, eq_comm,
    add_eq_left, CharTwo.add_eq_zero] at eq
  exact ne eq

/-- The triple and its residual triple have the same sum. It occurs
in neither, and the 12 extension points leave no other omission. -/
theorem extensions_eq (hp : Packing H) (size : H.card = 112)
    (hz : ∀ B ∈ H, (∑ x ∈ B, x) = 0) (ht : T.card = 3) :
    extensions H T = (univ \ T).erase (∑ x ∈ T, x) := by
  apply eq_of_subset_of_card_le
  · refine subset_erase.mpr ⟨extensions_sub H T, ?_⟩
    intro hx
    obtain ⟨B, hb, hit⟩ := mem_biUnion.mp hx
    obtain ⟨hbH, htb⟩ := mem_filter.mp hb
    have eq := hz B hbH
    rw [← sum_sdiff htb, CharTwo.add_eq_zero] at eq
    rw [← eq] at hit
    exact sum_outside (T := B \ T) (by rw [card_sdiff_of_subset htb, hp.size B hbH, ht]) hit
  · rw [card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ _, sum_outside ht⟩),
      card_sdiff_of_subset (subset_univ T), card_heads, ht, card_extensions hp ht,
      four_through hp size ht]

theorem section_of_zero (hp : Packing H) (size : H.card = 112)
    (hz : ∀ B ∈ H, (∑ x ∈ B, x) = 0) : Section H := by
  refine ⟨hp, hz, ?_⟩
  intro U hu hne
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < U.card by omega)
  have ht : (U.erase x).card = 3 := by rw [card_erase_of_mem hx, hu]
  have he : x ∈ extensions H (U.erase x) := by
    rw [extensions_eq hp size hz ht]
    rw [← add_sum_erase U (fun x => x) hx, Ne, CharTwo.add_eq_zero] at hne
    exact mem_erase.mpr ⟨hne, mem_sdiff.mpr ⟨mem_univ _, notMem_erase _ _⟩⟩
  obtain ⟨B, hb, hit⟩ := mem_biUnion.mp he
  obtain ⟨hbH, sub⟩ := mem_filter.mp hb
  exact ⟨B, hbH, (insert_erase hx) ▸ insert_subset (mem_sdiff.mp hit).1 sub⟩

/-! ## From the printed masks to the labelled heads -/

/-- The high four bits are the first four printed positions. -/
def rows : Finset Word := (fixtureRows.filter fun w => w.val < 2^16).toFinset

def printed (w : Word) : Finset (Fin 20) := univ.filter fun i => w.val.testBit (19 - i.val)

def emptyFixture : Finset (Finset (Fin 20)) := rows.image printed

def head (m : ℕ) : Finset (Fin 16) := univ.filter fun i => m.testBit (15 - i.val)

def numbers : Fin 16 → ℕ := ![0, 6, 9, 5, 15, 11, 7, 12, 14, 13, 10, 3, 1, 2, 4, 8]

def bits (n : ℕ) : Point := fun k => if n.testBit k.val then 1 else 0

def label (i : Fin 16) : Point := bits (numbers i)

theorem label_bijective : Function.Bijective label := by
  apply (Fintype.bijective_iff_injective_and_card label).mpr
  refine ⟨?_, by rw [Fintype.card_fin, ← card_univ, card_heads]⟩
  exact show ∀ i j, label i = label j → i = j by decide +kernel

def labels : Fin 16 ↪ Point := ⟨label, label_bijective.injective⟩

def block (w : Word) := (head w.val).map labels

def fixtureHeads := rows.image block

theorem rows_card : rows.card = 112 := by decide +kernel

-- Counting exceptions avoids a deeply nested decidability proof for 112 rows.
private lemma checked {p : Word → Prop} [DecidablePred p]
    (ok : (rows.filter fun w => ¬ p w).card = 0) : ∀ w ∈ rows, p w :=
  fun w hw => not_not.mp (card_filter_eq_zero_iff.mp ok w hw)

theorem round_trip : ∀ w ∈ rows, (∑ i ∈ head w.val, 2^(15 - i.val)) = w.val := by
  apply checked
  decide +kernel

theorem fixture_size : fixtureHeads.card = 112 := by
  rw [fixtureHeads, ← rows_card]
  apply card_image_iff.mpr
  intro u hu v hv e
  have eq := map_injective labels e
  apply Fin.ext
  exact (round_trip u hu).symm.trans ((congrArg (fun s : Finset (Fin 16) =>
    ∑ i ∈ s, 2^(15 - i.val)) eq).trans (round_trip v hv))

theorem head_sizes : ∀ w ∈ rows, (head w.val).card = 6 := by
  apply checked
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem mask_meet : ∀ u ∈ rows, ∀ v ∈ rows, u ≠ v → (head (u.val &&& v.val)).card ≤ 3 := by
  have ok : ∀ u ∈ rows, (rows.filter fun v =>
      ¬ (u ≠ v → (head (u.val &&& v.val)).card ≤ 3)).card = 0 := by
    apply checked
    decide +kernel
  exact fun u hu => checked (ok u hu)

theorem fixture_packing : Packing fixtureHeads := by
  constructor
  · intro B hb
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hb
    rw [block, card_map, head_sizes w hw]
  · intro B hb D hd ne
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hb
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hd
    have eq : head u.val ∩ head v.val = head (u.val &&& v.val) := by
      ext i
      simp [head, Nat.testBit_and]
    rw [block, block, ← map_inter, card_map, eq]
    exact mask_meet u hu v hv (mt (congrArg block) ne)

theorem head_sums : ∀ w ∈ rows, (∑ i ∈ head w.val, label i) = 0 := by
  apply checked
  decide +kernel

theorem fixture_zero : ∀ B ∈ fixtureHeads, (∑ x ∈ B, x) = 0 := by
  intro B hb
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hb
  rw [block, sum_map]
  exact head_sums w hw

theorem fixture_section : Section fixtureHeads :=
  section_of_zero fixture_packing fixture_size fixture_zero

/-- A transposition of labels 0 and 1 breaks exactly half of the sums. -/
theorem swap_control :
    (rows.filter fun w => (∑ i ∈ head w.val, bits (if numbers i < 2 then 1 - numbers i
      else numbers i)) ≠ 0).card = 56 := by decide +kernel

/-! ## Transport arbitrary packings of printed positions -/

def position (i : Fin 20) : Point ⊕ Fin 4 :=
  if h : i.val < 4 then .inr ⟨i.val, h⟩ else .inl (label ⟨i.val - 4, by omega⟩)

theorem position_bijective : Function.Bijective position := by
  apply (Fintype.bijective_iff_injective_and_card position).mpr
  refine ⟨?_, ?_⟩
  · exact show ∀ i j, position i = position j → i = j by decide +kernel
  · rw [Fintype.card_sum, ← card_univ (α := Point), card_heads, Fintype.card_fin,
      Fintype.card_fin]

def positions : Fin 20 ↪ Point ⊕ Fin 4 := ⟨position, position_bijective.injective⟩

def relabel (C : Finset (Finset (Fin 20))) := C.image (Finset.map positions)

theorem printed_block : ∀ w ∈ rows, (printed w).map positions =
    (block w).map (.inl : Point ↪ Point ⊕ Fin 4) := by
  apply checked
  decide +kernel

theorem relabel_fixture : relabel emptyFixture = fixtureHeads.image (Finset.map .inl) := by
  rw [relabel, emptyFixture, fixtureHeads, image_image, image_image]
  exact image_congr printed_block

theorem emptyFixture_card : emptyFixture.card = 112 := by
  rw [← card_image_of_injective emptyFixture (map_injective positions)]
  change (relabel emptyFixture).card = 112
  rw [relabel_fixture, card_image_of_injective _ (map_injective _), fixture_size]

variable {C : Finset (Finset (Fin 20))}

lemma relabel_packing (hc : Packing C) : AutoMath.Cwc2066TailPairs.Packing (relabel C) := by
  constructor
  · intro B hb
    obtain ⟨U, hu, rfl⟩ := mem_image.mp hb
    rw [card_map, hc.size _ hu]
  · intro B hb D hd ne
    obtain ⟨U, hu, rfl⟩ := mem_image.mp hb
    obtain ⟨V, hv, rfl⟩ := mem_image.mp hd
    rw [← map_inter, card_map]
    exact hc.meet _ hu _ hv (mt (congrArg (Finset.map positions)) ne)

lemma overlap (C : Finset (Finset (Fin 20))) :
    (C ∩ emptyFixture).card =
      (fixtureHeads.filter fun B => B.map .inl ∈ relabel C).card := by
  have eq : (fixtureHeads.filter fun B => B.map .inl ∈ relabel C).image
      (Finset.map .inl) = relabel (C ∩ emptyFixture) := by
    have hi : relabel (emptyFixture ∩ C) = relabel emptyFixture ∩ relabel C :=
      image_inter _ _ (map_injective positions)
    rw [inter_comm, hi, relabel_fixture, ← filter_mem_eq_inter, filter_image]
  rw [← card_image_of_injective _ (map_injective positions)]
  exact (congrArg card eq.symm).trans (card_image_of_injective _ (map_injective _))

/-- On the twenty printed positions, any 105 of the 112 empty-tail
fixture words suffice. Every other six-set is free subject to packing. -/
theorem fixture_bound (hc : Packing C) (keep : 105 ≤ (C ∩ emptyFixture).card) :
    C.card ≤ 232 := by
  rw [overlap] at keep
  have hd := (retained_iff (relabel C) fixture_size).mp keep
  have bound := section_bound (relabel_packing hc) fixture_section fixture_size hd
  rwa [relabel, card_image_of_injective _ (map_injective positions)] at bound

end AutoMath.Cwc2066Fixture
