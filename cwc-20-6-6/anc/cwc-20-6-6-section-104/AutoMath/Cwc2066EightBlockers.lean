import AutoMath.Cwc2066HeadBlockers
import AutoMath.Cwc2066Exceptional

/-!
# Three exceptional heads need at least eight section blocks

Coverage controls which point of a five-set can be absent from the
list of omissions. The zero sums of two shared blocks force these
points to differ. In the only possible seven-block pattern all three
would have to fit in a common intersection of size at most two.
-/

namespace AutoMath

theorem Cwc2066HeadBlockers.Packing.toExceptionalPacking
    {α : Type*} [DecidableEq α] {H : Finset (Finset α)}
    (h : Cwc2066HeadBlockers.Packing H) : Cwc2066Exceptional.Packing H :=
  ⟨h.size, h.meet⟩

namespace Cwc2066EightBlockers

open Finset Cwc2066SixLines Cwc2066Exceptional
open Cwc2066HeadBlockers (Section)

variable {H : Finset Line} {X Y Z B C : Line}

def tag (X : Line) : Point := ∑ x ∈ X, x

lemma erase_zero_iff {p : Point} (hp : p ∈ X) :
    (∑ x ∈ X.erase p, x) = 0 ↔ p = tag X := by
  rw [tag, ← add_sum_erase X (fun x => x) hp, left_eq_add]

private def omissions (H : Finset Line) (X : Line) :=
  (blockers H X).biUnion fun B => X \ B

/-- Deleting any point except the sum gives a covered four-set. Its
covering block cannot also contain the omitted point. -/
private lemma omissions_cover (h : Section H) (hx : X.card = 5)
    (out : ∀ B ∈ H, ¬ X ⊆ B) : X.erase (tag X) ⊆ omissions H X := by
  intro p hp
  obtain ⟨hne, hpx⟩ := mem_erase.mp hp
  have size : (X.erase p).card = 4 := by rw [card_erase_of_mem hpx, hx]
  obtain ⟨B, hb, sub⟩ := h.cover _ size (mt (erase_zero_iff hpx).mp hne)
  have missing : p ∉ B := by
    intro hpb
    apply out B hb
    rw [← insert_erase hpx]
    exact insert_subset hpb sub
  have trace : X ∩ B = X.erase p := by
    apply Subset.antisymm _ (subset_inter (erase_subset _ _) sub)
    exact subset_erase.mpr ⟨inter_subset_left, fun hp => missing (mem_inter.mp hp).2⟩
  exact mem_biUnion.mpr ⟨B, mem_filter.mpr ⟨hb, by rw [trace, size]⟩, mem_sdiff.mpr ⟨hpx, missing⟩⟩

private lemma omissions_le (H : Finset Line) (hx : X.card = 5) :
    (omissions H X).card ≤ (blockers H X).card := by
  have one (B : Line) (hb : B ∈ blockers H X) : (X \ B).card ≤ 1 := by
    have := card_sdiff_add_card_inter X B
    rw [hx, (mem_filter.mp hb).2] at this
    omega
  simpa only [omissions, mul_one] using
    card_biUnion_le_card_mul (blockers H X) (fun B => X \ B) 1 one

/-- A five-set outside the blocks automatically meets the numerical
hypothesis of the abstract exceptional pattern. -/
theorem four_blockers (h : Section H) (hx : X.card = 5)
    (out : ∀ B ∈ H, ¬ X ⊆ B) : 4 ≤ (blockers H X).card := by
  have bound := (card_le_card (omissions_cover h hx out)).trans (omissions_le H hx)
  by_cases ht : tag X ∈ X
  · rwa [card_erase_of_mem ht, hx] at bound
  · rw [erase_eq_of_notMem ht, hx] at bound
    omega

/-- With only four blockers the tag is the unique point of X that no
blocker omits. -/
theorem tag_of_four (h : Section H) (hx : X.card = 5)
    (out : ∀ B ∈ H, ¬ X ⊆ B) (four : (blockers H X).card = 4) :
    tag X ∈ X ∧ ∀ B ∈ blockers H X, tag X ∈ B := by
  have sub := omissions_cover h hx out
  have cap := (omissions_le H hx).trans_eq four
  have ht : tag X ∈ X := by
    by_contra hn
    have := (card_le_card sub).trans cap
    rw [erase_eq_of_notMem hn, hx] at this
    contradiction
  have eq := eq_of_subset_of_card_le sub (by rw [card_erase_of_mem ht, hx]; exact cap)
  refine ⟨ht, fun B hb => ?_⟩
  by_contra hm
  have mem : tag X ∈ omissions H X := mem_biUnion.mpr ⟨B, hb, mem_sdiff.mpr ⟨ht, hm⟩⟩
  rw [← eq] at mem
  exact notMem_erase _ _ mem

private lemma shared_geometry (h : Packing H) (hx : X.card = 5) (hy : Y.card = 5)
    (hxy : (X ∩ Y).card ≤ 3)
    (hb : B ∈ blockers H X ∩ blockers H Y) (hc : C ∈ blockers H X ∩ blockers H Y)
    (hne : B ≠ C) : B ∩ C = X ∩ Y ∧ X ∪ Y ⊆ B ∪ C := by
  obtain ⟨hbx, hby⟩ := mem_inter.mp hb
  obtain ⟨hcx, hcy⟩ := mem_inter.mp hc
  obtain ⟨ux, sx, three⟩ := blocker_pair h hx hbx hcx hne
  obtain ⟨uy, sy, _⟩ := blocker_pair h hy hby hcy hne
  exact ⟨eq_of_subset_of_card_le (subset_inter sx sy) (hxy.trans_eq three.symm),
    union_subset ux uy⟩

/-- The common intersection cancels in the two union sums. The two
points left over in the larger union have nonzero sum. -/
private lemma distinct_tags (h : Section H) (hx : X.card = 5) (hy : Y.card = 5)
    (hb : B ∈ H) (hc : C ∈ H) (meet : B ∩ C = X ∩ Y) (sub : X ∪ Y ⊆ B ∪ C) :
    tag X ≠ tag Y := by
  have size : ((B ∪ C) \ (X ∪ Y)).card = 2 := by
    have u := card_union_add_card_inter B C
    rw [meet, h.size B hb, h.size C hc] at u
    have v := card_union_add_card_inter X Y
    rw [card_sdiff_of_subset sub]
    omega
  obtain ⟨p, q, hpq, pair⟩ := card_eq_two.mp size
  have total : (∑ x ∈ B ∪ C, x) + (∑ x ∈ B ∩ C, x) =
      (∑ x ∈ B, x) + (∑ x ∈ C, x) := sum_union_inter
  rw [h.zero B hb, h.zero C hc, add_zero, ← sum_sdiff sub, add_assoc, meet,
    sum_union_inter, CharTwo.add_eq_zero, pair, sum_pair hpq] at total
  change p + q = tag X + tag Y at total
  intro same
  rw [same, CharTwo.add_self_eq_zero, CharTwo.add_eq_zero] at total
  exact hpq total

/-- Both tags belong to the shared triple, and they are distinct. -/
theorem shared_tags (h : Section H) (hx : Exceptional H X) (hy : Exceptional H Y)
    (hxy : (X ∩ Y).card ≤ 3) (fx : (blockers H X).card = 4)
    (fy : (blockers H Y).card = 4) (xy : (blockers H X ∩ blockers H Y).card = 2) :
    tag X ∈ X ∩ Y ∧ tag Y ∈ X ∩ Y ∧ tag X ≠ tag Y := by
  obtain ⟨B, hb, C, hc, hne⟩ := one_lt_card.mp xy.ge
  obtain ⟨meet, sub⟩ := shared_geometry h.toPacking.toExceptionalPacking hx.size hy.size
    hxy hb hc hne
  obtain ⟨hbx, hby⟩ := mem_inter.mp hb
  obtain ⟨hcx, hcy⟩ := mem_inter.mp hc
  have tx := (tag_of_four h hx.size hx.outside fx).2
  have ty := (tag_of_four h hy.size hy.outside fy).2
  rw [← meet]
  exact ⟨mem_inter.mpr ⟨tx B hbx, tx C hcx⟩, mem_inter.mpr ⟨ty B hby, ty C hcy⟩,
    distinct_tags h hx.size hy.size (mem_filter.mp hbx).1 (mem_filter.mp hcx).1 meet sub⟩

/-- The two pair-specific blockers through X contain the common head
intersection and also the point of X outside the common blocker. -/
private lemma common_small (h : Packing H)
    (hx : Exceptional H X) (hy : Exceptional H Y) (hz : Exceptional H Z)
    (hxy : (X ∩ Y).card ≤ 3) (hxz : (X ∩ Z).card ≤ 3)
    (xy : (blockers H X ∩ blockers H Y).card = 2)
    (xz : (blockers H X ∩ blockers H Z).card = 2)
    (one : (blockers H X ∩ blockers H Y ∩ blockers H Z).card = 1) :
    (X ∩ Y ∩ Z).card ≤ 2 := by
  obtain ⟨A, ha⟩ := card_pos.mp (Nat.zero_lt_one.trans_eq one.symm)
  obtain ⟨hay, haz⟩ := mem_inter.mp ha
  have hax := (mem_inter.mp hay).1
  obtain ⟨B, hb, hba⟩ := exists_mem_ne xy.ge A
  obtain ⟨C, hc, hca⟩ := exists_mem_ne xz.ge A
  have hbc : B ≠ C := by
    rintro rfl
    exact hba (card_le_one.mp one.le B (mem_inter.mpr ⟨hb, (mem_inter.mp hc).2⟩) A ha)
  obtain ⟨ab, u⟩ := shared_geometry h hx.size hy.size hxy hay hb hba.symm
  obtain ⟨ac, v⟩ := shared_geometry h hx.size hz.size hxz (mem_inter.mpr ⟨hax, haz⟩)
    hc hca.symm
  have common : A ∩ (B ∩ C) = X ∩ Y ∩ Z := by
    rw [inter_inter_distrib_left, ab, ac, ← inter_inter_distrib_left, inter_assoc]
  obtain ⟨p, hp, hn⟩ := not_subset.mp (hx.outside A (mem_filter.mp hax).1)
  have pb := (mem_union.mp (u (mem_union_left _ hp))).resolve_left hn
  have pc := (mem_union.mp (v (mem_union_left _ hp))).resolve_left hn
  have lt : (A ∩ (B ∩ C)).card < (B ∩ C).card :=
    card_lt_card ⟨inter_subset_right, fun sub => hn (mem_inter.mp (sub (mem_inter.mpr ⟨pb, pc⟩))).1⟩
  obtain ⟨_, _, three⟩ := blocker_pair h hx.size (mem_inter.mp hb).1 (mem_inter.mp hc).1 hbc
  rw [common, three] at lt
  omega

/-- Three compatible five-sets outside the section blocks require at
least eight distinct blockers in total. -/
theorem eight_blockers (h : Section H)
    (hx : X.card = 5) (hy : Y.card = 5) (hz : Z.card = 5)
    (ox : ∀ B ∈ H, ¬ X ⊆ B) (oy : ∀ B ∈ H, ¬ Y ⊆ B) (oz : ∀ B ∈ H, ¬ Z ⊆ B)
    (hxy : (X ∩ Y).card ≤ 3) (hxz : (X ∩ Z).card ≤ 3) (hyz : (Y ∩ Z).card ≤ 3) :
    8 ≤ (blockers H X ∪ blockers H Y ∪ blockers H Z).card := by
  by_contra! budget
  have pack := h.toPacking.toExceptionalPacking
  have ex : Exceptional H X := ⟨hx, ox, four_blockers h hx ox⟩
  have ey : Exceptional H Y := ⟨hy, oy, four_blockers h hy oy⟩
  have ez : Exceptional H Z := ⟨hz, oz, four_blockers h hz oz⟩
  obtain ⟨fx, fy, fz, xy, xz, yz, one, _⟩ :=
    exceptional_pattern pack ex ey ez hxy hxz hyz (by omega)
  have small := common_small pack ex ey ez hxy hxz xy xz one
  obtain ⟨ax, ay, nxy⟩ := shared_tags h ex ey hxy fx fy xy
  obtain ⟨bx, bz, nxz⟩ := shared_tags h ex ez hxz fx fz xz
  obtain ⟨cy, cz, nyz⟩ := shared_tags h ey ez hyz fy fz yz
  exact (not_lt_of_ge small) (two_lt_card_iff.mpr ⟨tag X, tag Y, tag Z,
    mem_inter.mpr ⟨ax, (mem_inter.mp bx).2⟩, mem_inter.mpr ⟨ay, (mem_inter.mp cy).2⟩,
    mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp bz).1, (mem_inter.mp cz).1⟩,
      (mem_inter.mp bz).2⟩, nxy, nxz, nyz⟩)

/-- With at most seven deleted blocks F, at most two exceptional heads
can coexist with the retained blocks. Index by words to count them
directly, even when their tails differ. -/
theorem exceptional_budget (h : Section H) {F : Finset Line} (hf : F.card ≤ 7)
    {ι : Type*} (I : Finset ι) (head : ι → Line)
    (size : ∀ i ∈ I, (head i).card = 5)
    (out : ∀ i ∈ I, ∀ B ∈ H, ¬ head i ⊆ B)
    (meet : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (head i ∩ head j).card ≤ 3)
    (compat : ∀ i ∈ I, ∀ B ∈ H \ F, (head i ∩ B).card ≤ 3) :
    I.card ≤ 2 ∧ (I.Nonempty → 4 ≤ F.card) := by
  have lost (i : ι) (hi : i ∈ I) : blockers H (head i) ⊆ F := by
    intro B hb
    obtain ⟨hbH, four⟩ := mem_filter.mp hb
    by_contra hn
    have := compat i hi B (mem_sdiff.mpr ⟨hbH, hn⟩)
    omega
  constructor
  · by_contra! big
    obtain ⟨i, j, k, hi, hj, hk, ij, ik, jk⟩ := two_lt_card_iff.mp big
    have lo := eight_blockers h (size i hi) (size j hj) (size k hk)
      (out i hi) (out j hj) (out k hk) (meet i hi j hj ij) (meet i hi k hk ik)
      (meet j hj k hk jk)
    have hi' := card_le_card (union_subset (union_subset (lost i hi) (lost j hj)) (lost k hk))
    omega
  · rintro ⟨i, hi⟩
    exact (four_blockers h (size i hi) (out i hi)).trans (card_le_card (lost i hi))

end Cwc2066EightBlockers
end AutoMath
