import AutoMath.Cwc2066JointHeads

/-!
# Four exceptional heads need at least nine blockers

In an eight-block union, every triple covers the union. The double
edges (pairs sharing two blockers) form either a four-cycle or a
perfect matching. In the latter case the two matched pairs have the
same two tags. The common omission at a cross blocker would give two
different four-subsets of equal sum inside one section block.
-/

namespace AutoMath.Cwc2066NineBlockers

open Finset AutoMath.Cwc2066SixLines AutoMath.Cwc2066Exceptional
  AutoMath.Cwc2066EightBlockers
open AutoMath.Cwc2066HeadBlockers (Section)
open AutoMath.Cwc2066DeletedBlock (pair_sum_injective)

private structure Quad (H : Finset Line) (X Y Z W : Line) : Prop where
  sec : Section H
  x : Exceptional H X
  y : Exceptional H Y
  z : Exceptional H Z
  w : Exceptional H W
  xy : (X ∩ Y).card ≤ 3
  xz : (X ∩ Z).card ≤ 3
  xw : (X ∩ W).card ≤ 3
  yz : (Y ∩ Z).card ≤ 3
  yw : (Y ∩ W).card ≤ 3
  zw : (Z ∩ W).card ≤ 3
  budget : (blockers H X ∪ blockers H Y ∪ blockers H Z ∪ blockers H W).card ≤ 8

variable {H : Finset Line} {X Y Z W B : Line}

local notation "F" => blockers H

namespace Quad

variable (q : Quad H X Y Z W)
include q

/-- Swap adjacent positions to apply the same counts in any order. -/
private lemma swap12 : Quad H Y X Z W :=
  ⟨q.sec, q.y, q.x, q.z, q.w, by rw [inter_comm]; exact q.xy, q.yz, q.yw, q.xz, q.xw, q.zw,
    by rw [union_comm (F Y)]; exact q.budget⟩

private lemma swap23 : Quad H X Z Y W :=
  ⟨q.sec, q.x, q.z, q.y, q.w, q.xz, q.xy, q.xw, by rw [inter_comm]; exact q.yz, q.zw, q.yw,
    by rw [union_right_comm (F X) (F Z)]; exact q.budget⟩

private lemma swap34 : Quad H X Y W Z :=
  ⟨q.sec, q.x, q.y, q.w, q.z, q.xy, q.xw, q.xz, q.yw, q.yz, by rw [inter_comm]; exact q.zw,
    by rw [union_right_comm _ (F W)]; exact q.budget⟩

private lemma flip : Quad H Z W X Y := q.swap23.swap12.swap34.swap23

private lemma pair_cap : (F X ∩ F Y).card ≤ 2 :=
  shared_le_two q.sec.toPacking.toExceptionalPacking q.x.size q.y.size q.xy

private lemma triple : (F X ∪ F Y ∪ F Z).card = 8 :=
  le_antisymm ((card_le_card subset_union_left).trans q.budget)
    (eight_blockers q.sec q.x.size q.y.size q.z.size q.x.outside q.y.outside q.z.outside
      q.xy q.xz q.yz)

/-- Removing any one head preserves the union. -/
private lemma no_private : F X ⊆ F Y ∪ F Z ∪ F W := by
  have r := q.swap12.swap23.swap34
  have eq := eq_of_subset_of_card_le subset_union_left (r.budget.trans_eq r.triple.symm)
  exact fun _ h => eq.symm.subset (mem_union_right _ h)

private lemma some_double :
    (F X ∩ F Y).card = 2 ∨ (F X ∩ F Z).card = 2 ∨ (F X ∩ F W).card = 2 := by
  have sub := subset_inter (Subset.refl _) q.no_private
  rw [inter_union_distrib_left, inter_union_distrib_left] at sub
  have bound := (q.x.many.trans (card_le_card sub)).trans (card_union_le _ _)
  have := card_union_le (F X ∩ F Y) (F X ∩ F Z)
  have a := q.pair_cap
  have b := q.swap23.pair_cap
  have c := q.swap34.swap23.pair_cap
  omega

/-! A missing edge forces a cycle of double edges. -/

private lemma fork (miss : (F X ∩ F Y).card = 0) :
    (F X).card = 4 ∧ (F X ∩ F Z).card = 2 ∧ (F X ∩ F W).card = 2 ∧
      (F X ∩ F Z ∩ F W).card = 0 := by
  have sub := subset_inter (Subset.refl _) q.no_private
  rw [inter_union_distrib_left, inter_union_distrib_left, card_eq_zero.mp miss,
    empty_union] at sub
  have lo := card_le_card sub
  have count := card_union_add_card_inter (F X ∩ F Z) (F X ∩ F W)
  rw [← inter_inter_distrib_left, ← inter_assoc] at count
  have b := q.swap23.pair_cap
  have c := q.swap34.swap23.pair_cap
  have a := q.x.many
  omega

private lemma opposite_missing (miss : (F X ∩ F Y).card = 0) :
    (F Z ∩ F W).card = 0 ∧ (Z ∩ W).card = 1 := by
  obtain ⟨_, xz, xw, empty⟩ := q.fork miss
  have pack := q.sec.toPacking.toExceptionalPacking
  exact ⟨no_shared_blocker pack q.x.size q.z.size q.w.size q.xz q.xw xz.ge xw.ge empty,
    disjoint_pairs pack q.x.size q.z.size q.w.size q.xz q.xw xz.ge xw.ge empty⟩

/-- Both opposite intersections are singletons. They would have to
contain the same tag, contradicting distinct tags along a double edge. -/
private lemma linked : 0 < (F X ∩ F Y).card := by
  by_contra! small
  have miss := Nat.eq_zero_of_le_zero small
  obtain ⟨opp, zw⟩ := q.opposite_missing miss
  have xy := (q.flip.opposite_missing opp).2
  obtain ⟨fx, xz, xw, _⟩ := q.fork miss
  obtain ⟨fy, yz, yw, _⟩ := q.swap12.fork (by rwa [inter_comm])
  have fz := (q.flip.fork opp).1
  have fw := (q.flip.swap12.fork (by rwa [inter_comm])).1
  obtain ⟨a, b, ne⟩ := shared_tags q.sec q.x q.z q.xz fx fz xz
  have c := (shared_tags q.sec q.x q.w q.xw fx fw xw).1
  obtain ⟨d, e, _⟩ := shared_tags q.sec q.y q.z q.yz fy fz yz
  have f := (shared_tags q.sec q.y q.w q.yw fy fw yw).1
  have eq := card_le_one.mp zw.le (tag X)
    (mem_inter.mpr ⟨(mem_inter.mp a).2, (mem_inter.mp c).2⟩) (tag Y)
    (mem_inter.mpr ⟨(mem_inter.mp d).2, (mem_inter.mp f).2⟩)
  exact ne (card_le_one.mp xy.le (tag X)
    (mem_inter.mpr ⟨(mem_inter.mp a).1, eq.symm ▸ (mem_inter.mp d).1⟩) (tag Z)
    (mem_inter.mpr ⟨(mem_inter.mp b).1, (mem_inter.mp e).1⟩))

/-! With every pair linked, a double edge forces a matching. -/

/-- Two blockers shared with Z cannot both lie outside Y. Otherwise
the double edges XY and XZ would leave Y and Z unlinked. -/
private lemma cross_cap (d : (F X ∩ F Y).card = 2) :
    ((F X ∩ F Z) \ F Y).card ≤ 1 := by
  have count := card_sdiff_add_card_inter (F X ∩ F Z) (F Y)
  rw [inter_right_comm (F X) (F Z)] at count
  have cap := q.swap23.pair_cap
  by_contra! big
  have empty : (F X ∩ F Y ∩ F Z).card = 0 := by omega
  exact q.swap12.swap23.linked.ne' (no_shared_blocker q.sec.toPacking.toExceptionalPacking
    q.x.size q.y.size q.z.size q.xy q.xz d.ge (by omega) empty)

private lemma four_of_double (d : (F X ∩ F Y).card = 2) : (F X).card = 4 := by
  have sub : F X \ F Y ⊆ ((F X ∩ F Z) \ F Y) ∪ ((F X ∩ F W) \ F Y) := by
    intro B hb
    obtain ⟨bx, by'⟩ := mem_sdiff.mp hb
    rcases mem_union.mp (q.no_private bx) with h | bw
    · have bz := (mem_union.mp h).resolve_left by'
      exact mem_union_left _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨bx, bz⟩, by'⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨bx, bw⟩, by'⟩)
  have hi := (card_le_card sub).trans (card_union_le _ _)
  have a := q.cross_cap d
  have b := q.swap34.cross_cap d
  have lo := q.x.many
  have := card_sdiff_add_card_inter (F X) (F Y)
  omega

private lemma four : (F X).card = 4 := by
  rcases q.some_double with d | d | d
  · exact q.four_of_double d
  · exact q.swap23.four_of_double d
  · exact q.swap34.swap23.four_of_double d

/-- Exactly two blockers are outside the six on XY. They must be
shared by Z and W and exhaust their intersection. -/
private lemma opposite (d : (F X ∩ F Y).card = 2) :
    (F Z ∩ F W).card = 2 ∧ F Z ∩ F W = F Z \ (F X ∪ F Y) := by
  have sub : F Z \ (F X ∪ F Y) ⊆ F Z ∩ F W := by
    intro B hb
    obtain ⟨bz, n⟩ := mem_sdiff.mp hb
    exact mem_inter.mpr ⟨bz, (mem_union.mp (q.swap23.swap12.no_private bz)).resolve_left n⟩
  have count := card_union_add_card_inter (F X) (F Y)
  rw [q.four, q.swap12.four, d] at count
  have two : (F Z \ (F X ∪ F Y)).card = 2 := by
    have i := card_union_add_card_inter (F X ∪ F Y) (F Z)
    rw [q.triple, q.flip.four] at i
    have j := card_sdiff_add_card_inter (F Z) (F X ∪ F Y)
    rw [inter_comm, q.flip.four] at j
    omega
  have cap := q.flip.pair_cap
  exact ⟨le_antisymm cap (two.symm.trans_le (card_le_card sub)),
    (eq_of_subset_of_card_le sub (cap.trans_eq two.symm)).symm⟩

/-- Every shared blocker on the double edge XY contains X ∩ Y. -/
private lemma through_double (d : (F X ∩ F Y).card = 2) (hb : B ∈ F X ∩ F Y) :
    X ∩ Y ⊆ B := by
  obtain ⟨C, hc, ne⟩ := exists_mem_ne d.ge B
  have pack := q.sec.toPacking.toExceptionalPacking
  obtain ⟨_, sx, three⟩ :=
    blocker_pair pack q.x.size (mem_inter.mp hc).1 (mem_inter.mp hb).1 ne
  have sy := (blocker_pair pack q.y.size (mem_inter.mp hc).2 (mem_inter.mp hb).2 ne).2.1
  rw [← eq_of_subset_of_card_le (subset_inter sx sy) (q.xy.trans_eq three.symm)]
  exact inter_subset_right

/-- Applied in both directions this rules out any blocker used three
times. The four remaining blockers therefore split one per cross edge. -/
private lemma separate (d : (F X ∩ F Y).card = 2) (hz : B ∈ F Z) (hw : B ∈ F W) :
    B ∉ F X ∪ F Y := by
  have hb := mem_inter.mpr ⟨hz, hw⟩
  rw [(q.opposite d).2] at hb
  exact (mem_sdiff.mp hb).2

end Quad

/-- A point other than the tag has a blocker omitting it. -/
private lemma omitted (h : Section H) (hx : Exceptional H X) {p : Point}
    (hp : p ∈ X) (hne : p ≠ tag X) : ∃ B ∈ F X, p ∉ B := by
  have size : (X.erase p).card = 4 := by rw [card_erase_of_mem hp, hx.size]
  obtain ⟨B, hb, sub⟩ := h.cover _ size (mt (erase_zero_iff hp).mp hne)
  have miss : p ∉ B := by
    intro pb
    apply hx.outside B hb
    rw [← insert_erase hp]
    exact insert_subset pb sub
  have trace : X ∩ B = X.erase p := Subset.antisymm
    (subset_erase.mpr ⟨inter_subset_left, fun h => miss (mem_inter.mp h).2⟩)
    (subset_inter (erase_subset _ _) sub)
  exact ⟨B, mem_filter.mpr ⟨hb, by rw [trace, size]⟩, miss⟩

/-- Two distinct heads cannot have the same sum and omit the same
point in a common blocker. The two complementary pairs would coincide. -/
private lemma different (h : Section H) (hx : Exceptional H X) (hy : Exceptional H Y)
    (xy : (X ∩ Y).card ≤ 3) (bx : B ∈ F X) (by' : B ∈ F Y)
    {p : Point} (px : p ∈ X) (py : p ∈ Y) (miss : p ∉ B) : tag X ≠ tag Y := by
  have hb := (mem_filter.mp bx).1
  have trace {T : Line} (ht : T.card = 5) (bt : B ∈ F T) (pt : p ∈ T) :
      T.erase p ⊆ B ∧ B \ T.erase p ∈ B.powersetCard 2 := by
    have sub : T ∩ B ⊆ T.erase p :=
      subset_erase.mpr ⟨inter_subset_left, fun h => miss (mem_inter.mp h).2⟩
    have size : (T.erase p).card = 4 := by rw [card_erase_of_mem pt, ht]
    have eq := eq_of_subset_of_card_le sub (size.trans (mem_filter.mp bt).2.symm).le
    have incl : T.erase p ⊆ B := eq.symm.subset.trans inter_subset_right
    exact ⟨incl, mem_powersetCard.mpr ⟨sdiff_subset,
      by rw [card_sdiff_of_subset incl, size, h.size B hb]⟩⟩
  obtain ⟨sx, ax⟩ := trace hx.size bx px
  obtain ⟨sy, ay⟩ := trace hy.size by' py
  intro same
  rw [tag, tag, ← add_sum_erase X (fun x => x) px, ← add_sum_erase Y (fun x => x) py] at same
  have sum := add_left_cancel same
  have eq : B \ X.erase p = B \ Y.erase p := by
    apply pair_sum_injective (h.size B hb) (h.zero B hb) ax ay
    have u := sum_sdiff sx (f := fun x => x)
    have v := sum_sdiff sy (f := fun x => x)
    rw [sum] at u
    exact add_right_cancel (u.trans v.symm)
  have sub : X.erase p ⊆ X ∩ Y := by
    apply subset_inter (erase_subset _ _)
    rw [← Finset.sdiff_sdiff_eq_self sx, eq, Finset.sdiff_sdiff_eq_self sy]
    exact erase_subset _ _
  have lo := card_le_card sub
  rw [card_erase_of_mem px, hx.size] at lo
  omega

namespace Quad

variable (q : Quad H X Y Z W)
include q

/-- Suppose the blocker on YZ omits the tag of X from Y. Both cross
blockers at W contain it. It lies in the ZW triple and is the tag of W. -/
private lemma transfer (d : (F X ∩ F Y).card = 2) (py : tag X ∈ Y)
    (by' : B ∈ F Y) (bz : B ∈ F Z) (miss : tag X ∉ B) :
    tag X ∈ Z ∧ tag X = tag W := by
  have pack := q.sec.toPacking.toExceptionalPacking
  have e := (q.opposite d).1
  have tx := (tag_of_four q.sec q.x.size q.x.outside q.four).2
  -- Two distinct blockers of Y cannot omit the same point.
  have other (D : Line) (dy : D ∈ F Y) (dw : D ∈ F W) : tag X ∈ D := by
    have ne : B ≠ D := by
      rintro rfl
      exact q.separate d bz dw (mem_union_right _ by')
    exact (mem_union.mp ((blocker_pair pack q.y.size by' dy ne).1 py)).resolve_left miss
  -- Intersect the XW and YW blockers.
  have pw : tag X ∈ W := by
    obtain ⟨A, ha⟩ := card_pos.mp q.swap34.swap23.linked
    obtain ⟨D, hd⟩ := card_pos.mp q.swap12.swap34.swap23.linked
    obtain ⟨ax, aw⟩ := mem_inter.mp ha
    obtain ⟨dy, dw⟩ := mem_inter.mp hd
    have ne : A ≠ D := by
      rintro rfl
      exact q.flip.separate e ax dy (mem_union_right _ aw)
    exact (blocker_pair pack q.w.size aw dw ne).2.1 (mem_inter.mpr ⟨tx A ax, other D dy dw⟩)
  -- At least one ZW blocker contains the point since they cover W.
  -- Intersect that one with the XZ blocker.
  have pz : tag X ∈ Z := by
    obtain ⟨A, ha⟩ := card_pos.mp q.swap23.linked
    obtain ⟨ax, az⟩ := mem_inter.mp ha
    have lift (D : Line) (hd : D ∈ F Z ∩ F W) (pd : tag X ∈ D) : tag X ∈ Z := by
      obtain ⟨dz, dw⟩ := mem_inter.mp hd
      have ne : A ≠ D := by
        rintro rfl
        exact q.separate d az dw (mem_union_left _ ax)
      exact (blocker_pair pack q.z.size az dz ne).2.1 (mem_inter.mpr ⟨tx A ax, pd⟩)
    obtain ⟨D, hd, E, he, ne⟩ := one_lt_card.mp e.ge
    have u := (blocker_pair pack q.w.size (mem_inter.mp hd).2 (mem_inter.mp he).2 ne).1
    exact (mem_union.mp (u pw)).elim (lift D hd) (lift E he)
  refine ⟨pz, ?_⟩
  by_contra hn
  obtain ⟨D, dw, absent⟩ := omitted q.sec q.w pw hn
  rcases mem_union.mp (q.swap34.swap23.swap12.no_private dw) with h | dz
  · exact absent ((mem_union.mp h).elim (tx D) (fun dy => other D dy dw))
  · exact absent (q.flip.through_double e (mem_inter.mpr ⟨dz, dw⟩) (mem_inter.mpr ⟨pz, pw⟩))

/-- X must have one of the tags on ZW. The common omission forbids Y
from having the other tag. Apply this again with X and Y exchanged. -/
private lemma alternatives (d : (F X ∩ F Y).card = 2) :
    (tag X = tag W ∧ tag Y ≠ tag Z) ∨ (tag X = tag Z ∧ tag Y ≠ tag W) := by
  obtain ⟨t, _, ne⟩ := shared_tags q.sec q.x q.y q.xy q.four q.swap12.four d
  have py := (mem_inter.mp t).2
  obtain ⟨B, by', miss⟩ := omitted q.sec q.y py ne
  have nx : B ∉ F X := fun bx => miss ((tag_of_four q.sec q.x.size q.x.outside q.four).2 B bx)
  rcases mem_union.mp (q.swap12.no_private by') with h | bw
  · have bz := (mem_union.mp h).resolve_left nx
    obtain ⟨pz, eq⟩ := q.transfer d py by' bz miss
    exact Or.inl ⟨eq, different q.sec q.y q.z q.yz by' bz py pz miss⟩
  · obtain ⟨pw, eq⟩ := q.swap34.transfer d py by' bw miss
    exact Or.inr ⟨eq, different q.sec q.y q.w q.yw by' bw py pw miss⟩

private lemma no_double (d : (F X ∩ F Y).card = 2) : False := by
  have ne := (shared_tags q.sec q.x q.y q.xy q.four q.swap12.four d).2.2
  rcases q.alternatives d with ⟨a, b⟩ | ⟨a, b⟩ <;>
    rcases q.swap12.alternatives (by rwa [inter_comm]) with ⟨c, _⟩ | ⟨c, _⟩
  · exact ne (a.trans c.symm)
  · exact b c
  · exact b c
  · exact ne (a.trans c.symm)

end Quad

/-- Four compatible five-sets outside all section blocks require at
least nine distinct blockers, without assuming a particular labelling. -/
theorem nine_blockers (h : Section H)
    (hx : X.card = 5) (hy : Y.card = 5) (hz : Z.card = 5) (hw : W.card = 5)
    (ox : ∀ B ∈ H, ¬ X ⊆ B) (oy : ∀ B ∈ H, ¬ Y ⊆ B)
    (oz : ∀ B ∈ H, ¬ Z ⊆ B) (ow : ∀ B ∈ H, ¬ W ⊆ B)
    (hxy : (X ∩ Y).card ≤ 3) (hxz : (X ∩ Z).card ≤ 3) (hxw : (X ∩ W).card ≤ 3)
    (hyz : (Y ∩ Z).card ≤ 3) (hyw : (Y ∩ W).card ≤ 3) (hzw : (Z ∩ W).card ≤ 3) :
    9 ≤ (F X ∪ F Y ∪ F Z ∪ F W).card := by
  by_contra! budget
  have q : Quad H X Y Z W := ⟨h, ⟨hx, ox, four_blockers h hx ox⟩,
    ⟨hy, oy, four_blockers h hy oy⟩, ⟨hz, oz, four_blockers h hz oz⟩,
    ⟨hw, ow, four_blockers h hw ow⟩, hxy, hxz, hxw, hyz, hyw, hzw, by omega⟩
  rcases q.some_double with d | d | d
  · exact q.no_double d
  · exact q.swap23.no_double d
  · exact q.swap34.swap23.no_double d

/-- Index by words so the cap counts exceptional heads across all
singleton tails together. -/
theorem exceptional_budget_eight (h : Section H) {D : Finset Line} (hd : D.card ≤ 8)
    {ι : Type*} (I : Finset ι) (head : ι → Line)
    (size : ∀ i ∈ I, (head i).card = 5)
    (out : ∀ i ∈ I, ∀ B ∈ H, ¬ head i ⊆ B)
    (meet : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (head i ∩ head j).card ≤ 3)
    (lost : ∀ i ∈ I, F (head i) ⊆ D) : I.card ≤ 3 := by
  classical
  by_contra! big
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < I.card by omega)
  have three : 2 < (I.erase i).card := by rw [card_erase_of_mem hi]; omega
  obtain ⟨j, k, l, hj, hk, hl, jk, jl, kl⟩ := two_lt_card_iff.mp three
  obtain ⟨ji, hj⟩ := mem_erase.mp hj
  obtain ⟨ki, hk⟩ := mem_erase.mp hk
  obtain ⟨li, hl⟩ := mem_erase.mp hl
  have lo := nine_blockers h (size i hi) (size j hj) (size k hk) (size l hl)
    (out i hi) (out j hj) (out k hk) (out l hl)
    (meet i hi j hj ji.symm) (meet i hi k hk ki.symm) (meet i hi l hl li.symm)
    (meet j hj k hk jk) (meet j hj l hl jl) (meet k hk l hl kl)
  have sub := union_subset (union_subset (union_subset (lost i hi) (lost j hj))
    (lost k hk)) (lost l hl)
  exact (by decide : ¬ 9 ≤ 8) (lo.trans ((card_le_card sub).trans hd))

open AutoMath.Cwc2066TailPairs (Block n weighted_bound)
open AutoMath.Cwc2066Projection (missing projected mem_projected projected_meet split_meet)
open AutoMath.Cwc2066SectionBound (exceptional count_words)
open AutoMath.Cwc2066JointHeads (covered_eight)

variable {C : Finset Block}

/-- Each blocker must be missing since its empty-tail copy would
share four points with the exceptional word. -/
theorem exceptional_eight (hc : Cwc2066TailPairs.Packing C) (hh : Section H)
    (hd : (missing C H).card ≤ 8) : (exceptional C H).card ≤ 3 := by
  apply exceptional_budget_eight hh hd (exceptional C H) Finset.toLeft
  · intro U hu
    obtain ⟨huC, one⟩ := mem_filter.mp (mem_filter.mp hu).1
    have : U.toLeft.card + U.toRight.card = 6 :=
      card_toLeft_add_card_toRight.trans (hc.size U huC)
    omega
  · exact fun _ hu B hb hs => (mem_filter.mp hu).2 ⟨B, hb, hs⟩
  · intro U hu V hv ne
    exact (Nat.le_add_right _ _).trans
      (split_meet hc (mem_filter.mp (mem_filter.mp hu).1).1
        (mem_filter.mp (mem_filter.mp hv).1).1 ne)
  · intro U hu B hb
    obtain ⟨huC, one⟩ := mem_filter.mp (mem_filter.mp hu).1
    obtain ⟨hbH, four⟩ := mem_filter.mp hb
    refine mem_sdiff.mpr ⟨hbH, fun keep => ?_⟩
    have hp : U.toLeft ∈ projected C U.toRight :=
      mem_projected.mpr (by rwa [toLeft_disjSum_toRight])
    have ht : U.toRight ≠ ∅ := (card_pos.mp (by omega : 0 < U.toRight.card)).ne_empty
    have := projected_meet hc hp keep (Or.inr ht)
    omega

/-- At exactly eight deletions and at least 119 words with two or
more tail points, even 232 is impossible. -/
theorem section_bound_eight (hc : Cwc2066TailPairs.Packing C) (hh : Section H)
    (size : H.card = 112) (eight : (missing C H).card = 8)
    (many : 119 ≤ n C 2 + n C 3 + n C 4) : C.card ≤ 231 := by
  have total := count_words hc hh (by omega)
  have covered_cap := covered_eight hc hh many eight
  have exc_cap := exceptional_eight hc hh eight.le
  have weighted := weighted_bound hc
  omega

end AutoMath.Cwc2066NineBlockers
