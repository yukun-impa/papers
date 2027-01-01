import AutoMath.OuterplanarSuppression
import AutoMath.OuterplanarContacts

/-!
# A singleton cannot be the ear after suppression

Two parallel bypasses may occur when there is just one group. With a
second group, deletion connectivity rules them out in the circular order.
The colour and wait counts below use original neighbours throughout.
-/

namespace AutoMath.OuterplanarRecolouring

open Finset

variable {V : Type} [DecidableEq V] {H : SimpleGraph V} {R M T : Finset V}
  {r : V → ℕ} {c x y z w : V}

private theorem connectedPair (e : H.Adj c z) :
    (H.induce (↑({c,z} : Finset V) : Set V)).Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨⟨c, by simp⟩, ?_⟩
  rintro ⟨v, hv⟩
  rcases mem_insert.mp hv with h | h
  · subst v
    exact .rfl
  · have := mem_singleton.mp h
    subst v
    exact SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr e)

/-- In the order starting at c, the two common neighbours z,w enclose x.
The whole connected set T containing x must remain between z and w.
No other vertex of T can see c across zx or xw. -/
private theorem parallelOrdered (ord : NoncrossingOn H R r)
    (sub : T ⊆ R) (conn : (H.induce (T : Set V)).Connected)
    (hc : c ∈ R) (hz : z ∈ R) (hw : w ∈ R) (hx : x ∈ T) (hy : y ∈ T)
    (ct : c ∉ T) (zt : z ∉ T) (wt : w ∉ T)
    (cz : H.Adj c z) (cw : H.Adj c w) (zx : H.Adj z x) (wx : H.Adj w x)
    (cy : H.Adj c y) (first : ∀ v ∈ R, r c ≤ r v) (zw : r z < r w) : y = x := by
  have start (v : V) (hv : v ∈ T) : r c < r v :=
    lt_of_le_of_ne (first v (sub hv)) (ord.inj.ne hc (sub hv) (fun eq => ct (eq.symm ▸ hv)))
  have cz' := lt_of_le_of_ne (first z hz) (ord.inj.ne hc hz cz.ne)
  have zx' : r z < r x := lt_of_not_ge fun le =>
    ord.noncrossing hc (sub hx) hz hw (start x hx)
      (lt_of_le_of_ne le (ord.inj.ne (sub hx) hz zx.ne.symm)) zw cz wx.symm
  have xw' : r x < r w := lt_of_not_ge fun le =>
    ord.noncrossing hc hz hw (sub hx) cz' zw
      (lt_of_le_of_ne le (ord.inj.ne hw (sub hx) wx.ne)) cw zx
  have side (v : V) (hv : v ∈ R) (vt : v ∉ T) (cv : H.Adj c v)
      (i j : V) (hi : i ∈ T) (hj : j ∈ T) (iv : r i < r v) : r j < r v := by
    have dj : Disjoint ({c,v} : Finset V) T := by simp [ct, vt]
    have inc : ({c,v} : Finset V) ⊆ R := insert_subset hc (singleton_subset_iff.mpr hv)
    exact lt_of_not_ge fun le => ord.no_alternation inc sub dj (connectedPair cv) conn
      (by simp : c ∈ ({c,v} : Finset V)) hi (by simp : v ∈ ({c,v} : Finset V)) hj
      (start i hi) iv (lt_of_le_of_ne le (ord.inj.ne hv (sub hj) (fun e => vt (e.symm ▸ hj))))
  have yw := side w hw wt cw x y hx hy xw'
  have zy : r z < r y := lt_of_not_ge fun le =>
    zx'.asymm (side z hz zt cz y x hy hx
      (lt_of_le_of_ne le (ord.inj.ne (sub hy) hz (fun e => zt (e ▸ hy)))))
  apply ord.inj (sub hy) (sub hx)
  exact le_antisymm
    (le_of_not_gt fun xy => ord.noncrossing hc (sub hx) (sub hy) hw (start x hx) xy yw cy wx.symm)
    (le_of_not_gt fun yx => ord.noncrossing hc hz (sub hy) (sub hx) cz' zy yx cy zx)

/-- The K₂,₃ obstruction with the third route specified by a connected set.
The possible edge cx is irrelevant. -/
theorem NoncrossingOn.parallel_contact (ord : NoncrossingOn H R r)
    (sub : T ⊆ R) (conn : (H.induce (T : Set V)).Connected)
    (hc : c ∈ R) (hz : z ∈ R) (hw : w ∈ R) (hx : x ∈ T) (hy : y ∈ T)
    (ct : c ∉ T) (zt : z ∉ T) (wt : w ∉ T)
    (cz : H.Adj c z) (cw : H.Adj c w) (zx : H.Adj z x) (wx : H.Adj w x)
    (cy : H.Adj c y) (ne : z ≠ w) : y = x := by
  obtain ⟨t, h, first⟩ := ord.exists_first hc
  rcases lt_or_gt_of_ne (h.inj.ne hz hw ne) with zw | wz
  · exact parallelOrdered h sub conn hc hz hw hx hy ct zt wt cz cw zx wx cy first zw
  · exact parallelOrdered h sub conn hc hw hz hx hy ct wt zt cw cz wx zx cy first wz

/-- If two distinct marks bypass the same edge, there is at most one
neighbour in the suppressed graph. No assumption on the degree of c. -/
theorem Suppressible.parallel_le_one [DecidableRel H.Adj] (sup : Suppressible H R M)
    (ord : NoncrossingOn H R r) (hc : c ∈ R \ M)
    (del : ((suppress H R M).induce ((R \ M).erase c : Set V)).Connected)
    (hx : x ∈ R \ M) (ne : c ≠ x) (hz : z ∈ M) (hw : w ∈ M)
    (zc : H.Adj z c) (wc : H.Adj w c) (zx : H.Adj z x) (wx : H.Adj w x)
    (zw : z ≠ w) : ((R \ M).filter ((suppress H R M).Adj c)).card ≤ 1 := by
  let T := R \ insert c ({z,w} : Finset V)
  have skip : ∀ v ∈ ({z,w} : Finset V), v ∈ M ∧ H.Adj v c := by
    simp only [mem_insert, mem_singleton]
    rintro v (rfl | rfl)
    · exact ⟨hz, zc⟩
    · exact ⟨hw, wc⟩
  have conn : (H.induce (T : Set V)).Connected := (sup.deletion_iff hc skip).mp del
  have keep (i : V) (hi : i ∈ R \ M) (ci : c ≠ i) : i ∈ T := by
    refine mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1, fun h => ?_⟩
    exact (mem_sdiff.mp hi).2 (skip _ ((mem_insert.mp h).resolve_left ci.symm)).1
  have hit (i : V) (hi : i ∈ T) (ci : H.Adj c i) : i = x :=
    ord.parallel_contact sdiff_subset conn (mem_sdiff.mp hc).1 (sup.sub hz) (sup.sub hw)
      (keep x hx ne) hi (by simp) (by simp) (by simp) zc.symm wc.symm zx wx ci zw
  suffices sub : (R \ M).filter ((suppress H R M).Adj c) ⊆ {x} from
    (card_le_card sub).trans (card_singleton x).le
  intro y hy
  obtain ⟨cy, _, sy, e⟩ := suppress_adj.mp (mem_filter.mp hy).2
  apply mem_singleton.mpr
  rcases e with e | ⟨v, hv, vc, vy⟩
  · exact hit y (keep y sy cy) e
  obtain ⟨f, a, away⟩ := sup.away c
  have endpoint (i : V) (hi : i ∈ R \ M) (ci : c ≠ i) (vi : H.Adj v i) : f v = i :=
    (sup.endpoints a hv (mem_sdiff.mp hc).1 (mem_sdiff.mp hi).1 ci vc vi).resolve_left (away v hv)
  by_cases d : v ∈ ({z,w} : Finset V)
  · have vx : H.Adj v x := by
      rw [mem_insert, mem_singleton] at d
      rcases d with rfl | rfl
      · exact zx
      · exact wx
    exact (endpoint y sy cy vy).symm.trans (endpoint x hx ne vx)
  have vt : v ∈ T := mem_sdiff.mpr ⟨sup.sub hv, fun h => d ((mem_insert.mp h).resolve_left vc.ne)⟩
  exact ((mem_sdiff.mp hx).2 (hit v vt vc.symm ▸ hv)).elim

namespace Digon

variable {K : Type} {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {a b : V → K}

/-- In the two-group case each group has at most one intervening mark,
even for a nonsingleton ear part and even with direct contacts. -/
theorem Ear.unique_mark (ear : Ear G S a b c) (ord : NoncrossingOn G S r)
    (ind : Independent G (markedVertices G S a b))
    (two : 2 ≤ ((survivors G S a b).filter ((J G S a b).Adj c)).card)
    (cx : (J G S a b).Adj c x) (mz : Marked G S a b z) (mw : Marked G S a b w)
    (zc : (Q G S a b).Adj z c) (wc : (Q G S a b).Adj w c)
    (zx : (Q G S a b).Adj z x) (wx : (Q G S a b).Adj w x) : z = w := by
  by_contra ne
  have small := (suppressible ind).parallel_le_one (ord.quotient rep_parts) ear.mem ear.noncut
    (J_adj.mp cx).2.2.1 cx.ne (mem_marked.mpr mz) (mem_marked.mpr mw) zc wc zx wx ne
  exact (by decide : ¬ 2 ≤ 1) (two.trans small)

/-! ### What a surviving singleton would force -/

/-- Count neighbours supporting a wait in either direction. Outside a
digon part no edge supports both directions. -/
def waits [DecidableEq K] (a b : V → K) (v : V) (N : Finset V) :=
  N.filter fun u => b v = a u ∨ b u = a v

theorem Ear.active (ear : Ear G S a b c) : c ∈ S :=
  (rep_parts.rep (mem_sdiff.mp ear.mem).1).1

/-- A surviving singleton has at least three neighbours before suppression.
At least one of those neighbours is itself a marked singleton. -/
theorem Ear.single_mark (ear : Ear G S a b c) (single : part G S a b c = {c})
    (hs : 2 ≤ S.card) (ha : ProperOn G S a) (h : StrongWait G S a b) :
    3 ≤ ((reps G S a b).filter ((Q G S a b).Adj c)).card ∧
      ∃ z, Marked G S a b z ∧ G.Adj z c := by
  have lower := two_le_neighbourParts ha hs h ear.active single
  have ne : (neighbourParts G S a b c).card ≠ 2 :=
    fun eq => (mem_sdiff.mp ear.mem).2 (mem_marked.mpr ⟨ear.active, single, eq⟩)
  have big : 3 ≤ ((reps G S a b).filter ((Q G S a b).Adj c)).card := by
    rw [single_degree ear.active single]
    omega
  refine ⟨big, ?_⟩
  by_contra none
  have sub : (reps G S a b).filter ((Q G S a b).Adj c) ⊆
      (survivors G S a b).filter ((J G S a b).Adj c) := by
    intro i hi
    obtain ⟨ir, ci⟩ := mem_filter.mp hi
    have keep : i ∈ survivors G S a b := by
      refine mem_sdiff.mpr ⟨ir, fun im => ?_⟩
      have m := mem_marked.mp im
      obtain ⟨v, hv, e⟩ := (m.adj_iff (mem_sdiff.mp ear.mem).1).mp ci.symm
      rw [single, mem_singleton] at hv
      exact none ⟨i, m, hv ▸ e⟩
    exact mem_filter.mpr ⟨keep, J_adj.mpr ⟨ci.ne, ear.mem, keep, .inl ci⟩⟩
  exact (by decide : ¬ 3 ≤ 2) (big.trans ((card_le_card sub).trans ear.upper))

variable [DecidableEq K]

omit [DecidableEq V] in
theorem waits_reverse (v : V) (N : Finset V) : waits b a v N = waits a b v N := by
  ext i
  simp only [waits, mem_filter]
  exact and_congr_right fun _ => ⟨fun e => e.symm.imp Eq.symm Eq.symm,
    fun e => e.symm.imp Eq.symm Eq.symm⟩

/-- An incoming private waiter and two distinct outgoing blockers.
The private waiter cannot be either blocker at a singleton. -/
theorem three_waits (only : Only G S a b z c) (single : part G S a b c = {c})
    (nc : ¬ Chain G S a b) (out : ∃ o ∈ S, G.Adj c o ∧ b c = a o) :
    3 ≤ (waits a b c (S.filter (G.Adj c))).card := by
  obtain ⟨o, ho, co, bo⟩ := out
  have more : ∃ i ∈ S, G.Adj c i ∧ b c = a i ∧ i ≠ o := by
    by_contra no
    exact nc ⟨z, c, o, only, only.right, ho, co, bo,
      fun i hi e eq => Classical.byContradiction fun ne => no ⟨i, hi, e, eq, ne⟩⟩
  obtain ⟨i, hi, ci, bi, io⟩ := more
  have nz (v : V) (bv : b c = a v) : z ≠ v := by
    rintro rfl
    exact no_mutual single only.right only.left only.adj.symm bv only.eq
  have sub : ({z,i,o} : Finset V) ⊆ waits a b c (S.filter (G.Adj c)) := by
    simp only [insert_subset_iff, singleton_subset_iff, waits, mem_filter]
    exact ⟨⟨⟨only.left, only.adj.symm⟩, .inr only.eq⟩,
      ⟨⟨hi, ci⟩, .inl bi⟩, ⟨⟨ho, co⟩, .inl bo⟩⟩
  simpa [nz i bi, nz o bo, io] using card_le_card sub

/-- At a singleton ear, its incident mark gives a unique blocker in
one orientation. Count all neighbours in S for the non-freeness test. -/
theorem Ear.single_forces (ear : Ear G S a b c) (single : part G S a b c = {c})
    (hs : 2 ≤ S.card) (ha : ProperOn G S a) (hb : ProperOn G S b)
    (h : StrongWait G S a b) (nc : ¬ Chain G S a b) (nc' : ¬ Chain G S b a)
    (nb : ¬ Boundary G S a b) (nb' : ¬ Boundary G S b a) :
    (S.filter (G.Adj c)).card ≤ (otherColours G S a b c).card ∧
      3 ≤ (waits a b c (S.filter (G.Adj c))).card := by
  obtain ⟨_, z, mz, e⟩ := ear.single_mark single hs ha h
  obtain ⟨_, _, sides⟩ := mz.sides ha hb hs h
  rcases sides.cover c ear.active e with ⟨_, inc⟩ | ⟨_, out⟩
  · have rev : part G S b a c = {c} := by rw [part_reverse, single]
    have only := mz.reverse.only_single sides.reverse ear.active e inc.symm rev
    have nf := only.nonfree nb'
    have colors : otherColours G S b a c = otherColours G S a b c := by
      simp only [otherColours, union_comm, pair_comm]
    rw [colors] at nf
    obtain ⟨i, hi, ci, bi⟩ := h.incoming hs ear.active
    rw [← waits_reverse]
    exact ⟨nf, three_waits only rev nc' ⟨i, hi, ci, bi.symm⟩⟩
  · have only := mz.only_single sides ear.active e out single
    exact ⟨only.nonfree nb, three_waits only single nc (h.outgoing hs ear.active)⟩

/-! ### Counting the original contacts of one group -/

variable {v u : V}

/-- At a vertex v of the part c, group the external neighbours by
J-neighbour x. Each contact is direct or a marked intermediate. The
bounds apply also to any subset T of the contacts of this group. -/
structure ContactGroup (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (a b : V → K) (c v x : V) (T : Finset V) : Prop where
  vertex : v ∈ part G S a b c
  edge : (J G S a b).Adj c x
  cover : ∀ u ∈ T, u ∈ S ∧ G.Adj v u ∧
    (u ∈ part G S a b x ∨
      (Marked G S a b u ∧ (Q G S a b).Adj u c ∧ (Q G S a b).Adj u x))

/-- A mark meeting two distinct parts uses one entry from each. -/
theorem Marked.pair_subset (m : Marked G S a b z) (ha : ProperOn G S a) (hb : ProperOn G S b)
    (hs : 2 ≤ S.card) (h : StrongWait G S a b) (hv : v ∈ S) (hu : u ∈ S)
    (zv : G.Adj z v) (zu : G.Adj z u) (ne : part G S a b v ≠ part G S a b u) :
    pair a b z ⊆ pair a b v ∪ pair a b u := by
  obtain ⟨_, _, s⟩ := m.sides ha hb hs h
  rcases s.cover v hv zv with ⟨pv, iv⟩ | ⟨pv, ov⟩ <;>
    rcases s.cover u hu zu with ⟨pu, iu⟩ | ⟨pu, ou⟩
  · exact (ne (pv.trans pu.symm)).elim
  · rw [pair, insert_subset_iff, singleton_subset_iff]
    exact ⟨mem_union_left _ (mem_pair.mpr (.inr iv.symm)), mem_union_right _ (mem_pair.mpr (.inl ou))⟩
  · rw [pair, insert_subset_iff, singleton_subset_iff]
    exact ⟨mem_union_right _ (mem_pair.mpr (.inr iu.symm)), mem_union_left _ (mem_pair.mpr (.inl ov))⟩
  · exact (ne (pv.trans pu.symm)).elim

namespace ContactGroup

variable (g : ContactGroup G S a b c v x T)
include g

/-- Repeated direct contacts and parallel bypasses still contribute
only colours from x after removal of v's own pair. -/
theorem colours_subset (hs : 2 ≤ S.card) (ha : ProperOn G S a) (hb : ProperOn G S b)
    (h : StrongWait G S a b) : otherColours G T a b v ⊆ pair a b x := by
  intro d hd
  obtain ⟨⟨i, hi, vi, di⟩, off⟩ := mem_otherColours.mp hd
  obtain ⟨is', _, dir | ⟨m, _, ix⟩⟩ := g.cover i hi
  · rwa [pair_eq (part_eq (mem_part.mp dir).2) is']
  have rx := (mem_sdiff.mp (J_adj.mp g.edge).2.2.1).1
  obtain ⟨j, hj, ij⟩ := (m.adj_iff rx).mp ix
  have ne : part G S a b v ≠ part G S a b j := by
    intro eq
    have same := (part_eq (mem_part.mp g.vertex).2).trans
      (eq.trans (part_eq (mem_part.mp hj).2).symm)
    obtain ⟨sc, fc⟩ := rep_parts.rep (mem_sdiff.mp (J_adj.mp g.edge).2.1).1
    obtain ⟨sx, fx⟩ := rep_parts.rep rx
    exact g.edge.ne (fc.symm.trans (((rep_eq_iff sc sx).mpr same).trans fx))
  have seen := m.pair_subset ha hb hs h (part_subset g.vertex) (part_subset hj) vi.symm ij ne di
  rw [pair_eq (part_eq (mem_part.mp hj).2) (part_subset hj)]
  exact (mem_union.mp seen).resolve_left off

theorem colours_le_two (hs : 2 ≤ S.card) (ha : ProperOn G S a) (hb : ProperOn G S b)
    (h : StrongWait G S a b) : (otherColours G T a b v).card ≤ 2 :=
  (card_le_card (g.colours_subset hs ha hb h)).trans card_le_two

omit g [DecidableEq V] in
private theorem overlap (hu : u ∈ waits a b v T) :
    ¬ Disjoint (pair a b v) (pair a b u) := by
  intro dis
  rcases (mem_filter.mp hu).2 with e | e
  · exact disjoint_left.mp dis (mem_pair.mpr (.inr rfl)) (mem_pair.mpr (.inl e))
  · exact disjoint_left.mp dis (mem_pair.mpr (.inl rfl)) (mem_pair.mpr (.inr e.symm))

omit g [DecidableEq V] in
private theorem one_of_overlap (sub : otherColours G T a b v ⊆ pair a b u)
    (share : ¬ Disjoint (pair a b v) (pair a b u)) : (otherColours G T a b v).card ≤ 1 := by
  obtain ⟨d, dv, du⟩ := not_disjoint_iff.mp share
  have strict := card_lt_card ((ssubset_iff_of_subset sub).mpr
    ⟨d, du, fun hd => (mem_otherColours.mp hd).2 dv⟩)
  have size : (pair a b u).card ≤ 2 := card_le_two
  omega

/-- For intersecting pairs, there is at most one other colour. -/
theorem intersecting (hs : 2 ≤ S.card) (ha : ProperOn G S a) (hb : ProperOn G S b)
    (h : StrongWait G S a b) (share : ¬ Disjoint (pair a b v) (pair a b x)) :
    (otherColours G T a b v).card ≤ 1 :=
  one_of_overlap (g.colours_subset hs ha hb h) share

/-- With disjoint pairs a direct contact has no wait. -/
theorem waiting_mark (dis : Disjoint (pair a b v) (pair a b x)) (hu : u ∈ waits a b v T) :
    Marked G S a b u ∧ (Q G S a b).Adj u c ∧ (Q G S a b).Adj u x := by
  obtain ⟨us, _, dir | marked⟩ := g.cover u (mem_filter.mp hu).1
  · rw [pair_eq (part_eq (mem_part.mp dir).2) us] at dis
    exact (overlap hu dis).elim
  · exact marked

/-- Only in the presence of a second group can we count on there being
at most one such wait. -/
theorem disjoint_waits (ear : Ear G S a b c) (ord : NoncrossingOn G S r)
    (ind : Independent G (markedVertices G S a b))
    (two : 2 ≤ ((survivors G S a b).filter ((J G S a b).Adj c)).card)
    (dis : Disjoint (pair a b v) (pair a b x)) : (waits a b v T).card ≤ 1 := by
  refine card_le_one.mpr fun i hi j hj => ?_
  obtain ⟨mi, ic, ix⟩ := g.waiting_mark dis hi
  obtain ⟨mj, jc, jx⟩ := g.waiting_mark dis hj
  exact ear.unique_mark ord ind two g.edge mi mj ic jc ix jx

omit g [DecidableEq V] in
private theorem small (few : T.card ≤ 1) :
    (otherColours G T a b v).card + (waits a b v T).card ≤ T.card + 1 := by
  have le : (waits a b v T).card ≤ T.card := card_filter_le _ _
  by_cases ht : T.Nonempty
  · obtain ⟨i, hi⟩ := ht
    have sub : otherColours G T a b v ⊆ pair a b i := by
      intro d hd
      obtain ⟨⟨j, hj, _, dj⟩, _⟩ := mem_otherColours.mp hd
      rwa [card_le_one.mp few j hj i hi] at dj
    have two := (card_le_card sub).trans (show (pair a b i).card ≤ 2 from card_le_two)
    by_cases hit : (waits a b v T).Nonempty
    · obtain ⟨j, hj⟩ := hit
      rw [card_le_one.mp few j (mem_filter.mp hj).1 i hi] at hj
      have := one_of_overlap sub (overlap hj)
      omega
    · rw [not_nonempty_iff_eq_empty.mp hit, card_empty]
      have := card_pos.mpr (show T.Nonempty from ⟨i, hi⟩)
      omega
  · rw [not_nonempty_iff_eq_empty.mp ht]
    simp [otherColours, waits]

/-- The contact count q is T.card. Even if the two parts are disjoint
in colour and T has a wait, q ≥ 2 pays for both colours and that wait.
For q ≤ 1 use the entries of the single contact itself. -/
theorem colours_add_waits (ear : Ear G S a b c) (ord : NoncrossingOn G S r)
    (ind : Independent G (markedVertices G S a b))
    (two : 2 ≤ ((survivors G S a b).filter ((J G S a b).Adj c)).card)
    (hs : 2 ≤ S.card) (ha : ProperOn G S a) (hb : ProperOn G S b) (h : StrongWait G S a b) :
    (otherColours G T a b v).card + (waits a b v T).card ≤ T.card + 1 := by
  by_cases few : T.card ≤ 1
  · exact small few
  by_cases dis : Disjoint (pair a b v) (pair a b x)
  · have := g.disjoint_waits ear ord ind two dis
    have := g.colours_le_two hs ha hb h
    omega
  · have := g.intersecting hs ha hb h dis
    have le : (waits a b v T).card ≤ T.card := card_filter_le _ _
    omega

end ContactGroup

/-! ### Summing by J-neighbour -/

omit [DecidableEq K] in
/-- Partition all external neighbours of v. The label of a direct
contact is its representative. A marked contact takes its other end.
No restriction on parallel bypasses is needed here. -/
theorem Ear.contact_groups (ear : Ear G S a b c) (ind : Independent G (markedVertices G S a b))
    (hv : v ∈ part G S a b c) :
    let E := (S \ part G S a b c).filter (G.Adj v)
    let N := (survivors G S a b).filter ((J G S a b).Adj c)
    ∃ p : V → V, Set.MapsTo p (E : Set V) N ∧
      ∀ x ∈ N, ContactGroup G S a b c v x (E.filter (fun i => p i = x)) := by
  intro E N
  have rc := (mem_sdiff.mp ear.mem).1
  have dest (i : V) (hi : i ∈ E) : ∃ x ∈ N, i ∈ part G S a b x ∨
      (Marked G S a b i ∧ (Q G S a b).Adj i c ∧ (Q G S a b).Adj i x) := by
    obtain ⟨he, vi⟩ := mem_filter.mp hi
    obtain ⟨is', out⟩ := mem_sdiff.mp he
    by_cases im : i ∈ markedVertices G S a b
    · have m := mem_marked.mp im
      have ic := (m.adj_iff rc).mpr ⟨v, hv, vi.symm⟩
      obtain ⟨x, ⟨cx, ix⟩, _⟩ := m.other_end ind ear.mem ic
      exact ⟨x, mem_filter.mpr ⟨(J_adj.mp cx).2.2.1, cx⟩, .inr ⟨m, ic, ix⟩⟩
    let x := rep G S a b i
    have rx : x ∈ reps G S a b := mem_image_of_mem _ is'
    have ix : i ∈ part G S a b x := by
      rw [← fibre rx]
      exact mem_partFibre.mpr ⟨is', rfl⟩
    have sx : x ∈ survivors G S a b := by
      refine mem_sdiff.mpr ⟨rx, fun xm => ?_⟩
      rw [(mem_marked.mp xm).single, mem_singleton] at ix
      exact im (ix.symm ▸ xm)
    have ne : c ≠ x := fun eq => out (eq.symm ▸ ix)
    have direct := Q_adj.mpr ⟨rc, rx, ne, v, hv, i, ix, vi⟩
    exact ⟨x, mem_filter.mpr ⟨sx, J_adj.mpr ⟨ne, ear.mem, sx, .inl direct⟩⟩, .inl ix⟩
  have : Nonempty V := ⟨c⟩
  choose! p hp desc using dest
  refine ⟨p, fun i hi => hp i hi, fun x hx => ⟨hv, (mem_filter.mp hx).2, ?_⟩⟩
  intro i hi
  obtain ⟨ie, rfl⟩ := mem_filter.mp hi
  obtain ⟨is', vi⟩ := mem_filter.mp ie
  exact ⟨(mem_sdiff.mp is').1, vi, desc i ie⟩

/-- The colour bound holds for any number of groups. With a second
group the stronger inequality also counts all incident external waits.
Internal neighbours contribute no other colours. -/
theorem Ear.group_counts (ear : Ear G S a b c) (ord : NoncrossingOn G S r)
    (ind : Independent G (markedVertices G S a b)) (hv : v ∈ part G S a b c)
    (hs : 2 ≤ S.card) (ha : ProperOn G S a) (hb : ProperOn G S b) (h : StrongWait G S a b) :
    let E := (S \ part G S a b c).filter (G.Adj v)
    let N := (survivors G S a b).filter ((J G S a b).Adj c)
    (otherColours G S a b v).card ≤ N.card * 2 ∧
    (2 ≤ N.card → (otherColours G S a b v).card + (waits a b v E).card ≤ E.card + N.card) := by
  intro E N
  obtain ⟨p, maps, groups⟩ := ear.contact_groups ind hv
  let F := fun x => E.filter fun i => p i = x
  let C := fun x => otherColours G (F x) a b v
  have cover : otherColours G S a b v ⊆ N.biUnion C := by
    intro d hd
    obtain ⟨⟨u, hu, vu, du⟩, off⟩ := mem_otherColours.mp hd
    have out : u ∉ part G S a b c := by
      intro hc
      have same := (part_eq (mem_part.mp hv).2).symm.trans (part_eq (mem_part.mp hc).2)
      apply off
      rwa [pair_eq same hu]
    have ue : u ∈ E := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu, out⟩, vu⟩
    exact mem_biUnion.mpr ⟨p u, maps ue,
      mem_otherColours.mpr ⟨⟨u, mem_filter.mpr ⟨ue, rfl⟩, vu, du⟩, off⟩⟩
  have colours : (otherColours G S a b v).card ≤ ∑ x ∈ N, (C x).card :=
    (card_le_card cover).trans card_biUnion_le
  refine ⟨(card_le_card cover).trans (card_biUnion_le_card_mul N C 2
    (fun x hx => (groups x hx).colours_le_two hs ha hb h)), ?_⟩
  intro two
  have contacts : E.card = ∑ x ∈ N, (F x).card := card_eq_sum_card_fiberwise maps
  have wm : Set.MapsTo p (waits a b v E : Set V) N := fun _ hu => maps (mem_filter.mp hu).1
  have total : (waits a b v E).card = ∑ x ∈ N, (waits a b v (F x)).card := by
    rw [card_eq_sum_card_fiberwise wm]
    refine sum_congr rfl fun x _ => ?_
    simp only [F, waits, filter_filter, and_comm]
  calc
    _ ≤ (∑ x ∈ N, (C x).card) + ∑ x ∈ N, (waits a b v (F x)).card :=
      Nat.add_le_add colours total.le
    _ = ∑ x ∈ N, ((C x).card + (waits a b v (F x)).card) := sum_add_distrib.symm
    _ ≤ ∑ x ∈ N, ((F x).card + 1) := sum_le_sum fun x hx =>
      (groups x hx).colours_add_waits ear ord ind two hs ha hb h
    _ = _ := by rw [sum_add_distrib, ← contacts]; simp

/-- Under both chain and boundary exclusions the part at any such ear
is nonsingleton. The one-neighbour case uses only the palette bound. -/
theorem Ear.not_singleton (ear : Ear G S a b c) (ord : NoncrossingOn G S r)
    (hs : 2 ≤ S.card) (ha : ProperOn G S a) (hb : ProperOn G S b)
    (h : StrongWait G S a b) (nc : ¬ Chain G S a b) (nc' : ¬ Chain G S b a)
    (nb : ¬ Boundary G S a b) (nb' : ¬ Boundary G S b a) :
    part G S a b c ≠ {c} := by
  intro single
  have ind := marked_independent hs ha hb h nc nc' nb nb'
  obtain ⟨nf, many⟩ := ear.single_forces single hs ha hb h nc nc' nb nb'
  obtain ⟨palette, count⟩ := ear.group_counts ord ind (self_mem ear.active) hs ha hb h
  have large := many.trans (show (waits a b c (S.filter (G.Adj c))).card ≤
    (S.filter (G.Adj c)).card from card_filter_le _ _)
  have two : 2 ≤ ((survivors G S a b).filter ((J G S a b).Adj c)).card := by omega
  have all : (S \ part G S a b c).filter (G.Adj c) = S.filter (G.Adj c) := by
    ext i
    rw [single, mem_filter, mem_sdiff, mem_singleton, mem_filter]
    exact ⟨fun p => ⟨p.1.1, p.2⟩, fun p => ⟨⟨p.1, p.2.ne.symm⟩, p.2⟩⟩
  have bound := count two
  rw [all] at bound
  have := ear.upper
  omega

/-- The dichotomy with a size guarantee for the chosen ear part.
Having just one surviving part is a different case. -/
theorem singleton_or_large_ear (ord : NoncrossingOn G S r)
    (hs : 2 ≤ S.card) (ha : ProperOn G S a) (hb : ProperOn G S b)
    (h : StrongWait G S a b) (nc : ¬ Chain G S a b) (nc' : ¬ Chain G S b a)
    (nb : ¬ Boundary G S a b) (nb' : ¬ Boundary G S b a) :
    (∃ c ∈ survivors G S a b, markedVertices G S a b = ∅ ∧ part G S a b c = S) ∨
    ∃ c, Ear G S a b c ∧ 2 ≤ (part G S a b c).card := by
  rcases singleton_or_ear ord hs ha hb h nc nc' nb nb' with whole | ⟨i, ear⟩
  · exact .inl whole
  refine .inr ⟨i, ear, ?_⟩
  by_contra! small
  exact ear.not_singleton ord hs ha hb h nc nc' nb nb'
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr (self_mem ear.active))
      (by rw [card_singleton]; omega)).symm

end Digon

namespace SingletonEarChecks

private abbrev diamond : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun i _ => i = 0 ∨ i = 2
local instance : DecidableRel diamond.Adj := fun _ _ => inferInstance

/-- The parallel-bypass control from suppression, now including the
drawing and the deletion hypothesis of parallel_le_one. -/
private theorem parallel :
    let M : Finset (Fin 4) := {1, 3}
    let H := suppress diamond univ M
    NoncrossingOn diamond univ Fin.val ∧ Suppressible diamond univ M ∧
    (H.induce ((univ \ M).erase 0 : Set (Fin 4))).Connected ∧
    diamond.Adj 0 2 ∧ (M.filter (fun z => diamond.Adj z 0 ∧ diamond.Adj z 2)).card = 2 ∧
    ((univ \ M).filter (H.Adj 0)).card = 1 := by
  intro M H
  have ord : NoncrossingOn diamond univ Fin.val := by
    refine ⟨Fin.val_injective.injOn, ?_⟩
    intro i j k l _ _ _ _ ij jk kl _ jl
    simp only [diamond, SimpleGraph.fromRel_adj] at jl
    omega
  have sup : Suppressible diamond univ M :=
    ⟨subset_univ _, by unfold Independent; decide +revert, by decide +revert⟩
  have del : (H.induce ((univ \ M).erase 0 : Set (Fin 4))).Connected := by
    rw [show (univ \ M).erase 0 = {2} by simp only [M]; decide]
    refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨⟨2, by simp⟩, ?_⟩
    rintro ⟨i, hi⟩
    have := mem_singleton.mp hi
    subst i
    exact .rfl
  have bound := sup.parallel_le_one (c := 0) (x := 2) (z := 1) (w := 3) ord
    (by simp only [M]; decide) del (by simp only [M]; decide) (by decide) (by simp only [M]; decide)
    (by simp only [M]; decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨ord, sup, del, by decide, by simp only [M]; decide, le_antisymm bound (by simp only [H, M]; decide)⟩

open Digon

private abbrev nextColour (i : Fin 4) := i + 1

/-- All forward cycle edges are waits. -/
private theorem cycle : StrongWait diamond univ id nextColour := by
  have arc : ∀ i : Fin 4, diamond.Adj i (i+1) := by decide
  rintro ⟨T, ⟨x, hx⟩, _, lt, closed⟩
  have step (i : Fin 4) (hi : i ∈ T) : i + 1 ∈ T :=
    closed i hi _ (mem_univ _) (arc i) rfl
  have cover : ∀ i j : Fin 4, j = i ∨ j = i+1 ∨ j = i+1+1 ∨ j = i+1+1+1 := by decide
  refine lt.not_ge (card_le_card ?_)
  intro y _
  have h1 := step _ hx
  have h2 := step _ h1
  have h3 := step _ h2
  rcases cover x y with rfl | rfl | rfl | rfl <;> assumption

/-- The same drawing with actual waits. All digon parts are singletons.
The two parallel marks alone would violate the group inequality. The
second J-neighbour is absent and a singleton payment is available. -/
private theorem coloured_parallel :
    ProperOn diamond univ id ∧ ProperOn diamond univ nextColour ∧
    StrongWait diamond univ id nextColour ∧
    part diamond univ id nextColour 0 = {0} ∧ Ear diamond univ id nextColour 0 ∧
    markedVertices diamond univ id nextColour = {1, 3} ∧
    ContactGroup diamond univ id nextColour 0 0 2 {1, 3} ∧
    (otherColours diamond {1, 3} id nextColour 0).card = 2 ∧
    (waits id nextColour 0 {1, 3}).card = 2 ∧ Boundary diamond univ id nextColour := by
  have proper : ∀ i j, diamond.Adj i j → nextColour i ≠ nextColour j := by decide
  have single (i : Fin 4) : part diamond univ id nextColour i = {i} := by
    have no : ∀ j k, diamond.Adj j k → nextColour j = k → nextColour k ≠ j := by decide
    exact (singleton_iff (mem_univ i)).mpr fun k _ => no i k
  have allReps : reps diamond univ id nextColour = univ := by
    ext i
    exact iff_of_true (single_mem_reps (mem_univ i) (single i)) (mem_univ i)
  have q : Q diamond univ id nextColour = diamond := by
    have fix (i : Fin 4) (_ : i ∈ (univ : Finset (Fin 4))) := rep_single (mem_univ i) (single i)
    ext i j
    rw [Q, partGraph_adj_of_fixed fix]
    simp
  have marks : markedVertices diamond univ id nextColour = {1, 3} := by
    have deg : ∀ i : Fin 4, (univ.filter (diamond.Adj i)).card = 2 ↔
        i ∈ ({1, 3} : Finset (Fin 4)) := by decide
    ext i
    have eq : (reps diamond univ id nextColour).filter ((Q diamond univ id nextColour).Adj i) =
        univ.filter (diamond.Adj i) := by
      ext j
      simp only [mem_filter, allReps, q]
    have size := single_degree (mem_univ i) (single i)
    rw [eq] at size
    rw [mem_marked, ← deg i, size]
    exact ⟨fun m => m.two, fun d => ⟨mem_univ i, single i, d⟩⟩
  have keep : survivors diamond univ id nextColour = univ \ {1, 3} := by
    rw [survivors, allReps, marks]
  have j : J diamond univ id nextColour = suppress diamond univ {1, 3} := by
    rw [J, allReps, marks, q]
  have hc : 0 ∈ survivors diamond univ id nextColour := by rw [keep]; decide
  have ind : Independent diamond (markedVertices diamond univ id nextColour) := by
    rw [marks, Independent]
    decide
  obtain ⟨_, _, del, _, _, deg⟩ := parallel
  have conn : ((J diamond univ id nextColour).induce
      ((survivors diamond univ id nextColour).erase 0 : Set (Fin 4))).Connected := by
    rw [j, keep]
    exact del
  have nb : (survivors diamond univ id nextColour).filter ((J diamond univ id nextColour).Adj 0)
      = (univ \ ({1, 3} : Finset (Fin 4))).filter ((suppress diamond univ {1, 3}).Adj 0) := by
    ext i
    simp only [mem_filter, j, keep]
  obtain ⟨out, omitOne⟩ := reattach ind hc conn
  refine ⟨fun _ _ _ _ e => e.ne, fun i _ k _ => proper i k, cycle, single 0,
    ⟨hc, by rw [nb, deg], by rw [nb, deg]; decide, conn, out, omitOne⟩, marks,
    ⟨self_mem (mem_univ _), by rw [j]; decide, ?_⟩, by decide, by decide, ?_⟩
  · intro i hi
    have both : ∀ k ∈ ({1, 3} : Finset (Fin 4)), diamond.Adj k 0 ∧ diamond.Adj k 2 := by decide
    obtain ⟨e, f⟩ := both i hi
    refine ⟨mem_univ _, e.symm, .inr ⟨mem_marked.mp (by rwa [marks]), ?_, ?_⟩⟩
    · rwa [q]
    · rwa [q]
  · have only : Only diamond univ id nextColour 3 0 :=
      ⟨mem_univ _, mem_univ _, by decide, by decide, fun i _ _ e => e.symm⟩
    by_contra no
    exact (by decide : ¬ (univ.filter (diamond.Adj 0)).card ≤
      (otherColours diamond univ id nextColour 0).card) (only.nonfree no)

end SingletonEarChecks

end AutoMath.OuterplanarRecolouring
