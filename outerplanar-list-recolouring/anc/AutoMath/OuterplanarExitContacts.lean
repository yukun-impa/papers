import AutoMath.OuterplanarSingletonEar
import AutoMath.OuterplanarTerminalSelection

/-!
# Simultaneous contacts at two exits of a digon ear

A connected exterior can be used as one side of an alternating pair
even when its two contact groups have no edge directly between them.
For a marked contact the two groups are the mark and its connected
remainder. For direct contacts they can be the outside digon parts.
-/

namespace AutoMath.OuterplanarRecolouring

open Finset

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {r : V → ℕ}
  {S C O A B X Y : Finset V} {v w x y z : V}

/-- Some original edge joins the two finite sets. -/
def Touches (G : SimpleGraph V) (A X : Finset V) : Prop :=
  ∃ v ∈ A, ∃ x ∈ X, G.Adj v x

theorem Touches.union_connected (e : Touches G A X)
    (ca : (G.induce (A : Set V)).Connected) (cx : (G.induce (X : Set V)).Connected) :
    (G.induce (↑(A ∪ X) : Set V)).Connected := by
  obtain ⟨v, hv, x, hx, vx⟩ := e
  have left : (A : Set V) ≤ (↑(A ∪ X) : Set V) := coe_subset.mpr subset_union_left
  have right : (X : Set V) ≤ (↑(A ∪ X) : Set V) := coe_subset.mpr subset_union_right
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨⟨v, left hv⟩, ?_⟩
  rintro ⟨i, hi⟩
  rcases mem_union.mp hi with h | h
  · exact (ca ⟨v, hv⟩ ⟨i, h⟩).map (G.induceHomOfLE left).toHom
  · have edge : (G.induce (↑(A ∪ X) : Set V)).Adj ⟨v, left hv⟩ ⟨x, right hx⟩ := vx
    exact edge.reachable.trans ((cx ⟨x, hx⟩ ⟨i, h⟩).map (G.induceHomOfLE right).toHom)

omit [DecidableEq V] in
private theorem connectedSingleton (v : V) :
    (G.induce (↑({v} : Finset V) : Set V)).Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    ⟨⟨v, mem_singleton_self v⟩, ?_⟩
  rintro ⟨x, hx⟩
  have := mem_singleton.mp hx
  subst x
  exact .rfl

/-- Two disjoint connected subsets on each side of a connected cut
cannot have all four cross contacts. The two sets on a side need not
exhaust it, nor touch one another. In particular this forbids four
disjoint connected sets with all six pairwise contacts. -/
theorem NoncrossingOn.no_simultaneous_contacts (ord : NoncrossingOn G S r)
    (sc : C ⊆ S) (so : O ⊆ S) (dis : Disjoint C O)
    (cc : (G.induce (C : Set V)).Connected) (co : (G.induce (O : Set V)).Connected)
    (ac : A ⊆ C) (bc : B ⊆ C) (ab : Disjoint A B)
    (ca : (G.induce (A : Set V)).Connected) (cb : (G.induce (B : Set V)).Connected)
    (xo : X ⊆ O) (yo : Y ⊆ O) (xy : Disjoint X Y)
    (cx : (G.induce (X : Set V)).Connected) (cy : (G.induce (Y : Set V)).Connected)
    (ax : Touches G A X) (ay : Touches G A Y)
    (bx : Touches G B X) (by' : Touches G B Y) : False := by
  obtain ⟨v, hv, x, hx, _⟩ := id ax
  obtain ⟨w, hw, y, hy, _⟩ := id by'
  obtain ⟨t, h, first⟩ := ord.exists_first (sc (ac hv))
  -- Choose the earlier outside representative x after cutting at v.
  have impossible {X Y : Finset V} {x y : V}
      (xo : X ⊆ O) (yo : Y ⊆ O) (xy : Disjoint X Y)
      (cx : (G.induce (X : Set V)).Connected) (cy : (G.induce (Y : Set V)).Connected)
      (ax : Touches G A X) (ay : Touches G A Y)
      (bx : Touches G B X) (by' : Touches G B Y)
      (hx : x ∈ X) (hy : y ∈ Y) (lt : t x < t y) : False := by
    have vw := lt_of_le_of_ne (first w (sc (bc hw))) (h.inj.ne (sc (ac hv)) (sc (bc hw))
      (fun eq => disjoint_left.mp ab (eq ▸ hv) hw))
    have vx := lt_of_le_of_ne (first x (so (xo hx))) (h.inj.ne (sc (ac hv)) (so (xo hx))
      (fun eq => disjoint_left.mp dis (ac hv) (eq.symm ▸ xo hx)))
    have wx := h.inj.ne (sc (bc hw)) (so (xo hx))
      (fun eq => disjoint_left.mp dis (bc hw) (eq.symm ▸ xo hx))
    have wy := h.inj.ne (sc (bc hw)) (so (yo hy))
      (fun eq => disjoint_left.mp dis (bc hw) (eq.symm ▸ yo hy))
    rcases lt_or_gt_of_ne wx with before | after
    · have d : Disjoint (A ∪ X) (B ∪ Y) :=
        disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨ab, dis.mono ac yo⟩,
          disjoint_union_right.mpr ⟨dis.symm.mono xo bc, xy⟩⟩
      exact h.no_alternation (union_subset (ac.trans sc) (xo.trans so))
        (union_subset (bc.trans sc) (yo.trans so)) d (ax.union_connected ca cx)
        (by'.union_connected cb cy) (mem_union_left _ hv) (mem_union_left _ hw)
        (mem_union_right _ hx) (mem_union_right _ hy) vw before lt
    rcases lt_or_gt_of_ne wy with before | after'
    · exact h.no_alternation sc so dis cc co (ac hv) (xo hx) (bc hw) (yo hy) vx after before
    · have d : Disjoint (A ∪ Y) (B ∪ X) :=
        disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨ab, dis.mono ac xo⟩,
          disjoint_union_right.mpr ⟨dis.symm.mono yo bc, xy.symm⟩⟩
      exact h.no_alternation (union_subset (ac.trans sc) (yo.trans so))
        (union_subset (bc.trans sc) (xo.trans so)) d (ay.union_connected ca cy)
        (bx.union_connected cb cx) (mem_union_left _ hv) (mem_union_right _ hx)
        (mem_union_right _ hy) (mem_union_left _ hw) vx lt after'
  have ne := h.inj.ne (so (xo hx)) (so (yo hy)) (fun eq => disjoint_left.mp xy (eq ▸ hx) hy)
  rcases lt_or_gt_of_ne ne with lt | lt
  · exact impossible xo yo xy cx cy ax ay bx by' hx hy lt
  · exact impossible yo xo xy.symm cy cx ay ax by' bx hy hx lt

/-- The special case of four pairwise adjacent connected branch sets. -/
theorem NoncrossingOn.no_four_branches (ord : NoncrossingOn G S r)
    (left : A ∪ B ⊆ S) (right : X ∪ Y ⊆ S) (dis : Disjoint (A ∪ B) (X ∪ Y))
    (ab : Disjoint A B) (xy : Disjoint X Y)
    (ca : (G.induce (A : Set V)).Connected) (cb : (G.induce (B : Set V)).Connected)
    (cx : (G.induce (X : Set V)).Connected) (cy : (G.induce (Y : Set V)).Connected)
    (e : Touches G A B) (f : Touches G X Y)
    (ax : Touches G A X) (ay : Touches G A Y)
    (bx : Touches G B X) (by' : Touches G B Y) : False :=
  ord.no_simultaneous_contacts left right dis (e.union_connected ca cb) (f.union_connected cx cy)
    subset_union_left subset_union_right ab ca cb subset_union_left subset_union_right xy cx cy
    ax ay bx by'

/-- Deleting a non-cut leaves just one rooted side, with a neighbour
of the deleted vertex. The statement includes nonemptiness. -/
private theorem neighbourAfterErase (cc : (G.induce (C : Set V)).Connected)
    (hv : v ∈ C) (del : (G.induce (C.erase v : Set V)).Connected) :
    ∃ x ∈ C.erase v, G.Adj v x := by
  have side : RootedSide G C v (C.erase v) :=
    ⟨hv, Subset.refl _, del, fun _ _ _ hy _ => by rw [insert_erase hv]; exact hy⟩
  exact side.neighbour cc

namespace Digon

variable {K : Type} {a b : V → K} {c i o : V}

/-- Either exit can be used to avoid any one prescribed vertex. -/
theorem ExitWitness.avoid (ev : ExitWitness G S C a b v) (z : V) :
    ∃ x ∈ (S \ C).erase z, G.Adj v x := by
  obtain ⟨x, hx, y, hy, ne, e, _, f, _⟩ := ev.exits
  by_cases eq : x = z
  · exact ⟨y, mem_erase.mpr ⟨eq ▸ ne.symm, hy⟩, f⟩
  exact ⟨x, mem_erase.mpr ⟨eq, hx⟩, e⟩

/-- In any connected part with a connected exterior, a contact z at
one witness cannot also touch the rest of the part if it leaves the
exterior connected. Both witnesses can avoid z, possibly using the
same outside vertex. -/
theorem ExitWitness.no_second_contact (ev : ExitWitness G S C a b v)
    (ew : ExitWitness G S C a b w) (ne : v ≠ w)
    (ord : NoncrossingOn G S r) (sub : C ⊆ S) (cc : (G.induce (C : Set V)).Connected)
    (co : (G.induce (↑(S \ C) : Set V)).Connected) (hz : z ∈ S \ C)
    (del : (G.induce ((S \ C).erase z : Set V)).Connected) (vz : G.Adj v z) :
    ¬ ∃ u ∈ C.erase v, G.Adj z u := by
  rintro ⟨u, hu, zu⟩
  obtain ⟨i, hi, vi⟩ := neighbourAfterErase cc ev.mem ev.noncut
  obtain ⟨j, hj, zj⟩ := neighbourAfterErase co hz del
  obtain ⟨x, hx, vx⟩ := ev.avoid z
  obtain ⟨y, hy, wy⟩ := ew.avoid z
  have left : {v} ∪ C.erase v ⊆ C :=
    union_subset (singleton_subset_iff.mpr ev.mem) (erase_subset _ _)
  have right : {z} ∪ (S \ C).erase z ⊆ S \ C :=
    union_subset (singleton_subset_iff.mpr hz) (erase_subset _ _)
  have dis : Disjoint C (S \ C) := disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 h
  exact ord.no_four_branches (left.trans sub) (right.trans sdiff_subset) (dis.mono left right)
    (by simp) (by simp) (connectedSingleton v) ev.noncut (connectedSingleton z) del
    ⟨v, by simp, i, hi, vi⟩ ⟨z, by simp, j, hj, zj⟩
    ⟨v, by simp, z, by simp, vz⟩ ⟨v, by simp, x, hx, vx⟩
    ⟨u, hu, z, by simp, zu.symm⟩ ⟨w, mem_erase.mpr ⟨ne.symm, ew.mem⟩, y, hy, wy⟩

variable [DecidableRel G.Adj]

/-- Uniqueness is required only among contacts in the one part,
irrespective of its size or the number of contacts on the other side. -/
theorem Marked.only_of_unique_contact (m : Marked G S a b z) (s : Sides G S a b z i o)
    (hv : v ∈ S) (e : G.Adj z v) (out : b z = a v)
    (unique : ∀ x ∈ part G S a b v, G.Adj z x → x = v) : Only G S a b z v := by
  refine ⟨m.mem, hv, e, out, ?_⟩
  intro x hx ex eq
  have same := (m.out_part s hv e out).trans (m.out_part s hx ex eq).symm
  exact unique x ((part_eq_iff hx).mp same) ex

variable [DecidableEq K]

/-- At a free contact of a mark, the mark must touch the same part
again. Reverse the orientation when v waits for z. -/
theorem Marked.second_contact (m : Marked G S a b z) (hs : 2 ≤ S.card)
    (ha : ProperOn G S a) (hb : ProperOn G S b) (h : StrongWait G S a b)
    (nb : ¬ Boundary G S a b) (nr : ¬ Boundary G S b a)
    (hv : v ∈ S) (e : G.Adj z v)
    (few : (otherColours G S a b v).card < (S.filter (G.Adj v)).card) :
    ∃ u ∈ (part G S a b v).erase v, G.Adj z u := by
  by_contra none
  have unique (x : V) (hx : x ∈ part G S a b v) (edge : G.Adj z x) : x = v :=
    Classical.byContradiction fun ne => none ⟨x, mem_erase.mpr ⟨ne, hx⟩, edge⟩
  obtain ⟨_, _, s⟩ := m.sides ha hb hs h
  rcases s.cover v hv e with ⟨_, inc⟩ | ⟨_, out⟩
  · have only := m.reverse.only_of_unique_contact s.reverse hv e inc.symm
      (by rw [part_reverse]; exact unique)
    have free : FreeOn G S a b {v} := fun x hx => (mem_singleton.mp hx).symm ▸ few
    exact (only.nonfree nr).not_gt (free.reverse v (mem_singleton_self _))
  · exact ((m.only_of_unique_contact s hv e out unique).nonfree nb).not_gt few

/-- A mark adjacent to the first witness is impossible. Only freeness
at this witness is used. The exterior deletion is supplied by the ear's
reattachment theorem, with no restriction on parallel bypasses. -/
theorem Ear.no_marked_contact (ear : Ear G S a b c)
    (ord : NoncrossingOn G S r) (hs : 2 ≤ S.card)
    (ha : ProperOn G S a) (hb : ProperOn G S b) (h : StrongWait G S a b)
    (nb : ¬ Boundary G S a b) (nr : ¬ Boundary G S b a)
    (ev : ExitWitness G S (part G S a b c) a b v)
    (ew : ExitWitness G S (part G S a b c) a b w) (ne : v ≠ w)
    (few : (otherColours G S a b v).card < (S.filter (G.Adj v)).card)
    (vz : G.Adj v z) : ¬ Marked G S a b z := by
  intro m
  have same := part_eq (mem_part.mp ev.mem).2
  have hz : z ∈ S \ part G S a b c := by
    refine mem_sdiff.mpr ⟨m.mem, fun inside => ?_⟩
    exact external m.single (part_subset ev.mem) vz.symm
      ((part_eq (mem_part.mp inside).2).symm.trans same)
  have del := ear.omit_mark z m ⟨v, ev.mem, vz.symm⟩
  have second := m.second_contact hs ha hb h nb nr (part_subset ev.mem) vz.symm few
  rw [← same] at second
  exact ev.no_second_contact ew ne ord part_subset (part_connected ear.active) ear.outside hz
    del vz second

/-! ### The outside groups as connected sets in the original graph -/

section Groups

omit [DecidableEq K]

/-- All direct vertices of x together with every mark on a c–x bypass.
No choice of representative for a bypass is needed. -/
noncomputable def outsideGroup (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (a b : V → K) (c x : V) : Finset V :=
  part G S a b x ∪ (markedVertices G S a b).filter
    (fun z => (Q G S a b).Adj z c ∧ (Q G S a b).Adj z x)

theorem mem_outsideGroup : z ∈ outsideGroup G S a b c x ↔
    z ∈ part G S a b x ∨ (Marked G S a b z ∧
      (Q G S a b).Adj z c ∧ (Q G S a b).Adj z x) := by
  rw [outsideGroup, mem_union, mem_filter, mem_marked]

theorem ContactGroup.subset_outsideGroup (g : ContactGroup G S a b c v x A) :
    A ⊆ outsideGroup G S a b c x :=
  fun _ hi => mem_outsideGroup.mpr (g.cover _ hi).2.2

theorem outsideGroup_connected (edge : (J G S a b).Adj c x) :
    (G.induce (outsideGroup G S a b c x : Set V)).Connected := by
  have rx := (mem_sdiff.mp (J_adj.mp edge).2.2.1).1
  have hx := (rep_parts.rep rx).1
  let X := outsideGroup G S a b c x
  have sub : (part G S a b x : Set V) ≤ (X : Set V) :=
    coe_subset.mpr (show part G S a b x ⊆ X from subset_union_left)
  let root : (X : Set V) := ⟨x, sub (self_mem hx)⟩
  have direct (i : V) (hi : i ∈ part G S a b x) :
      (G.induce (X : Set V)).Reachable root ⟨i, sub hi⟩ :=
    (part_connected hx ⟨x, self_mem hx⟩ ⟨i, hi⟩).map (G.induceHomOfLE sub).toHom
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨root, ?_⟩
  rintro ⟨z, hz⟩
  rcases mem_outsideGroup.mp hz with d | ⟨m, _, zx⟩
  · exact direct _ d
  obtain ⟨i, hi, zi⟩ := (m.adj_iff rx).mp zx
  exact (direct i hi).trans (SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr zi.symm))

private theorem survivor_ne_mark (hx : x ∈ survivors G S a b)
    (hz : z ∈ part G S a b x) (m : Marked G S a b z) : False := by
  rw [← fibre (mem_sdiff.mp hx).1] at hz
  have eq := (rep_single m.mem m.single).symm.trans (mem_partFibre.mp hz).2
  exact (mem_sdiff.mp hx).2 (eq ▸ mem_marked.mpr m)

private theorem distinct_fibres (hx : x ∈ survivors G S a b)
    (hy : y ∈ survivors G S a b) (ne : x ≠ y) :
    Disjoint (part G S a b x) (part G S a b y) := by
  rw [← fibre (mem_sdiff.mp hx).1, ← fibre (mem_sdiff.mp hy).1]
  exact disjoint_left.mpr fun _ i j =>
    ne ((mem_partFibre.mp i).2.symm.trans (mem_partFibre.mp j).2)

theorem outsideGroup_subset (edge : (J G S a b).Adj c x) :
    outsideGroup G S a b c x ⊆ S \ part G S a b c := by
  obtain ⟨ne, hc, hx, _⟩ := J_adj.mp edge
  intro z hz
  rcases mem_outsideGroup.mp hz with d | ⟨m, _⟩
  · exact mem_sdiff.mpr ⟨part_subset d,
      disjoint_left.mp (distinct_fibres hc hx ne).symm d⟩
  · exact mem_sdiff.mpr ⟨m.mem, fun h => survivor_ne_mark hc h m⟩

theorem outsideGroup_disjoint (ind : Independent G (markedVertices G S a b))
    (ex : (J G S a b).Adj c x) (ey : (J G S a b).Adj c y) (ne : x ≠ y) :
    Disjoint (outsideGroup G S a b c x) (outsideGroup G S a b c y) := by
  have hx := (J_adj.mp ex).2.2.1
  have hy := (J_adj.mp ey).2.2.1
  refine disjoint_left.mpr ?_
  intro z zx zy
  rcases mem_outsideGroup.mp zx with dx | ⟨m, e, f⟩ <;>
    rcases mem_outsideGroup.mp zy with dy | ⟨n, _, g⟩
  · exact disjoint_left.mp (distinct_fibres hx hy ne) dx dy
  · exact survivor_ne_mark hx dx n
  · exact survivor_ne_mark hy dy m
  · exact ne ((m.other_end ind (J_adj.mp ex).2.1 e).unique ⟨ex, f⟩ ⟨ey, g⟩)

/-- If v reaches two groups, no connected subset of C minus v can reach
both. This also handles contacts through intermediate marks, for use in
the freeness argument at a possible cut vertex. -/
theorem Ear.no_shared_groups (ear : Ear G S a b c) (ord : NoncrossingOn G S r)
    (ind : Independent G (markedVertices G S a b))
    (hv : v ∈ part G S a b c) (sub : B ⊆ (part G S a b c).erase v)
    (cb : (G.induce (B : Set V)).Connected)
    (ex : (J G S a b).Adj c x) (ey : (J G S a b).Adj c y) (ne : x ≠ y)
    (vx : ∃ u ∈ outsideGroup G S a b c x, G.Adj v u)
    (vy : ∃ u ∈ outsideGroup G S a b c y, G.Adj v u)
    (bx : Touches G B (outsideGroup G S a b c x))
    (by' : Touches G B (outsideGroup G S a b c y)) : False := by
  have dis : Disjoint (part G S a b c) (S \ part G S a b c) :=
    disjoint_left.mpr fun _ i j => (mem_sdiff.mp j).2 i
  have vb : Disjoint ({v} : Finset V) B := by
    exact disjoint_left.mpr fun _ i j => (mem_erase.mp (sub j)).1 (mem_singleton.mp i)
  exact ord.no_simultaneous_contacts part_subset sdiff_subset dis
    (part_connected ear.active) ear.outside (singleton_subset_iff.mpr hv)
    (sub.trans (erase_subset _ _)) vb (connectedSingleton v) cb
    (outsideGroup_subset ex) (outsideGroup_subset ey) (outsideGroup_disjoint ind ex ey ne)
    (outsideGroup_connected ex) (outsideGroup_connected ey)
    ⟨v, mem_singleton_self _, vx⟩ ⟨v, mem_singleton_self _, vy⟩ bx by'

end Groups

/-! ### Two direct witnesses exhaust the same two groups -/

/-- If no marked vertex meets a witness, its two waiting neighbours
represent *all* J-neighbours of the ear. -/
theorem Ear.direct_groups (ear : Ear G S a b c)
    (ind : Independent G (markedVertices G S a b)) (hb : ProperOn G S b)
    (ev : ExitWitness G S (part G S a b c) a b v)
    (direct : ∀ z, G.Adj v z → ¬ Marked G S a b z) :
    let N := (survivors G S a b).filter ((J G S a b).Adj c)
    N.card = 2 ∧ ∀ i ∈ N, ∃ u ∈ part G S a b i, G.Adj v u := by
  intro N
  obtain ⟨p, maps, groups⟩ := ear.contact_groups ind ev.mem
  have contact (i : V) (hi : i ∈ S \ part G S a b c) (vi : G.Adj v i) :
      p i ∈ N ∧ i ∈ part G S a b (p i) := by
    have ie := mem_filter.mpr ⟨hi, vi⟩
    have dest := maps ie
    have cover := (groups (p i) dest).cover i (mem_filter.mpr ⟨ie, rfl⟩)
    exact ⟨dest, cover.2.2.resolve_right fun h => direct i vi h.1⟩
  obtain ⟨x, hx, y, hy, diff, vx, _, vy, _⟩ := ev.distinct_parts rfl hb
  obtain ⟨nx, px⟩ := contact x hx vx
  obtain ⟨ny, py⟩ := contact y hy vy
  have ne : p x ≠ p y := by
    intro eq
    rw [eq] at px
    exact diff ((part_eq (mem_part.mp px).2).symm.trans (part_eq (mem_part.mp py).2))
  have size : ({p x, p y} : Finset V).card = 2 := by simp [ne]
  have all : {p x, p y} = N := eq_of_subset_of_card_le
    (insert_subset_iff.mpr ⟨nx, singleton_subset_iff.mpr ny⟩) (size.symm ▸ ear.upper)
  refine ⟨all ▸ size, ?_⟩
  intro i hi
  rw [← all, mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact ⟨x, px, vx⟩
  · exact ⟨y, py, vy⟩

/-- Two witnesses with only direct contacts would meet the same
two groups, one from each side of the first witness's deletion. -/
theorem Ear.no_two_direct (ear : Ear G S a b c)
    (ord : NoncrossingOn G S r) (ind : Independent G (markedVertices G S a b))
    (hb : ProperOn G S b)
    (ev : ExitWitness G S (part G S a b c) a b v)
    (ew : ExitWitness G S (part G S a b c) a b w) (ne : v ≠ w)
    (dv : ∀ z, G.Adj v z → ¬ Marked G S a b z)
    (dw : ∀ z, G.Adj w z → ¬ Marked G S a b z) : False := by
  obtain ⟨two, tv⟩ := ear.direct_groups ind hb ev dv
  obtain ⟨_, tw⟩ := ear.direct_groups ind hb ew dw
  obtain ⟨x, hx, y, hy, diff⟩ := one_lt_card.mp (lt_of_lt_of_eq (by decide : 1 < 2) two.symm)
  have hit {u i : V} (d : ∃ z ∈ part G S a b i, G.Adj u z) :
      ∃ z ∈ outsideGroup G S a b c i, G.Adj u z := by
    obtain ⟨z, hz, e⟩ := d
    exact ⟨z, mem_outsideGroup.mpr (.inl hz), e⟩
  have rest := mem_erase.mpr ⟨ne.symm, ew.mem⟩
  exact ear.no_shared_groups ord ind ev.mem (Subset.refl _) ev.noncut
    (mem_filter.mp hx).2 (mem_filter.mp hy).2 diff (hit (tv x hx)) (hit (tv y hy))
    ⟨w, rest, hit (tw x hx)⟩ ⟨w, rest, hit (tw y hy)⟩

/-- An exit witness already has enough *external* waits to certify
its own freeness. The nonempty connected deletion gives an additional
internal neighbour, even for a part of order two. -/
theorem Ear.exit_free (ear : Ear G S a b c)
    (ord : NoncrossingOn G S r) (ind : Independent G (markedVertices G S a b))
    (hs : 2 ≤ S.card) (ha : ProperOn G S a) (hb : ProperOn G S b) (h : StrongWait G S a b)
    (ev : ExitWitness G S (part G S a b c) a b v) :
    (otherColours G S a b v).card < (S.filter (G.Adj v)).card := by
  let E := (S \ part G S a b c).filter (G.Adj v)
  obtain ⟨i, hi, vi⟩ := neighbourAfterErase (part_connected ear.active) ev.mem ev.noncut
  have strict : E ⊂ S.filter (G.Adj v) := by
    refine ⟨filter_subset_filter _ sdiff_subset, fun sub => ?_⟩
    have inside := mem_of_mem_erase hi
    have out := sub (mem_filter.mpr ⟨part_subset inside, vi⟩)
    exact (mem_sdiff.mp (mem_filter.mp out).1).2 inside
  obtain ⟨x, hx, y, hy, diff, vx, out, vy, inc⟩ := ev.exits
  have many : 1 < (waits a b v E).card := one_lt_card.mpr
    ⟨x, mem_filter.mpr ⟨mem_filter.mpr ⟨hx, vx⟩, .inl out⟩,
     y, mem_filter.mpr ⟨mem_filter.mpr ⟨hy, vy⟩, .inr inc⟩, diff⟩
  obtain ⟨palette, count⟩ := ear.group_counts ord ind ev.mem hs ha hb h
  have lower := many.trans_le (show (waits a b v E).card ≤ E.card from card_filter_le _ _)
  apply lt_of_le_of_lt _ (card_lt_card strict)
  have upper := ear.upper
  by_cases two : 2 ≤ ((survivors G S a b).filter ((J G S a b).Adj c)).card
  · have sum := count two
    dsimp only [E] at many ⊢
    omega
  · omega

/-- Under the no-payment hypotheses an ear has at most one exit witness.
Freeness at each witness follows from its exits. The general estimates
in PartFree enter later, in the terminal selection step. -/
theorem Ear.no_two_witnesses (ear : Ear G S a b c)
    (ord : NoncrossingOn G S r) (hs : 2 ≤ S.card)
    (ha : ProperOn G S a) (hb : ProperOn G S b) (h : StrongWait G S a b)
    (nc : ¬ Chain G S a b) (nc' : ¬ Chain G S b a)
    (nb : ¬ Boundary G S a b) (nr : ¬ Boundary G S b a)
    (ev : ExitWitness G S (part G S a b c) a b v)
    (ew : ExitWitness G S (part G S a b c) a b w) : v = w := by
  by_contra ne
  have ind := marked_independent hs ha hb h nc nc' nb nr
  exact ear.no_two_direct ord ind hb ev ew ne
    (fun _ => ear.no_marked_contact ord hs ha hb h nb nr ev ew ne
      (ear.exit_free ord ind hs ha hb h ev))
    (fun _ => ear.no_marked_contact ord hs ha hb h nb nr ew ev (Ne.symm ne)
      (ear.exit_free ord ind hs ha hb h ew))

/-- Apply terminal selection to the given nonsingleton ear. -/
theorem Ear.not_partFree (ear : Ear G S a b c) (size : 2 ≤ (part G S a b c).card)
    (ord : NoncrossingOn G S r) (hs : 2 ≤ S.card)
    (ha : ProperOn G S a) (hb : ProperOn G S b) (h : StrongWait G S a b)
    (nc : ¬ Chain G S a b) (nc' : ¬ Chain G S b a)
    (nb : ¬ Boundary G S a b) (nr : ¬ Boundary G S b a) :
    ¬ PartFree G S (part G S a b c) a b := by
  intro free
  obtain ⟨v, w, ne, ev, ew⟩ := two_witnesses rfl size ord ha hb free nb nr ear.outside
  exact ne (ear.no_two_witnesses ord hs ha hb h nc nc' nb nr ev ew)

/-- The remaining alternatives for a counterexample to the boundary
criterion. A single surviving part has empty exterior. -/
theorem whole_or_nonfree_ear (ord : NoncrossingOn G S r) (hs : 2 ≤ S.card)
    (ha : ProperOn G S a) (hb : ProperOn G S b) (h : StrongWait G S a b)
    (nc : ¬ Chain G S a b) (nc' : ¬ Chain G S b a)
    (nb : ¬ Boundary G S a b) (nr : ¬ Boundary G S b a) :
    (∃ c ∈ survivors G S a b, markedVertices G S a b = ∅ ∧ part G S a b c = S) ∨
    ∃ c, Ear G S a b c ∧ 2 ≤ (part G S a b c).card ∧ ¬ PartFree G S (part G S a b c) a b := by
  rcases singleton_or_large_ear ord hs ha hb h nc nc' nb nr with whole | ⟨c, ear, size⟩
  · exact .inl whole
  exact .inr ⟨c, ear, size, ear.not_partFree size ord hs ha hb h nc nc' nb nr⟩

/-! ### Controls -/

namespace ExitChecks

/-- Even with all the freeness estimates and non-cut vertices, the
single part of the two-vertex swap fails the exterior hypothesis. -/
private theorem emptyExterior :
    let H := (⊤ : SimpleGraph (Fin 2))
    let a := fun i : Fin 2 => i.val
    let b := fun i : Fin 2 => 1 - i.val
    let C := part H univ a b 0
    C = univ ∧ PartFree H univ C a b ∧
      ¬ (H.induce (↑(univ \ C) : Set (Fin 2))).Connected ∧
      ¬ Ear H univ a b 0 ∧ ¬ ∃ v, ExitWitness H univ C a b v := by
  intro H a b C
  have step : (graph H univ a b).Adj 0 1 :=
    ⟨mem_univ _, mem_univ _, by decide, rfl, rfl⟩
  have whole : C = univ := by
    refine Subset.antisymm part_subset ?_
    intro i hi
    fin_cases i
    · exact self_mem (mem_univ _)
    · exact mem_part.mpr ⟨mem_univ _, step.reachable⟩
  have free : FreeOn H univ a b univ := by unfold FreeOn; decide
  have empty : ¬ (H.induce (↑(univ \ C) : Set (Fin 2))).Connected := by
    intro co
    obtain ⟨⟨v, hv⟩⟩ := co.nonempty
    simp [whole] at hv
  refine ⟨whole, ⟨fun i _ _ => free i (mem_univ _), fun i _ _ => free i (mem_univ _),
    fun _ _ _ i _ _ => free i (mem_univ _)⟩, empty, fun e => empty e.outside, ?_⟩
  rintro ⟨i, ev⟩
  obtain ⟨x, hx, _⟩ := ev.exits
  simp [whole] at hx

/-- A hexagon with chords 02 and 35. The two digons are 05 and 23.
Each of 1 and 4 gives a separate bypass between the same pair of parts. -/
private abbrev hex : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun i j =>
    j.val = i.val + 1 ∨ (i = 0 ∧ (j = 2 ∨ j = 5)) ∨ (i = 3 ∧ j = 5)

local instance : DecidableRel hex.Adj := fun _ _ => inferInstance

private abbrev first : Fin 6 → ℕ := ![0, 2, 1, 2, 0, 1]
private abbrev last : Fin 6 → ℕ := ![1, 0, 2, 1, 2, 0]
private abbrev left : Finset (Fin 6) := {0, 5}
private abbrev right : Finset (Fin 6) := {2, 3}

private theorem drawing : NoncrossingOn hex univ Fin.val := by
  refine ⟨Fin.val_injective.injOn, ?_⟩
  intro i j k l _ _ _ _ ij jk kl ik jl
  simp only [hex, SimpleGraph.fromRel_adj] at ik jl
  omega

private theorem proper : ProperOn hex univ first ∧ ProperOn hex univ last := by
  have h : ∀ i j, hex.Adj i j → first i ≠ first j ∧ last i ≠ last j := by decide
  exact ⟨fun i _ j _ e => (h i j e).1, fun i _ j _ e => (h i j e).2⟩

private theorem strong : StrongWait hex univ first last := by
  rintro ⟨T, ⟨x, hx⟩, _, lt, closed⟩
  have step (i j : Fin 6) (e : hex.Adj i j) (wait : last i = first j) (hi : i ∈ T) : j ∈ T :=
    closed i hi j (mem_univ _) e wait
  have tri (i j k : Fin 6) (ij : i ∈ T → j ∈ T) (jk : j ∈ T → k ∈ T)
      (ki : k ∈ T → i ∈ T) : (j ∈ T ↔ i ∈ T) ∧ (k ∈ T ↔ i ∈ T) :=
    ⟨⟨ki ∘ jk, ij⟩, ⟨ki, jk ∘ ij⟩⟩
  obtain ⟨two, one⟩ := tri 0 2 1 (step 0 2 (by decide) rfl)
    (step 2 1 (by decide) rfl) (step 1 0 (by decide) rfl)
  obtain ⟨four, three⟩ := tri 5 4 3 (step 5 4 (by decide) rfl)
    (step 4 3 (by decide) rfl) (step 3 5 (by decide) rfl)
  have five : 5 ∈ T ↔ 0 ∈ T := ⟨step 5 0 (by decide) rfl, step 0 5 (by decide) rfl⟩
  have all (i : Fin 6) : i ∈ T ↔ 0 ∈ T := by
    fin_cases i
    · rfl
    · exact one
    · exact two
    · exact three.trans five
    · exact four.trans five
    · exact five
  exact lt.not_ge (card_le_card (fun i _ => (all i).mpr ((all x).mp hx)))

private theorem parts :
    part hex univ first last 0 = left ∧ part hex univ first last 2 = right := by
  have step (i j : Fin 6) (ij : hex.Adj i j) (p : last i = first j) (q : last j = first i)
      (cover : ∀ k, pair first last i = pair first last k → k = i ∨ k = j) :
      part hex univ first last i = {i, j} := by
    have e : (graph hex univ first last).Adj i j := ⟨mem_univ _, mem_univ _, ij, p, q⟩
    refine Subset.antisymm ?_ (insert_subset_iff.mpr ⟨self_mem (mem_univ _),
      singleton_subset_iff.mpr (mem_part.mpr ⟨mem_univ _, e.reachable⟩)⟩)
    intro k hk
    rw [mem_insert, mem_singleton]
    exact cover k (pair_eq (part_eq (mem_part.mp hk).2) (mem_univ k))
  exact ⟨step 0 5 (by decide) rfl rfl (by decide), step 2 3 (by decide) rfl rfl (by decide)⟩

private theorem marks : markedVertices hex univ first last = {1, 4} := by
  have exactSingle : ∀ z : Fin 6, z ∈ ({1, 4} : Finset (Fin 6)) ↔
      ∀ i, hex.Adj z i → last z = first i → last i ≠ first z := by decide
  have cover : ∀ z ∈ ({1, 4} : Finset (Fin 6)), ∃ i j, ∀ k, hex.Adj z k → k = i ∨ k = j := by
    decide
  ext z
  have sing : part hex univ first last z = {z} ↔ z ∈ ({1, 4} : Finset (Fin 6)) := by
    rw [singleton_iff (mem_univ _), exactSingle]
    simp only [mem_univ, forall_const]
  rw [mem_marked]
  refine ⟨fun m => sing.mp m.single, fun hz => ⟨mem_univ _, sing.mpr hz, le_antisymm ?_ ?_⟩⟩
  · obtain ⟨i, j, all⟩ := cover z hz
    have sub : neighbourParts hex univ first last z ⊆
        {part hex univ first last i, part hex univ first last j} := by
      intro T hT
      obtain ⟨_, k, _, e, rfl⟩ := mem_neighbourParts.mp hT
      rcases all k e with rfl | rfl <;> simp
    exact (card_le_card sub).trans card_le_two
  · exact two_le_neighbourParts proper.1 (by simp) strong (mem_univ _) (sing.mpr hz)

private theorem parallel_ear :
    ∃ c x, Ear hex univ first last c ∧ part hex univ first last c = left ∧
      part hex univ first last x = right ∧ (J hex univ first last).Adj c x ∧
      outsideGroup hex univ first last c x = univ \ left ∧
      ((survivors hex univ first last).filter ((J hex univ first last).Adj c)) = {x} := by
  let c := rep hex univ first last 0
  let x := rep hex univ first last 2
  have rc : c ∈ reps hex univ first last := mem_image_of_mem _ (mem_univ 0)
  have rx : x ∈ reps hex univ first last := mem_image_of_mem _ (mem_univ 2)
  have pc : part hex univ first last c = left :=
    (fibre rc).symm.trans ((fibre_rep (G := hex) (a := first) (b := last) (mem_univ 0)).trans parts.1)
  have px : part hex univ first last x = right :=
    (fibre rx).symm.trans ((fibre_rep (G := hex) (a := first) (b := last) (mem_univ 2)).trans parts.2)
  have ne : c ≠ x := by
    intro eq
    rw [eq, px] at pc
    exact (by decide : right ≠ left) pc
  have hc : c ∈ survivors hex univ first last := by
    refine mem_sdiff.mpr ⟨rc, fun h => ?_⟩
    have l : c ∈ left := parts.1 ▸ rep_mem (G := hex) (a := first) (b := last) (mem_univ 0)
    rw [marks] at h
    exact disjoint_left.mp (by decide : Disjoint left ({1, 4} : Finset (Fin 6))) l h
  have hx : x ∈ survivors hex univ first last := by
    refine mem_sdiff.mpr ⟨rx, fun h => ?_⟩
    have l : x ∈ right := parts.2 ▸ rep_mem (G := hex) (a := first) (b := last) (mem_univ 2)
    rw [marks] at h
    exact disjoint_left.mp (by decide : Disjoint right ({1, 4} : Finset (Fin 6))) l h
  have rest : (survivors hex univ first last).erase c = {x} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_erase.mpr ⟨ne.symm, hx⟩))
    intro i hi
    obtain ⟨diff, surv⟩ := mem_erase.mp hi
    obtain ⟨ri, unmarked⟩ := mem_sdiff.mp surv
    rw [marks] at unmarked
    have fix := (rep_parts.rep ri).2
    have cover : ∀ j : Fin 6, j ∉ ({1, 4} : Finset (Fin 6)) → j ∈ left ∨ j ∈ right := by decide
    rcases cover i unmarked with l | r
    · rw [← pc, ← fibre rc] at l
      exact (diff (fix.symm.trans (mem_partFibre.mp l).2)).elim
    · rw [← px, ← fibre rx] at r
      exact mem_singleton.mpr (fix.symm.trans (mem_partFibre.mp r).2)
  have e : (J hex univ first last).Adj c x :=
    J_adj.mpr ⟨ne, hc, hx, .inl (Q_adj.mpr ⟨rc, rx, ne,
      0, by rw [pc]; decide, 2, by rw [px]; decide, by decide⟩)⟩
  have nb : (survivors hex univ first last).filter ((J hex univ first last).Adj c) = {x} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_filter.mpr ⟨hx, e⟩))
    intro i hi
    rw [← rest]
    exact mem_erase.mpr ⟨(mem_filter.mp hi).2.ne.symm, (mem_filter.mp hi).1⟩
  have ind : Independent hex (markedVertices hex univ first last) := by
    rw [marks, Independent]
    decide
  have del : ((J hex univ first last).induce
      ((survivors hex univ first last).erase c : Set (Fin 6))).Connected := by
    rw [rest]
    exact connectedSingleton _
  obtain ⟨co, drop⟩ := reattach ind hc del
  refine ⟨c, x, ⟨hc, by rw [nb, card_singleton], by rw [nb, card_singleton]; decide,
    del, co, drop⟩, pc, px, e, Subset.antisymm (by rw [← pc]; exact outsideGroup_subset e) ?_, nb⟩
  intro i hi
  have cover : ∀ j ∈ univ \ left, j ∈ right ∨ (j ∈ ({1, 4} : Finset (Fin 6)) ∧
      (∃ u ∈ left, hex.Adj j u) ∧ ∃ u ∈ right, hex.Adj j u) := by decide
  rw [mem_outsideGroup, px]
  rcases cover i hi with d | ⟨m, t, u⟩
  · exact .inl d
  have mi : Marked hex univ first last i := mem_marked.mp (by rwa [marks])
  exact .inr ⟨mi, (mi.adj_iff rc).mpr (by rwa [pc]), (mi.adj_iff rx).mpr (by rwa [px])⟩

/-- Both vertices of the ear really are free exit witnesses. The mark
at 1 has only 0 as a blocker, so the no-payment assumption fails.
Removing 1 leaves 4 on the outside, and conversely. -/
private theorem parallel :
    NoncrossingOn hex univ Fin.val ∧ ProperOn hex univ first ∧ ProperOn hex univ last ∧
    StrongWait hex univ first last ∧ markedVertices hex univ first last = {1, 4} ∧
    ExitWitness hex univ left first last 0 ∧ ExitWitness hex univ left first last 5 ∧
    PartFree hex univ left first last ∧
    (hex.induce ((univ \ left).erase 1 : Set (Fin 6))).Connected ∧
    (hex.induce ((univ \ left).erase 4 : Set (Fin 6))).Connected ∧
    Only hex univ first last 1 0 ∧ Boundary hex univ first last := by
  have a : ExitWitness hex univ left first last 0 := by
    refine ⟨by decide, ?_, 2, by decide, 1, by decide, by decide, by decide, rfl, by decide, rfl⟩
    rw [show left.erase 0 = {5} by decide]
    exact connectedSingleton _
  have b : ExitWitness hex univ left first last 5 := by
    refine ⟨by decide, ?_, 4, by decide, 3, by decide, by decide, by decide, rfl, by decide, rfl⟩
    rw [show left.erase 5 = {0} by decide]
    exact connectedSingleton _
  obtain ⟨c, x, ear, pc, _, e, group, _⟩ := parallel_ear
  have ind : Independent hex (markedVertices hex univ first last) := by
    rw [marks, Independent]
    decide
  have free : FreeOn hex univ first last left := by
    intro v hv
    apply ear.exit_free drawing ind (by simp) proper.1 proper.2 strong
    rw [pc]
    rcases mem_insert.mp hv with rfl | h
    · exact a
    rw [mem_singleton.mp h]
    exact b
  have pf : PartFree hex univ left first last :=
    ⟨fun i hi _ => free i hi, fun i hi _ => free i hi, fun _ _ _ i hi _ => free i hi⟩
  have drop (i : Fin 6) (hi : i ∈ ({1, 4} : Finset (Fin 6))) :
      (hex.induce ((univ \ left).erase i : Set (Fin 6))).Connected := by
    have m : Marked hex univ first last i := mem_marked.mp (by rwa [marks])
    have inside : i ∈ outsideGroup hex univ first last c x := by
      rw [group]
      exact (show ({1, 4} : Finset (Fin 6)) ⊆ univ \ left by decide) hi
    have bypass := (mem_outsideGroup.mp inside).resolve_left
      (fun h => survivor_ne_mark (J_adj.mp e).2.2.1 h m)
    rw [← pc]
    exact ear.omit_mark i m ((m.adj_iff (mem_sdiff.mp ear.mem).1).mp bypass.2.1)
  have only : Only hex univ first last 1 0 :=
    ⟨mem_univ _, mem_univ _, by decide, rfl, by decide⟩
  refine ⟨drawing, proper.1, proper.2, strong, marks, a, b, pf, drop 1 (by decide),
    drop 4 (by decide), only, ?_⟩
  exact Classical.byContradiction fun nb => (only.nonfree nb).not_gt (free 0 (by decide))

/-- The same ear has a direct contact at 2 whose deletion isolates 1
in the exterior. Reattachment is specific to the marked contacts. -/
private theorem direct_cut :
    hex.Adj 0 2 ∧ ¬ Marked hex univ first last 2 ∧
      (hex.induce (↑(univ \ left) : Set (Fin 6))).Connected ∧
      ¬ (hex.induce ((univ \ left).erase 2 : Set (Fin 6))).Connected := by
  obtain ⟨_, _, ear, pc, _⟩ := parallel_ear
  have co := ear.outside
  rw [pc] at co
  refine ⟨by decide, by rw [← mem_marked, marks]; decide, co, ?_⟩
  intro conn
  let T := (univ \ left).erase 2
  have h1 : 1 ∈ T := by decide
  have h3 : 3 ∈ T := by decide
  have : Nontrivial (T : Set (Fin 6)) :=
    ⟨⟨⟨1, h1⟩, ⟨3, h3⟩, fun eq => (by decide : (1 : Fin 6) ≠ 3) (congrArg Subtype.val eq)⟩⟩
  have alone : ∀ i ∈ T, ¬ hex.Adj 1 i := by decide
  obtain ⟨i, e⟩ := conn.preconnected.exists_adj_of_nontrivial ⟨1, h1⟩
  exact alone i i.property e

end ExitChecks

end Digon

end AutoMath.OuterplanarRecolouring
