import AutoMath.OuterplanarExitContacts

/-!
# Internal degree of a non-free vertex in a digon ear

Count original neighbours at v, grouped by the other end in J. At
internal degree two, both groups have to contribute a surplus colour.
The resulting restrictions on waits apply across the *whole* part.
-/

namespace AutoMath.OuterplanarRecolouring.Digon

open Finset

variable {V K : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S T : Finset V} {a b : V → K} {c v u x y z w : V} {r : V → ℕ}

/-- All contacts at v assigned to x, including parallel marks. -/
noncomputable def contacts (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (a b : V → K) (c v x : V) : Finset V :=
  (outsideGroup G S a b c x).filter (G.Adj v)

theorem contacts_group (hv : v ∈ part G S a b c) (edge : (J G S a b).Adj c x) :
    ContactGroup G S a b c v x (contacts G S a b c v x) := by
  refine ⟨hv, edge, fun i hi => ?_⟩
  obtain ⟨out, e⟩ := mem_filter.mp hi
  exact ⟨(mem_sdiff.mp (outsideGroup_subset edge out)).1, e, mem_outsideGroup.mp out⟩

theorem Ear.external_contact (ear : Ear G S a b c)
    (ind : Independent G (markedVertices G S a b)) (hv : v ∈ part G S a b c)
    (hu : u ∈ S \ part G S a b c) (e : G.Adj v u) :
    ∃ x, (J G S a b).Adj c x ∧ u ∈ contacts G S a b c v x := by
  obtain ⟨p, maps, groups⟩ := ear.contact_groups ind hv
  have mem := mem_filter.mpr ⟨hu, e⟩
  have g := groups (p u) (maps mem)
  exact ⟨p u, g.edge, mem_filter.mpr ⟨g.subset_outsideGroup (mem_filter.mpr ⟨mem, rfl⟩), e⟩⟩

variable [DecidableEq K]

namespace ContactGroup

variable (g : ContactGroup G S a b c v x T)
include g

/-- No uniqueness hypothesis on marks. An empty group pays nothing. -/
theorem colours_le_contacts_add_one (hs : 2 ≤ S.card) (ha : ProperOn G S a)
    (hb : ProperOn G S b) (h : StrongWait G S a b) :
    (otherColours G T a b v).card ≤ T.card + 1 := by
  by_cases ht : T.Nonempty
  · have := card_pos.mpr ht
    have := g.colours_le_two hs ha hb h
    omega
  · rw [not_nonempty_iff_eq_empty.mp ht]
    simp [otherColours]

/-- A positive surplus is exactly one. It requires a single direct
contact and disjoint pairs. Such a contact contributes both colours. -/
theorem positive_iff (hs : 2 ≤ S.card) (ha : ProperOn G S a)
    (hb : ProperOn G S b) (h : StrongWait G S a b) :
    T.card < (otherColours G T a b v).card ↔
      Disjoint (pair a b v) (pair a b x) ∧ ∃ u ∈ part G S a b x, T = {u} := by
  constructor
  · intro pos
    have one : T.card = 1 := by
      have := g.colours_le_two hs ha hb h
      by_cases ht : T.Nonempty
      · have := card_pos.mpr ht
        omega
      · rw [not_nonempty_iff_eq_empty.mp ht] at pos
        simp [otherColours] at pos
    have dis : Disjoint (pair a b v) (pair a b x) := by
      by_contra share
      have := g.intersecting hs ha hb h share
      omega
    obtain ⟨i, eq⟩ := card_eq_one.mp one
    have hi : i ∈ T := eq.symm ▸ mem_singleton_self i
    refine ⟨dis, i, ?_, eq⟩
    obtain ⟨_, vi, direct | ⟨m, _⟩⟩ := g.cover i hi
    · exact direct
    have sub : otherColours G T a b v ⊆ pair a b i := by
      intro d hd
      obtain ⟨⟨j, hj, _, dj⟩, _⟩ := mem_otherColours.mp hd
      rw [eq, mem_singleton] at hj
      exact hj ▸ dj
    have both := eq_of_subset_of_card_le sub
      (by rw [pair_card ha hs h m.mem]; omega)
    have off : Disjoint (pair a b v) (pair a b i) := by
      rw [← both]
      exact disjoint_left.mpr fun _ hv hd => (mem_otherColours.mp hd).2 hv
    obtain ⟨_, _, s⟩ := m.sides ha hb hs h
    rcases s.cover v (part_subset g.vertex) vi.symm with ⟨_, inc⟩ | ⟨_, out⟩
    · exact (disjoint_left.mp off (mem_pair.mpr (.inr rfl)) (mem_pair.mpr (.inl inc))).elim
    · exact (disjoint_left.mp off (mem_pair.mpr (.inl rfl)) (mem_pair.mpr (.inr out.symm))).elim
  · rintro ⟨dis, i, ix, eq⟩
    have hi : i ∈ T := eq.symm ▸ mem_singleton_self i
    have sub : pair a b i ⊆ otherColours G T a b v := by
      rw [pair_eq (part_eq (mem_part.mp ix).2) (part_subset ix)] at dis
      intro d hd
      exact mem_otherColours.mpr ⟨⟨i, hi, (g.cover i hi).2.1, hd⟩, disjoint_left.mp dis.symm hd⟩
    apply lt_of_lt_of_le _ (card_le_card sub)
    rw [eq, card_singleton, pair_card ha hs h (part_subset ix)]
    decide

end ContactGroup

/-- The original degree splits exactly. The colour count is subadditive
across groups, and internal neighbours contribute no other colours. -/
theorem Ear.contact_totals (ear : Ear G S a b c)
    (ind : Independent G (markedVertices G S a b)) (hv : v ∈ part G S a b c) :
    let N := (survivors G S a b).filter ((J G S a b).Adj c)
    let F := contacts G S a b c v
    (S.filter (G.Adj v)).card =
      ((part G S a b c).filter (G.Adj v)).card + ∑ x ∈ N, (F x).card ∧
    (otherColours G S a b v).card ≤ ∑ x ∈ N, (otherColours G (F x) a b v).card := by
  intro N F
  let I := (part G S a b c).filter (G.Adj v)
  have ext (i : V) (hi : i ∈ S) (e : G.Adj v i) (out : i ∉ part G S a b c) :
      ∃ x ∈ N, i ∈ F x := by
    obtain ⟨x, edge, mem⟩ := ear.external_contact ind hv (mem_sdiff.mpr ⟨hi, out⟩) e
    exact ⟨x, mem_filter.mpr ⟨(J_adj.mp edge).2.2.1, edge⟩, mem⟩
  have sub (x : V) (hx : x ∈ N) : F x ⊆ S \ part G S a b c :=
    (filter_subset _ _).trans (outsideGroup_subset (mem_filter.mp hx).2)
  constructor
  · have split : S.filter (G.Adj v) = I ∪ N.biUnion F := by
      ext i
      rw [mem_filter, mem_union, mem_biUnion]
      constructor
      · rintro ⟨hi, e⟩
        by_cases h : i ∈ part G S a b c
        · exact .inl (mem_filter.mpr ⟨h, e⟩)
        · exact .inr (ext i hi e h)
      · rintro (hi | ⟨x, hx, hi⟩)
        · exact ⟨part_subset (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩
        · exact ⟨(mem_sdiff.mp (sub x hx hi)).1, (mem_filter.mp hi).2⟩
    have dis : Disjoint I (N.biUnion F) := by
      refine disjoint_left.mpr fun i hi he => ?_
      obtain ⟨x, hx, ix⟩ := mem_biUnion.mp he
      exact (mem_sdiff.mp (sub x hx ix)).2 (mem_filter.mp hi).1
    rw [split, card_union_of_disjoint dis, card_biUnion]
    intro x hx y hy ne
    exact (outsideGroup_disjoint ind (mem_filter.mp hx).2 (mem_filter.mp hy).2 ne).mono
      (filter_subset _ _) (filter_subset _ _)
  · let P := fun x => otherColours G (F x) a b v
    have cover : otherColours G S a b v ⊆ N.biUnion P := by
      intro d hd
      obtain ⟨⟨i, hi, e, di⟩, off⟩ := mem_otherColours.mp hd
      have out : i ∉ part G S a b c := by
        intro inside
        have same := (part_eq (mem_part.mp hv).2).symm.trans (part_eq (mem_part.mp inside).2)
        apply off
        rwa [pair_eq same hi]
      obtain ⟨x, hx, ix⟩ := ext i hi e out
      exact mem_biUnion.mpr ⟨x, hx, mem_otherColours.mpr ⟨⟨i, ix, e, di⟩, off⟩⟩
    exact (card_le_card cover).trans card_biUnion_le

/-- Each J-neighbour can pay for at most one internal neighbour.
At equality every group must have positive surplus. -/
theorem Ear.nonfree_degree (ear : Ear G S a b c)
    (ind : Independent G (markedVertices G S a b))
    (hs : 2 ≤ S.card) (ha : ProperOn G S a) (hb : ProperOn G S b) (h : StrongWait G S a b)
    (hv : v ∈ part G S a b c)
    (nf : (S.filter (G.Adj v)).card ≤ (otherColours G S a b v).card) :
    let N := (survivors G S a b).filter ((J G S a b).Adj c)
    let k := ((part G S a b c).filter (G.Adj v)).card
    k ≤ N.card ∧ (N.card ≤ k → ∀ x, (J G S a b).Adj c x →
      Disjoint (pair a b v) (pair a b x) ∧
        ∃ u ∈ part G S a b x, contacts G S a b c v x = {u}) := by
  intro N k
  let F := contacts G S a b c v
  let p := fun x => (otherColours G (F x) a b v).card
  let q := fun x => (F x).card + 1
  have point : ∀ x ∈ N, p x ≤ q x := fun _ hx =>
    (contacts_group hv (mem_filter.mp hx).2).colours_le_contacts_add_one hs ha hb h
  obtain ⟨degree, palette⟩ := ear.contact_totals ind hv
  have lo : k + (∑ x ∈ N, (F x).card) ≤ ∑ x ∈ N, p x :=
    degree.symm.le.trans (nf.trans palette)
  have hi : (∑ x ∈ N, p x) ≤ ∑ x ∈ N, q x := sum_le_sum point
  have total : (∑ x ∈ N, q x) = (∑ x ∈ N, (F x).card) + N.card := by
    simp [q, sum_add_distrib]
  refine ⟨by omega, ?_⟩
  intro full x edge
  have eq : (∑ x ∈ N, p x) = ∑ x ∈ N, q x := by omega
  have hx : x ∈ N := mem_filter.mpr ⟨(J_adj.mp edge).2.2.1, edge⟩
  have hit := (sum_eq_sum_iff_of_le point).mp eq x hx
  apply ((contacts_group hv edge).positive_iff hs ha hb h).mp
  change (F x).card < p x
  rw [hit]
  exact Nat.lt_succ_self _

/-! ### The two directions across the part -/

/-- An edge uz from C minus v to a mark on the bypass from c to x. -/
structure MarkedContact (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (a b : V → K) (c v x u z : V) : Prop where
  inside : u ∈ (part G S a b c).erase v
  adj : G.Adj u z
  edge : (J G S a b).Adj c x
  mark : Marked G S a b z
  left : (Q G S a b).Adj z c
  right : (Q G S a b).Adj z x

omit [DecidableEq K] in
theorem MarkedContact.touches (m : MarkedContact G S a b c v x u z) :
    Touches G ((part G S a b c).erase v) (outsideGroup G S a b c x) :=
  ⟨u, m.inside, z, mem_outsideGroup.mpr (.inr ⟨m.mark, m.left, m.right⟩), m.adj⟩

/-- Disjointness at v excludes direct waits at *every* u in C.
The single direct contact at v then forces u to survive deletion. -/
theorem Ear.marked_wait (ear : Ear G S a b c)
    (ind : Independent G (markedVertices G S a b)) (hv : v ∈ part G S a b c)
    (full : ∀ x, (J G S a b).Adj c x → Disjoint (pair a b v) (pair a b x) ∧
      ∃ i ∈ part G S a b x, contacts G S a b c v x = {i})
    (hu : u ∈ part G S a b c) (hz : z ∈ S \ part G S a b c)
    (uz : G.Adj u z) (wait : b u = a z ∨ b z = a u) :
    ∃ x, MarkedContact G S a b c v x u z := by
  obtain ⟨x, edge, hit⟩ := ear.external_contact ind hu hz uz
  obtain ⟨dis, i, ix, single⟩ := full x edge
  have same := (part_eq (mem_part.mp hv).2).symm.trans (part_eq (mem_part.mp hu).2)
  rw [pair_eq same (part_subset hu)] at dis
  obtain ⟨m, zc, zx⟩ := (contacts_group hu edge).waiting_mark dis (mem_filter.mpr ⟨hit, wait⟩)
  refine ⟨x, mem_erase.mpr ⟨?_, hu⟩, uz, edge, m, zc, zx⟩
  rintro rfl
  rw [single, mem_singleton] at hit
  subst i
  have hx : x ∈ part G S a b x := self_mem (rep_parts.rep (mem_sdiff.mp (J_adj.mp edge).2.2.1).1).1
  rw [part_eq (mem_part.mp ix).2, m.single, mem_singleton] at hx
  exact zx.ne hx.symm

/-- Strong waits leave C and its complement. If they used the same
group, uniqueness of the mark and uniform orientation on C would
give a mutual wait at a singleton. -/
theorem Ear.opposite_marks (ear : Ear G S a b c)
    (ord : NoncrossingOn G S r) (ind : Independent G (markedVertices G S a b))
    (ha : ProperOn G S a) (h : StrongWait G S a b) (hv : v ∈ part G S a b c)
    (two : 2 ≤ ((survivors G S a b).filter ((J G S a b).Adj c)).card)
    (full : ∀ x, (J G S a b).Adj c x → Disjoint (pair a b v) (pair a b x) ∧
      ∃ i ∈ part G S a b x, contacts G S a b c v x = {i}) :
    ∃ x y u i z w, x ≠ y ∧ MarkedContact G S a b c v x u z ∧ b u = a z ∧
      MarkedContact G S a b c v y i w ∧ b w = a i := by
  obtain ⟨⟨j, hj⟩⟩ := ear.outside.nonempty
  have lt : part G S a b c ⊂ S :=
    ⟨part_subset, fun sub => (mem_sdiff.mp hj).2 (sub (mem_sdiff.mp hj).1)⟩
  have lt' : S \ part G S a b c ⊂ S :=
    ⟨sdiff_subset, fun sub => (mem_sdiff.mp (sub (part_subset hv))).2 hv⟩
  obtain ⟨u, hu, z, hz, uz, out, zo⟩ := h.exit ⟨v, hv⟩ lt
  obtain ⟨w, hw, i, hi, wi, inc, ni⟩ := h.exit ⟨j, hj⟩ lt'
  have ic : i ∈ part G S a b c :=
    Classical.byContradiction fun no => ni (mem_sdiff.mpr ⟨hi, no⟩)
  obtain ⟨x, mx⟩ := ear.marked_wait ind hv full hu (mem_sdiff.mpr ⟨hz, zo⟩) uz (.inl out)
  obtain ⟨y, my⟩ := ear.marked_wait ind hv full ic hw wi.symm (.inr inc)
  refine ⟨x, y, u, i, z, w, ?_, mx, out, my, inc⟩
  rintro rfl
  have eq := ear.unique_mark ord ind two mx.edge mx.mark my.mark mx.left my.left mx.right my.right
  subst w
  have same := (part_eq (mem_part.mp hu).2).symm.trans (part_eq (mem_part.mp ic).2)
  exact no_mutual mx.mark.single hz hi wi inc (incoming_uniform ha hz hi wi same out)

/-- With independence supplied, the count and the deletion obstruction
need no further exclusions. This version also applies to payable ears. -/
theorem Ear.nonfree_cut_of_independent (ear : Ear G S a b c)
    (ord : NoncrossingOn G S r) (ind : Independent G (markedVertices G S a b))
    (hs : 2 ≤ S.card) (ha : ProperOn G S a) (hb : ProperOn G S b) (h : StrongWait G S a b)
    (hv : v ∈ part G S a b c)
    (nf : (S.filter (G.Adj v)).card ≤ (otherColours G S a b v).card)
    (deg : 2 ≤ ((part G S a b c).filter (G.Adj v)).card) :
    ((part G S a b c).filter (G.Adj v)).card = 2 ∧
      ¬ (G.induce ((part G S a b c).erase v : Set V)).Connected := by
  obtain ⟨bound, tight⟩ := ear.nonfree_degree ind hs ha hb h hv nf
  have full := tight (ear.upper.trans deg)
  obtain ⟨x, y, u, i, z, w, ne, mx, _, my, _⟩ :=
    ear.opposite_marks ord ind ha h hv (deg.trans bound) full
  have hit (j : V) (edge : (J G S a b).Adj c j) :
      ∃ t ∈ outsideGroup G S a b c j, G.Adj v t := by
    obtain ⟨t, _, eq⟩ := (full j edge).2
    exact ⟨t, mem_filter.mp (show t ∈ contacts G S a b c v j by rw [eq]; exact mem_singleton_self _)⟩
  refine ⟨le_antisymm (bound.trans ear.upper) deg, fun conn => ?_⟩
  exact ear.no_shared_groups ord ind hv (Subset.refl _) conn mx.edge my.edge ne
    (hit x mx.edge) (hit y my.edge) mx.touches my.touches

/-! ### Consequences under the hypotheses of whole_or_nonfree_ear -/

section NoPayment

variable (ear : Ear G S a b c) (ord : NoncrossingOn G S r) (hs : 2 ≤ S.card)
    (ha : ProperOn G S a) (hb : ProperOn G S b) (h : StrongWait G S a b)
    (nc : ¬ Chain G S a b) (nc' : ¬ Chain G S b a)
    (nb : ¬ Boundary G S a b) (nr : ¬ Boundary G S b a)

include ear ord hs ha hb h nc nc' nb nr

theorem Ear.nonfree_cut (hv : v ∈ part G S a b c)
    (nf : (S.filter (G.Adj v)).card ≤ (otherColours G S a b v).card)
    (deg : 2 ≤ ((part G S a b c).filter (G.Adj v)).card) :
    ((part G S a b c).filter (G.Adj v)).card = 2 ∧
      ¬ (G.induce ((part G S a b c).erase v : Set V)).Connected :=
  ear.nonfree_cut_of_independent ord (marked_independent hs ha hb h nc nc' nb nr)
    hs ha hb h hv nf deg

/-- The high-degree field of PartFree. -/
theorem Ear.high : ∀ v ∈ part G S a b c, 3 ≤ ((part G S a b c).filter (G.Adj v)).card →
    (otherColours G S a b v).card < (S.filter (G.Adj v)).card := by
  intro v hv high
  by_contra! nf
  have eq := (ear.nonfree_cut ord hs ha hb h nc nc' nb nr hv nf (by omega)).1
  omega

/-- The non-cut field of PartFree restricted to internal degree at least two. -/
theorem Ear.noncut_free : ∀ v ∈ part G S a b c, 2 ≤ ((part G S a b c).filter (G.Adj v)).card →
    (G.induce ((part G S a b c).erase v : Set V)).Connected →
    (otherColours G S a b v).card < (S.filter (G.Adj v)).card := by
  intro v hv deg conn
  exact lt_of_not_ge fun nf => (ear.nonfree_cut ord hs ha hb h nc nc' nb nr hv nf deg).2 conn

end NoPayment

/-! ### Controls -/

namespace DegreeChecks

omit [DecidableEq K] in
open Fin.NatCast in
private theorem cycle {n : ℕ} [NeZero n] {H : SimpleGraph (Fin n)} {p q : Fin n → K}
    (step : ∀ i, H.Adj i (i + 1) ∧ q i = p (i + 1)) : StrongWait H univ p q := by
  rintro ⟨T, ⟨x, hx⟩, _, lt, closed⟩
  have reach (k : ℕ) : x + (k : Fin n) ∈ T := by
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact closed _ ih _ (mem_univ _) (step _).1 (step _).2
  refine lt.not_ge (card_le_card fun i _ => ?_)
  simpa [add_comm x] using reach (i - x).val

omit [DecidableEq K] in
private theorem mark_of_two (ha : ProperOn G S a) (h : StrongWait G S a b)
    (hs : 2 ≤ S.card) (hz : z ∈ S) (single : part G S a b z = {z})
    (cover : ∃ i j, ∀ k, G.Adj z k → k = i ∨ k = j) : Marked G S a b z := by
  obtain ⟨i, j, all⟩ := cover
  have sub : neighbourParts G S a b z ⊆ {part G S a b i, part G S a b j} := by
    intro T hT
    obtain ⟨_, k, _, e, rfl⟩ := mem_neighbourParts.mp hT
    rcases all k e with rfl | rfl <;> simp
  exact ⟨hz, single, le_antisymm ((card_le_card sub).trans card_le_two)
    (two_le_neighbourParts ha hs h hz single)⟩

section Parallel

private abbrev diamond : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun i _ => i = 0 ∨ i = 2
local instance : DecidableRel diamond.Adj := fun _ _ => inferInstance
private abbrev nextColour (i : Fin 4) := i + 1

/-- On the chorded four-cycle both marks touch 0 and 2. As a subset
of this group they give two colours on two contacts, with two waits.
The direct contact alone has surplus one. -/
private theorem parallel :
    ContactGroup diamond univ id nextColour 0 0 2 {1, 3} ∧
    ContactGroup diamond univ id nextColour 0 0 2 {2} ∧
    (∀ i ∈ ({1, 3} : Finset (Fin 4)), Marked diamond univ id nextColour i ∧
      (otherColours diamond {i} id nextColour 0).card = 1) ∧
    (otherColours diamond {1, 3} id nextColour 0).card = 2 ∧
    (waits id nextColour 0 {1, 3}).card = 2 ∧
    (otherColours diamond {2} id nextColour 0).card = 2 := by
  have ha : ProperOn diamond univ id := fun _ _ _ _ e => e.ne
  have hb : ProperOn diamond univ nextColour := by unfold ProperOn; decide
  have h : StrongWait diamond univ id nextColour := cycle (by decide)
  have single (i : Fin 4) : part diamond univ id nextColour i = {i} := by
    have no : ∀ j k, diamond.Adj j k → nextColour j = k → nextColour k ≠ j := by decide
    exact (singleton_iff (mem_univ i)).mpr fun k _ => no i k
  have keep (i : Fin 4) (hi : i = 0 ∨ i = 2) : i ∈ survivors diamond univ id nextColour := by
    refine mem_sdiff.mpr ⟨single_mem_reps (mem_univ i) (single i), fun m => ?_⟩
    have size := (mem_marked.mp m).two
    have three : 3 ≤ (neighbourParts diamond univ id nextColour i).card := by
      have f : part diamond univ id nextColour = fun j => {j} := funext single
      rw [neighbourParts, f]
      rcases hi with rfl | rfl <;> decide
    omega
  have k0 := keep 0 (.inl rfl)
  have k2 := keep 2 (.inr rfl)
  have e : (J diamond univ id nextColour).Adj 0 2 :=
    J_adj.mpr ⟨by decide, k0, k2, .inl (Q_adj.mpr ⟨(mem_sdiff.mp k0).1, (mem_sdiff.mp k2).1,
      by decide, 0, self_mem (mem_univ _), 2, self_mem (mem_univ _), by decide⟩)⟩
  have g : ContactGroup diamond univ id nextColour 0 0 2 {1, 3} := by
    refine ⟨self_mem (mem_univ _), e, fun i hi => ?_⟩
    have edges : ∀ j ∈ ({1, 3} : Finset (Fin 4)), diamond.Adj j 0 ∧ diamond.Adj j 2 ∧
        ∀ k, diamond.Adj j k → k = 0 ∨ k = 2 := by decide
    obtain ⟨l, r, all⟩ := edges i hi
    have m := mark_of_two ha h (by simp) (mem_univ i) (single i) ⟨0, 2, all⟩
    exact ⟨mem_univ _, l.symm, .inr ⟨m,
      (m.adj_iff (mem_sdiff.mp k0).1).mpr ⟨0, self_mem (mem_univ _), l⟩,
      (m.adj_iff (mem_sdiff.mp k2).1).mpr ⟨2, self_mem (mem_univ _), r⟩⟩⟩
  have d : ContactGroup diamond univ id nextColour 0 0 2 {2} := by
    refine ⟨self_mem (mem_univ _), e, fun i hi => ?_⟩
    rw [mem_singleton.mp hi]
    exact ⟨mem_univ _, by decide, .inl (self_mem (mem_univ _))⟩
  have pos := (d.positive_iff (by simp) ha hb h).mpr
    ⟨by decide, 2, self_mem (mem_univ _), rfl⟩
  rw [card_singleton] at pos
  refine ⟨g, d, ?_, by decide, by decide, le_antisymm (d.colours_le_two (by simp) ha hb h) pos⟩
  intro i hi
  have each : ∀ j ∈ ({1, 3} : Finset (Fin 4)), j ∈ waits id nextColour 0 {1, 3} ∧
      (otherColours diamond {j} id nextColour 0).card = 1 := by decide
  obtain ⟨hit, one⟩ := each i hi
  exact ⟨(g.waiting_mark (by decide) hit).1, one⟩

end Parallel

section Cut

/-- A cycle of waits with two chords from 0. Only the two cycle
edges at 0 are mutual. -/
private abbrev oct : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun i j =>
    j.val = i.val + 1 ∨ (i = 0 ∧ (j = 3 ∨ j = 5 ∨ j = 7))

local instance : DecidableRel oct.Adj := fun _ _ => inferInstance
private abbrev first : Fin 8 → ℕ := ![0, 1, 0, 2, 3, 4, 5, 1]
private abbrev last : Fin 8 → ℕ := ![1, 0, 2, 3, 4, 5, 1, 0]
private abbrev C : Finset (Fin 8) := {0, 1, 7}
private abbrev M : Finset (Fin 8) := {2, 4, 6}

private theorem drawing : NoncrossingOn oct univ Fin.val := by
  refine ⟨Fin.val_injective.injOn, ?_⟩
  intro i j k l _ _ _ _ ij jk kl _ jl
  simp only [oct, SimpleGraph.fromRel_adj] at jl
  omega

private theorem proper : ProperOn oct univ first ∧ ProperOn oct univ last := by
  have all : ∀ i j, oct.Adj i j → first i ≠ first j ∧ last i ≠ last j := by decide
  exact ⟨fun i _ j _ e => (all i j e).1, fun i _ j _ e => (all i j e).2⟩

private theorem strong : StrongWait oct univ first last := cycle (by decide)

private theorem centre : part oct univ first last 0 = C := by
  have e : (graph oct univ first last).Adj 0 1 :=
    ⟨mem_univ _, mem_univ _, by decide, rfl, rfl⟩
  have f : (graph oct univ first last).Adj 0 7 :=
    ⟨mem_univ _, mem_univ _, by decide, rfl, rfl⟩
  have cover : ∀ i, pair first last 0 = pair first last i → i ∈ C := by decide
  exact Subset.antisymm (fun i hi => cover i (pair_eq (part_eq (mem_part.mp hi).2) (mem_univ _)))
    (insert_subset_iff.mpr ⟨self_mem (mem_univ _), insert_subset_iff.mpr
      ⟨mem_part.mpr ⟨mem_univ _, e.reachable⟩,
        singleton_subset_iff.mpr (mem_part.mpr ⟨mem_univ _, f.reachable⟩)⟩⟩)

private theorem single (z : Fin 8) (hz : z ∉ C) : part oct univ first last z = {z} := by
  have no : ∀ j ∉ C, ∀ k, oct.Adj j k → last j = first k → last k ≠ first j := by decide
  exact (singleton_iff (mem_univ z)).mpr fun k _ => no z hz k

private theorem marks : markedVertices oct univ first last = M := by
  have cover : ∀ z ∈ M, z ∉ C ∧ ∃ i j, ∀ k, oct.Adj z k → k = i ∨ k = j := by decide
  have outside : ∀ z ∉ C, z ∉ M → z = 3 ∨ z = 5 := by decide
  ext z
  rw [mem_marked]
  refine ⟨fun m => ?_, fun hz =>
    mark_of_two proper.1 strong (by simp) (mem_univ z) (single z (cover z hz).1) (cover z hz).2⟩
  have out : z ∉ C := by
    intro hz
    rw [← centre] at hz
    have eq := (part_eq (mem_part.mp hz).2).trans m.single
    rw [centre] at eq
    exact (by decide : C.card ≠ 1) (by rw [eq, card_singleton])
  by_contra nm
  have few := m.otherColours_le proper.1 proper.2 (by simp) strong
  rcases outside z out nm with rfl | rfl
  · exact (by decide : ¬ (otherColours oct univ first last 3).card ≤ 2) few
  · exact (by decide : ¬ (otherColours oct univ first last 5).card ≤ 2) few

private theorem independent : Independent oct (markedVertices oct univ first last) := by
  rw [marks, Independent]
  decide

private theorem cut_ear :
    ∃ c, Ear oct univ first last c ∧ part oct univ first last c = C ∧
      (survivors oct univ first last).filter ((J oct univ first last).Adj c) = {3, 5} := by
  let c := rep oct univ first last 0
  have rc : c ∈ reps oct univ first last := mem_image_of_mem _ (mem_univ 0)
  have pc : part oct univ first last c = C :=
    (fibre rc).symm.trans ((fibre_rep (G := oct) (a := first) (b := last) (mem_univ 0)).trans centre)
  have cc : c ∈ C := centre ▸ rep_mem (G := oct) (a := first) (b := last) (mem_univ 0)
  have hc : c ∈ survivors oct univ first last :=
    mem_sdiff.mpr ⟨rc, by rw [marks]; exact disjoint_left.mp (by decide : Disjoint C M) cc⟩
  have keep (i : Fin 8) (hi : i ∈ ({3, 5} : Finset (Fin 8))) :
      i ∈ survivors oct univ first last ∧ c ≠ i ∧ (J oct univ first last).Adj c i := by
    have props : ∀ j ∈ ({3, 5} : Finset (Fin 8)), j ∉ C ∧ j ∉ M ∧ oct.Adj 0 j := by decide
    obtain ⟨out, nm, e⟩ := props i hi
    have ne : c ≠ i := fun h => out (h ▸ cc)
    have ri := single_mem_reps (mem_univ i) (single i out)
    have si : i ∈ survivors oct univ first last := mem_sdiff.mpr ⟨ri, by rwa [marks]⟩
    exact ⟨si, ne, J_adj.mpr ⟨ne, hc, si, .inl (Q_adj.mpr
      ⟨rc, ri, ne, 0, by rw [pc]; decide, i, self_mem (mem_univ _), e⟩)⟩⟩
  have rest : (survivors oct univ first last).erase c = {3, 5} := by
    refine Subset.antisymm ?_ (fun i hi =>
      mem_erase.mpr ⟨(keep i hi).2.1.symm, (keep i hi).1⟩)
    intro i hi
    obtain ⟨ne, surv⟩ := mem_erase.mp hi
    obtain ⟨ri, nm⟩ := mem_sdiff.mp surv
    rw [marks] at nm
    have cover : ∀ j ∉ M, j ∈ C ∨ j ∈ ({3, 5} : Finset (Fin 8)) := by decide
    refine (cover i nm).resolve_left fun inside => ?_
    rw [← pc, ← fibre rc] at inside
    exact ne ((rep_parts.rep ri).2.symm.trans (mem_partFibre.mp inside).2)
  have nbr : (survivors oct univ first last).filter ((J oct univ first last).Adj c) = {3, 5} := by
    refine Subset.antisymm ?_ (fun i hi => mem_filter.mpr ⟨(keep i hi).1, (keep i hi).2.2⟩)
    intro i hi
    rw [← rest]
    exact mem_erase.mpr ⟨(mem_filter.mp hi).2.ne.symm, (mem_filter.mp hi).1⟩
  have del : ((J oct univ first last).induce
      ((survivors oct univ first last).erase c : Set (Fin 8))).Connected := by
    rw [rest]
    have l := (keep 3 (by decide)).1
    have r := (keep 5 (by decide)).1
    have m : Marked oct univ first last 4 := mem_marked.mp (by rw [marks]; decide)
    rw [coe_insert, coe_singleton]
    apply SimpleGraph.induce_pair_connected_of_adj
    exact J_adj.mpr ⟨by decide, l, r, .inr ⟨4, m,
      (m.adj_iff (mem_sdiff.mp l).1).mpr ⟨3, self_mem (mem_univ _), by decide⟩,
      (m.adj_iff (mem_sdiff.mp r).1).mpr ⟨5, self_mem (mem_univ _), by decide⟩⟩⟩
  obtain ⟨out, drop⟩ := reattach independent hc del
  exact ⟨c, ⟨hc, by rw [nbr]; decide, by rw [nbr]; decide, del, out, drop⟩, pc, nbr⟩

/-- The centre is non-free in a genuine ear, with a marked wait on
each side after deletion. A singleton payment exists at 7. -/
private theorem cut :
    (C.filter (oct.Adj 0)).card = 2 ∧ (univ.filter (oct.Adj 0)).card = 4 ∧
    (otherColours oct univ first last 0).card = 4 ∧
    ¬ (oct.induce (C.erase 0 : Set (Fin 8))).Connected ∧
    Boundary oct univ first last := by
  obtain ⟨c, ear, pc, _⟩ := cut_ear
  have deg : (C.filter (oct.Adj 0)).card = 2 := by decide
  have all : (univ.filter (oct.Adj 0)).card = 4 := by decide
  have count : (otherColours oct univ first last 0).card = 4 := by decide
  have hv : 0 ∈ part oct univ first last c := by rw [pc]; decide
  have result := ear.nonfree_cut_of_independent drawing independent (by simp)
    proper.1 proper.2 strong hv (by rw [all, count]) (by rw [pc, deg])
  rw [pc] at result
  refine ⟨result.1, all, count, result.2, ?_⟩
  have only : Only oct univ first last 6 7 :=
    ⟨mem_univ _, mem_univ _, by decide, rfl, by decide⟩
  by_contra nb
  exact (by decide : ¬ (univ.filter (oct.Adj 7)).card ≤
    (otherColours oct univ first last 7).card) (only.nonfree nb)

end Cut

end DegreeChecks

end AutoMath.OuterplanarRecolouring.Digon
