import AutoMath.OuterplanarEarDegree

/-!
# Neighbours of leaves in a digon ear

At a non-free vertex v of internal degree two, an adjacent leaf u
would be a component by itself after deletion of v. The opposite marks
must meet different components. The mark at u would then have a free
unique blocker in one orientation.
-/

namespace AutoMath.OuterplanarRecolouring

open Finset

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {C B : Finset V} {u v : V}

namespace RootedSide

/-- The leaf condition is internal to C. -/
theorem of_leaf (hu : u ∈ C) (leaf : (C.filter (G.Adj u)).card = 1)
    (hv : v ∈ C) (uv : G.Adj u v) : RootedSide G C v {u} := by
  refine ⟨hv, singleton_subset_iff.mpr (mem_erase.mpr ⟨uv.ne, hu⟩), ?_, ?_⟩
  · rw [coe_singleton, SimpleGraph.induce_singleton_eq_top, SimpleGraph.connected_top_iff]
    exact ⟨⟨u, Set.mem_singleton _⟩⟩
  intro i hi j hj ij
  rw [mem_singleton.mp hi] at ij
  exact mem_insert.mpr (.inl (card_le_one.mp leaf.le j (mem_filter.mpr ⟨hj, ij⟩)
    v (mem_filter.mpr ⟨hv, uv⟩)))

/-- The adjacent-leaf case has no second side. -/
theorem pair_of_leaves (cc : (G.induce (C : Set V)).Connected)
    (hu : u ∈ C) (leaf : (C.filter (G.Adj u)).card = 1)
    (hv : v ∈ C) (uv : G.Adj u v) (one : (C.filter (G.Adj v)).card ≤ 1) :
    C = {v, u} := by
  have s := of_leaf hu leaf hv uv
  refine Subset.antisymm ?_ s.incl
  by_contra no
  obtain ⟨w, hw, out, vw⟩ := s.outside cc ⟨s.incl, no⟩
  have eq := card_le_one.mp one w (mem_filter.mpr ⟨hw, vw⟩) u (mem_filter.mpr ⟨hu, uv.symm⟩)
  exact out (mem_insert_of_mem (mem_singleton.mpr eq))

/-- Deleting v leaves exactly the singleton u and its connected,
nonempty complement. Delete u first to prove connectivity there. -/
theorem split_leaf (cc : (G.induce (C : Set V)).Connected)
    (hu : u ∈ C) (leaf : (C.filter (G.Adj u)).card = 1)
    (hv : v ∈ C) (uv : G.Adj u v) (two : (C.filter (G.Adj v)).card = 2) :
    RootedSide G C v {u} ∧ RootedSide G C v ((C.erase v).erase u) := by
  have s := of_leaf hu leaf hv uv
  refine ⟨s, hv, erase_subset _ _, ?_, ?_⟩
  · have one : ((C.erase u).filter (G.Adj v)).card = 1 := by
      rw [filter_erase, card_erase_of_mem (mem_filter.mpr ⟨hu, uv.symm⟩), two]
    obtain ⟨w, eq⟩ := card_eq_one.mp one
    rw [erase_right_comm]
    exact leaf_noncut (leaf_noncut cc hu (s.bridge cc)) (mem_erase.mpr ⟨uv.ne.symm, hv⟩) eq
  intro i hi j hj ij
  rcases mem_erase.mp hi with ⟨iu, iv⟩
  by_cases jv : j = v
  · exact mem_insert.mpr (.inl jv)
  refine mem_insert_of_mem (mem_erase.mpr ⟨?_, mem_erase.mpr ⟨jv, hj⟩⟩)
  rintro rfl
  have mem := s.attach j (mem_singleton_self _) i (mem_of_mem_erase iv) ij.symm
  exact iu (mem_singleton.mp ((mem_insert.mp mem).resolve_left (mem_erase.mp iv).1))

end RootedSide

namespace Digon

variable {K : Type} {S : Finset V} {a b : V → K} {c x z : V} {r : V → ℕ}

namespace MarkedContact

variable (m : MarkedContact G S a b c v x u z)
include m

theorem mem_group : z ∈ outsideGroup G S a b c x :=
  mem_outsideGroup.mpr (.inr ⟨m.mark, m.left, m.right⟩)

theorem touches_of_mem (hu : u ∈ B) : Touches G B (outsideGroup G S a b c x) :=
  ⟨u, hu, z, m.mem_group, m.adj⟩

/-- A bypass mark cannot be one of the direct contacts of its group. -/
theorem not_direct : z ∉ part G S a b x := by
  intro hz
  have hx : x ∈ part G S a b x :=
    self_mem (rep_parts.rep (mem_sdiff.mp (J_adj.mp m.edge).2.2.1).1).1
  rw [part_eq (mem_part.mp hz).2, m.mark.single, mem_singleton] at hx
  exact m.right.ne hx.symm

/-- At any vertex touching this mark the entire group cannot consist
of a single direct neighbour. -/
theorem ne_single_direct {j t : V} (jz : G.Adj j z) (ht : t ∈ part G S a b x) :
    contacts G S a b c j x ≠ {t} := by
  intro eq
  have hz : z ∈ contacts G S a b c j x := mem_filter.mpr ⟨m.mem_group, jz⟩
  rw [eq, mem_singleton] at hz
  exact m.not_direct (hz.symm ▸ ht)

/-- The mark can have many neighbours outside C. All its blockers
in the chosen direction are in C. -/
theorem only (hs : 2 ≤ S.card) (ha : ProperOn G S a) (hb : ProperOn G S b)
    (h : StrongWait G S a b)
    (unique : ∀ j ∈ part G S a b c, G.Adj z j → j = u) :
    Only G S a b z u ∨ Only G S b a z u := by
  have hu := mem_of_mem_erase m.inside
  have us := part_subset hu
  rw [part_eq (mem_part.mp hu).2] at unique
  obtain ⟨_, _, sides⟩ := m.mark.sides ha hb hs h
  rcases sides.cover u us m.adj.symm with ⟨_, inc⟩ | ⟨_, out⟩
  · exact .inr (m.mark.reverse.only_of_unique_contact sides.reverse us m.adj.symm inc.symm
      (by rw [part_reverse]; exact unique))
  · exact .inl (m.mark.only_of_unique_contact sides us m.adj.symm out unique)

variable [DecidableEq K]

/-- If u has an internal neighbour and all its external contacts go to
the group of this mark, it is free in S. Count every vertex in each
group, including repeated direct contacts and parallel bypasses. -/
theorem free_of_one_group (ear : Ear G S a b c) (ind : Independent G (markedVertices G S a b))
    (hs : 2 ≤ S.card) (ha : ProperOn G S a) (hb : ProperOn G S b) (h : StrongWait G S a b)
    (hv : v ∈ part G S a b c) (uv : G.Adj u v)
    (one : ∀ y, (J G S a b).Adj c y → (contacts G S a b c u y).Nonempty → y = x) :
    (otherColours G S a b u).card < (S.filter (G.Adj u)).card := by
  have hu := mem_of_mem_erase m.inside
  have bound (y : V) (edge : (J G S a b).Adj c y) :
      (otherColours G (contacts G S a b c u y) a b u).card ≤
        (contacts G S a b c u y).card := by
    by_contra! pos
    obtain ⟨_, j, hj, eq⟩ := ((contacts_group hu edge).positive_iff hs ha hb h).mp pos
    have yx := one y edge ⟨j, by rw [eq]; exact mem_singleton_self _⟩
    subst y
    exact m.ne_single_direct m.adj hj eq
  obtain ⟨degree, colours⟩ := ear.contact_totals ind hu
  rw [degree]
  refine lt_of_le_of_lt (colours.trans (sum_le_sum fun y hy => bound y (mem_filter.mp hy).2)) ?_
  exact Nat.lt_add_of_pos_left (card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, uv⟩⟩)

end MarkedContact

variable [DecidableEq K]

/-! ### Assigning contacts to the two components -/

/-- The two marks meet different sides. The singleton side can touch
only its assigned group, and its mark touches no other vertex in C.
This conclusion uses independence but permits a payment. -/
theorem Ear.split_leaf_marks (ear : Ear G S a b c)
    (ord : NoncrossingOn G S r) (ind : Independent G (markedVertices G S a b))
    (hs : 2 ≤ S.card) (ha : ProperOn G S a) (hb : ProperOn G S b) (h : StrongWait G S a b)
    (hu : u ∈ part G S a b c) (leaf : ((part G S a b c).filter (G.Adj u)).card = 1)
    (hv : v ∈ part G S a b c) (uv : G.Adj u v)
    (two : ((part G S a b c).filter (G.Adj v)).card = 2)
    (nf : (S.filter (G.Adj v)).card ≤ (otherColours G S a b v).card) :
    ∃ x z, MarkedContact G S a b c v x u z ∧
      (∀ y, (J G S a b).Adj c y → (contacts G S a b c u y).Nonempty → y = x) ∧
      (∀ j ∈ part G S a b c, G.Adj z j → j = u) := by
  obtain ⟨single, rest⟩ := RootedSide.split_leaf (part_connected ear.active) hu leaf hv uv two
  obtain ⟨bound, tight⟩ := ear.nonfree_degree ind hs ha hb h hv nf
  have full := tight (ear.upper.trans two.ge)
  have hit (j : V) (edge : (J G S a b).Adj c j) :
      ∃ t ∈ outsideGroup G S a b c j, G.Adj v t := by
    obtain ⟨t, _, eq⟩ := (full j edge).2
    exact ⟨t, mem_filter.mp (show t ∈ contacts G S a b c v j by rw [eq]; simp)⟩
  have separate {A : Finset V} (side : RootedSide G (part G S a b c) v A)
      {p q : V} (ep : (J G S a b).Adj c p) (eq : (J G S a b).Adj c q) (ne : p ≠ q)
      (tp : Touches G A (outsideGroup G S a b c p))
      (tq : Touches G A (outsideGroup G S a b c q)) : False :=
    ear.no_shared_groups ord ind hv side.sub side.conn ep eq ne (hit p ep) (hit q eq) tp tq
  -- Orient the pair of groups so that x is met by the singleton.
  obtain ⟨x, y, z, i, w, ne, mx, my, hi⟩ :
      ∃ x y z i w, x ≠ y ∧ MarkedContact G S a b c v x u z ∧
        MarkedContact G S a b c v y i w ∧ i ∈ ((part G S a b c).erase v).erase u := by
    obtain ⟨p, q, j, k, z, w, ne, mp, _, mq, _⟩ :=
      ear.opposite_marks ord ind ha h hv (two.ge.trans bound) full
    by_cases ju : j = u
    · subst j
      refine ⟨p, q, z, k, w, ne, mp, mq, mem_erase.mpr ⟨?_, mq.inside⟩⟩
      intro ku
      exact separate single mp.edge mq.edge ne (mp.touches_of_mem (mem_singleton_self _))
        (mq.touches_of_mem (mem_singleton.mpr ku))
    have jr := mem_erase.mpr ⟨ju, mp.inside⟩
    by_cases ku : k = u
    · subst k
      exact ⟨q, p, w, j, z, ne.symm, mq, mp, jr⟩
    exact (separate rest mp.edge mq.edge ne (mp.touches_of_mem jr)
      (mq.touches_of_mem (mem_erase.mpr ⟨ku, mq.inside⟩))).elim
  refine ⟨x, z, mx, ?_, ?_⟩
  · rintro j edge ⟨t, ht⟩
    by_contra diff
    exact separate single edge mx.edge diff
      ⟨u, mem_singleton_self _, t, mem_filter.mp ht⟩ (mx.touches_of_mem (mem_singleton_self _))
  · intro j hj zj
    by_contra ju
    by_cases jv : j = v
    · subst j
      obtain ⟨t, ht, eq⟩ := (full x mx.edge).2
      exact mx.ne_single_direct zj.symm ht eq
    exact separate rest mx.edge my.edge ne
      ⟨j, mem_erase.mpr ⟨ju, mem_erase.mpr ⟨jv, hj⟩⟩, z, mx.mem_group, zj.symm⟩
      (my.touches_of_mem hi)

/-- A degree-two non-free neighbour of a leaf gives a specific
singleton payment in one of the two orientations. -/
theorem Ear.leaf_blocker (ear : Ear G S a b c)
    (ord : NoncrossingOn G S r) (ind : Independent G (markedVertices G S a b))
    (hs : 2 ≤ S.card) (ha : ProperOn G S a) (hb : ProperOn G S b) (h : StrongWait G S a b)
    (hu : u ∈ part G S a b c) (leaf : ((part G S a b c).filter (G.Adj u)).card = 1)
    (hv : v ∈ part G S a b c) (uv : G.Adj u v)
    (two : ((part G S a b c).filter (G.Adj v)).card = 2)
    (nf : (S.filter (G.Adj v)).card ≤ (otherColours G S a b v).card) :
    ∃ z, Marked G S a b z ∧ (Only G S a b z u ∨ Only G S b a z u) ∧
      (otherColours G S a b u).card < (S.filter (G.Adj u)).card := by
  obtain ⟨_, z, m, one, unique⟩ :=
    ear.split_leaf_marks ord ind hs ha hb h hu leaf hv uv two nf
  exact ⟨z, m.mark, m.only hs ha hb h unique, m.free_of_one_group ear ind hs ha hb h hv uv one⟩

section NoPayment

variable (ear : Ear G S a b c) (ord : NoncrossingOn G S r) (hs : 2 ≤ S.card)
    (ha : ProperOn G S a) (hb : ProperOn G S b) (h : StrongWait G S a b)
    (nc : ¬ Chain G S a b) (nc' : ¬ Chain G S b a)
    (nb : ¬ Boundary G S a b) (nr : ¬ Boundary G S b a)

include ear ord hs ha hb h nc nc' nb nr

theorem Ear.no_leaf_of_nonfree_two (hv : v ∈ part G S a b c)
    (nf : (S.filter (G.Adj v)).card ≤ (otherColours G S a b v).card)
    (two : ((part G S a b c).filter (G.Adj v)).card = 2)
    (hu : u ∈ part G S a b c) (leaf : ((part G S a b c).filter (G.Adj u)).card = 1) :
    ¬ G.Adj u v := by
  intro uv
  have ind := marked_independent hs ha hb h nc nc' nb nr
  obtain ⟨z, _, only | only, few⟩ := ear.leaf_blocker ord ind hs ha hb h hu leaf hv uv two nf
  · exact (only.nonfree nb).not_gt few
  · have free : FreeOn G S a b {u} := fun j hj => (mem_singleton.mp hj).symm ▸ few
    exact (only.nonfree nr).not_gt (free.reverse u (mem_singleton_self _))

/-- The leafNbr field of PartFree for neighbours of internal degree at least two. -/
theorem Ear.leafNbr : ∀ u ∈ part G S a b c, ((part G S a b c).filter (G.Adj u)).card = 1 →
    ∀ v ∈ part G S a b c, G.Adj u v → 2 ≤ ((part G S a b c).filter (G.Adj v)).card →
    (otherColours G S a b v).card < (S.filter (G.Adj v)).card := by
  intro u hu leaf v hv uv deg
  rcases deg.eq_or_lt with two | high
  · exact lt_of_not_ge fun nf =>
      ear.no_leaf_of_nonfree_two ord hs ha hb h nc nc' nb nr hv nf two.symm hu leaf uv
  · exact ear.high ord hs ha hb h nc nc' nb nr v hv high

/-- In a connected part on at least three vertices this gives the entire
leafNbr field. The two-vertex case would require a degree-one neighbour. -/
theorem Ear.leafNbr_of_three (big : 3 ≤ (part G S a b c).card) :
    ∀ u ∈ part G S a b c, ((part G S a b c).filter (G.Adj u)).card = 1 →
    ∀ v ∈ part G S a b c, G.Adj u v →
    (otherColours G S a b v).card < (S.filter (G.Adj v)).card := by
  intro u hu leaf v hv uv
  apply ear.leafNbr ord hs ha hb h nc nc' nb nr u hu leaf v hv uv
  by_contra! small
  rw [RootedSide.pair_of_leaves (part_connected ear.active) hu leaf hv uv
    (Nat.le_of_lt_succ small)] at big
  exact (by decide : ¬ 3 ≤ (2 : ℕ)) (big.trans card_le_two)

end NoPayment

end Digon

namespace LeafChecks

/-- K₂ leaves one nonempty side. Its unique neighbour fails the
degree hypothesis of split_leaf, and the proposed second side is empty. -/
private theorem edge :
    let H := (⊤ : SimpleGraph (Fin 2))
    let C : Finset (Fin 2) := univ
    (C.filter (H.Adj 0)).card = 1 ∧ (C.filter (H.Adj 1)).card = 1 ∧
      RootedSide H C 1 {0} ∧ C = {1, 0} ∧ ¬ RootedSide H C 1 ((C.erase 1).erase 0) := by
  intro H C
  have cc : (H.induce (C : Set (Fin 2))).Connected := by
    rw [SimpleGraph.induce_top, SimpleGraph.connected_top_iff]
    exact ⟨⟨0, mem_univ _⟩⟩
  have left : (C.filter (H.Adj 0)).card = 1 := by decide
  have right : (C.filter (H.Adj 1)).card = 1 := by decide
  have e : H.Adj 0 1 := by decide
  refine ⟨left, right, RootedSide.of_leaf (mem_univ _) left (mem_univ _) e,
    RootedSide.pair_of_leaves cc (mem_univ _) left (mem_univ _) e right.le, ?_⟩
  intro side
  exact (by decide : ¬ ((C.erase 1).erase 0).Nonempty) side.nonempty

/-- On the path 0–1–2–3 the second side is a whole edge. -/
private theorem path :
    RootedSide (SimpleGraph.pathGraph 4) univ 1 {0} ∧
      RootedSide (SimpleGraph.pathGraph 4) univ 1 {2, 3} := by
  let H := SimpleGraph.pathGraph 4
  let : DecidableRel H.Adj := fun _ _ => decidable_of_iff' _ SimpleGraph.pathGraph_adj
  have cc : (H.induce (↑(univ : Finset (Fin 4)) : Set (Fin 4))).Connected := by
    rw [coe_univ, H.induceUnivIso.connected_iff]
    exact SimpleGraph.connected_pathGraph_add_one 3
  have sides := RootedSide.split_leaf (u := 0) (v := 1) cc
    (mem_univ _) (by decide) (mem_univ _) (by decide) (by decide)
  rw [show ((univ : Finset (Fin 4)).erase 1).erase 0 = {2, 3} by decide] at sides
  exact sides

end LeafChecks

end AutoMath.OuterplanarRecolouring
