import AutoMath.OuterplanarEndBlock

/-!
# Selecting two terminal pieces of a digon part

Keep the interior of each side separate from its attachment. Successive
interiors shrink, even when the attachment changes. Thus the two searches
started in different components can never return the same non-root vertex.
-/

namespace AutoMath.OuterplanarRecolouring

open Finset

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {C A D : Finset V} {z u v : V}

/-- A is one component of C with z deleted. The enlarged set `insert z A`
can meet the rest of C only at z. -/
structure RootedSide (G : SimpleGraph V) (C : Finset V) (z : V) (A : Finset V) : Prop where
  root : z ∈ C
  sub : A ⊆ C.erase z
  conn : (G.induce (A : Set V)).Connected
  attach : ∀ x ∈ A, ∀ y ∈ C, G.Adj x y → y ∈ insert z A

/-- A proper terminal piece, including a bridge when A is a singleton. -/
structure EndSide (G : SimpleGraph V) (C : Finset V) (z : V) (A : Finset V) : Prop
    extends RootedSide G C z A where
  proper : insert z A ⊂ C
  del : ∀ x ∈ insert z A, (G.induce ((insert z A).erase x : Set V)).Connected

namespace RootedSide

theorem nonempty (s : RootedSide G C z A) : A.Nonempty := by
  obtain ⟨x⟩ := s.conn.nonempty
  exact ⟨x, x.property⟩

theorem away (s : RootedSide G C z A) : z ∉ A :=
  fun hz => notMem_erase z C (s.sub hz)

theorem incl (s : RootedSide G C z A) : insert z A ⊆ C :=
  insert_subset_iff.mpr ⟨s.root, s.sub.trans (erase_subset _ _)⟩

private theorem component (hz : z ∈ C) (x : (C.erase z : Set V)) :
    ∃ A, RootedSide G C z A ∧ ∀ y : (C.erase z : Set V),
      y.val ∈ A ↔ (G.induce (C.erase z : Set V)).Reachable x y := by
  classical
  let T := C.erase z
  let H := G.induce (T : Set V)
  let A := T.filter fun v => ∃ hv : v ∈ T, H.Reachable x ⟨v, hv⟩
  have mem (y : (T : Set V)) : y.val ∈ A ↔ H.Reachable x y :=
    ⟨fun hy => (mem_filter.mp hy).2.choose_spec,
     fun p => mem_filter.mpr ⟨y.property, y.property, p⟩⟩
  have sub : A ⊆ T := filter_subset _ _
  refine ⟨A, ⟨hz, sub, ?_, ?_⟩, mem⟩
  · let a : (A : Set V) := ⟨x.val, (mem x).mpr .rfl⟩
    refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨a, ?_⟩
    have lift (y : (T : Set V)) (p : H.Reachable x y) :
        (G.induce (A : Set V)).Reachable a ⟨y.val, (mem y).mpr p⟩ := by
      have path := (SimpleGraph.reachable_iff_reflTransGen _ _).mp p
      induction path with
      | refl => exact .rfl
      | @tail i j path e ih =>
        exact (ih ((SimpleGraph.reachable_iff_reflTransGen _ _).mpr path)).trans
          (SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr e))
    exact fun y => lift ⟨y.val, sub y.property⟩ ((mem _).mp y.property)
  · intro i hi j hj e
    by_cases eq : j = z
    · exact mem_insert.mpr (.inl eq)
    let b : (T : Set V) := ⟨j, mem_erase.mpr ⟨eq, hj⟩⟩
    exact mem_insert_of_mem ((mem b).mpr (((mem ⟨i, sub hi⟩).mp hi).trans
      (SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr e))))

/-- Choose the component containing u and a second one avoiding it. -/
theorem at_cut (hz : z ∈ C) (hu : u ∈ C.erase z)
    (cut : ¬ (G.induce (C.erase z : Set V)).Connected) :
    ∃ A D, RootedSide G C z A ∧ RootedSide G C z D ∧ u ∈ A ∧ Disjoint A D := by
  let x : (C.erase z : Set V) := ⟨u, hu⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable] at cut
  push Not at cut
  obtain ⟨y, apart⟩ := cut x
  obtain ⟨A, s, ha⟩ := component (G := G) hz x
  obtain ⟨D, t, hd⟩ := component (G := G) hz y
  refine ⟨A, D, s, t, (ha x).mpr .rfl, disjoint_left.mpr ?_⟩
  intro i hi hj
  let w : (C.erase z : Set V) := ⟨i, s.sub hi⟩
  exact apart (((ha w).mp hi).trans ((hd w).mp hj).symm)

/-- If the enlarged side still has a cut v, v is in its interior.
Choose a component avoiding the old root. Its only possible attachment
in the original C is now v. -/
theorem shrink (s : RootedSide G C z A) (hv : v ∈ insert z A)
    (cut : ¬ (G.induce ((insert z A).erase v : Set V)).Connected) :
    ∃ D, RootedSide G C v D ∧ D ⊂ A ∧ insert v D ⊂ C := by
  have ne : v ≠ z := by
    rintro rfl
    exact cut (by rw [erase_insert s.away]; exact s.conn)
  have va := (mem_insert.mp hv).resolve_left ne
  obtain ⟨_, D, _, t, first, dis⟩ := at_cut hv
    (mem_erase.mpr ⟨ne.symm, mem_insert_self _ _⟩) cut
  have sub : D ⊆ A := fun x hx =>
    (mem_insert.mp (mem_of_mem_erase (t.sub hx))).resolve_left fun eq =>
      disjoint_left.mp dis first (eq ▸ hx)
  have side : RootedSide G C v D :=
    ⟨s.incl hv, t.sub.trans (erase_subset_erase _ s.incl), t.conn,
      fun x hx y hy e => t.attach x hx y (s.attach x (sub hx) y hy e) e⟩
  have small : insert v D ⊆ A := insert_subset_iff.mpr ⟨va, sub⟩
  exact ⟨D, side, ⟨sub, fun h => t.away (h va)⟩,
    side.incl, fun h => s.away (small (h s.root))⟩

/-- Descend by strict cardinality of the interior. No block-cut tree or
drawing is required, and only the interior must stay on the original side. -/
theorem descend (s : RootedSide G C z A) (proper : insert z A ⊂ C) :
    ∃ w D, EndSide G C w D ∧ D ⊆ A := by
  induction A using (measure fun T : Finset V => T.card).wf.induction generalizing z with
  | h A ih =>
    by_cases del : ∀ x ∈ insert z A, (G.induce ((insert z A).erase x : Set V)).Connected
    · exact ⟨z, A, ⟨s, proper, del⟩, Subset.refl _⟩
    push Not at del
    obtain ⟨v, hv, cut⟩ := del
    obtain ⟨D, t, lt, small⟩ := s.shrink hv cut
    obtain ⟨w, E, term, sub⟩ := ih D (card_lt_card lt) t small
    exact ⟨w, E, term, sub.trans lt.1⟩

theorem proper_of_disjoint (s : RootedSide G C z A) (t : RootedSide G C z D)
    (dis : Disjoint A D) : insert z A ⊂ C := by
  obtain ⟨x, hx⟩ := t.nonempty
  obtain ⟨ne, xc⟩ := mem_erase.mp (t.sub hx)
  exact ⟨s.incl, fun h => disjoint_left.mp dis ((mem_insert.mp (h xc)).resolve_left ne) hx⟩

/-- The two roots can coincide. The two interiors cannot intersect. -/
theorem two_ends (size : 2 ≤ C.card) (hz : z ∈ C)
    (cut : ¬ (G.induce (C.erase z : Set V)).Connected) :
    ∃ i A j D, EndSide G C i A ∧ EndSide G C j D ∧ Disjoint A D := by
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (C.erase z).card by rw [card_erase_of_mem hz]; omega)
  obtain ⟨L, R, s, t, _, dis⟩ := at_cut hz hx cut
  obtain ⟨i, A, l, al⟩ := s.descend (s.proper_of_disjoint t dis)
  obtain ⟨j, D, r, dr⟩ := t.descend (t.proper_of_disjoint s dis.symm)
  exact ⟨i, A, j, D, l, r, dis.mono al dr⟩

omit [DecidableEq V] in
private theorem leaving (cc : (G.induce (C : Set V)).Connected)
    (ne : A.Nonempty) (lt : A ⊂ C) : ∃ x ∈ A, ∃ y ∈ C, y ∉ A ∧ G.Adj x y := by
  obtain ⟨a, ha⟩ := ne
  by_contra no
  apply lt.2
  have all (w : (C : Set V)) : w.val ∈ A := by
    have path := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (cc ⟨a, lt.1 ha⟩ w)
    induction path with
    | refl => exact ha
    | @tail x y _ e ih =>
      exact Classical.byContradiction fun out => no ⟨_, ih, _, y.property, out, e⟩
  exact fun x hx => all ⟨x, hx⟩

theorem neighbour (s : RootedSide G C z A) (cc : (G.induce (C : Set V)).Connected) :
    ∃ x ∈ A, G.Adj z x := by
  have lt : A ⊂ C := ⟨s.sub.trans (erase_subset _ _), fun h => s.away (h s.root)⟩
  obtain ⟨x, hx, y, hy, out, e⟩ := leaving cc s.nonempty lt
  have eq := (mem_insert.mp (s.attach x hx y hy e)).resolve_right out
  exact ⟨x, hx, eq ▸ e.symm⟩

theorem outside (s : RootedSide G C z A) (cc : (G.induce (C : Set V)).Connected)
    (proper : insert z A ⊂ C) : ∃ y ∈ C, y ∉ insert z A ∧ G.Adj z y := by
  obtain ⟨x, hx, y, hy, out, e⟩ := leaving cc (insert_nonempty _ _) proper
  rcases mem_insert.mp hx with rfl | hx
  · exact ⟨y, hy, out, e⟩
  · exact (out (s.attach x hx y hy e)).elim

/-- A proper side certifies that the attachment is a cut of C. -/
theorem cut (s : RootedSide G C z A) (proper : insert z A ⊂ C) :
    ¬ (G.induce (C.erase z : Set V)).Connected := by
  intro conn
  have lt : A ⊂ C.erase z := by
    refine ⟨s.sub, fun h => proper.2 ?_⟩
    intro y hy
    by_cases eq : y = z
    · exact mem_insert.mpr (.inl eq)
    exact mem_insert_of_mem (h (mem_erase.mpr ⟨eq, hy⟩))
  obtain ⟨x, hx, y, hy, out, e⟩ := leaving conn s.nonempty lt
  exact out ((mem_insert.mp (s.attach x hx y (mem_of_mem_erase hy) e)).resolve_left
    (mem_erase.mp hy).1)

/-- Sides with the same root that share an interior vertex coincide. -/
theorem eq_of_common (s : RootedSide G C z A) (t : RootedSide G C z D)
    (hu : u ∈ A) (hv : u ∈ D) : A = D := by
  have incl {L R} (l : RootedSide G C z L) (r : RootedSide G C z R)
      (hl : u ∈ L) (hr : u ∈ R) : L ⊆ R := by
    have all (y : (L : Set V)) : y.val ∈ R := by
      have path := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (l.conn ⟨u, hl⟩ y)
      induction path with
      | refl => exact hr
      | @tail x y _ e ih =>
        obtain ⟨ne, yc⟩ := mem_erase.mp (l.sub y.property)
        exact (mem_insert.mp (r.attach x ih y yc e)).resolve_left ne
    exact fun x hx => all ⟨x, hx⟩
  exact Subset.antisymm (incl s t hu hv) (incl t s hv hu)

theorem singleton_of_small (s : RootedSide G C z A) (small : ¬ 3 ≤ (insert z A).card) :
    ∃ u, A = {u} := by
  rw [card_insert_of_notMem s.away] at small
  have := card_pos.mpr s.nonempty
  exact card_eq_one.mp (by omega)

variable [DecidableRel G.Adj]

/-- A singleton side is a leaf of C, even if it has neighbours in S outside C. -/
theorem bridge (s : RootedSide G C z {u}) (cc : (G.induce (C : Set V)).Connected) :
    C.filter (G.Adj u) = {z} := by
  obtain ⟨x, hx, e⟩ := s.neighbour cc
  rw [mem_singleton.mp hx] at e
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_filter.mpr ⟨s.root, e.symm⟩))
  intro y hy
  obtain ⟨hy, adj⟩ := mem_filter.mp hy
  exact mem_singleton.mpr ((mem_insert.mp (s.attach u (mem_singleton_self _) y hy adj)).resolve_right
    fun h => adj.ne (mem_singleton.mp h).symm)

/-- A cut would have a neighbour in each of two disjoint components. -/
theorem leaf_noncut (cc : (G.induce (C : Set V)).Connected)
    (hu : u ∈ C) (leaf : C.filter (G.Adj u) = {z}) :
    (G.induce (C.erase u : Set V)).Connected := by
  have hz := mem_filter.mp (show z ∈ C.filter (G.Adj u) by rw [leaf]; simp)
  by_contra cut
  obtain ⟨L, R, _, t, zl, dis⟩ := at_cut hu (mem_erase.mpr ⟨hz.2.ne.symm, hz.1⟩) cut
  obtain ⟨x, hx, e⟩ := t.neighbour cc
  have mem : x ∈ C.filter (G.Adj u) := mem_filter.mpr ⟨mem_of_mem_erase (t.sub hx), e⟩
  rw [leaf, mem_singleton] at mem
  exact disjoint_left.mp dis zl (mem ▸ hx)

end RootedSide

variable [DecidableRel G.Adj]

/-- There are two neighbours on the block (delete the first to find
the second) and another in the rest of C. -/
theorem EndSide.root_degree (t : EndSide G C z A) (cc : (G.induce (C : Set V)).Connected)
    (big : 3 ≤ (insert z A).card) : 3 ≤ (C.filter (G.Adj z)).card := by
  let B := insert z A
  obtain ⟨x, hx, e⟩ := t.neighbour cc
  have xb : x ∈ B := mem_insert_of_mem hx
  have zb : z ∈ B := mem_insert_self _ _
  have size : 1 < (B.erase x).card := by
    rw [card_erase_of_mem xb]
    change 3 ≤ B.card at big
    omega
  have : Nontrivial (B.erase x : Set V) :=
    Set.nontrivial_coe_sort.mpr (one_lt_card_iff_nontrivial.mp size)
  obtain ⟨y, f⟩ := (t.del x xb).preconnected.exists_adj_of_nontrivial
    ⟨z, mem_erase.mpr ⟨e.ne, zb⟩⟩
  obtain ⟨ne, yb⟩ := mem_erase.mp y.property
  have two : 1 < (B.filter (G.Adj z)).card := one_lt_card.mpr
    ⟨x, mem_filter.mpr ⟨xb, e⟩, y.val, mem_filter.mpr ⟨yb, f⟩, ne.symm⟩
  obtain ⟨w, hw, out, g⟩ := t.outside cc t.proper
  have lt : B.filter (G.Adj z) ⊂ C.filter (G.Adj z) :=
    ⟨filter_subset_filter _ t.incl,
     fun h => out (mem_filter.mp (h (mem_filter.mpr ⟨hw, g⟩))).1⟩
  exact lt_of_le_of_lt two (card_lt_card lt)

namespace Digon

variable {K : Type} {S : Finset V} {a b : V → K} {c : V} {r : V → ℕ}

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem reroot (partC : C = part G S a b c) (hu : u ∈ C) : C = part G S a b u := by
  rw [partC] at hu
  exact partC.trans (part_eq (mem_part.mp hu).2)

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem connected_of_part_eq (partC : C = part G S a b c) (hu : u ∈ C) :
    (G.induce (C : Set V)).Connected := by
  rw [reroot partC hu]
  exact part_connected (part_subset (partC ▸ hu : u ∈ part G S a b c))

omit [DecidableRel G.Adj] in
theorem terminal_of_side (partC : C = part G S a b c) (t : EndSide G C z A)
    (big : 3 ≤ (insert z A).card) : TerminalBlock G S C (insert z A) a b z := by
  refine ⟨reroot partC t.root, t.incl, mem_insert_self _ _, big, t.del, ?_⟩
  exact fun x hx ne => t.attach x ((mem_insert.mp hx).resolve_left ne)

/-- Both waits are at the same non-cut vertex. The two outside neighbours
are distinct, with no requirement on the neighbours of another witness. -/
structure ExitWitness (G : SimpleGraph V) (S C : Finset V) (a b : V → K) (u : V) : Prop where
  mem : u ∈ C
  noncut : (G.induce (C.erase u : Set V)).Connected
  exits : ∃ x ∈ S \ C, ∃ y ∈ S \ C,
    x ≠ y ∧ G.Adj u x ∧ b u = a x ∧ G.Adj u y ∧ b y = a u

variable [DecidableEq K]

omit [DecidableRel G.Adj] in
/-- The two contacts at a witness even lie in different digon parts.
Otherwise the outgoing wait would propagate to the incoming neighbour,
making that edge internal. -/
theorem ExitWitness.distinct_parts (w : ExitWitness G S C a b u)
    (partC : C = part G S a b c) (hb : ProperOn G S b) :
    ∃ x ∈ S \ C, ∃ y ∈ S \ C, part G S a b x ≠ part G S a b y ∧
      G.Adj u x ∧ b u = a x ∧ G.Adj u y ∧ b y = a u := by
  obtain ⟨x, hx, y, hy, _, e, out, f, inc⟩ := w.exits
  refine ⟨x, hx, y, hy, ?_, e, out, f, inc⟩
  intro same
  have sub : C ⊆ S := partC.symm ▸ part_subset
  have hu := sub w.mem
  obtain ⟨ys, ext⟩ := mem_sdiff.mp hy
  have step : (graph G S a b).Adj u y :=
    ⟨hu, ys, f, outgoing_uniform hb hu ys f same out, inc⟩
  apply ext
  rw [reroot partC w.mem]
  exact mem_part.mpr ⟨ys, step.reachable⟩

/-- Internal degrees refer to C. Freeness always uses all active neighbours in S. -/
structure PartFree (G : SimpleGraph V) [DecidableRel G.Adj] (S C : Finset V)
    (a b : V → K) : Prop where
  noncut : ∀ x ∈ C, (G.induce (C.erase x : Set V)).Connected →
    (otherColours G S a b x).card < (S.filter (G.Adj x)).card
  high : ∀ x ∈ C, 3 ≤ (C.filter (G.Adj x)).card →
    (otherColours G S a b x).card < (S.filter (G.Adj x)).card
  leafNbr : ∀ u ∈ C, (C.filter (G.Adj u)).card = 1 → ∀ x ∈ C, G.Adj u x →
    (otherColours G S a b x).card < (S.filter (G.Adj x)).card

/-- The only potential cut vertex of this block has high internal degree. -/
theorem PartFree.block (free : PartFree G S C a b) (partC : C = part G S a b c)
    (t : EndSide G C z A) (big : 3 ≤ (insert z A).card) :
    FreeOn G S a b (insert z A) := by
  have block := terminal_of_side partC t big
  intro x hx
  by_cases eq : x = z
  · subst x
    exact free.high z t.root (t.root_degree (connected_of_part_eq partC t.root) big)
  exact free.noncut x (t.incl hx) (block.noncut hx eq)

omit [DecidableEq K] in
/-- In either orientation, if no wait leaves C at a leaf then its internal
neighbour is its only blocker. -/
theorem only_of_no_leaf_exit (sub : C ⊆ S) (hu : u ∈ C) (leaf : C.filter (G.Adj u) = {z})
    (eq : b u = a z) (none : ¬ WaitTo G a b u (S \ C)) : Only G S a b u z := by
  have hz := mem_filter.mp (show z ∈ C.filter (G.Adj u) by rw [leaf]; simp)
  refine ⟨sub hu, sub hz.1, hz.2, eq, ?_⟩
  intro x hx e f
  have xc : x ∈ C := Classical.byContradiction fun out =>
    none ⟨x, mem_sdiff.mpr ⟨hx, out⟩, e, f⟩
  have mem : x ∈ C.filter (G.Adj u) := mem_filter.mpr ⟨xc, e⟩
  rwa [leaf, mem_singleton] at mem

theorem leaf_witness (partC : C = part G S a b c) (ha : ProperOn G S a) (hb : ProperOn G S b)
    (free : PartFree G S C a b) (nb : ¬ Boundary G S a b) (nr : ¬ Boundary G S b a)
    (hu : u ∈ C) (leaf : C.filter (G.Adj u) = {z}) : ExitWitness G S C a b u := by
  have sub : C ⊆ S := partC.symm ▸ part_subset
  have cc := connected_of_part_eq partC hu
  have hz := mem_filter.mp (show z ∈ C.filter (G.Adj u) by rw [leaf]; simp)
  have swap := internal_mutual ha hb (sub hu) (sub hz.1) hz.2
    ((reroot partC hu).symm.trans (reroot partC hz.1))
  have f : FreeOn G S a b {z} := by
    intro w hw
    rw [mem_singleton.mp hw]
    exact free.leafNbr u hu (by rw [leaf, card_singleton]) z hz.1 hz.2
  have out : WaitTo G a b u (S \ C) := by
    by_contra none
    exact (only_of_no_leaf_exit sub hu leaf swap.2.2.2.1 none).nonfree nb |>.not_gt
      (f z (mem_singleton_self _))
  have inc : WaitTo G b a u (S \ C) := by
    by_contra none
    exact (only_of_no_leaf_exit sub hu leaf swap.2.2.2.2.symm none).nonfree nr |>.not_gt
      (f.reverse z (mem_singleton_self _))
  obtain ⟨x, hx, e, p⟩ := out
  obtain ⟨y, hy, g, q⟩ := inc
  refine ⟨hu, RootedSide.leaf_noncut cc hu leaf, x, hx, y, hy, ?_, e, p, g, q.symm⟩
  rintro rfl
  have step : (graph G S a b).Adj u x := ⟨sub hu, (mem_sdiff.mp hx).1, e, p, q.symm⟩
  apply (mem_sdiff.mp hx).2
  rw [reroot partC hu]
  exact mem_part.mpr ⟨step.2.1, step.reachable⟩

/-- A proper terminal piece supplies a witness in its interior. For a
nontrivial block, only the exterior of C needs to be connected. -/
theorem end_witness (partC : C = part G S a b c)
    (order : NoncrossingOn G S r) (ha : ProperOn G S a) (hb : ProperOn G S b)
    (free : PartFree G S C a b) (nb : ¬ Boundary G S a b) (nr : ¬ Boundary G S b a)
    (co : (G.induce (↑(S \ C) : Set V)).Connected) (t : EndSide G C z A) :
    ∃ u ∈ A, ExitWitness G S C a b u := by
  by_cases big : 3 ≤ (insert z A).card
  · have block := terminal_of_side partC t big
    obtain ⟨u, hu, ne, _, _, out⟩ :=
      block.common_exit order ha hb (free.block partC t big) nb nr (.inr co)
    exact ⟨u, (mem_insert.mp hu).resolve_left ne, t.incl hu, block.noncut hu ne, out⟩
  obtain ⟨u, rfl⟩ := t.singleton_of_small big
  have cc := connected_of_part_eq partC t.root
  have hu := mem_singleton_self u
  exact ⟨u, hu, leaf_witness partC ha hb free nb nr (mem_of_mem_erase (t.sub hu))
    (t.bridge cc)⟩

omit [DecidableEq K] in
theorem leaf_of_two (cc : (G.induce (C : Set V)).Connected) (two : C.card = 2)
    (hu : u ∈ C) (hv : v ∈ C) (ne : u ≠ v) : C.filter (G.Adj u) = {v} := by
  have small : (C.erase u).card ≤ 1 := by rw [card_erase_of_mem hu, two]
  have eq (x : V) (hx : x ∈ C) (e : G.Adj u x) : x = v :=
    card_le_one.mp small x (mem_erase.mpr ⟨e.ne.symm, hx⟩) v (mem_erase.mpr ⟨ne.symm, hv⟩)
  have : Nontrivial (C : Set V) :=
    Set.nontrivial_coe_sort.mpr (one_lt_card_iff_nontrivial.mp (by omega))
  obtain ⟨x, e⟩ := cc.preconnected.exists_adj_of_nontrivial ⟨u, hu⟩
  have edge : G.Adj u x.val := e
  rw [eq x x.property edge] at edge
  exact Subset.antisymm (fun y hy => mem_singleton.mpr
    (eq y (mem_filter.mp hy).1 (mem_filter.mp hy).2))
    (singleton_subset_iff.mpr (mem_filter.mpr ⟨hv, edge⟩))

/-- Conditional two-witness theorem for a nonsingleton digon part.
The two witnesses are non-cuts in C and each has distinct entering
and leaving neighbours in S outside C. No chain or strong wait
assumption is needed once the three freeness estimates are available. -/
theorem two_witnesses (partC : C = part G S a b c) (size : 2 ≤ C.card)
    (order : NoncrossingOn G S r) (ha : ProperOn G S a) (hb : ProperOn G S b)
    (free : PartFree G S C a b) (nb : ¬ Boundary G S a b) (nr : ¬ Boundary G S b a)
    (co : (G.induce (↑(S \ C) : Set V)).Connected) :
    ∃ u v, u ≠ v ∧ ExitWitness G S C a b u ∧ ExitWitness G S C a b v := by
  obtain ⟨i, hi, j, hj, ne⟩ := one_lt_card.mp size
  by_cases two : C.card = 2
  · have cc := connected_of_part_eq partC hi
    exact ⟨i, j, ne, leaf_witness partC ha hb free nb nr hi (leaf_of_two cc two hi hj ne),
      leaf_witness partC ha hb free nb nr hj (leaf_of_two cc two hj hi ne.symm)⟩
  by_cases del : ∀ w ∈ C, (G.induce (C.erase w : Set V)).Connected
  · have block : TerminalBlock G S C C a b i :=
      ⟨reroot partC hi, Subset.refl _, hi, by omega, del, fun _ _ _ _ hy _ => hy⟩
    have all : FreeOn G S a b C := fun x hx => free.noncut x hx (del x hx)
    obtain ⟨u, hu, v, hv, diff, _, _, exits⟩ :=
      block.whole_two_exits order ha hb all nb nr co
    exact ⟨u, v, diff, ⟨hu, del u hu, exits u (by simp)⟩, hv, del v hv, exits v (by simp)⟩
  push Not at del
  obtain ⟨z, hz, cut⟩ := del
  obtain ⟨_, _, _, _, s, t, dis⟩ := RootedSide.two_ends size hz cut
  obtain ⟨u, hu, wu⟩ := end_witness partC order ha hb free nb nr co s
  obtain ⟨v, hv, wv⟩ := end_witness partC order ha hb free nb nr co t
  exact ⟨u, v, fun eq => disjoint_left.mp dis (eq ▸ hu) hv, wu, wv⟩

namespace SelectionChecks

/-- The actual swap on K₂ has no exterior. Each leaf waits only for
the other one and its free blocker gives Boundary. -/
private theorem edge :
    let H := (⊤ : SimpleGraph (Fin 2))
    let a := fun i : Fin 2 => i.val
    let b := fun i : Fin 2 => 1 - i.val
    ∀ i j, i ≠ j →
      (H.induce (univ.erase i : Set (Fin 2))).Connected ∧
      Only H univ a b i j ∧ Boundary H univ a b := by
  intro H a b i j ne
  have cc : (H.induce ↑(univ : Finset (Fin 2))).Connected := by
    rw [SimpleGraph.induce_top, SimpleGraph.connected_top_iff]
    exact ⟨⟨0, mem_univ _⟩⟩
  have leaf := leaf_of_two cc (by decide) (mem_univ i) (mem_univ j) ne
  have swap : ∀ x y, x ≠ y → b x = a y := by decide
  have only := only_of_no_leaf_exit (Subset.refl _) (mem_univ i) leaf (swap i j ne)
    (by simp [WaitTo])
  have free : FreeOn H univ a b univ := by unfold FreeOn; decide
  exact ⟨RootedSide.leaf_noncut cc (mem_univ i) leaf, only,
    Classical.byContradiction fun nb => (only.nonfree nb).not_gt (free j (mem_univ j))⟩

private abbrev path : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun x y => x.val + 1 = y.val

local instance : DecidableRel path.Adj := fun _ _ => inferInstance

/-- On 0-1-2-3, starting with the side {2,3} at 1 requires a strict
descent. The root changes to 2 and the remaining interior is {3}. -/
private theorem changedRoot : EndSide path univ 2 {3} := by
  have cc : (path.induce ↑(univ : Finset (Fin 4))).Connected := by
    refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨⟨1, mem_univ _⟩, ?_⟩
    rintro ⟨x, hx⟩
    have cover : ∀ y : Fin 4, y = 1 ∨ path.Adj 1 y ∨ path.Adj 2 y := by decide
    rcases cover x with rfl | e | e
    · exact .rfl
    · exact SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr e)
    · have f : (path.induce ↑(univ : Finset (Fin 4))).Adj
          ⟨1, mem_univ _⟩ ⟨2, mem_univ _⟩ := SimpleGraph.induce_adj.mpr (by decide)
      exact f.reachable.trans (SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr e))
  have s : RootedSide path univ 1 {2, 3} := by
    refine ⟨mem_univ _, by decide, ?_, by decide⟩
    rw [coe_insert, coe_singleton]
    exact SimpleGraph.induce_pair_connected_of_adj (by decide)
  obtain ⟨w, D, t, sub⟩ := s.descend (by decide)
  have small : ∀ y : Fin 4, ¬ 3 ≤ (univ.filter (path.Adj y)).card := by decide
  obtain ⟨x, rfl⟩ := t.singleton_of_small (fun big => small w (t.root_degree cc big))
  have last : ∀ y ∈ ({2, 3} : Finset (Fin 4)), ∀ i,
      univ.filter (path.Adj y) = {i} → y = 3 ∧ i = 2 := by decide
  obtain ⟨rfl, rfl⟩ := last x (singleton_subset_iff.mp sub) w (t.bridge cc)
  exact t

private abbrev squares : SimpleGraph (Fin 7) :=
  SimpleGraph.fromRel fun x y =>
    ((x = 0 ∨ x = 2) ∧ (y = 1 ∨ y = 3)) ∨ ((x = 0 ∨ x = 5) ∧ (y = 4 ∨ y = 6))

local instance : DecidableRel squares.Adj := fun _ _ => inferInstance

private abbrev L : Finset (Fin 7) := {1, 2, 3}
private abbrev R : Finset (Fin 7) := {4, 5, 6}

private theorem squares_connected :
    (squares.induce ↑(univ : Finset (Fin 7))).Connected := by
  have paths : ∀ x, x = 0 ∨ squares.Adj 0 x ∨ ∃ y, squares.Adj 0 y ∧ squares.Adj y x := by
    decide
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨⟨0, mem_univ _⟩, ?_⟩
  rintro ⟨x, hx⟩
  rcases paths x with rfl | e | ⟨y, f, g⟩
  · exact .rfl
  · exact SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr e)
  · have first : (squares.induce ↑(univ : Finset (Fin 7))).Adj
        ⟨0, mem_univ _⟩ ⟨y, mem_univ _⟩ := f
    exact first.reachable.trans (SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr g))

private theorem square_sides :
    RootedSide squares univ 0 L ∧ RootedSide squares univ 0 R := by
  have hub (T : Finset (Fin 7)) (i : Fin 7) (hi : i ∈ T)
      (all : ∀ j ∈ T, j = i ∨ squares.Adj i j) :
      (squares.induce (T : Set (Fin 7))).Connected := by
    refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨⟨i, hi⟩, ?_⟩
    rintro ⟨j, hj⟩
    rcases all j hj with rfl | e
    · exact .rfl
    · exact SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr e)
  exact ⟨⟨mem_univ _, by decide, hub L 2 (by decide) (by decide), by decide⟩,
    mem_univ _, by decide, hub R 5 (by decide) (by decide), by decide⟩

private theorem identify {i : Fin 7} {T : Finset (Fin 7)} (t : EndSide squares univ i T) :
    i = 0 ∧ (T = L ∨ T = R) := by
  have degrees : ∀ x : Fin 7, (univ.filter (squares.Adj x)).card = if x = 0 then 4 else 2 := by
    intro x
    fin_cases x <;> decide
  have big : 3 ≤ (insert i T).card := by
    by_contra small
    obtain ⟨x, rfl⟩ := t.singleton_of_small small
    have d := degrees x
    rw [t.bridge squares_connected, card_singleton] at d
    split at d <;> contradiction
  have h := t.root_degree squares_connected big
  rw [degrees] at h
  have eq : i = 0 := by split at h <;> omega
  subst i
  obtain ⟨x, hx⟩ := t.nonempty
  have cover : ∀ y : Fin 7, y ≠ 0 → y ∈ L ∨ y ∈ R := by decide
  exact ⟨rfl, (cover x (mem_erase.mp (t.sub hx)).1).imp
    (t.eq_of_common square_sides.1 hx) (t.eq_of_common square_sides.2 hx)⟩

/-- The two squares 0123 and 0456 exchange the same pair of colours.
The general selection at the common cut recovers exactly their interiors
in either order. All six non-root deletions lift to the whole graph. -/
private theorem twoSquares :
    let C := (univ : Finset (Fin 7))
    let a := (![0, 1, 0, 1, 1, 0, 1] : Fin 7 → ℕ)
    let b := (![1, 0, 1, 0, 0, 1, 0] : Fin 7 → ℕ)
    NoncrossingOn squares C Fin.val ∧ C = part squares C a b 0 ∧
    ¬ (squares.induce (C.erase 0 : Set (Fin 7))).Connected ∧
    (∃ A D, EndSide squares C 0 A ∧ EndSide squares C 0 D ∧
      ((A = L ∧ D = R) ∨ (A = R ∧ D = L))) ∧
    ∀ x : Fin 7, x ≠ 0 → (squares.induce (C.erase x : Set (Fin 7))).Connected := by
  intro C a b
  have order : NoncrossingOn squares C Fin.val := by
    refine ⟨Fin.val_injective.injOn, ?_⟩
    intro i j k l _ _ _ _ ij jk kl ik jl
    simp only [squares, SimpleGraph.fromRel_adj] at ik jl
    omega
  have changeColour : ∀ x y, squares.Adj x y → b x = a y := by decide
  have whole : C = part squares C a b 0 := by
    refine Subset.antisymm ?_ part_subset
    intro x hx
    let f : (squares.induce (C : Set (Fin 7))) →g graph squares C a b :=
      ⟨Subtype.val, fun {i j} e =>
        ⟨i.property, j.property, e, changeColour _ _ e, changeColour _ _ e.symm⟩⟩
    exact mem_part.mpr ⟨hx, (squares_connected ⟨0, mem_univ _⟩ ⟨x, hx⟩).map f⟩
  obtain ⟨l, r⟩ := square_sides
  have cut := l.cut (l.proper_of_disjoint r (by decide))
  obtain ⟨i, A, j, D, s, t, dis⟩ := RootedSide.two_ends (by decide) (mem_univ _) cut
  obtain ⟨rfl, ha⟩ := identify s
  obtain ⟨rfl, hd⟩ := identify t
  have sides : (A = L ∧ D = R) ∨ (A = R ∧ D = L) := by
    rcases ha with rfl | rfl <;> rcases hd with rfl | rfl
    · exact (disjoint_left.mp dis (show 1 ∈ L by decide) (by decide)).elim
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩
    · exact (disjoint_left.mp dis (show 4 ∈ R by decide) (by decide)).elim
  refine ⟨order, whole, cut, ⟨A, D, s, t, sides⟩, ?_⟩
  have both : EndSide squares C 0 L ∧ EndSide squares C 0 R := by
    rcases sides with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨s, t⟩
    · exact ⟨t, s⟩
  intro x ne
  have cover : ∀ y : Fin 7, y ≠ 0 → y ∈ L ∨ y ∈ R := by decide
  rcases cover x ne with hx | hx
  · exact (terminal_of_side whole both.1 (by decide)).noncut (mem_insert_of_mem hx) ne
  · exact (terminal_of_side whole both.2 (by decide)).noncut (mem_insert_of_mem hx) ne

end SelectionChecks
end Digon

end AutoMath.OuterplanarRecolouring
