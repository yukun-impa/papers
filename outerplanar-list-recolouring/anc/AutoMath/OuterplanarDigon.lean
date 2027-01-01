import AutoMath.OuterplanarListRecolouring

/-!
# Singleton digon components before suppression

Work on the active set of the list induction. Parts are connected components
of the mutual waits. Neighbouring parts are counted along **all** edges of
the original induced graph. A singleton with two neighbouring parts is
marked. Under the exclusions in the boundary argument the marked vertices
are independent, without assuming a noncrossing order.
-/

namespace AutoMath.OuterplanarRecolouring

open Finset

variable {V K : Type} {G : SimpleGraph V} {S T : Finset V} {a b : V → K}
variable {z u v w i o : V}

/-- A wait leaves every nonempty proper subset of the active vertices. -/
theorem StrongWait.exit (h : StrongWait G S a b) (ne : T.Nonempty) (lt : T ⊂ S) :
    ∃ x ∈ T, ∃ y ∈ S, G.Adj x y ∧ b x = a y ∧ y ∉ T := by
  by_contra hn
  refine h ⟨T, ne, lt.1, card_lt_card lt, ?_⟩
  intro x hx y hy e eq
  exact Classical.byContradiction fun ny => hn ⟨x, hx, y, hy, e, eq, ny⟩

theorem StrongWait.outgoing (h : StrongWait G S a b) (hs : 2 ≤ S.card) (hz : z ∈ S) :
    ∃ o ∈ S, G.Adj z o ∧ b z = a o := by
  classical
  have lt : ({z} : Finset V) ⊂ S := by
    refine ⟨singleton_subset_iff.mpr hz, fun sub => ?_⟩
    have := card_le_card sub
    rw [card_singleton] at this
    omega
  obtain ⟨x, hx, o, ho, e, eq, _⟩ := h.exit (singleton_nonempty z) lt
  rw [mem_singleton.mp hx] at e eq
  exact ⟨o, ho, e, eq⟩

theorem StrongWait.incoming (h : StrongWait G S a b) (hs : 2 ≤ S.card) (hz : z ∈ S) :
    ∃ i ∈ S, G.Adj z i ∧ b i = a z := by
  classical
  have ne : (S.erase z).Nonempty := card_pos.mp (by rw [card_erase_of_mem hz]; omega)
  obtain ⟨i, hi, y, hy, e, eq, ny⟩ := h.exit ne (erase_ssubset hz)
  have yz : y = z := Classical.byContradiction fun hn => ny (mem_erase.mpr ⟨hn, hy⟩)
  subst y
  exact ⟨i, mem_of_mem_erase hi, e.symm, eq⟩

/-- A free unique blocker pays with two singletons in the count criterion. -/
theorem Only.nonfree [DecidableEq V] [DecidableEq K] [DecidableRel G.Adj]
    (h : Only G S a b u v) (nb : ¬ Boundary G S a b) :
    (S.filter (G.Adj v)).card ≤ (otherColours G S a b v).card := by
  apply le_of_not_gt
  intro few
  refine nb ⟨{v}, {u}, a v, singleton_nonempty _, union_subset
    (singleton_subset_iff.mpr h.right) (singleton_subset_iff.mpr h.left),
    disjoint_singleton.mpr h.adj.ne.symm, by simp, ?_, ?_⟩
  · intro w hw
    rw [mem_singleton.mp hw]
    exact ⟨rfl, few⟩
  · intro w hw
    rw [mem_singleton.mp hw]
    exact ⟨⟨v, mem_singleton_self _, h.adj, h.eq⟩,
      fun x hx e eq => mem_singleton.mpr (h.unique x hx e eq)⟩

namespace Digon

def ProperOn (G : SimpleGraph V) (S : Finset V) (a : V → K) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → a u ≠ a v

/-- Both ends of every step must be active, even at intermediate vertices. -/
def graph (G : SimpleGraph V) (S : Finset V) (a b : V → K) : SimpleGraph V where
  Adj u v := u ∈ S ∧ v ∈ S ∧ G.Adj u v ∧ b u = a v ∧ b v = a u
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.2, h.2.2.2.1⟩⟩
  loopless := ⟨fun _ h => h.2.2.1.ne rfl⟩

noncomputable def part (G : SimpleGraph V) (S : Finset V) (a b : V → K) (u : V) :
    Finset V := by
  classical
  exact S.filter ((graph G S a b).Reachable u)

theorem mem_part : v ∈ part G S a b u ↔ v ∈ S ∧ (graph G S a b).Reachable u v := by
  classical
  exact mem_filter

theorem self_mem (hu : u ∈ S) : u ∈ part G S a b u := mem_part.mpr ⟨hu, .rfl⟩

theorem part_subset : part G S a b u ⊆ S := fun _ hv => (mem_part.mp hv).1

theorem part_eq (h : (graph G S a b).Reachable u v) : part G S a b u = part G S a b v := by
  ext w
  rw [mem_part, mem_part]
  exact and_congr_right fun _ => ⟨h.symm.trans, h.trans⟩

theorem part_eq_iff (hv : v ∈ S) : part G S a b u = part G S a b v ↔ v ∈ part G S a b u :=
  ⟨fun eq => eq.symm ▸ self_mem hv, fun h => part_eq (mem_part.mp h).2⟩

theorem part_disjoint (h : part G S a b u ≠ part G S a b v) :
    Disjoint (part G S a b u) (part G S a b v) := by
  refine disjoint_left.mpr fun _ hu hv => ?_
  exact h (part_eq ((mem_part.mp hu).2.trans (mem_part.mp hv).2.symm))

theorem part_reverse : part G S b a = part G S a b := by
  have eq : graph G S b a = graph G S a b := by
    ext x y
    constructor <;> rintro ⟨hx, hy, e, p, q⟩ <;> exact ⟨hx, hy, e, q.symm, p.symm⟩
  funext x
  ext y
  rw [mem_part, mem_part, eq]

/-- The vertices of a part induce a connected subgraph of G. -/
theorem part_connected (hu : u ∈ S) :
    (G.induce (part G S a b u : Set V)).Connected := by
  let P := part G S a b u
  let root : (P : Set V) := ⟨u, self_mem hu⟩
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨root, ?_⟩
  have liftPath (x : V) (h : (graph G S a b).Reachable u x) :
      ∀ hx : x ∈ P, (G.induce (P : Set V)).Reachable root ⟨x, hx⟩ := by
    have path := (SimpleGraph.reachable_iff_reflTransGen _ _).mp h
    clear h
    induction path with
    | refl => exact fun _ => .rfl
    | @tail x y path e ih =>
      intro hy
      have hx : x ∈ P := mem_part.mpr
        ⟨e.1, (SimpleGraph.reachable_iff_reflTransGen _ _).mpr path⟩
      exact (ih hx).trans (SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr e.2.2.1))
  exact fun x => liftPath x (mem_part.mp x.property).2 x.property

section Colours

variable [DecidableEq K]

def pair (a b : V → K) (v : V) : Finset K := {a v, b v}

theorem mem_pair {c : K} : c ∈ pair a b v ↔ c = a v ∨ c = b v := by
  simp only [pair, mem_insert, mem_singleton]

theorem pair_card (ha : ProperOn G S a) (hs : 2 ≤ S.card) (h : StrongWait G S a b)
    (hu : u ∈ S) : (pair a b u).card = 2 := by
  obtain ⟨v, hv, e, eq⟩ := h.outgoing hs hu
  simp [pair, eq, ha u hu v hv e]

theorem pair_eq (h : part G S a b u = part G S a b v) (hv : v ∈ S) :
    pair a b u = pair a b v := by
  have reach := (mem_part.mp ((part_eq_iff hv).mp h)).2
  have path := (SimpleGraph.reachable_iff_reflTransGen _ _).mp reach
  clear h hv reach
  induction path with
  | refl => rfl
  | @tail x y _ e ih =>
    refine ih.trans ?_
    unfold pair
    rw [e.2.2.2.1, e.2.2.2.2, pair_comm]

theorem mutual_of_pair_eq (ha : ProperOn G S a) (hb : ProperOn G S b)
    (hu : u ∈ S) (hv : v ∈ S) (e : G.Adj u v) (h : pair a b u = pair a b v) :
    (graph G S a b).Adj u v := by
  have bu : b u ∈ pair a b v := h ▸ mem_pair.mpr (.inr rfl)
  have au : a u ∈ pair a b v := h ▸ mem_pair.mpr (.inl rfl)
  exact ⟨hu, hv, e, (mem_pair.mp bu).resolve_right (hb u hu v hv e),
    ((mem_pair.mp au).resolve_left (ha u hu v hv e)).symm⟩

theorem internal_mutual (ha : ProperOn G S a) (hb : ProperOn G S b)
    (hu : u ∈ S) (hv : v ∈ S) (e : G.Adj u v)
    (h : part G S a b u = part G S a b v) : (graph G S a b).Adj u v :=
  mutual_of_pair_eq ha hb hu hv e (pair_eq h hv)

theorem external_pair_ne (ha : ProperOn G S a) (hb : ProperOn G S b)
    (hu : u ∈ S) (hv : v ∈ S) (e : G.Adj u v)
    (h : part G S a b u ≠ part G S a b v) : pair a b u ≠ pair a b v :=
  fun eq => h (part_eq (mutual_of_pair_eq ha hb hu hv e eq).reachable)

/-- A contact using the target of z forces every contact from z to that
part to use it. This does not require z to be a singleton. -/
theorem outgoing_uniform (hb : ProperOn G S b) (hz : z ∈ S) (hv : v ∈ S)
    (e : G.Adj z v) (h : part G S a b u = part G S a b v) (out : b z = a u) :
    b z = a v := by
  have mem : b z ∈ pair a b v := by rw [← pair_eq h hv]; exact mem_pair.mpr (.inl out)
  exact (mem_pair.mp mem).resolve_right (hb z hz v hv e)

theorem incoming_uniform (ha : ProperOn G S a) (hz : z ∈ S) (hv : v ∈ S)
    (e : G.Adj z v) (h : part G S a b u = part G S a b v) (inc : b u = a z) :
    b v = a z := by
  have mem : a z ∈ pair a b v := by rw [← pair_eq h hv]; exact mem_pair.mpr (.inr inc.symm)
  exact ((mem_pair.mp mem).resolve_left (ha z hz v hv e)).symm

end Colours

theorem external (single : part G S a b z = {z}) (hv : v ∈ S) (e : G.Adj z v) :
    part G S a b z ≠ part G S a b v := by
  intro eq
  have mem := (part_eq_iff hv).mp eq
  rw [single] at mem
  exact e.ne (mem_singleton.mp mem).symm

theorem no_mutual (single : part G S a b z = {z}) (hz : z ∈ S) (hv : v ∈ S)
    (e : G.Adj z v) (out : b z = a v) (inc : b v = a z) : False := by
  have step : (graph G S a b).Adj z v := ⟨hz, hv, e, out, inc⟩
  exact external single hv e (part_eq step.reachable)

theorem singleton_iff (hz : z ∈ S) : part G S a b z = {z} ↔
    ∀ v ∈ S, G.Adj z v → b z = a v → b v ≠ a z := by
  refine ⟨fun h _ hv e => no_mutual h hz hv e, fun h => ?_⟩
  refine Subset.antisymm (fun x hx => mem_singleton.mpr ?_) (singleton_subset_iff.mpr (self_mem hz))
  have path := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (mem_part.mp hx).2
  clear hx
  induction path with
  | refl => rfl
  | @tail x y _ e ih =>
    subst x
    exact (h y e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2).elim

variable [DecidableEq V]

/-- On an active edge swapping its two colours the whole partition is
one part, even if the ambient graph contains other vertices. -/
theorem two_vertex_swap (e : G.Adj u v) (p : b u = a v) (q : b v = a u) :
    ({u, v} : Finset V).image (part G {u, v} a b) = {{u, v}} := by
  have hu : u ∈ ({u, v} : Finset V) := by simp
  have hv : v ∈ ({u, v} : Finset V) := by simp
  have step : (graph G {u, v} a b).Adj u v := ⟨hu, hv, e, p, q⟩
  have same := part_eq step.reachable
  have both : part G {u, v} a b u = {u, v} := Subset.antisymm part_subset
    (insert_subset_iff.mpr ⟨self_mem hu, singleton_subset_iff.mpr ((part_eq_iff hv).mp same)⟩)
  rw [image_insert, image_singleton, ← same, both, insert_eq_of_mem (mem_singleton_self _)]

variable [DecidableRel G.Adj]

/-- Parts other than z's own that z touches. For a singleton this is
exactly its neighbourhood after contraction and simplification. -/
noncomputable def neighbourParts (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (a b : V → K) (z : V) : Finset (Finset V) :=
  ((S.filter (G.Adj z)).image (part G S a b)).erase (part G S a b z)

theorem mem_neighbourParts : T ∈ neighbourParts G S a b z ↔
    T ≠ part G S a b z ∧ ∃ v ∈ S, G.Adj z v ∧ part G S a b v = T := by
  simp only [neighbourParts, mem_erase, mem_image, mem_filter, and_assoc]

theorem neighbour_mem (single : part G S a b z = {z}) (hv : v ∈ S) (e : G.Adj z v) :
    part G S a b v ∈ neighbourParts G S a b z :=
  mem_neighbourParts.mpr ⟨(external single hv e).symm, v, hv, e, rfl⟩

structure Marked (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (a b : V → K)
    (z : V) : Prop where
  mem : z ∈ S
  single : part G S a b z = {z}
  two : (neighbourParts G S a b z).card = 2

/-- The two representatives need not be the only neighbours of z. -/
structure Sides (G : SimpleGraph V) (S : Finset V) (a b : V → K) (z i o : V) : Prop where
  inc : i ∈ S ∧ G.Adj z i ∧ b i = a z
  out : o ∈ S ∧ G.Adj z o ∧ b z = a o
  diff : part G S a b i ≠ part G S a b o
  cover : ∀ x ∈ S, G.Adj z x →
    (part G S a b x = part G S a b i ∧ b x = a z) ∨
    (part G S a b x = part G S a b o ∧ b z = a x)

theorem Marked.reverse (m : Marked G S a b z) : Marked G S b a z := by
  refine ⟨m.mem, by rw [part_reverse]; exact m.single, ?_⟩
  rw [neighbourParts, part_reverse]
  exact m.two

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem Sides.reverse (s : Sides G S a b z i o) : Sides G S b a z o i := by
  refine ⟨⟨s.out.1, s.out.2.1, s.out.2.2.symm⟩, ⟨s.inc.1, s.inc.2.1, s.inc.2.2.symm⟩, ?_, ?_⟩
  · rw [part_reverse]
    exact s.diff.symm
  · intro x hx e
    rw [part_reverse]
    exact (s.cover x hx e).symm.imp (fun h => ⟨h.1, h.2.symm⟩) (fun h => ⟨h.1, h.2.symm⟩)

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem distinct_sides (ha : ProperOn G S a) (hs : 2 ≤ S.card) (h : StrongWait G S a b)
    (hz : z ∈ S) (single : part G S a b z = {z}) :
    ∃ i o, (i ∈ S ∧ G.Adj z i ∧ b i = a z) ∧ (o ∈ S ∧ G.Adj z o ∧ b z = a o) ∧
      part G S a b i ≠ part G S a b o := by
  classical
  obtain ⟨i, hi, ei, inc⟩ := h.incoming hs hz
  obtain ⟨o, ho, eo, out⟩ := h.outgoing hs hz
  exact ⟨i, o, ⟨hi, ei, inc⟩, ⟨ho, eo, out⟩, fun eq =>
    no_mutual single hz ho eo out (incoming_uniform ha hz ho eo eq inc)⟩

theorem two_le_neighbourParts (ha : ProperOn G S a) (hs : 2 ≤ S.card) (h : StrongWait G S a b)
    (hz : z ∈ S) (single : part G S a b z = {z}) : 2 ≤ (neighbourParts G S a b z).card := by
  obtain ⟨i, o, hi, ho, diff⟩ := distinct_sides ha hs h hz single
  exact one_lt_card.mpr ⟨_, neighbour_mem single hi.1 hi.2.1,
    _, neighbour_mem single ho.1 ho.2.1, diff⟩

theorem Marked.sides (m : Marked G S a b z) (ha : ProperOn G S a) (hb : ProperOn G S b)
    (hs : 2 ≤ S.card) (h : StrongWait G S a b) : ∃ i o, Sides G S a b z i o := by
  classical
  obtain ⟨i, o, hi, ho, diff⟩ := distinct_sides ha hs h m.mem m.single
  refine ⟨i, o, hi, ho, diff, ?_⟩
  have groups : {part G S a b i, part G S a b o} = neighbourParts G S a b z := by
    refine eq_of_subset_of_card_le (insert_subset_iff.mpr
      ⟨neighbour_mem m.single hi.1 hi.2.1, singleton_subset_iff.mpr
        (neighbour_mem m.single ho.1 ho.2.1)⟩) ?_
    simp [m.two, diff]
  intro x hx e
  have mem := neighbour_mem m.single hx e
  rw [← groups, mem_insert, mem_singleton] at mem
  exact mem.imp (fun eq => ⟨eq, incoming_uniform ha m.mem hx e eq.symm hi.2.2⟩)
    (fun eq => ⟨eq, outgoing_uniform hb m.mem hx e eq.symm ho.2.2⟩)

/-- Though the quotient includes edges carrying neither wait, no such
edge can be incident with a marked vertex. There is exactly one direction. -/
theorem Marked.wait_iff (m : Marked G S a b z) (ha : ProperOn G S a) (hb : ProperOn G S b)
    (hs : 2 ≤ S.card) (h : StrongWait G S a b) (hv : v ∈ S) (e : G.Adj z v) :
    b z = a v ↔ b v ≠ a z := by
  refine ⟨no_mutual m.single m.mem hv e, fun hn => ?_⟩
  obtain ⟨_, _, s⟩ := m.sides ha hb hs h
  exact ((s.cover v hv e).resolve_left fun p => hn p.2).2

theorem Marked.out_part (m : Marked G S a b z) (s : Sides G S a b z i o)
    (hv : v ∈ S) (e : G.Adj z v) (out : b z = a v) : part G S a b v = part G S a b o := by
  rcases s.cover v hv e with h | h
  · exact (no_mutual m.single m.mem hv e out h.2).elim
  · exact h.1

/-- A singleton on the outgoing side makes that contact unique, even if
the incoming part has many contacts. -/
theorem Marked.only_single (m : Marked G S a b z) (s : Sides G S a b z i o)
    (hv : v ∈ S) (e : G.Adj z v) (out : b z = a v) (single : part G S a b v = {v}) :
    Only G S a b z v := by
  refine ⟨m.mem, hv, e, out, ?_⟩
  intro x hx ex eq
  have same := (m.out_part s hx ex eq).trans (m.out_part s hv e out).symm
  have mem := (part_eq_iff hx).mp same.symm
  rwa [single, mem_singleton] at mem

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem Sides.ne (s : Sides G S a b z i o) : i ≠ o :=
  fun eq => s.diff (congrArg (part G S a b) eq)

theorem Marked.only_two (m : Marked G S a b z) (s : Sides G S a b z i o)
    (deg : (S.filter (G.Adj z)).card = 2) : Only G S a b z o := by
  have all : {i, o} = S.filter (G.Adj z) := by
    refine eq_of_subset_of_card_le (insert_subset_iff.mpr
      ⟨mem_filter.mpr ⟨s.inc.1, s.inc.2.1⟩, singleton_subset_iff.mpr
        (mem_filter.mpr ⟨s.out.1, s.out.2.1⟩)⟩) ?_
    simp [deg, s.ne]
  refine ⟨m.mem, s.out.1, s.out.2.1, s.out.2.2, ?_⟩
  intro x hx e eq
  have mem : x ∈ S.filter (G.Adj z) := mem_filter.mpr ⟨hx, e⟩
  rw [← all, mem_insert, mem_singleton] at mem
  exact mem.resolve_left fun hi => s.diff (hi ▸ m.out_part s hx e eq)

variable [DecidableEq K]

omit [DecidableEq V] in
theorem mem_otherColours {c : K} : c ∈ otherColours G S a b z ↔
    (∃ x ∈ S, G.Adj z x ∧ c ∈ pair a b x) ∧ c ∉ pair a b z := by
  rw [otherColours, mem_sdiff, mem_union]
  refine and_congr_left fun _ => ⟨fun seen => ?_, ?_⟩
  · rcases seen with ha | hb
    · obtain ⟨x, hx, eq⟩ := mem_image.mp ha
      exact ⟨x, (mem_filter.mp hx).1, (mem_filter.mp hx).2, mem_pair.mpr (.inl eq.symm)⟩
    · obtain ⟨x, hx, eq⟩ := mem_image.mp hb
      exact ⟨x, (mem_filter.mp hx).1, (mem_filter.mp hx).2, mem_pair.mpr (.inr eq.symm)⟩
  · rintro ⟨x, hx, e, h⟩
    exact (mem_pair.mp h).imp (fun eq => mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, e⟩, eq.symm⟩)
      (fun eq => mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, e⟩, eq.symm⟩)

omit [DecidableEq V] in
/-- The filter defining otherColours includes every adjacent vertex in S.
The incoming part contributes at most a i, the outgoing part at most b o. -/
theorem Sides.otherColours_subset (s : Sides G S a b z i o) :
    otherColours G S a b z ⊆ {a i, b o} := by
  intro c hc
  obtain ⟨⟨x, hx, e, h⟩, off⟩ := mem_otherColours.mp hc
  rw [mem_pair] at off
  rw [mem_insert, mem_singleton]
  rcases s.cover x hx e with side | side
  · rw [pair_eq side.1 s.inc.1, mem_pair, s.inc.2.2] at h
    exact .inl (h.resolve_right fun eq => off (.inl eq))
  · rw [pair_eq side.1 s.out.1, mem_pair, ← s.out.2.2] at h
    exact .inr (h.resolve_left fun eq => off (.inr eq))

omit [DecidableEq V] in
theorem Sides.otherColours_le (s : Sides G S a b z i o) :
    (otherColours G S a b z).card ≤ 2 :=
  (card_le_card s.otherColours_subset).trans card_le_two

theorem Marked.otherColours_le (m : Marked G S a b z) (ha : ProperOn G S a) (hb : ProperOn G S b)
    (hs : 2 ≤ S.card) (h : StrongWait G S a b) : (otherColours G S a b z).card ≤ 2 := by
  obtain ⟨_, _, s⟩ := m.sides ha hb hs h
  exact s.otherColours_le

omit [DecidableEq V] in
theorem Sides.degree_two (s : Sides G S a b z i o)
    (nf : (S.filter (G.Adj z)).card ≤ (otherColours G S a b z).card) :
    (S.filter (G.Adj z)).card = 2 :=
  le_antisymm (nf.trans s.otherColours_le)
    (one_lt_card.mpr ⟨i, mem_filter.mpr ⟨s.inc.1, s.inc.2.1⟩,
      o, mem_filter.mpr ⟨s.out.1, s.out.2.1⟩, s.ne⟩)

/-- The head of an arc between marked vertices is the unique blocker,
hence non-free and of actual degree two. It too has a unique blocker. -/
theorem Marked.arc_forces (mz : Marked G S a b z) (mv : Marked G S a b v)
    (s : Sides G S a b z i o) (t : Sides G S a b v u w)
    (nb : ¬ Boundary G S a b) (e : G.Adj z v) (out : b z = a v) :
    (S.filter (G.Adj v)).card = 2 ∧ Chain G S a b := by
  have only := mz.only_single s mv.mem e out mv.single
  have deg := t.degree_two (only.nonfree nb)
  exact ⟨deg, z, v, w, only, mv.only_two t deg⟩

/-- Reading the same arc backwards exchanges the roles of the two
singletons. Both actual degrees are forced, in the graph induced on S. -/
theorem Marked.arc_chains (mz : Marked G S a b z) (mv : Marked G S a b v)
    (s : Sides G S a b z i o) (t : Sides G S a b v u w)
    (nb : ¬ Boundary G S a b) (nb' : ¬ Boundary G S b a)
    (e : G.Adj z v) (out : b z = a v) :
    (S.filter (G.Adj v)).card = 2 ∧ (S.filter (G.Adj z)).card = 2 ∧
      Chain G S a b ∧ Chain G S b a := by
  obtain ⟨dv, f⟩ := mz.arc_forces mv s t nb e out
  obtain ⟨dz, r⟩ := mv.reverse.arc_forces mz.reverse t.reverse s.reverse nb' e.symm out.symm
  exact ⟨dv, dz, f, r⟩

theorem Marked.not_adj (mz : Marked G S a b z) (mv : Marked G S a b v)
    (hs : 2 ≤ S.card) (ha : ProperOn G S a) (hb : ProperOn G S b)
    (h : StrongWait G S a b) (nc : ¬ Chain G S a b) (nc' : ¬ Chain G S b a)
    (nb : ¬ Boundary G S a b) (nb' : ¬ Boundary G S b a) : ¬ G.Adj z v := by
  intro e
  obtain ⟨i, o, s⟩ := mz.sides ha hb hs h
  obtain ⟨u, w, t⟩ := mv.sides ha hb hs h
  rcases s.cover v mv.mem e with ⟨_, inc⟩ | ⟨_, out⟩
  · obtain ⟨_, _, _, r⟩ := mv.arc_chains mz t s nb nb' e.symm inc
    exact nc' r
  · obtain ⟨_, _, f, _⟩ := mz.arc_chains mv s t nb nb' e out
    exact nc f

noncomputable def markedVertices (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (a b : V → K) : Finset V := by
  classical
  exact S.filter (Marked G S a b)

omit [DecidableEq K] in
theorem mem_marked : z ∈ markedVertices G S a b ↔ Marked G S a b z := by
  classical
  rw [markedVertices, mem_filter]
  exact ⟨And.right, fun m => ⟨m.mem, m⟩⟩

/-- Suppression prerequisite for the remaining case of OuterplanarBoundary.
Only the two proper colourings, connectivity of waits, and the exclusions
are needed. There is no assumption on how the graph is drawn. -/
theorem marked_independent (hs : 2 ≤ S.card)
    (ha : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → a u ≠ a v)
    (hb : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → b u ≠ b v)
    (h : StrongWait G S a b) (nc : ¬ Chain G S a b) (nc' : ¬ Chain G S b a)
    (nb : ¬ Boundary G S a b) (nb' : ¬ Boundary G S b a) :
    Independent G (markedVertices G S a b) := by
  intro z hz v hv
  exact (mem_marked.mp hz).not_adj (mem_marked.mp hv) hs ha hb h nc nc' nb nb'

/-! ### Repeated contacts -/

namespace Example

private abbrev H : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun x y => y.val = x.val + 1 ∨ (x = 0 ∧ (y = 2 ∨ y = 4))

local instance : DecidableRel H.Adj := fun _ _ => inferInstance

private abbrev first : Fin 5 → ℕ := ![0, 1, 2, 0, 2]
private abbrev last : Fin 5 → ℕ := ![1, 2, 0, 2, 0]

private theorem cycle_wait : StrongWait H univ first last := by
  have arc : ∀ x : Fin 5, H.Adj x (x+1) ∧ last x = first (x+1) := by decide
  rintro ⟨T, ⟨x, hx⟩, _, lt, closed⟩
  have step (y : Fin 5) (hy : y ∈ T) : y + 1 ∈ T :=
    closed y hy _ (mem_univ _) (arc y).1 (arc y).2
  have cover : ∀ x y : Fin 5, y = x ∨ y = x+1 ∨ y = x+1+1 ∨
      y = x+1+1+1 ∨ y = x+1+1+1+1 := by decide
  refine lt.not_ge (card_le_card ?_)
  intro y _
  have h1 := step _ hx
  have h2 := step _ h1
  have h3 := step _ h2
  have h4 := step _ h3
  rcases cover x y with rfl | rfl | rfl | rfl | rfl <;> assumption

/-- The chord 02 and the edge 04 both meet the digon path 2-3-4.
Vertex 0 is marked, yet has degree three. Its only other colour is 2. -/
private theorem repeated_contacts :
    Marked H univ first last 0 ∧ part H univ first last 2 = part H univ first last 4 ∧
    (univ.filter (H.Adj 0)).card = 3 ∧ otherColours H univ first last 0 = {2} := by
  have proper : ∀ x y, H.Adj x y → first x ≠ first y ∧ last x ≠ last y := by decide
  have ha : ProperOn H univ first := fun x _ y _ e => (proper x y e).1
  have single : part H univ first last 0 = {0} := by
    rw [singleton_iff (mem_univ _)]
    simp only [mem_univ, forall_const]
    decide
  have e23 : (graph H univ first last).Adj 2 3 :=
    ⟨mem_univ _, mem_univ _, by decide, rfl, rfl⟩
  have e34 : (graph H univ first last).Adj 3 4 :=
    ⟨mem_univ _, mem_univ _, by decide, rfl, rfl⟩
  have same := part_eq (e23.reachable.trans e34.reachable)
  have nb : ∀ x, H.Adj 0 x → x = 1 ∨ x = 2 ∨ x = 4 := by decide
  have hs : 2 ≤ (univ : Finset (Fin 5)).card := by simp
  have sub : neighbourParts H univ first last 0 ⊆
      {part H univ first last 1, part H univ first last 2} := by
    intro T hT
    obtain ⟨_, x, _, e, rfl⟩ := mem_neighbourParts.mp hT
    rw [mem_insert, mem_singleton]
    rcases nb x e with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
    · exact .inr same.symm
  have m : Marked H univ first last 0 :=
    ⟨mem_univ _, single, le_antisymm ((card_le_card sub).trans card_le_two)
      (two_le_neighbourParts ha hs cycle_wait (mem_univ _) single)⟩
  exact ⟨m, same, by decide, by decide⟩

end Example

end Digon

end AutoMath.OuterplanarRecolouring
