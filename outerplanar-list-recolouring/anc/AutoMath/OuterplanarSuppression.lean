import AutoMath.OuterplanarDigon
import AutoMath.OuterplanarQuotient

/-!
# Suppression and deletion of digon parts

Contract the digons first. Suppressing an independent set of degree-two
vertices gives the same simple graph whichever incident edges we contract.
For deletion, assign every mark away from the deleted part, except those
marks we wish to delete with it. This makes both lifts whole-fibre lifts.
-/

namespace AutoMath.OuterplanarRecolouring

open Finset

variable {V : Type} [DecidableEq V] {H : SimpleGraph V} {R M D : Finset V}
  {f : V → V} {x y z c : V}

/-- The graph on survivors. Direct edges and all two-step bypasses between
the same endpoints contribute just one edge. -/
def suppress (H : SimpleGraph V) (R M : Finset V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ x ∈ R \ M ∧ y ∈ R \ M ∧
    (H.Adj x y ∨ ∃ z ∈ M, H.Adj z x ∧ H.Adj z y)
  symm := ⟨by
    rintro x y ⟨ne, hx, hy, e | ⟨z, hz, zx, zy⟩⟩
    · exact ⟨ne.symm, hy, hx, .inl e.symm⟩
    · exact ⟨ne.symm, hy, hx, .inr ⟨z, hz, zy, zx⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem suppress_adj : (suppress H R M).Adj x y ↔
    x ≠ y ∧ x ∈ R \ M ∧ y ∈ R \ M ∧
    (H.Adj x y ∨ ∃ z ∈ M, H.Adj z x ∧ H.Adj z y) := Iff.rfl

instance [DecidableRel H.Adj] : DecidableRel (suppress H R M).Adj :=
  fun _ _ => decidable_of_iff _ suppress_adj.symm

structure Assignment (H : SimpleGraph V) (R M : Finset V) (f : V → V) : Prop where
  fix : ∀ x ∈ R \ M, f x = x
  attach : ∀ z ∈ M, f z ∈ R \ M ∧ H.Adj z (f z)

namespace Assignment

theorem maps (a : Assignment H R M f) (hx : x ∈ R) : f x ∈ R \ M := by
  by_cases h : x ∈ M
  · exact (a.attach x h).1
  · have keep := mem_sdiff.mpr ⟨hx, h⟩
    rwa [a.fix x keep]

theorem image_eq (a : Assignment H R M f) : R.image f = R \ M := by
  ext i
  constructor
  · rintro hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    exact a.maps hj
  · exact fun hi => mem_image.mpr ⟨i, (mem_sdiff.mp hi).1, a.fix i hi⟩

/-- Each fibre is a star centred at a surviving representative. -/
theorem parts (a : Assignment H R M f) : ConnectedParts H R f := by
  refine ⟨fun _ hx => (mem_sdiff.mp (a.maps hx)).1,
    fun _ hx => a.fix _ (a.maps hx), ?_⟩
  intro i hi
  rw [a.image_eq] at hi
  have root := mem_partFibre.mpr ⟨(mem_sdiff.mp hi).1, a.fix i hi⟩
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨⟨i, root⟩, ?_⟩
  rintro ⟨j, hj⟩
  obtain ⟨jr, ji⟩ := mem_partFibre.mp hj
  by_cases jm : j ∈ M
  · have e := (a.attach j jm).2
    rw [ji] at e
    exact SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr e.symm)
  · have eq := (a.fix j (mem_sdiff.mpr ⟨jr, jm⟩)).symm.trans ji
    subst j
    exact .rfl

end Assignment

structure Suppressible (H : SimpleGraph V) [DecidableRel H.Adj] (R M : Finset V) : Prop where
  sub : M ⊆ R
  indep : Independent H M
  two : ∀ z ∈ M, (R.filter (H.Adj z)).card = 2

namespace Suppressible

variable [DecidableRel H.Adj] (h : Suppressible H R M)
include h

theorem survives (hz : z ∈ M) (hx : x ∈ R) (e : H.Adj z x) : x ∈ R \ M :=
  mem_sdiff.mpr ⟨hx, fun hm => h.indep z hz x hm e⟩

theorem two_survivors (hz : z ∈ M) :
    ∃ i ∈ R \ M, ∃ j ∈ R \ M, i ≠ j ∧ H.Adj z i ∧ H.Adj z j := by
  obtain ⟨i, hi, j, hj, ne⟩ := one_lt_card.mp (show 1 < (R.filter (H.Adj z)).card by
    rw [h.two z hz]; decide)
  obtain ⟨hi, ei⟩ := mem_filter.mp hi
  obtain ⟨hj, ej⟩ := mem_filter.mp hj
  exact ⟨i, h.survives hz hi ei, j, h.survives hz hj ej, ne, ei, ej⟩

/-- At a bypass the chosen contraction can only run towards one of its ends. -/
theorem endpoints (a : Assignment H R M f) (hz : z ∈ M) (hx : x ∈ R) (hy : y ∈ R)
    (ne : x ≠ y) (zx : H.Adj z x) (zy : H.Adj z y) : f z = x ∨ f z = y := by
  have eq : {x, y} = R.filter (H.Adj z) := by
    refine eq_of_subset_of_card_le (insert_subset_iff.mpr
      ⟨mem_filter.mpr ⟨hx, zx⟩, singleton_subset_iff.mpr (mem_filter.mpr ⟨hy, zy⟩)⟩) ?_
    simp [h.two z hz, ne]
  obtain ⟨keep, e⟩ := a.attach z hz
  have mem : f z ∈ R.filter (H.Adj z) := mem_filter.mpr ⟨(mem_sdiff.mp keep).1, e⟩
  rwa [← eq, mem_insert, mem_singleton] at mem

/-- Equality of simple graphs on the ambient type, for every assignment. -/
theorem quotient (a : Assignment H R M f) : partGraph H R f = suppress H R M := by
  ext i j
  rw [partGraph_adj, suppress_adj]
  constructor
  · rintro ⟨ne, u, hu, v, hv, rfl, rfl, e⟩
    refine ⟨ne, a.maps hu, a.maps hv, ?_⟩
    by_cases um : u ∈ M
    · have vk := h.survives um hv e
      rw [a.fix v vk]
      exact .inr ⟨u, um, (a.attach u um).2, e⟩
    · rw [a.fix u (mem_sdiff.mpr ⟨hu, um⟩)]
      by_cases vm : v ∈ M
      · exact .inr ⟨v, vm, e.symm, (a.attach v vm).2⟩
      · rw [a.fix v (mem_sdiff.mpr ⟨hv, vm⟩)]
        exact .inl e
  · rintro ⟨ne, hi, hj, e⟩
    have ir := (mem_sdiff.mp hi).1
    have jr := (mem_sdiff.mp hj).1
    refine ⟨ne, ?_⟩
    rcases e with ij | ⟨w, hw, wi, wj⟩
    · exact ⟨i, ir, j, jr, a.fix i hi, a.fix j hj, ij⟩
    rcases h.endpoints a hw ir jr ne wi wj with fi | fj
    · exact ⟨w, h.sub hw, j, jr, fi, a.fix j hj, wj⟩
    · exact ⟨i, ir, w, h.sub hw, a.fix i hi, fj, wi.symm⟩

/-- All marks can simultaneously be sent away from any specified vertex. -/
theorem away (c : V) : ∃ f, Assignment H R M f ∧ ∀ z ∈ M, f z ≠ c := by
  have pick (v : V) (hv : v ∈ M) : ∃ i ∈ R \ M, H.Adj v i ∧ i ≠ c := by
    obtain ⟨i, hi, j, hj, ne, ei, ej⟩ := h.two_survivors hv
    by_cases ic : i = c
    · exact ⟨j, hj, ej, ic ▸ ne.symm⟩
    · exact ⟨i, hi, ei, ic⟩
  let f := fun v => if hv : v ∈ M then Classical.choose (pick v hv) else v
  have spec (v : V) (hv : v ∈ M) : f v ∈ R \ M ∧ H.Adj v (f v) ∧ f v ≠ c := by
    rw [show f v = _ from dite_eq_left hv]
    exact Classical.choose_spec (pick v hv)
  exact ⟨f, ⟨fun _ hv => dite_eq_right (mem_sdiff.mp hv).2,
    fun _ hv => ⟨(spec _ hv).1, (spec _ hv).2.1⟩⟩, fun _ hv => (spec _ hv).2.2⟩

/-- Leave out any selection of incident marks. Only these are reassigned to c.
In particular D may be empty or a singleton. -/
theorem deletion_iff (hc : c ∈ R \ M) (hd : ∀ z ∈ D, z ∈ M ∧ H.Adj z c) :
    ((suppress H R M).induce ((R \ M).erase c : Set V)).Connected ↔
      (H.induce (↑(R \ insert c D) : Set V)).Connected := by
  obtain ⟨f, a, avoid⟩ := h.away c
  let g := fun v => if v ∈ D then c else f v
  have b : Assignment H R M g := by
    constructor
    · intro i hi
      have out : i ∉ D := fun hd' => (mem_sdiff.mp hi).2 (hd i hd').1
      simp [g, out, a.fix i hi]
    · intro i hi
      by_cases di : i ∈ D
      · simpa [g, di] using And.intro hc (hd i di).2
      · simpa [g, di] using a.attach i hi
  have fibre : partFibre R g c = insert c D := by
    ext i
    rw [mem_partFibre, mem_insert]
    by_cases di : i ∈ D
    · simp [g, di, h.sub (hd i di).1]
    · simp only [g, ite_eq_right di, di, or_false]
      constructor
      · rintro ⟨hi, eq⟩
        have out : i ∉ M := fun hm => avoid i hm eq
        exact (a.fix i (mem_sdiff.mpr ⟨hi, out⟩)).symm.trans eq
      · rintro rfl
        exact ⟨(mem_sdiff.mp hc).1, a.fix _ hc⟩
  have lift := b.parts.erase_connected_iff c
  rwa [h.quotient b, b.image_eq, fibre] at lift

theorem empty_of_small (small : (R \ M).card ≤ 1) : M = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun i hi => ?_
  obtain ⟨u, hu, v, hv, ne, _⟩ := h.two_survivors hi
  exact ne (card_le_one.mp small u hu v hv)

/-- The inherited ranks still work, and connectivity includes nonemptiness. -/
theorem order_connected {r : V → ℕ} (order : NoncrossingOn H R r)
    (conn : (H.induce (R : Set V)).Connected) :
    NoncrossingOn (suppress H R M) (R \ M) r ∧
    ((suppress H R M).induce (↑(R \ M) : Set V)).Connected := by
  obtain ⟨i⟩ := conn.nonempty
  obtain ⟨_, a, _⟩ := h.away i.val
  have out := And.intro (order.quotient a.parts) (a.parts.connected_iff.mpr conn)
  rwa [h.quotient a, a.image_eq] at out

end Suppressible

namespace Digon

variable {K : Type} {G : SimpleGraph V} {S : Finset V} {a b : V → K}

/-! ### From mutual waits to a representative quotient -/

/-- Choose using the part alone, with a default for vertices outside S. -/
noncomputable def rep (G : SimpleGraph V) (S : Finset V) (a b : V → K) (x : V) : V := by
  classical
  exact if h : (part G S a b x).Nonempty then Classical.choose h else x

noncomputable abbrev reps (G : SimpleGraph V) (S : Finset V) (a b : V → K) :=
  S.image (rep G S a b)

noncomputable abbrev Q (G : SimpleGraph V) (S : Finset V) (a b : V → K) :=
  partGraph G S (rep G S a b)

omit [DecidableEq V] in
theorem rep_mem (hx : x ∈ S) : rep G S a b x ∈ part G S a b x := by
  have ne : (part G S a b x).Nonempty := ⟨x, self_mem hx⟩
  unfold rep
  rw [dite_eq_left ne]
  exact Classical.choose_spec ne

omit [DecidableEq V] in
theorem rep_eq_iff (hx : x ∈ S) (hy : y ∈ S) :
    rep G S a b x = rep G S a b y ↔ part G S a b x = part G S a b y := by
  have mx : rep G S a b x ∈ part G S a b x := rep_mem hx
  have my : rep G S a b y ∈ part G S a b y := rep_mem hy
  constructor
  · intro eq
    rw [eq] at mx
    exact part_eq ((mem_part.mp mx).2.trans (mem_part.mp my).2.symm)
  · intro eq
    unfold rep
    rw [dite_eq_left (show (part G S a b x).Nonempty from ⟨x, self_mem hx⟩),
        dite_eq_left (show (part G S a b y).Nonempty from ⟨y, self_mem hy⟩)]
    simp only [eq]

theorem fibre_rep (hx : x ∈ S) :
    partFibre S (rep G S a b) (rep G S a b x) = part G S a b x := by
  ext i
  rw [mem_partFibre]
  constructor
  · rintro ⟨hi, eq⟩
    exact (part_eq_iff hi).mp ((rep_eq_iff hx hi).mp eq.symm)
  · intro hi
    exact ⟨part_subset hi, (rep_eq_iff (part_subset hi) hx).mpr
      ((part_eq_iff (part_subset hi)).mpr hi).symm⟩

theorem rep_parts : ConnectedParts G S (rep G S a b) := by
  refine ⟨fun _ hx => part_subset (rep_mem hx), ?_, ?_⟩
  · intro i hi
    have m : rep G S a b i ∈ part G S a b i := rep_mem hi
    exact (rep_eq_iff (part_subset m) hi).mpr (part_eq (mem_part.mp m).2).symm
  · intro i hi
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hi
    rw [fibre_rep hv]
    exact part_connected hv

theorem fibre (hx : x ∈ reps G S a b) : partFibre S (rep G S a b) x = part G S a b x := by
  obtain ⟨hx, eq⟩ := rep_parts.rep hx
  simpa only [eq] using (fibre_rep (G := G) (a := a) (b := b) hx)

theorem Q_adj : (Q G S a b).Adj x y ↔
    x ∈ reps G S a b ∧ y ∈ reps G S a b ∧ x ≠ y ∧
      ∃ u ∈ part G S a b x, ∃ v ∈ part G S a b y, G.Adj u v := by
  constructor
  · intro e
    obtain ⟨hx, hy⟩ := partGraph_ends e
    obtain ⟨ne, u, hu, v, hv, ux, vy, uv⟩ := partGraph_adj.mp e
    rw [← fibre hx, ← fibre hy]
    exact ⟨hx, hy, ne, u, mem_partFibre.mpr ⟨hu, ux⟩, v, mem_partFibre.mpr ⟨hv, vy⟩, uv⟩
  · rintro ⟨hx, hy, ne, e⟩
    rw [← fibre hx, ← fibre hy] at e
    obtain ⟨u, hu, v, hv, uv⟩ := e
    obtain ⟨hu, ux⟩ := mem_partFibre.mp hu
    obtain ⟨hv, vy⟩ := mem_partFibre.mp hv
    exact partGraph_adj.mpr ⟨ne, u, hu, v, hv, ux, vy, uv⟩

omit [DecidableEq V] in
theorem rep_single (hz : z ∈ S) (single : part G S a b z = {z}) : rep G S a b z = z := by
  have m : rep G S a b z ∈ part G S a b z := rep_mem hz
  rwa [single, mem_singleton] at m

theorem single_mem_reps (hz : z ∈ S) (single : part G S a b z = {z}) : z ∈ reps G S a b :=
  mem_image.mpr ⟨z, hz, rep_single hz single⟩

variable [DecidableRel G.Adj]

/-- Only for a singleton can we count the contacts of z alone. No
multiplicity is retained, even if several neighbours lie in one part. -/
theorem single_neighbours (hz : z ∈ S) (single : part G S a b z = {z}) :
    ((reps G S a b).filter ((Q G S a b).Adj z)).image (part G S a b) =
      neighbourParts G S a b z := by
  ext T
  rw [mem_image, mem_neighbourParts]
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨_, _, _, u, hu, v, hv, e⟩ := Q_adj.mp (mem_filter.mp hi).2
    rw [single, mem_singleton] at hu
    subst u
    exact ⟨fun eq => external single (part_subset hv) e (eq.symm.trans (part_eq (mem_part.mp hv).2)),
      v, part_subset hv, e, (part_eq (mem_part.mp hv).2).symm⟩
  · rintro ⟨ne, v, hv, e, rfl⟩
    have vr : rep G S a b v ∈ part G S a b v := rep_mem hv
    have diff : rep G S a b z ≠ rep G S a b v :=
      fun eq => ne ((rep_eq_iff hz hv).mp eq).symm
    have edge : (Q G S a b).Adj (rep G S a b z) (rep G S a b v) :=
      partGraph_adj.mpr ⟨diff, z, hz, v, hv, rfl, rfl, e⟩
    rw [rep_single hz single] at edge
    exact ⟨_, mem_filter.mpr ⟨mem_image_of_mem _ hv, edge⟩, (part_eq (mem_part.mp vr).2).symm⟩

theorem single_degree (hz : z ∈ S) (single : part G S a b z = {z}) :
    ((reps G S a b).filter ((Q G S a b).Adj z)).card = (neighbourParts G S a b z).card := by
  rw [← single_neighbours hz single]
  symm
  apply card_image_iff.mpr
  intro i hi j hj eq
  obtain ⟨si, fi⟩ := rep_parts.rep (mem_filter.mp hi).1
  obtain ⟨sj, fj⟩ := rep_parts.rep (mem_filter.mp hj).1
  exact fi.symm.trans (((rep_eq_iff si sj).mpr eq).trans fj)

theorem suppressible (ind : Independent G (markedVertices G S a b)) :
    Suppressible (Q G S a b) (reps G S a b) (markedVertices G S a b) := by
  refine ⟨fun _ hz => single_mem_reps (mem_marked.mp hz).mem (mem_marked.mp hz).single, ?_, ?_⟩
  · intro i hi j hj e
    obtain ⟨_, _, _, u, hu, v, hv, uv⟩ := Q_adj.mp e
    rw [(mem_marked.mp hi).single, mem_singleton] at hu
    rw [(mem_marked.mp hj).single, mem_singleton] at hv
    subst u v
    exact ind _ hi _ hj uv
  · intro i hi
    have m := mem_marked.mp hi
    exact (single_degree m.mem m.single).trans m.two

theorem Marked.adj_iff (m : Marked G S a b z) (hc : c ∈ reps G S a b) :
    (Q G S a b).Adj z c ↔ ∃ v ∈ part G S a b c, G.Adj z v := by
  constructor
  · intro e
    obtain ⟨_, _, _, u, hu, v, hv, uv⟩ := Q_adj.mp e
    rw [m.single, mem_singleton] at hu
    exact ⟨v, hv, hu ▸ uv⟩
  · rintro ⟨v, hv, e⟩
    have ne : z ≠ c := by
      rintro rfl
      rw [m.single, mem_singleton] at hv
      exact e.ne hv.symm
    exact Q_adj.mpr ⟨single_mem_reps m.mem m.single, hc, ne, z, self_mem m.mem, v, hv, e⟩

/-! ### Reattaching the surviving marks -/

noncomputable abbrev survivors (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (a b : V → K) := reps G S a b \ markedVertices G S a b

noncomputable abbrev J (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (a b : V → K) := suppress (Q G S a b) (reps G S a b) (markedVertices G S a b)

/-- This description does not mention the assignment. In particular, using
different choices at different parallel bypasses gives the same graph. -/
theorem J_adj : (J G S a b).Adj x y ↔
    x ≠ y ∧ x ∈ survivors G S a b ∧ y ∈ survivors G S a b ∧
    ((Q G S a b).Adj x y ∨ ∃ z, Marked G S a b z ∧
      (Q G S a b).Adj z x ∧ (Q G S a b).Adj z y) := by
  simp only [J, suppress_adj, mem_marked, survivors]

/-- A marked neighbour of c remains attached to exactly one other
representative. That representative is a neighbour of c in J. -/
theorem Marked.other_end (m : Marked G S a b z)
    (ind : Independent G (markedVertices G S a b))
    (hc : c ∈ survivors G S a b) (e : (Q G S a b).Adj z c) :
    ∃! y, (J G S a b).Adj c y ∧ (Q G S a b).Adj z y := by
  have h := suppressible ind
  have hz := mem_marked.mpr m
  obtain ⟨f, a, away⟩ := h.away c
  obtain ⟨keep, edge⟩ := a.attach z hz
  have ne := away z hz
  refine ⟨f z, ⟨J_adj.mpr ⟨ne.symm, hc, keep, .inr ⟨z, m, e, edge⟩⟩, edge⟩, ?_⟩
  rintro i ⟨ci, zi⟩
  exact ((h.endpoints a hz (partGraph_ends e).2 (partGraph_ends zi).2 ci.ne e zi).resolve_left
    ne).symm

theorem quotient_eq_J (ind : Independent G (markedVertices G S a b))
    (asgn : Assignment (Q G S a b) (reps G S a b) (markedVertices G S a b) f) :
    ConnectedParts G S (f ∘ rep G S a b) ∧ S.image (f ∘ rep G S a b) = survivors G S a b ∧
      partGraph G S (f ∘ rep G S a b) = J G S a b := by
  refine ⟨rep_parts.comp asgn.parts, ?_, ?_⟩
  · rw [← image_image]
    exact asgn.image_eq
  · rw [← partGraph_comp]
    exact (suppressible ind).quotient asgn

/-- Marks are singleton fibres in Q. Removing a collection of them and
one more representative removes just those vertices and that digon part. -/
theorem expand_deletion (hc : c ∈ reps G S a b) (hd : D ⊆ markedVertices G S a b) :
    partUnion S (rep G S a b) (reps G S a b \ insert c D) = (S \ part G S a b c) \ D := by
  ext i
  by_cases hi : i ∈ S
  · have im : rep G S a b i ∈ reps G S a b := mem_image_of_mem _ hi
    have own : i ∈ part G S a b c ↔ rep G S a b i = c := by
      rw [← fibre hc, mem_partFibre, and_iff_right hi]
    have mark : rep G S a b i ∈ D ↔ i ∈ D := by
      constructor
      · intro h
        have m := mem_marked.mp (hd h)
        have mem : i ∈ part G S a b (rep G S a b i) := by
          rw [← fibre im]
          exact mem_partFibre.mpr ⟨hi, rfl⟩
        rw [m.single, mem_singleton] at mem
        exact mem.symm ▸ h
      · intro h
        rwa [rep_single hi (mem_marked.mp (hd h)).single]
    simp only [mem_partUnion, mem_sdiff, mem_insert, hi, true_and, im, own, mark, not_or]
  · simp [hi]

/-- The non-cut test in J is exactly the original connectivity test, even
when an arbitrary subset of the incident marked singletons is removed. -/
theorem deletion_iff (ind : Independent G (markedVertices G S a b))
    (hc : c ∈ survivors G S a b) (hd : ∀ z ∈ D, Marked G S a b z ∧ (Q G S a b).Adj z c) :
    ((J G S a b).induce ((survivors G S a b).erase c : Set V)).Connected ↔
      (G.induce (↑((S \ part G S a b c) \ D) : Set V)).Connected := by
  have sub : D ⊆ markedVertices G S a b := fun _ hz => mem_marked.mpr (hd _ hz).1
  have lift := (suppressible ind).deletion_iff hc
    (D := D) (fun z hz => ⟨sub hz, (hd z hz).2⟩)
  have inc : reps G S a b \ insert c D ⊆ reps G S a b := sdiff_subset
  have expand := rep_parts.union_connected_iff inc
  rw [expand_deletion (mem_sdiff.mp hc).1 sub] at expand
  exact lift.trans expand

/-- Both exterior connectivity statements for the end-block argument.
The second accepts an actual contact anywhere on the original part. -/
theorem reattach (ind : Independent G (markedVertices G S a b)) (hc : c ∈ survivors G S a b)
    (del : ((J G S a b).induce ((survivors G S a b).erase c : Set V)).Connected) :
    (G.induce (↑(S \ part G S a b c) : Set V)).Connected ∧
      ∀ z, Marked G S a b z → (∃ v ∈ part G S a b c, G.Adj z v) →
        (G.induce ((S \ part G S a b c).erase z : Set V)).Connected := by
  constructor
  · have out := (deletion_iff ind hc (D := ∅) (by simp)).mp del
    rwa [sdiff_empty] at out
  · intro i m touch
    have edge := (m.adj_iff (mem_sdiff.mp hc).1).mpr touch
    have hd : ∀ z ∈ ({i} : Finset V), Marked G S a b z ∧ (Q G S a b).Adj z c := by
      intro z hz
      rw [mem_singleton.mp hz]
      exact ⟨m, edge⟩
    rw [← sdiff_singleton_eq_erase]
    exact (deletion_iff ind hc hd).mp del

/-- No mark can have two distinct neighbours if there is only one survivor. -/
theorem singleton_J (ind : Independent G (markedVertices G S a b))
    (small : (survivors G S a b).card ≤ 1) (hc : c ∈ survivors G S a b) :
    markedVertices G S a b = ∅ ∧ part G S a b c = S := by
  have empty := (suppressible ind).empty_of_small small
  refine ⟨empty, Subset.antisymm part_subset ?_⟩
  intro i hi
  have im : rep G S a b i ∈ survivors G S a b :=
    mem_sdiff.mpr ⟨mem_image_of_mem _ hi, by simp [empty]⟩
  rw [← fibre (mem_sdiff.mp hc).1]
  exact mem_partFibre.mpr ⟨hi, card_le_one.mp small _ im _ hc⟩

structure Ear (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (a b : V → K)
    (c : V) : Prop where
  mem : c ∈ survivors G S a b
  lower : 1 ≤ ((survivors G S a b).filter ((J G S a b).Adj c)).card
  upper : ((survivors G S a b).filter ((J G S a b).Adj c)).card ≤ 2
  noncut : ((J G S a b).induce ((survivors G S a b).erase c : Set V)).Connected
  outside : (G.induce (↑(S \ part G S a b c) : Set V)).Connected
  omit_mark : ∀ z, Marked G S a b z → (∃ v ∈ part G S a b c, G.Adj z v) →
    (G.induce ((S \ part G S a b c).erase z : Set V)).Connected

/-- Apply the two contractions and the ear theorem under the hypotheses
of the contradiction argument for OuterplanarBoundary. -/
theorem singleton_or_ear [DecidableEq K] {r : V → ℕ} (order : NoncrossingOn G S r)
    (hs : 2 ≤ S.card) (ha : ProperOn G S a) (hb : ProperOn G S b)
    (h : StrongWait G S a b) (nc : ¬ Chain G S a b) (nc' : ¬ Chain G S b a)
    (nb : ¬ Boundary G S a b) (nb' : ¬ Boundary G S b a) :
    (∃ c ∈ survivors G S a b, markedVertices G S a b = ∅ ∧ part G S a b c = S) ∨
    ∃ c, Ear G S a b c := by
  have ind := marked_independent hs ha hb h nc nc' nb nb'
  have p : ConnectedParts G S (rep G S a b) := rep_parts
  have conn := h.connected (card_pos.mp (by omega))
  obtain ⟨ordJ, connJ⟩ := (suppressible ind).order_connected (order.quotient p)
    (p.connected_iff.mpr conn)
  by_cases size : 2 ≤ (survivors G S a b).card
  · obtain ⟨i, hi, lo, up, del⟩ := ordJ.exists_ear size connJ
    obtain ⟨out, omitOne⟩ := reattach ind hi del
    exact .inr ⟨i, hi, lo, up, del, out, omitOne⟩
  · obtain ⟨i⟩ := connJ.nonempty
    exact .inl ⟨i, i.property, singleton_J ind (by omega) i.property⟩

/-! ### Controls -/

namespace SuppressionChecks

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem connected_one (i : V) : (G.induce (↑({i} : Finset V) : Set V)).Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    ⟨⟨i, mem_singleton_self i⟩, ?_⟩
  rintro ⟨j, hj⟩
  have := mem_singleton.mp hj
  subst j
  exact .rfl

/-- Identity colourings give a convenient control with no mutual edges.
This tests the actual digon quotient without any wait assumptions. -/
private theorem identity_parts [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∀ i, part G univ id id i = {i}) ∧ reps G univ id id = univ ∧ Q G univ id id = G ∧
      markedVertices G univ id id = univ.filter (fun i => (univ.filter (G.Adj i)).card = 2) := by
  have single (i : V) : part G univ id id i = {i} :=
    (singleton_iff (mem_univ i)).mpr fun _ _ e eq => (e.ne eq).elim
  have fix (i : V) (_ : i ∈ (univ : Finset V)) := rep_single (mem_univ i) (single i)
  have allReps : reps G univ id id = univ := by
    ext i
    exact iff_of_true (single_mem_reps (mem_univ i) (single i)) (mem_univ i)
  have q : Q G univ id id = G := by
    ext i j
    rw [Q, partGraph_adj_of_fixed fix]
    simp
  refine ⟨single, allReps, q, ?_⟩
  ext i
  have eq : (reps G univ id id).filter ((Q G univ id id).Adj i) = univ.filter (G.Adj i) := by
    ext j
    simp only [mem_filter, q, allReps]
  have degree := single_degree (mem_univ i) (single i)
  rw [eq] at degree
  rw [mem_marked, mem_filter, degree]
  exact ⟨fun m => ⟨m.mem, m.two⟩, fun h => ⟨h.1, single i, h.2⟩⟩

private abbrev path : SimpleGraph (Fin 3) := SimpleGraph.fromRel fun i _ => i = 1
local instance : DecidableRel path.Adj := fun _ _ => inferInstance

/-- The bypass 0–1–2 creates 02. Deleting 0 keeps the edge 12.
Omitting its marked endpoint as well leaves vertex 2. -/
private theorem suppressed_path :
    markedVertices path univ id id = {1} ∧ survivors path univ id id = {0, 2} ∧
    ¬path.Adj 0 2 ∧ (J path univ id id).Adj 0 2 ∧
    (path.induce (↑({1, 2} : Finset (Fin 3)) : Set (Fin 3))).Connected ∧
    (path.induce (↑({2} : Finset (Fin 3)) : Set (Fin 3))).Connected := by
  obtain ⟨single, allReps, q, marks⟩ := identity_parts path
  have m : markedVertices path univ id id = {1} := by rw [marks]; decide
  have keep : survivors path univ id id = {0, 2} := by
    rw [survivors, allReps, m]
    decide
  have ind : Independent path (markedVertices path univ id id) := by
    rw [m, Independent]
    decide
  have hc : 0 ∈ survivors path univ id id := by rw [keep]; decide
  have mz : Marked path univ id id 1 := mem_marked.mp (by rw [m]; decide)
  have edge : (Q path univ id id).Adj 1 0 := by rw [q]; decide
  have del : ((J path univ id id).induce ((survivors path univ id id).erase 0 :
      Set (Fin 3))).Connected := by
    rw [keep, show ({0, 2} : Finset (Fin 3)).erase 0 = {2} by decide]
    exact connected_one 2
  obtain ⟨out, omitOne⟩ := reattach ind hc del
  have out' := omitOne 1 mz ((mz.adj_iff (mem_sdiff.mp hc).1).mp edge)
  have rem : univ \ part path univ id id 0 = {1, 2} := by rw [single]; decide
  rw [rem] at out out'
  rw [show ({1, 2} : Finset (Fin 3)).erase 1 = {2} by decide] at out'
  refine ⟨m, keep, by decide, J_adj.mpr ⟨by decide, hc, by rw [keep]; decide,
    .inr ⟨1, mz, edge, ?_⟩⟩, out, out'⟩
  rw [q]
  decide

private abbrev diamond : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun i _ => i = 0 ∨ i = 2
local instance : DecidableRel diamond.Adj := fun _ _ => inferInstance

/-- At the Q stage, 0 and 2 have a direct edge and two parallel bypasses.
Contracting both towards 0 or splitting the choices yields the same single
edge. Deleting 0 and only the first mark leaves the second one attached. -/
private theorem parallel :
    let left : Fin 4 → Fin 4 := ![0, 0, 2, 0]
    let split : Fin 4 → Fin 4 := ![0, 0, 2, 2]
    let H := suppress diamond univ {1, 3}
    partGraph diamond univ left = H ∧ partGraph diamond univ split = H ∧
    univ.filter (H.Adj 0) = {2} ∧
    (diamond.induce (↑({2, 3} : Finset (Fin 4)) : Set (Fin 4))).Connected := by
  intro left split H
  have h : Suppressible diamond univ {1, 3} :=
    ⟨subset_univ _, by unfold Independent; decide, by decide⟩
  have l : Assignment diamond univ {1, 3} left := ⟨by decide +revert, by decide +revert⟩
  have s : Assignment diamond univ {1, 3} split := ⟨by decide +revert, by decide +revert⟩
  refine ⟨h.quotient l, h.quotient s, ?_, ?_⟩
  · unfold H
    decide
  · have del : (H.induce ((univ \ ({1, 3} : Finset (Fin 4))).erase 0 : Set (Fin 4))).Connected := by
      rw [show (univ \ ({1, 3} : Finset (Fin 4))).erase 0 = {2} by decide]
      exact connected_one 2
    have out := (h.deletion_iff (c := 0) (D := {1}) (by decide) (by decide)).mp del
    rwa [show univ \ insert 0 ({1} : Finset (Fin 4)) = {2, 3} by decide] at out

/-- The two-vertex swap contracts to a single representative. There are no
marks, and deleting the sole survivor fails the nonempty connectivity test. -/
private theorem swap (e : G.Adj x y) (p : b x = a y) (q : b y = a x) :
    let T := ({x, y} : Finset V)
    let i := rep G T a b x
    survivors G T a b = {i} ∧ markedVertices G T a b = ∅ ∧ part G T a b i = T ∧
      ¬((J G T a b).induce ((survivors G T a b).erase i : Set V)).Connected := by
  intro T i
  have allPart (v : V) (hv : v ∈ T) : part G T a b v = T := by
    have mem : part G T a b v ∈ T.image (part G T a b) := mem_image_of_mem _ hv
    rw [show T.image (part G T a b) = {T} from two_vertex_swap e p q] at mem
    exact mem_singleton.mp mem
  have hx : x ∈ T := by simp [T]
  have empty : markedVertices G T a b = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun z hz => ?_
    have m := mem_marked.mp hz
    have size := congrArg Finset.card ((allPart z m.mem).symm.trans m.single)
    simp [T, e.ne] at size
  have one : survivors G T a b = {i} := by
    rw [survivors, empty, sdiff_empty]
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_image_of_mem _ hx))
    intro v hv
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
    exact mem_singleton.mpr ((rep_eq_iff hw hx).mpr ((allPart w hw).trans (allPart x hx).symm))
  have ind : Independent G (markedVertices G T a b) := by simp [empty, Independent]
  obtain ⟨none, whole⟩ := singleton_J ind (c := i) (by rw [one, card_singleton]) (by simp [one])
  refine ⟨one, none, whole, fun conn => ?_⟩
  obtain ⟨v⟩ := conn.nonempty
  have mem : v.val ∈ (survivors G T a b).erase i := v.property
  simp [one] at mem

end SuppressionChecks

end Digon

end AutoMath.OuterplanarRecolouring
