import AutoMath.OuterplanarContraction

/-!
# Simple quotients by connected parts

The representative map only has to be a retraction on the active finset.
The quotient lives on the ambient type, with all vertices outside the image
isolated. Its edges use witnesses in the active set only.

* `ConnectedParts.reachable_iff` projects and lifts paths within a union
  of parts. In particular `ConnectedParts.erase_connected_iff` deletes
  the whole part of the erased representative.
* `NoncrossingOn.quotient` preserves the ranks of the chosen representatives.
-/

namespace AutoMath.OuterplanarRecolouring

open Finset

variable {V : Type*} {G : SimpleGraph V} {S T : Finset V} {q : V → V}
  {a b x y : V} {r : V → ℕ}

/-- One edge per contacting pair of distinct parts. -/
def partGraph (G : SimpleGraph V) (S : Finset V) (q : V → V) : SimpleGraph V where
  Adj a b := a ≠ b ∧ ∃ x ∈ S, ∃ y ∈ S, q x = a ∧ q y = b ∧ G.Adj x y
  symm := ⟨by
    rintro a b ⟨ne, x, hx, y, hy, xa, yb, e⟩
    exact ⟨ne.symm, y, hy, x, hx, yb, xa, e.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem partGraph_adj : (partGraph G S q).Adj a b ↔
    a ≠ b ∧ ∃ x ∈ S, ∃ y ∈ S, q x = a ∧ q y = b ∧ G.Adj x y := Iff.rfl

/-- Map a path by sending each step to a path, possibly of length zero. -/
private theorem mapSteps {W U : Type*} {A : SimpleGraph W} {B : SimpleGraph U}
    (f : W → U) (step : ∀ u v, A.Adj u v → B.Reachable (f u) (f v))
    {u v : W} (p : A.Reachable u v) : B.Reachable (f u) (f v) := by
  have path := (SimpleGraph.reachable_iff_reflTransGen _ _).mp p
  clear p
  induction path with
  | refl => exact .rfl
  | tail _ e ih => exact ih.trans (step _ _ e)

variable [DecidableEq V]

instance [DecidableRel G.Adj] : DecidableRel (partGraph G S q).Adj :=
  fun _ _ => decidable_of_iff _ partGraph_adj.symm

theorem partGraph_ends (e : (partGraph G S q).Adj a b) :
    a ∈ S.image q ∧ b ∈ S.image q := by
  obtain ⟨_, x, hx, y, hy, xa, yb, _⟩ := partGraph_adj.mp e
  exact ⟨mem_image.mpr ⟨x, hx, xa⟩, mem_image.mpr ⟨y, hy, yb⟩⟩

def partFibre (S : Finset V) (q : V → V) (a : V) : Finset V :=
  S.filter fun x => q x = a

def partUnion (S : Finset V) (q : V → V) (T : Finset V) : Finset V :=
  S.filter fun x => q x ∈ T

@[simp] theorem mem_partFibre : x ∈ partFibre S q a ↔ x ∈ S ∧ q x = a := mem_filter
@[simp] theorem mem_partUnion : x ∈ partUnion S q T ↔ x ∈ S ∧ q x ∈ T := mem_filter

/-- Every part contains its representative. Connectivity is in the original
graph induced on that part, with no paths through the other parts. -/
structure ConnectedParts (G : SimpleGraph V) (S : Finset V) (q : V → V) : Prop where
  maps : ∀ x ∈ S, q x ∈ S
  idem : ∀ x ∈ S, q (q x) = q x
  connected : ∀ a ∈ S.image q, (G.induce (partFibre S q a : Set V)).Connected

theorem ConnectedParts.rep (h : ConnectedParts G S q) (ha : a ∈ S.image q) :
    a ∈ S ∧ q a = a := by
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
  exact ⟨h.maps x hx, h.idem x hx⟩

/-! ### Path projection and lifting -/

/-- The map of vertices over a selected set of parts. -/
def partProj (S : Finset V) (q : V → V) (T : Finset V)
    (x : (partUnion S q T : Set V)) : (T : Set V) :=
  ⟨q x, (mem_partUnion.mp x.property).2⟩

/-- Consecutive vertices in the same part give a reflexive step.
This direction needs no hypothesis on the fibres. -/
theorem partProj_reachable {u v : (partUnion S q T : Set V)}
    (p : (G.induce (partUnion S q T : Set V)).Reachable u v) :
    ((partGraph G S q).induce (T : Set V)).Reachable (partProj S q T u) (partProj S q T v) := by
  refine mapSteps (partProj S q T) ?_ p
  intro i j e
  by_cases eq : q i = q j
  · rw [show partProj S q T i = partProj S q T j from Subtype.ext eq]
  · exact SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr (partGraph_adj.mpr
      ⟨eq, i, (mem_partUnion.mp i.property).1, j, (mem_partUnion.mp j.property).1, rfl, rfl, e⟩))

namespace ConnectedParts

variable (h : ConnectedParts G S q) (sub : T ⊆ S.image q)

/-- Include the chosen representatives into the union. -/
def sectionRep (h : ConnectedParts G S q) (sub : T ⊆ S.image q)
    (i : (T : Set V)) : (partUnion S q T : Set V) :=
  ⟨i, mem_partUnion.mpr ⟨(h.rep (sub i.property)).1, (h.rep (sub i.property)).2.symm ▸
    (show i.val ∈ T from i.property)⟩⟩

include h sub

private theorem toRep (u : (partUnion S q T : Set V)) (i : (T : Set V)) (eq : q u = i) :
    (G.induce (partUnion S q T : Set V)).Reachable u (h.sectionRep sub i) := by
  have inc : (partFibre S q i : Set V) ⊆ (partUnion S q T : Set V) := by
    intro v hv
    obtain ⟨hv, eqv⟩ := mem_partFibre.mp hv
    exact mem_partUnion.mpr ⟨hv, eqv.symm ▸ (show i.val ∈ T from i.property)⟩
  have hu := mem_partFibre.mpr ⟨(mem_partUnion.mp u.property).1, eq⟩
  have hi := mem_partFibre.mpr (h.rep (sub i.property))
  exact ((h.connected i (sub i.property)) ⟨u, hu⟩ ⟨i, hi⟩).map (G.induceHomOfLE inc).toHom

/-- Lift a quotient edge using its original endpoints and paths inside
the two incident parts. -/
private theorem liftEdge (i j : (T : Set V)) (e : (partGraph G S q).Adj i j) :
    (G.induce (partUnion S q T : Set V)).Reachable (h.sectionRep sub i) (h.sectionRep sub j) := by
  obtain ⟨_, x, hx, y, hy, xi, yj, xy⟩ := partGraph_adj.mp e
  let u : (partUnion S q T : Set V) :=
    ⟨x, mem_partUnion.mpr ⟨hx, xi.symm ▸ (show i.val ∈ T from i.property)⟩⟩
  let v : (partUnion S q T : Set V) :=
    ⟨y, mem_partUnion.mpr ⟨hy, yj.symm ▸ (show j.val ∈ T from j.property)⟩⟩
  have bridge : (G.induce (partUnion S q T : Set V)).Adj u v := xy
  exact (h.toRep sub u i xi).symm.trans (bridge.reachable.trans (h.toRep sub v j yj))

theorem reachable_iff (u v : (partUnion S q T : Set V)) :
    ((partGraph G S q).induce (T : Set V)).Reachable (partProj S q T u) (partProj S q T v) ↔
      (G.induce (partUnion S q T : Set V)).Reachable u v := by
  refine ⟨fun p => ?_, partProj_reachable⟩
  have path := mapSteps (h.sectionRep sub) (B := G.induce (partUnion S q T : Set V))
    (A := (partGraph G S q).induce (T : Set V)) (fun i j => h.liftEdge sub i j) p
  exact (h.toRep sub u _ rfl).trans (path.trans (h.toRep sub v _ rfl).symm)

/-- This also covers the empty selection, when both graphs fail to be connected. -/
theorem union_connected_iff :
    ((partGraph G S q).induce (T : Set V)).Connected ↔
      (G.induce (partUnion S q T : Set V)).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable,
    SimpleGraph.connected_iff_exists_forall_reachable]
  have sec (a : (T : Set V)) : partProj S q T (h.sectionRep sub a) = a :=
    Subtype.ext (h.rep (sub a.property)).2
  constructor
  · rintro ⟨i, reach⟩
    refine ⟨h.sectionRep sub i, fun v => (h.reachable_iff sub _ _).mp ?_⟩
    rw [sec]
    exact reach _
  · rintro ⟨u, reach⟩
    refine ⟨partProj S q T u, fun j => ?_⟩
    simpa only [sec] using partProj_reachable (reach (h.sectionRep sub j))

omit sub in
theorem connected_iff :
    ((partGraph G S q).induce (S.image q : Set V)).Connected ↔ (G.induce (S : Set V)).Connected := by
  have eq : partUnion S q (S.image q) = S := by
    ext x
    exact mem_partUnion.trans ⟨And.left, fun hx => ⟨hx, mem_image_of_mem q hx⟩⟩
  rw [h.union_connected_iff (Subset.refl _), eq]

omit sub in
theorem erase_connected_iff (a : V) :
    ((partGraph G S q).induce ((S.image q).erase a : Set V)).Connected ↔
      (G.induce (↑(S \ partFibre S q a) : Set V)).Connected := by
  have eq : partUnion S q ((S.image q).erase a) = S \ partFibre S q a := by
    ext x
    by_cases hx : x ∈ S
    · simp [hx, mem_image_of_mem q hx]
    · simp [hx]
  rw [h.union_connected_iff (erase_subset a _), eq]

end ConnectedParts

/-! ### Two successive partitions -/

/-- Simplifying at the intermediate stage does not lose a contact between
distinct final parts. -/
theorem partGraph_comp (f : V → V) :
    partGraph (partGraph G S q) (S.image q) f = partGraph G S (f ∘ q) := by
  ext a b
  rw [partGraph_adj, partGraph_adj]
  refine and_congr_right fun ne => ?_
  constructor
  · rintro ⟨i, _, j, _, rfl, rfl, e⟩
    obtain ⟨_, x, hx, y, hy, rfl, rfl, xy⟩ := partGraph_adj.mp e
    exact ⟨x, hx, y, hy, rfl, rfl, xy⟩
  · rintro ⟨x, hx, y, hy, rfl, rfl, xy⟩
    exact ⟨q x, mem_image_of_mem q hx, q y, mem_image_of_mem q hy, rfl, rfl,
      partGraph_adj.mpr ⟨ne_of_apply_ne f ne, x, hx, y, hy, rfl, rfl, xy⟩⟩

/-- A connected part of the quotient expands to a connected part of G. -/
theorem ConnectedParts.comp {f : V → V} (h : ConnectedParts G S q)
    (k : ConnectedParts (partGraph G S q) (S.image q) f) : ConnectedParts G S (f ∘ q) := by
  refine ⟨fun v hv => (h.rep (k.maps _ (mem_image_of_mem q hv))).1, ?_, ?_⟩
  · intro v hv
    have hv' := mem_image_of_mem q hv
    simp only [Function.comp_apply, (h.rep (k.maps _ hv')).2, k.idem _ hv']
  · intro a ha
    rw [← image_image] at ha
    have sub : partFibre (S.image q) f a ⊆ S.image q := filter_subset _ _
    have expand : partFibre S (f ∘ q) a = partUnion S q (partFibre (S.image q) f a) := by
      ext v
      by_cases hv : v ∈ S
      · simp [hv, mem_image_of_mem q hv]
      · simp [hv]
    rw [expand]
    exact (h.union_connected_iff sub).mp (k.connected _ ha)

/-! ### Shrinking a nonsingleton part -/

omit [DecidableEq V] in
/-- With singleton fibres the quotient just restricts the original edges to S. -/
theorem partGraph_adj_of_fixed (fixed : ∀ x ∈ S, q x = x) :
    (partGraph G S q).Adj a b ↔ a ∈ S ∧ b ∈ S ∧ G.Adj a b := by
  rw [partGraph_adj]
  constructor
  · rintro ⟨_, u, hu, v, hv, rfl, rfl, e⟩
    rw [fixed u hu, fixed v hv]
    exact ⟨hu, hv, e⟩
  · rintro ⟨ha, hb, e⟩
    exact ⟨e.ne, a, ha, b, hb, fixed _ ha, fixed _ hb, e⟩

/-- Contracting inside a part changes neither the presence nor the absence
of any quotient edge. The active set prevents spurious outside witnesses. -/
theorem partGraph_contract (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) (same : q y = q x) :
    partGraph (contractEdge G x y) (S.erase y) q = partGraph G S q := by
  ext a b
  rw [partGraph_adj, partGraph_adj]
  refine and_congr_right fun ab => ?_
  constructor
  · rintro ⟨u, hu, v, hv, ua, vb, e⟩
    have hu := mem_of_mem_erase hu
    have hv := mem_of_mem_erase hv
    rcases (contractEdge_adj.mp e).2 with ⟨_, _, old⟩ | ⟨rfl, _, yv⟩ | ⟨rfl, _, uy⟩
    · exact ⟨u, hu, v, hv, ua, vb, old⟩
    · exact ⟨y, hy, v, hv, same.trans ua, vb, yv⟩
    · exact ⟨u, hu, y, hy, ua, same.trans vb, uy⟩
  · rintro ⟨u, hu, v, hv, ua, vb, e⟩
    let f := fun i => if i = y then x else i
    have keep (i : V) (hi : i ∈ S) : f i ∈ S.erase y ∧ q (f i) = q i := by
      by_cases eq : i = y
      · subst i
        exact ⟨by simpa [f] using mem_erase.mpr ⟨ne, hx⟩, by simp [f, same]⟩
      · simp [f, eq, hi]
    obtain ⟨fu, qu⟩ := keep u hu
    obtain ⟨fv, qv⟩ := keep v hv
    have diff : f u ≠ f v := fun eq =>
      ab ((qu.trans ua).symm.trans ((congrArg q eq).trans (qv.trans vb)))
    refine ⟨f u, fu, f v, fv, qu.trans ua, qv.trans vb, ?_⟩
    rw [contractEdge, SimpleGraph.map_adj']
    exact ⟨diff, u, v, e, rfl, rfl⟩

/-- It suffices to choose an edge incident with the representative itself. -/
private theorem ConnectedParts.exists_step (h : ConnectedParts G S q)
    (hz : x ∈ S) (moved : q x ≠ x) :
    ∃ y ∈ S, G.Adj (q x) y ∧ q y = q x := by
  have hx := mem_partFibre.mpr (show x ∈ S ∧ q x = q x from ⟨hz, rfl⟩)
  have hr := mem_partFibre.mpr ⟨h.maps x hz, h.idem x hz⟩
  have : Nontrivial (partFibre S q (q x) : Set V) :=
    ⟨⟨⟨q x, hr⟩, ⟨x, hx⟩, fun eq => moved (congrArg Subtype.val eq)⟩⟩
  have c := h.connected _ (mem_image_of_mem q hz)
  obtain ⟨y, e⟩ := c.preconnected.exists_adj_of_nontrivial ⟨q x, hr⟩
  obtain ⟨hy, eq⟩ := mem_partFibre.mp y.property
  exact ⟨y, hy, e, eq⟩

/-- Remove a neighbour of a representative in its own part. The same
map on the survivors is still a retraction with connected fibres. -/
theorem ConnectedParts.shrink (h : ConnectedParts G S q)
    (hx : x ∈ S) (hy : y ∈ S) (e : G.Adj x y) (fix : q x = x) (same : q y = x) :
    (S.erase y).image q = S.image q ∧ ConnectedParts (contractEdge G x y) (S.erase y) q := by
  have avoid (v : V) (hv : v ∈ S) : q v ≠ y := by
    intro eq
    have idem := h.idem v hv
    rw [eq] at idem
    exact e.ne (same.symm.trans idem)
  have im : (S.erase y).image q = S.image q := by
    refine Subset.antisymm (image_subset_image (erase_subset _ _)) ?_
    intro v hv
    obtain ⟨hv, eq⟩ := h.rep hv
    exact mem_image.mpr ⟨v, mem_erase.mpr ⟨eq ▸ avoid v hv, hv⟩, eq⟩
  refine ⟨im, fun v hv => mem_erase.mpr ⟨avoid v (mem_of_mem_erase hv),
    h.maps v (mem_of_mem_erase hv)⟩, fun v hv => h.idem v (mem_of_mem_erase hv), ?_⟩
  intro a ha
  rw [im] at ha
  have old := h.connected a ha
  have fibre : partFibre (S.erase y) q a = (partFibre S q a).erase y := by
    ext v
    simp [and_assoc]
  rw [fibre]
  by_cases eq : a = x
  · subst a
    exact (contractEdge_connected_iff (mem_partFibre.mpr ⟨hx, fix⟩)
      (mem_partFibre.mpr ⟨hy, same⟩) e).mpr old
  -- All edges on any other fibre are unchanged.
  have away (v : V) (hv : v ∈ partFibre S q a) : v ≠ x ∧ v ≠ y := by
    have va := (mem_partFibre.mp hv).2
    exact ⟨fun vx => eq (va.symm.trans ((congrArg q vx).trans fix)),
      fun vy => eq (va.symm.trans ((congrArg q vy).trans same))⟩
  rw [erase_eq_of_notMem (fun hy' => (away y hy').2 rfl)]
  have unchanged : (contractEdge G x y).induce (partFibre S q a : Set V) =
      G.induce (partFibre S q a : Set V) := by
    ext u v
    obtain ⟨ux, uy⟩ := away u u.property
    obtain ⟨vx, vy⟩ := away v v.property
    exact contractEdge_adj_away ux uy vx vy
  rw [unchanged]
  exact old

/-- Keep the given ranks, for any choice of one representative per connected part.
Each contraction removes one vertex of the excess over the number of parts. -/
theorem NoncrossingOn.quotient (order : NoncrossingOn G S r) (h : ConnectedParts G S q) :
    NoncrossingOn (partGraph G S q) (S.image q) r := by
  induction S using (measure fun A : Finset V => A.card - (A.image q).card).wf.induction
      generalizing G with
  | h S ih =>
    by_cases fixed : ∀ x ∈ S, q x = x
    · have sub : S.image q ⊆ S := fun _ ha => (h.rep ha).1
      refine ⟨order.inj.mono sub, ?_⟩
      intro a b c d ha hb hc hd ab bc cd ac bd
      exact order.noncrossing (sub ha) (sub hb) (sub hc) (sub hd) ab bc cd
        ((partGraph_adj_of_fixed fixed).mp ac).2.2 ((partGraph_adj_of_fixed fixed).mp bd).2.2
    push Not at fixed
    obtain ⟨z, hz, moved⟩ := fixed
    obtain ⟨y, hy, e, same⟩ := h.exists_step hz moved
    have hx := h.maps z hz
    have fix := h.idem z hz
    obtain ⟨im, parts⟩ := h.shrink hx hy e fix same
    have less : (S.erase y).card - ((S.erase y).image q).card < S.card - (S.image q).card := by
      have le : ((S.erase y).image q).card ≤ (S.erase y).card := card_image_le
      have lt := card_erase_lt_of_mem hy
      rw [im] at le ⊢
      omega
    have out := ih (S.erase y) less (order.contract hx hy e) parts
    rw [partGraph_contract hx hy e.ne (same.trans fix.symm), im] at out
    exact out

/-- Even as a graph on all vertices, the quotient works with the original
permutation because every edge has both ends in the image. -/
theorem Circular.quotient {n : ℕ} {H : SimpleGraph (Fin n)} {A : Finset (Fin n)}
    {f : Fin n → Fin n} (circ : Circular H) (h : ConnectedParts H A f) :
    Circular (partGraph H A f) := by
  obtain ⟨p, hp⟩ := circ
  have order : NoncrossingOn H A (fun v => (p.symm v).val) := by
    refine ⟨(Fin.val_injective.comp p.symm.injective).injOn, ?_⟩
    intro i j k l _ _ _ _ ij jk kl ik jl
    exact hp (p.symm i) (p.symm j) (p.symm k) (p.symm l) ij jk kl
      (by simpa using ik) (by simpa using jl)
  refine ⟨p, ?_⟩
  intro i j k l ij jk kl ik jl
  obtain ⟨hi, hk⟩ := partGraph_ends ik
  obtain ⟨hj, hl⟩ := partGraph_ends jl
  exact (order.quotient h).noncrossing hi hj hk hl
    (by simpa using ij) (by simpa using jk) (by simpa using kl) ik jl

/-- Apply the ear lemma in the quotient and lift the connected remainder.
The degree counts distinct neighbouring parts, even for parallel contacts. -/
theorem NoncrossingOn.exists_ear_part [DecidableRel G.Adj] (order : NoncrossingOn G S r)
    (h : ConnectedParts G S q) (size : 2 ≤ (S.image q).card)
    (hc : (G.induce (S : Set V)).Connected) :
    ∃ a ∈ S.image q, 1 ≤ ((S.image q).filter ((partGraph G S q).Adj a)).card ∧
      ((S.image q).filter ((partGraph G S q).Adj a)).card ≤ 2 ∧
      (G.induce (↑(S \ partFibre S q a) : Set V)).Connected := by
  obtain ⟨a, ha, lo, hi, del⟩ := (order.quotient h).exists_ear size (h.connected_iff.mpr hc)
  exact ⟨a, ha, lo, hi, (h.erase_connected_iff a).mp del⟩

/-! ### Checks on small graphs -/

namespace QuotientChecks

omit [DecidableEq V] in
private theorem hub (hx : x ∈ S) (cover : ∀ y ∈ S, y = x ∨ G.Adj x y) :
    (G.induce (S : Set V)).Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨⟨x, hx⟩, ?_⟩
  rintro ⟨y, hy⟩
  rcases cover y hy with rfl | e
  · exact .rfl
  · exact SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr e)

private abbrev hex : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun i j => j.val = i.val + 1 ∨ (i = 5 ∧ j = 0) ∨ (i = 2 ∧ j = 4)

local instance : DecidableRel hex.Adj := fun _ _ => inferInstance

private def group (i : Fin 6) : Fin 6 := if i ≤ 2 then 0 else if i ≤ 4 then 3 else 5

/-- The first part is a path with representative at one end. Edges 23
and 24 give the same quotient edge 03. Vertex 5 is a singleton. -/
private theorem repeated :
    let Q := partGraph hex univ group
    let R := univ.image group
    ConnectedParts hex univ group ∧ R = {0, 3, 5} ∧ partFibre univ group 5 = {5} ∧
      hex.Adj 2 3 ∧ hex.Adj 2 4 ∧ ¬ hex.Adj 0 3 ∧
      R.filter (Q.Adj 0) = {3, 5} ∧ NoncrossingOn Q R Fin.val ∧
      (hex.induce (↑(univ \ partFibre univ group 0) : Set (Fin 6))).Connected := by
  have order : NoncrossingOn hex univ Fin.val := by
    refine ⟨Fin.val_injective.injOn, ?_⟩
    intro i j k l _ _ _ _ ij jk kl ik jl
    simp only [hex, SimpleGraph.fromRel_adj] at ik jl
    omega
  have im : univ.image group = {0, 3, 5} := by decide
  have parts : ConnectedParts hex univ group := by
    refine ⟨fun _ _ => mem_univ _, by decide, ?_⟩
    intro a ha
    rw [im] at ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact hub (x := 1) (by decide) (by decide)
    · exact hub (x := 3) (by decide) (by decide)
    · exact hub (x := 5) (by decide) (by decide)
  refine ⟨parts, im, by decide, by decide, by decide, by decide, ?_,
    order.quotient parts, (parts.erase_connected_iff 0).mp ?_⟩
  · rw [im]
    decide
  · rw [im]
    exact hub (x := 3) (by decide) (by decide)

omit [DecidableEq V] in
private theorem isolated (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y)
    (iso : ∀ v ∈ S, ¬ G.Adj x v) : ¬ (G.induce (S : Set V)).Connected := by
  intro hc
  have : Nontrivial (S : Set V) :=
    ⟨⟨⟨x, hx⟩, ⟨y, hy⟩, fun eq => ne (congrArg Subtype.val eq)⟩⟩
  obtain ⟨v, e⟩ := hc.preconnected.exists_adj_of_nontrivial ⟨x, hx⟩
  exact iso v v.property e

private abbrev fan : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun i j => j.val = i.val + 1 ∨ i = 1

local instance : DecidableRel fan.Adj := fun _ _ => inferInstance

private def identify (i : Fin 5) : Fin 5 := if i = 2 then 0 else i

/-- The original graph is connected and the map idempotent. Merging
nonadjacent 0 and 2 creates 03 crossing 14. Erasing 1 leaves a connected
quotient but isolates 0 in the original graph. -/
private theorem disconnected :
    let Q := partGraph fan univ identify
    let R := univ.image identify
    NoncrossingOn fan univ Fin.val ∧ (fan.induce ↑(univ : Finset (Fin 5))).Connected ∧
    (∀ v, identify (identify v) = identify v) ∧
    ¬(fan.induce (partFibre univ identify 0 : Set (Fin 5))).Connected ∧
    Q.Adj 0 3 ∧ Q.Adj 1 4 ∧ ¬NoncrossingOn Q R Fin.val ∧
    (Q.induce (R.erase 1 : Set (Fin 5))).Connected ∧
    ¬(fan.induce (↑(univ \ partFibre univ identify 1) : Set (Fin 5))).Connected := by
  have e : (partGraph fan univ identify).Adj 0 3 := by decide
  have f : (partGraph fan univ identify).Adj 1 4 := by decide
  refine ⟨⟨Fin.val_injective.injOn, ?_⟩, hub (x := 1) (by decide) (by decide), by decide,
    isolated (x := 0) (y := 2) (by decide) (by decide) (by decide) (by decide),
    e, f, ?_, hub (x := 3) (by decide) (by decide),
    isolated (x := 0) (y := 2) (by decide) (by decide) (by decide) (by decide)⟩
  · intro i j k l _ _ _ _ ij jk kl ik jl
    simp only [fan, SimpleGraph.fromRel_adj] at ik jl
    omega
  · intro h
    exact h.noncrossing (a := 0) (b := 1) (c := 3) (d := 4)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) e f

end QuotientChecks

end AutoMath.OuterplanarRecolouring
