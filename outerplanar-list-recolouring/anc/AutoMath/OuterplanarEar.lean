import AutoMath.OuterplanarListRecolouring

/-!
# A low-degree non-cut vertex in a noncrossing order

Only the ranks of members of the finite set matter. They can have gaps.
Connectivity throughout is Mathlib connectivity of the induced graph, so
the remainder is nonempty, even in the two-vertex case.
-/

namespace AutoMath.OuterplanarRecolouring

open Finset

variable {V : Type*} {G : SimpleGraph V} {S : Finset V} {r : V → ℕ} {a b v : V}

/-- The order and the prohibition on alternating edge ends are local to `S`. -/
structure NoncrossingOn (G : SimpleGraph V) (S : Finset V) (r : V → ℕ) : Prop where
  inj : Set.InjOn r S
  noncrossing : ∀ ⦃a b c d⦄, a ∈ S → b ∈ S → c ∈ S → d ∈ S →
    r a < r b → r b < r c → r c < r d → G.Adj a c → ¬ G.Adj b d

/-- If all neighbours of `v` can reach a common vertex without `v`, then
so can every survivor. Follow a walk starting at `v`, restarting at each
departure from `v`. -/
private theorem connectedErase [DecidableEq V] (hc : (G.induce (S : Set V)).Connected)
    (hv : v ∈ S) (hub : (S.erase v : Set V))
    (bypass : ∀ y : (S.erase v : Set V), G.Adj v y →
      (G.induce (S.erase v : Set V)).Reachable hub y) :
    (G.induce (S.erase v : Set V)).Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨hub, ?_⟩
  have reach (y : (S : Set V)) : ∀ hy : y.val ∈ S.erase v,
      (G.induce (S.erase v : Set V)).Reachable hub ⟨y.val, hy⟩ := by
    have path := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (hc ⟨v, hv⟩ y)
    induction path with
    | refl => exact fun hy => (notMem_erase v S hy).elim
    | @tail x y _ e ih =>
      intro hy
      change G.Adj x.val y.val at e
      by_cases eq : x.val = v
      · rw [eq] at e
        exact bypass ⟨y.val, hy⟩ e
      · exact (ih (mem_erase.mpr ⟨eq, x.property⟩)).trans
          (SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr e))
  exact fun y => reach ⟨y.val, mem_of_mem_erase y.property⟩ y.property

/-- Reach a specified endpoint by taking steps decreasing a natural measure. -/
private theorem reachByDescent {T : Finset V} (z : (T : Set V)) (P : V → Prop) (f : V → ℕ)
    (step : ∀ x ∈ T, P x → x ≠ z.val → ∃ y ∈ T, P y ∧ f y < f x ∧ G.Adj x y)
    (x : (T : Set V)) (hx : P x) : (G.induce (T : Set V)).Reachable z x := by
  induction x using (measure fun u : (T : Set V) => f u).wf.induction with
  | h x ih =>
    by_cases eq : x = z
    · subst x
      exact .rfl
    obtain ⟨y, hy, py, lt, e⟩ := step x x.property hx (fun h => eq (Subtype.ext h))
    exact (ih ⟨y, hy⟩ lt py).trans (SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr e.symm))

/-- Minimality is among edges skipping a vertex of `S`, even when two
successive members of `S` are far apart in the ambient order. -/
private structure ShortChord (G : SimpleGraph V) (S : Finset V) (r : V → ℕ) (a b : V) : Prop where
  left : a ∈ S
  right : b ∈ S
  adj : G.Adj a b
  skip : ∃ x ∈ S, r a < r x ∧ r x < r b
  minimal : ∀ ⦃x y z⦄, x ∈ S → y ∈ S → z ∈ S → r x < r y → r y < r z →
    G.Adj x z → r b - r a ≤ r z - r x

private theorem orderedNeighbours [DecidableRel G.Adj] (h : NoncrossingOn G S r)
    (hd : 2 ≤ (S.filter (G.Adj v)).card) :
    ∃ u ∈ S, ∃ w ∈ S, G.Adj v u ∧ G.Adj v w ∧ r u < r w := by
  obtain ⟨u, hu, w, hw, ne⟩ := one_lt_card.mp hd
  obtain ⟨hu, eu⟩ := mem_filter.mp hu
  obtain ⟨hw, ew⟩ := mem_filter.mp hw
  rcases lt_or_gt_of_ne (h.inj.ne hu hw ne) with lt | gt
  · exact ⟨u, hu, w, hw, eu, ew, lt⟩
  · exact ⟨w, hw, u, hu, ew, eu, gt⟩

private theorem existsShortChord [DecidableRel G.Adj] (h : NoncrossingOn G S r)
    (hs : S.Nonempty) (hd : ∀ v ∈ S, 2 ≤ (S.filter (G.Adj v)).card) :
    ∃ a b, ShortChord G S r a b := by
  classical
  let chords := (S ×ˢ S).filter fun p =>
    G.Adj p.1 p.2 ∧ ∃ x ∈ S, r p.1 < r x ∧ r x < r p.2
  have ne : chords.Nonempty := by
    obtain ⟨v, hv, least⟩ := S.exists_min_image r hs
    obtain ⟨u, hu, w, hw, eu, ew, lt⟩ := orderedNeighbours h (hd v hv)
    have vu := lt_of_le_of_ne (least u hu) (h.inj.ne hv hu eu.ne)
    exact ⟨(v, w), mem_filter.mpr ⟨mem_product.mpr ⟨hv, hw⟩, ew, u, hu, vu, lt⟩⟩
  obtain ⟨⟨a, b⟩, hab, least⟩ := chords.exists_min_image (fun p => r p.2 - r p.1) ne
  obtain ⟨hm, e, skip⟩ := mem_filter.mp hab
  obtain ⟨ha, hb⟩ := mem_product.mp hm
  refine ⟨a, b, ha, hb, e, skip, ?_⟩
  intro x y z hx hy hz xy yz xz
  exact least (x, z) (mem_filter.mpr ⟨mem_product.mpr ⟨hx, hz⟩, xz, y, hy, xy, yz⟩)

/-- No neighbour of an interior point can lie outside the chord. -/
private theorem ShortChord.bounds (c : ShortChord G S r a b) (h : NoncrossingOn G S r)
    (hv : v ∈ S) (av : r a < r v) (vb : r v < r b)
    {y : V} (hy : y ∈ S) (e : G.Adj v y) : r a ≤ r y ∧ r y ≤ r b := by
  constructor
  · exact le_of_not_gt fun ya => h.noncrossing hy c.left hv c.right ya av vb e.symm c.adj
  · exact le_of_not_gt fun by' => h.noncrossing c.left hv c.right hy av vb by' c.adj e

/-- Every edge incident to an interior vertex joins consecutive members
of `S`. Skipping even one member would give a strictly shorter chord. -/
private theorem ShortChord.consecutive (c : ShortChord G S r a b) (h : NoncrossingOn G S r)
    (hv : v ∈ S) (av : r a < r v) (vb : r v < r b)
    {y x : V} (hy : y ∈ S) (e : G.Adj v y) (hx : x ∈ S) :
    ¬ (r v < r x ∧ r x < r y) ∧ ¬ (r y < r x ∧ r x < r v) := by
  obtain ⟨ay, yb⟩ := c.bounds h hv av vb hy e
  constructor
  · rintro ⟨vx, xy⟩
    have := c.minimal hv hx hy vx xy e
    omega
  · rintro ⟨yx, xv⟩
    have := c.minimal hy hx hv yx xv e.symm
    omega

variable [DecidableEq V] [DecidableRel G.Adj]

/-- Two distinct neighbours must straddle the vertex. This forces the
full consecutive path through the interval, with no other interior edges. -/
private theorem ShortChord.steps (c : ShortChord G S r a b) (h : NoncrossingOn G S r)
    (hv : v ∈ S) (av : r a < r v) (vb : r v < r b) (hd : 2 ≤ (S.filter (G.Adj v)).card) :
    (S.filter (G.Adj v)).card = 2 ∧
    (∃ u ∈ S, r a ≤ r u ∧ r u < r v ∧ G.Adj v u) ∧
    (∃ w ∈ S, r v < r w ∧ r w ≤ r b ∧ G.Adj v w) := by
  obtain ⟨u, hu, w, hw, eu, ew, uw⟩ := orderedNeighbours h hd
  have uv : r u < r v := by
    have := (c.consecutive h hv av vb hw ew hu).1
    have := h.inj.ne hv hu eu.ne
    omega
  have vw : r v < r w := by
    have := (c.consecutive h hv av vb hu eu hw).2
    have := h.inj.ne hv hw ew.ne
    omega
  refine ⟨le_antisymm ?_ hd, ⟨u, hu, (c.bounds h hv av vb hu eu).1, uv, eu⟩,
    ⟨w, hw, vw, (c.bounds h hv av vb hw ew).2, ew⟩⟩
  refine (card_le_card (t := {u, w}) ?_).trans card_le_two
  intro x hx
  obtain ⟨hx, ex⟩ := mem_filter.mp hx
  simp only [mem_insert, mem_singleton]
  rcases lt_or_gt_of_ne (h.inj.ne hx hv ex.ne.symm) with lt | gt
  · left
    apply h.inj hx hu
    have := (c.consecutive h hv av vb hx ex hu).2
    have := (c.consecutive h hv av vb hu eu hx).2
    omega
  · right
    apply h.inj hx hw
    have := (c.consecutive h hv av vb hx ex hw).1
    have := (c.consecutive h hv av vb hw ew hx).1
    omega

/-- Deleting *any* interior vertex works. Left neighbours descend to `a`,
right neighbours ascend to `b`, and `ab` itself survives. -/
private theorem ShortChord.erase (c : ShortChord G S r a b) (h : NoncrossingOn G S r)
    (hc : (G.induce (S : Set V)).Connected) (hd : ∀ x ∈ S, 2 ≤ (S.filter (G.Adj x)).card)
    (hv : v ∈ S) (av : r a < r v) (vb : r v < r b) :
    (G.induce (S.erase v : Set V)).Connected := by
  let leftEnd : (S.erase v : Set V) := ⟨a, mem_erase.mpr ⟨ne_of_apply_ne r av.ne, c.left⟩⟩
  let rightEnd : (S.erase v : Set V) := ⟨b, mem_erase.mpr ⟨ne_of_apply_ne r vb.ne', c.right⟩⟩
  apply connectedErase hc hv leftEnd
  intro y ey
  obtain ⟨ny, hy⟩ := mem_erase.mp y.property
  obtain ⟨ay, yb⟩ := c.bounds h hv av vb hy ey
  rcases lt_or_gt_of_ne (h.inj.ne hy hv ny) with yv | vy
  · refine reachByDescent leftEnd (fun x => r a ≤ r x ∧ r x < r v) r ?_ y ⟨ay, yv⟩
    rintro x hx ⟨ax, xv⟩ ne
    have sx := mem_of_mem_erase hx
    have lt := lt_of_le_of_ne ax (h.inj.ne c.left sx ne.symm)
    obtain ⟨u, hu, au, ux, e⟩ := (c.steps h sx lt (xv.trans vb) (hd x sx)).2.1
    have uv := ux.trans xv
    exact ⟨u, mem_erase.mpr ⟨ne_of_apply_ne r uv.ne, hu⟩, ⟨au, uv⟩, ux, e⟩
  · have edge : (G.induce (S.erase v : Set V)).Adj leftEnd rightEnd := c.adj
    refine edge.reachable.trans (reachByDescent rightEnd (fun x => r v < r x ∧ r x ≤ r b)
      (fun x => r b - r x) ?_ y ⟨vy, yb⟩)
    rintro x hx ⟨vx, xb⟩ ne
    have sx := mem_of_mem_erase hx
    have lt := lt_of_le_of_ne xb (h.inj.ne sx c.right ne)
    obtain ⟨w, hw, xw, wb, e⟩ := (c.steps h sx (av.trans vx) lt (hd x sx)).2.2
    have vw := vx.trans xw
    exact ⟨w, mem_erase.mpr ⟨ne_of_apply_ne r vw.ne', hw⟩, ⟨vw, wb⟩, by omega, e⟩

/-- A connected induced set of at least two vertices admits a non-cut
vertex of degree one or two in the set. No restrictions outside `S`. -/
theorem NoncrossingOn.exists_ear (h : NoncrossingOn G S r) (hs : 2 ≤ S.card)
    (hc : (G.induce (S : Set V)).Connected) :
    ∃ v ∈ S, 1 ≤ (S.filter (G.Adj v)).card ∧ (S.filter (G.Adj v)).card ≤ 2 ∧
      (G.induce (S.erase v : Set V)).Connected := by
  by_cases leaf : ∃ v ∈ S, (S.filter (G.Adj v)).card ≤ 1
  · obtain ⟨v, hv, small⟩ := leaf
    have : Nontrivial (S : Set V) := Set.nontrivial_coe_sort.mpr (one_lt_card_iff_nontrivial.mp hs)
    obtain ⟨u, e⟩ := hc.preconnected.exists_adj_of_nontrivial ⟨v, hv⟩
    change G.Adj v u.val at e
    have hu : u.val ∈ S.filter (G.Adj v) := mem_filter.mpr ⟨u.property, e⟩
    refine ⟨v, hv, card_pos.mpr ⟨_, hu⟩, small.trans (by decide), ?_⟩
    let hub : (S.erase v : Set V) := ⟨u.val, mem_erase.mpr ⟨e.ne.symm, u.property⟩⟩
    apply connectedErase hc hv hub
    intro y ey
    have eq := card_le_one.mp small u.val hu y.val
      (mem_filter.mpr ⟨mem_of_mem_erase y.property, ey⟩)
    exact (show hub = y from Subtype.ext eq) ▸ SimpleGraph.Reachable.rfl
  · push Not at leaf
    obtain ⟨a, b, c⟩ := existsShortChord h (card_pos.mp (by omega)) leaf
    obtain ⟨v, hv, av, vb⟩ := c.skip
    have d := (c.steps h hv av vb (leaf v hv)).1
    exact ⟨v, hv, by omega, d.le, c.erase h hc leaf hv av vb⟩

/-- The permutation in `Circular` sends positions to vertices. Read it
backwards to rank the vertices of any induced set. -/
theorem Circular.noncrossingOn {n : ℕ} {H : SimpleGraph (Fin n)} (h : Circular H)
    (T : Finset (Fin n)) : ∃ f : Fin n → ℕ, NoncrossingOn H T f := by
  obtain ⟨p, hp⟩ := h
  refine ⟨fun v => (p.symm v).val, (Fin.val_injective.comp p.symm.injective).injOn, ?_⟩
  intro a b c d _ _ _ _ ab bc cd ac bd
  exact hp (p.symm a) (p.symm b) (p.symm c) (p.symm d) ab bc cd
    (by simpa using ac) (by simpa using bd)

theorem Circular.exists_ear {n : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    (h : Circular H) {T : Finset (Fin n)} (hs : 2 ≤ T.card)
    (hc : (H.induce (T : Set (Fin n))).Connected) :
    ∃ v ∈ T, 1 ≤ (T.filter (H.Adj v)).card ∧ (T.filter (H.Adj v)).card ≤ 2 ∧
      (H.induce (T.erase v : Set (Fin n))).Connected := by
  obtain ⟨_, ho⟩ := h.noncrossingOn T
  exact ho.exists_ear hs hc

/-! ### Checks at a leaf and at a cut vertex -/

private theorem twoVertexEdge :
    ∃ v : Fin 2, (univ.filter ((⊤ : SimpleGraph (Fin 2)).Adj v)).card = 1 ∧
      (univ.erase v).card = 1 ∧
      ((⊤ : SimpleGraph (Fin 2)).induce (univ.erase v : Set (Fin 2))).Connected := by
  have h : NoncrossingOn (⊤ : SimpleGraph (Fin 2)) univ (fun i => 2 * i.val) := by
    constructor
    · intro x _ y _ eq
      change 2 * x.val = 2 * y.val at eq
      omega
    · intro a b c d _ _ _ _ ab bc cd
      omega
  have hc : ((⊤ : SimpleGraph (Fin 2)).induce ↑(univ : Finset (Fin 2))).Connected := by
    rw [SimpleGraph.induce_top, SimpleGraph.connected_top_iff]
    exact ⟨⟨0, mem_univ _⟩⟩
  obtain ⟨v, _, _, _, conn⟩ := h.exists_ear (by decide) hc
  exact ⟨v, by fin_cases v <;> decide, by fin_cases v <;> decide, conn⟩

/-- The triangles 012 and 234 share just vertex 2. -/
private def twoTriangles : SimpleGraph (Fin 5) where
  Adj x y := x ≠ y ∧ ((x ≤ 2 ∧ y ≤ 2) ∨ (2 ≤ x ∧ 2 ≤ y))
  symm := ⟨by intro x y h; omega⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

local instance : DecidableRel twoTriangles.Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ ((x ≤ 2 ∧ y ≤ 2) ∨ (2 ≤ x ∧ 2 ≤ y))))

private theorem twoTrianglesEar :
    ∃ v : Fin 5, v ≠ 2 ∧ (univ.filter (twoTriangles.Adj v)).card = 2 ∧
      (twoTriangles.induce (univ.erase v : Set (Fin 5))).Connected := by
  have h : Circular twoTriangles := ⟨Equiv.refl _, by decide⟩
  have hc : (twoTriangles.induce ↑(univ : Finset (Fin 5))).Connected := by
    refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨⟨2, mem_univ _⟩, ?_⟩
    rintro ⟨y, hy⟩
    by_cases eq : y = 2
    · subst y
      exact .rfl
    · apply SimpleGraph.Adj.reachable
      change twoTriangles.Adj 2 y
      exact ⟨Ne.symm eq, Or.imp (fun le => ⟨le_rfl, le⟩) (fun le => ⟨le_rfl, le⟩) (le_total y 2)⟩
  obtain ⟨v, _, _, small, conn⟩ := h.exists_ear (T := univ) (by decide) hc
  have check : ∀ x : Fin 5, (univ.filter (twoTriangles.Adj x)).card ≤ 2 →
      x ≠ 2 ∧ (univ.filter (twoTriangles.Adj x)).card = 2 := by decide
  exact ⟨v, (check v small).1, (check v small).2, conn⟩

end AutoMath.OuterplanarRecolouring
