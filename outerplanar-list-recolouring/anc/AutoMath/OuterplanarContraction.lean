import AutoMath.OuterplanarEar

/-!
# Contracting a chord in a noncrossing order

Keep the ambient type and erase only the absorbed vertex from the active
finset. The original ranks still work on the survivors, even for a diagonal.
The proof cuts the circle at the retained endpoint, uses the separation
between the two open arcs, then restores the original cut.
-/

namespace AutoMath.OuterplanarRecolouring

open Finset

variable {V : Type*} {G : SimpleGraph V} {S : Finset V} {r : V → ℕ} {x y u v : V}

/-! ### Changing the cut in a circular order -/

/-- In increasing order of the new ranks we first see the old ranks at
least `k`, then the ranks below `k`, each block in increasing order. -/
private theorem NoncrossingOn.recut (h : NoncrossingOn G S r) {t : V → ℕ} (k : ℕ)
    (inj : Set.InjOn t S)
    (step : ∀ ⦃u v⦄, u ∈ S → v ∈ S → t u < t v →
      (r u < r v ∧ (r u < k ↔ r v < k)) ∨ (k ≤ r u ∧ r v < k)) :
    NoncrossingOn G S t := by
  refine ⟨inj, ?_⟩
  intro a b c d ha hb hc hd ab bc cd ac bd
  have := step ha hb ab
  have := step hb hc bc
  have := step hc hd cd
  have cyclic :
      (r a < r b ∧ r b < r c ∧ r c < r d) ∨
      (r b < r c ∧ r c < r d ∧ r d < r a) ∨
      (r c < r d ∧ r d < r a ∧ r a < r b) ∨
      (r d < r a ∧ r a < r b ∧ r b < r c) := by omega
  rcases cyclic with ⟨i, j, l⟩ | ⟨i, j, l⟩ | ⟨i, j, l⟩ | ⟨i, j, l⟩
  · exact h.noncrossing ha hb hc hd i j l ac bd
  · exact h.noncrossing hb hc hd ha i j l bd ac.symm
  · exact h.noncrossing hc hd ha hb i j l ac.symm bd.symm
  · exact h.noncrossing hd ha hb hc i j l bd.symm ac

private def rotateRank (S : Finset V) (r : V → ℕ) (x v : V) : ℕ :=
  if r v < r x then S.sup r + 1 + r v else r v

private theorem NoncrossingOn.rotate (h : NoncrossingOn G S r) (hx : x ∈ S) :
    NoncrossingOn G S (rotateRank S r x) ∧
    ∀ v ∈ S, rotateRank S r x x ≤ rotateRank S r x v := by
  refine ⟨h.recut (r x) ?_ ?_, ?_⟩
  · intro u hu v hv eq
    apply h.inj hu hv
    have := le_sup (f := r) (show u ∈ S from hu)
    have := le_sup (f := r) (show v ∈ S from hv)
    unfold rotateRank at eq
    split_ifs at eq <;> omega
  · intro u v hu hv lt
    have := le_sup (f := r) hu
    have := le_sup (f := r) hv
    unfold rotateRank at lt
    split_ifs at lt <;> omega
  · intro v _
    have := le_sup (f := r) hx
    simp only [rotateRank, lt_self_iff_false, ite_false]
    split <;> omega

/-- After cutting at `x`, an edge `uv` avoiding `y` cannot straddle `y`
with `u` strictly between `x` and `y`. For `x < u < v` this puts both
endpoints in the same open arc. -/
theorem NoncrossingOn.noStraddle (h : NoncrossingOn G S r)
    (hx : x ∈ S) (hy : y ∈ S) (xy : G.Adj x y)
    (hu : u ∈ S) (hv : v ∈ S) (uy : u ≠ y) (vy : v ≠ y)
    (xu : r x < r u) (e : G.Adj u v) :
    r v < r y ∨ r y < r u := by
  rcases lt_or_gt_of_ne (h.inj.ne hu hy uy) with lt | gt
  · rcases lt_or_gt_of_ne (h.inj.ne hv hy vy) with lt' | gt'
    · exact Or.inl lt'
    · exact (h.noncrossing hx hu hy hv xu lt gt' xy e).elim
  · exact Or.inr gt

/-- Four pairwise adjacent survivors would have alternating diagonals
in every possible order. -/
theorem NoncrossingOn.clique_card_le_three {T : Finset V} (h : NoncrossingOn G S r)
    (sub : T ⊆ S) (cl : G.IsClique (T : Set V)) : T.card ≤ 3 := by
  by_contra! big
  have four : 4 ≤ (T.image r).card := by
    rw [card_image_of_injOn (h.inj.mono sub)]
    exact big
  choose w mem rank using fun i : Fin 4 => mem_image.mp (orderEmbOfCardLe_mem _ four i)
  have strict : StrictMono (fun i => r (w i)) := by
    intro i j lt
    simp only [rank]
    exact (orderEmbOfCardLe _ four).strictMono lt
  have ab := strict (show (0 : Fin 4) < 1 by decide)
  have bc := strict (show (1 : Fin 4) < 2 by decide)
  have cd := strict (show (2 : Fin 4) < 3 by decide)
  exact h.noncrossing (sub (mem 0)) (sub (mem 1)) (sub (mem 2)) (sub (mem 3)) ab bc cd
    (cl (mem 0) (mem 2) (ne_of_apply_ne r (ab.trans bc).ne))
    (cl (mem 1) (mem 3) (ne_of_apply_ne r (bc.trans cd).ne))

/-! ### Identification and the surviving order -/

variable [DecidableEq V]

/-- Identify `y` with `x`. Graph image suppresses loops and parallel edges.
For distinct endpoints `y` becomes isolated. Use `S.erase y` as active set. -/
def contractEdge (G : SimpleGraph V) (x y : V) : SimpleGraph V :=
  G.map fun v => if v = y then x else v

theorem contractEdge_adj : (contractEdge G x y).Adj u v ↔ u ≠ v ∧
    ((u ≠ y ∧ v ≠ y ∧ G.Adj u v) ∨ (u = x ∧ v ≠ y ∧ G.Adj y v) ∨
      (v = x ∧ u ≠ y ∧ G.Adj u y)) := by
  rw [contractEdge, SimpleGraph.map_adj']
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨a, b, e, rfl, rfl⟩
    split_ifs with ha hb hb
    · exact (e.ne (ha.trans hb.symm)).elim
    · exact .inr (.inl ⟨rfl, hb, ha ▸ e⟩)
    · exact .inr (.inr ⟨rfl, ha, hb ▸ e⟩)
    · exact .inl ⟨ha, hb, e⟩
  · rintro (⟨hu, hv, e⟩ | ⟨rfl, hv, e⟩ | ⟨rfl, hu, e⟩)
    · exact ⟨_, _, e, ite_eq_right hu, ite_eq_right hv⟩
    · exact ⟨_, _, e, ite_eq_left rfl, ite_eq_right hv⟩
    · exact ⟨_, _, e, ite_eq_right hu, ite_eq_left rfl⟩

instance [DecidableRel G.Adj] : DecidableRel (contractEdge G x y).Adj :=
  fun _ _ => decidable_of_iff _ contractEdge_adj.symm

theorem contractEdge_adj_keep (hxy : x ≠ y) (vx : v ≠ x) (vy : v ≠ y) :
    (contractEdge G x y).Adj x v ↔ G.Adj x v ∨ G.Adj y v := by
  simp [contractEdge_adj, hxy, vx, vx.symm, vy]

theorem contractEdge_adj_away (ux : u ≠ x) (uy : u ≠ y) (vx : v ≠ x) (vy : v ≠ y) :
    (contractEdge G x y).Adj u v ↔ G.Adj u v := by
  simp [contractEdge_adj, ux, uy, vx, vy, and_iff_right_of_imp SimpleGraph.Adj.ne]

theorem contractEdge_ends (hxy : x ≠ y) (e : (contractEdge G x y).Adj u v) :
    u ≠ y ∧ v ≠ y := by
  rcases (contractEdge_adj.mp e).2 with ⟨hu, hv, _⟩ | ⟨rfl, hv, _⟩ | ⟨rfl, hu, _⟩
  · exact ⟨hu, hv⟩
  · exact ⟨hxy, hv⟩
  · exact ⟨hu, hxy⟩

private theorem NoncrossingOn.contractFirst (h : NoncrossingOn G S r)
    (hx : x ∈ S) (hy : y ∈ S) (xy : G.Adj x y) (first : ∀ v ∈ S, r x ≤ r v) :
    NoncrossingOn (contractEdge G x y) (S.erase y) r := by
  refine ⟨h.inj.mono (erase_subset y S), ?_⟩
  intro a b c d ha hb hc hd ab bc cd ac bd
  have ha := mem_of_mem_erase ha
  obtain ⟨b_ne_y, hb⟩ := mem_erase.mp hb
  have hc := mem_of_mem_erase hc
  obtain ⟨dy, hd⟩ := mem_erase.mp hd
  have xb := lt_of_le_of_lt (first a ha) ab
  have bx := ne_of_apply_ne r xb.ne'
  have cx := ne_of_apply_ne r (xb.trans bc).ne'
  have dx := ne_of_apply_ne r ((xb.trans bc).trans cd).ne'
  -- Only a can be x. Thus bd was already present, while ac may come from yc.
  have e := (contractEdge_adj_away bx b_ne_y dx dy).mp bd
  have moved : ¬ G.Adj y c := by
    intro yc
    rcases h.noStraddle hx hy xy hb hd b_ne_y dy xb e with dy' | yb
    · exact h.noncrossing hb hc hd hy bc cd dy' e yc.symm
    · exact h.noncrossing hy hb hc hd yb bc cd yc e
  rcases (contractEdge_adj.mp ac).2 with ⟨_, _, old⟩ | ⟨_, _, yc⟩ | ⟨eq, _⟩
  · exact h.noncrossing ha hb hc hd ab bc cd old e
  · exact moved yc
  · exact cx eq

/-- Edge contraction preserves the very same rank function on the
survivors. No bound on the number of vertices between `x` and `y`. -/
theorem NoncrossingOn.contract (h : NoncrossingOn G S r)
    (hx : x ∈ S) (hy : y ∈ S) (xy : G.Adj x y) :
    NoncrossingOn (contractEdge G x y) (S.erase y) r := by
  obtain ⟨rot, first⟩ := h.rotate hx
  refine (rot.contractFirst hx hy xy first).recut (S.sup r + 1)
    (h.inj.mono (erase_subset y S)) ?_
  intro u v hu hv lt
  have := le_sup (f := r) (mem_of_mem_erase hu)
  have := le_sup (f := r) (mem_of_mem_erase hv)
  unfold rotateRank
  split_ifs <;> omega

/-- An order on the contracted set with the retained vertex first. -/
theorem NoncrossingOn.exists_contract (h : NoncrossingOn G S r)
    (hx : x ∈ S) (hy : y ∈ S) (xy : G.Adj x y) :
    ∃ t : V → ℕ, NoncrossingOn (contractEdge G x y) (S.erase y) t ∧
      ∀ v ∈ S.erase y, t x ≤ t v := by
  obtain ⟨rot, first⟩ := h.rotate hx
  exact ⟨_, rot.contractFirst hx hy xy first, fun v hv => first v (mem_of_mem_erase hv)⟩

/-- For a global permutation the old position of `y` can be left in place,
since no surviving edge uses it. Restrict to the active set for the ear. -/
theorem Circular.contract {n : ℕ} {H : SimpleGraph (Fin n)} {a b : Fin n}
    (h : Circular H) (e : H.Adj a b) : Circular (contractEdge H a b) := by
  obtain ⟨p, hp⟩ := h
  have order : NoncrossingOn H univ (fun v => (p.symm v).val) := by
    refine ⟨(Fin.val_injective.comp p.symm.injective).injOn, ?_⟩
    intro i j k l _ _ _ _ ij jk kl ik jl
    exact hp (p.symm i) (p.symm j) (p.symm k) (p.symm l) ij jk kl
      (by simpa using ik) (by simpa using jl)
  have out := order.contract (mem_univ _) (mem_univ _) e
  refine ⟨p, ?_⟩
  intro i j k l ij jk kl ik jl
  obtain ⟨hi, hk⟩ := contractEdge_ends e.ne ik
  obtain ⟨hj, hl⟩ := contractEdge_ends e.ne jl
  have mem {v : Fin n} (hv : v ≠ b) : v ∈ univ.erase b := mem_erase.mpr ⟨hv, mem_univ _⟩
  exact out.noncrossing (mem hi) (mem hj) (mem hk) (mem hl)
    (by simpa using ij) (by simpa using jk) (by simpa using kl) ik jl

/-! ### Connectivity on the active set -/

omit [DecidableEq V] in
/-- The induced graph is connected iff every property true at `x` and
propagated by each edge holds on all of `S`. -/
private theorem connected_iff_propagate (hx : x ∈ S) :
    (G.induce (S : Set V)).Connected ↔
      ∀ P : V → Prop, P x → (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → P u → P v) →
        ∀ v ∈ S, P v := by
  let root : (S : Set V) := ⟨x, hx⟩
  constructor
  · intro h P px step
    suffices ∀ v : (S : Set V), P v.val from fun v hv => this ⟨v, hv⟩
    intro v
    have path := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (h root v)
    induction path with
    | refl => exact px
    | @tail u v _ e ih => exact step _ u.property _ v.property e ih
  · intro h
    refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨root, ?_⟩
    intro v
    refine h (fun w => ∀ hw : w ∈ S, (G.induce (S : Set V)).Reachable root ⟨w, hw⟩)
      (fun _ => .rfl) ?_ v v.property v.property
    intro u hu w _ e ih hw
    exact (ih hu).trans (SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr e))

/-- A nonempty set with no proper nonempty wait-closed subset is
connected in the underlying graph. -/
theorem StrongWait.connected {W K : Type} {H : SimpleGraph W} {T : Finset W}
    {a b : W → K} (h : StrongWait H T a b) (ne : T.Nonempty) :
    (H.induce (T : Set W)).Connected := by
  classical
  obtain ⟨x, hx⟩ := ne
  rw [connected_iff_propagate hx]
  intro P px step v hv
  by_contra np
  have ss : T.filter P ⊂ T :=
    ⟨filter_subset _ _, fun sub => np (mem_filter.mp (sub hv)).2⟩
  refine h ⟨T.filter P, ⟨x, mem_filter.mpr ⟨hx, px⟩⟩, ss.1, card_lt_card ss, ?_⟩
  intro u hu w hw e _
  obtain ⟨hu, pu⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨hw, step u hu w hw e pu⟩

/-- Connectedness descends and lifts, including on any smaller active
set still containing both ends of the edge. -/
theorem contractEdge_connected_iff (hx : x ∈ S) (hy : y ∈ S) (xy : G.Adj x y) :
    ((contractEdge G x y).induce (S.erase y : Set V)).Connected ↔
      (G.induce (S : Set V)).Connected := by
  have keep := mem_erase.mpr ⟨xy.ne, hx⟩
  rw [connected_iff_propagate keep, connected_iff_propagate hx]
  constructor
  · intro h P px step v hv
    have py := step x hx y hy xy px
    by_cases vy : v = y
    · exact vy.symm ▸ py
    refine h P px ?_ v (mem_erase.mpr ⟨vy, hv⟩)
    intro u hu w hw e pu
    rcases (contractEdge_adj.mp e).2 with ⟨_, _, old⟩ | ⟨_, _, yw⟩ | ⟨wx, _⟩
    · exact step u (mem_of_mem_erase hu) w (mem_of_mem_erase hw) old pu
    · exact step y hy w (mem_of_mem_erase hw) yw py
    · exact wx.symm ▸ px
  · intro h P px step v hv
    obtain ⟨vy, hv⟩ := mem_erase.mp hv
    refine h (fun w => w ≠ y → P w) (fun _ => px) ?_ v hv vy
    intro u hu w hw e ih wy
    have sw := mem_erase.mpr ⟨wy, hw⟩
    by_cases uy : u = y
    · by_cases wx : w = x
      · exact wx.symm ▸ px
      · exact step x keep w sw ((contractEdge_adj_keep xy.ne wx wy).mpr (.inr (uy ▸ e))) px
    · exact step u (mem_erase.mpr ⟨uy, hu⟩) w sw
        (contractEdge_adj.mpr ⟨e.ne, .inl ⟨uy, wy, e⟩⟩) (ih uy)

/-! ### Examples and the edge hypothesis -/

private abbrev hexagon : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun i j => j.val = i.val + 1 ∨ (i = 5 ∧ j = 0) ∨
    (i = 1 ∧ (j = 3 ∨ j = 4))

local instance : DecidableRel hexagon.Adj := fun _ _ => inferInstance

/-- Contracting the diagonal 41 transfers 10 and 12 in opposite arcs,
coalesces 13 with 43 and leaves 05 and 23 intact. -/
private theorem diagonal :
    let H := contractEdge hexagon 4 1
    let T := univ.erase (1 : Fin 6)
    (¬ hexagon.Adj 4 0 ∧ ¬ hexagon.Adj 4 2 ∧ hexagon.Adj 4 3 ∧ hexagon.Adj 1 3) ∧
    T.filter (H.Adj 4) = {0, 2, 3, 5} ∧ H.Adj 0 5 ∧ H.Adj 2 3 ∧
    NoncrossingOn H T Fin.val ∧
    (H.induce (T : Set (Fin 6))).Connected := by
  have nc : NoncrossingOn hexagon univ Fin.val := by
    refine ⟨Fin.val_injective.injOn, ?_⟩
    intro i j k l _ _ _ _ ij jk kl ik jl
    simp only [hexagon, SimpleGraph.fromRel_adj] at ik jl
    omega
  have hc : (hexagon.induce ↑(univ : Finset (Fin 6))).Connected := by
    rw [connected_iff_propagate (mem_univ (1 : Fin 6))]
    intro P p1 step w _
    have p4 := step 1 (mem_univ _) 4 (mem_univ _) (by decide) p1
    have cover : ∀ i, i = 1 ∨ hexagon.Adj 1 i ∨ hexagon.Adj 4 i := by decide
    rcases cover w with rfl | e | e
    · exact p1
    · exact step 1 (mem_univ _) _ (mem_univ _) e p1
    · exact step 4 (mem_univ _) _ (mem_univ _) e p4
  have e : hexagon.Adj 4 1 := by decide
  have nc' := nc.contract (mem_univ _) (mem_univ _) e
  have hc' := (contractEdge_connected_iff (mem_univ _) (mem_univ _) e).mpr hc
  exact ⟨by decide, by decide, by decide, by decide, nc', hc'⟩

/-- Contract the newly created 40 and use the ear theorem with the
original ranks on the four survivors. -/
private theorem twiceToEar :
    let J := contractEdge (contractEdge hexagon 4 1) 4 0
    let U := (univ.erase (1 : Fin 6)).erase 0
    ∃ v ∈ U, 1 ≤ (U.filter (J.Adj v)).card ∧ (U.filter (J.Adj v)).card ≤ 2 ∧
      (J.induce (U.erase v : Set (Fin 6))).Connected := by
  obtain ⟨_, _, _, _, nc, hc⟩ := diagonal
  have e : (contractEdge hexagon 4 1).Adj 4 0 := by decide
  have hx : (4 : Fin 6) ∈ univ.erase 1 := by decide
  have hy : (0 : Fin 6) ∈ univ.erase 1 := by decide
  have size : 2 ≤ ((univ.erase (1 : Fin 6)).erase 0).card := by decide
  have conn := (contractEdge_connected_iff hx hy e).mpr hc
  have order := nc.contract hx hy e
  exact order.exists_ear size conn

private theorem lastEdge :
    let H := contractEdge (⊤ : SimpleGraph (Fin 2)) 1 0
    let T := univ.erase (0 : Fin 2)
    T = {1} ∧ (∀ i j, ¬ H.Adj i j) ∧ (H.induce (T : Set (Fin 2))).Connected ∧
      ∃ t : Fin 2 → ℕ, NoncrossingOn H T t ∧ ∀ v ∈ T, t 1 ≤ t v := by
  have nc : NoncrossingOn (⊤ : SimpleGraph (Fin 2)) univ Fin.val := by
    refine ⟨Fin.val_injective.injOn, ?_⟩
    intro i j k l _ _ _ _ ij jk kl
    omega
  have e : (⊤ : SimpleGraph (Fin 2)).Adj 1 0 := by decide
  refine ⟨by decide, by decide, (contractEdge_connected_iff (mem_univ _) (mem_univ _) e).mpr ?_,
    nc.exists_contract (mem_univ _) (mem_univ _) e⟩
  rw [SimpleGraph.induce_top, SimpleGraph.connected_top_iff]
  exact ⟨⟨1, mem_univ _⟩⟩

private abbrev splitClique : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun i j => (i = 0 ∧ (j = 1 ∨ j = 4)) ∨
    (i = 1 ∧ (j = 3 ∨ j = 4)) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 4)

/-- Identifying the nonadjacent 0 and 2 creates 03 crossing 14.
In fact no reordering of the four survivors can work. -/
private theorem nonedge :
    let H := contractEdge splitClique 0 2
    let T := univ.erase (2 : Fin 5)
    NoncrossingOn splitClique univ Fin.val ∧ ¬ splitClique.Adj 0 2 ∧
    H.Adj 0 3 ∧ H.Adj 1 4 ∧ ¬ NoncrossingOn H T Fin.val ∧
    ¬ ∃ t, NoncrossingOn H T t := by
  refine ⟨⟨Fin.val_injective.injOn, ?_⟩, by decide, by decide, by decide, ?_, ?_⟩
  · intro i j k l _ _ _ _ ij jk kl ik jl
    simp only [splitClique, SimpleGraph.fromRel_adj] at ik jl
    omega
  · intro h
    exact h.noncrossing (a := 0) (b := 1) (c := 3) (d := 4)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · rintro ⟨t, h⟩
    have complete : ∀ i j : Fin 5, i ∈ univ.erase 2 → j ∈ univ.erase 2 → i ≠ j →
        (contractEdge splitClique 0 2).Adj i j := by decide
    have small := h.clique_card_le_three (Subset.refl _) (fun i hi j hj => complete i j hi hj)
    exact (by decide : ¬ (univ.erase (2 : Fin 5)).card ≤ 3) small

end AutoMath.OuterplanarRecolouring
