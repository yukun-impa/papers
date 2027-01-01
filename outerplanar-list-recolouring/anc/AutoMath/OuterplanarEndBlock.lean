import AutoMath.OuterplanarContacts
import AutoMath.OuterplanarDigon

/-!
# The two exits of a terminal digon block

Cut the inherited rank order at each block vertex. The last vertex in
that cut gives a permutation exchanging the two colour orders. This
makes one whole side payable if the opposite side has no outgoing wait.
-/

namespace AutoMath.OuterplanarRecolouring

open Finset

section Order

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S B : Finset V} {r : V → ℕ}

/-- Any two vertices survive some common deletion, even at size three. -/
theorem connected_of_block_deletions (size : 3 ≤ B.card)
    (del : ∀ v ∈ B, (G.induce (B.erase v : Set V)).Connected) :
    (G.induce (B : Set V)).Connected := by
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < B.card by omega)
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨⟨x, hx⟩, ?_⟩
  rintro ⟨y, hy⟩
  have lt : ({x, y} : Finset V).card < B.card := lt_of_le_of_lt card_le_two size
  obtain ⟨z, hz, out⟩ := exists_mem_notMem_of_card_lt_card lt
  simp only [mem_insert, mem_singleton, not_or] at out
  have sub : (B.erase z : Set V) ≤ (B : Set V) := coe_subset.mpr (erase_subset z B)
  exact (del z hz ⟨x, mem_erase.mpr ⟨Ne.symm out.1, hx⟩⟩
    ⟨y, mem_erase.mpr ⟨Ne.symm out.2, hy⟩⟩).map (G.induceHomOfLE sub).toHom

/-- The last vertex in the cut at x is the predecessor of x in B.
If x and y had the same predecessor, each would have to precede the
other in the order starting just after that predecessor. -/
theorem NoncrossingOn.cyclicPred (h : NoncrossingOn G S r) (sb : B ⊆ S)
    (size : 3 ≤ B.card) (del : ∀ v ∈ B, (G.induce (B.erase v : Set V)).Connected) :
    ∃ p : Equiv.Perm B, ∀ x : B, G.Adj x.val (p x).val ∧
      ∀ w ∈ B, cutRank S r x w ≤ cutRank S r x (p x) := by
  have cb := connected_of_block_deletions size del
  have pred (x : B) : ∃ y : B, G.Adj x.val y.val ∧
      ∀ w ∈ B, cutRank S r x w ≤ cutRank S r x y := by
    obtain ⟨ord, first⟩ := h.cut_first (sb x.property)
    obtain ⟨y, hy, last⟩ := B.exists_max_image (cutRank S r x) ⟨x, x.property⟩
    exact ⟨⟨y, hy⟩, ord.extremes_adj sb (by omega) cb del x.property hy
      (fun w hw => first w (sb hw)) last, last⟩
  choose p hp using pred
  have inj : Function.Injective p := by
    intro x y eq
    apply Subtype.ext
    apply h.inj (sb x.property) (sb y.property)
    have xy := (hp x).2 y y.property
    have yx := (hp y).2 x x.property
    rw [eq] at xy
    have := le_sup (f := r) (sb (p y).property)
    unfold cutRank at xy yx
    split_ifs at xy yx <;> omega
  exact ⟨Equiv.ofBijective p inj.bijective_of_finite, hp⟩

end Order

namespace Digon

variable {V K : Type} {G : SimpleGraph V} {S B W U O : Finset V}
  {a b : V → K} {z u v : V} {r : V → ℕ}

variable [DecidableEq V]

/-- W contains the designated vertex z. U has the opposite colour order.
Every vertex in U has a neighbour in W, and every internal neighbour
of a vertex in U belongs to W, including along chords. -/
structure BlockSides (G : SimpleGraph V) (B : Finset V) (a b : V → K)
    (z : V) (W U : Finset V) : Prop where
  root : z ∈ W
  cover : W ∪ U = B
  dis : Disjoint W U
  balance : W.card = U.card
  same : ∀ w ∈ W, a w = a z ∧ b w = b z
  opposite : ∀ u ∈ U, a u = b z ∧ b u = a z
  hit : ∀ u ∈ U, ∃ w ∈ W, G.Adj u w
  cross : ∀ u ∈ U, ∀ w ∈ B, G.Adj u w → w ∈ W

theorem BlockSides.nonempty (s : BlockSides G B a b z W U) : W.Nonempty ∧ U.Nonempty := by
  have nw : W.Nonempty := ⟨z, s.root⟩
  exact ⟨nw, card_pos.mp (s.balance ▸ card_pos.mpr nw)⟩

theorem BlockSides.reverse (s : BlockSides G B a b z W U) : BlockSides G B b a z W U :=
  ⟨s.root, s.cover, s.dis, s.balance, fun w hw => (s.same w hw).symm,
    fun x hx => (s.opposite x hx).symm, s.hit, s.cross⟩

theorem BlockSides.sub (s : BlockSides G B a b z W U) : W ⊆ B ∧ U ⊆ B := by
  rw [← s.cover]
  exact ⟨subset_union_left, subset_union_right⟩

/-- Propagate the ordered pair from z, then restrict the predecessor
permutation to a bijection from W to U. The swap hypothesis applies to
both orders of *every* internal edge. -/
theorem block_sides (h : NoncrossingOn G S r) (sb : B ⊆ S)
    (size : 3 ≤ B.card) (del : ∀ v ∈ B, (G.induce (B.erase v : Set V)).Connected)
    (hz : z ∈ B) (ha : ProperOn G B a)
    (swap : ∀ x ∈ B, ∀ y ∈ B, G.Adj x y → b x = a y) :
    ∃ W U, BlockSides G B a b z W U := by
  classical
  obtain ⟨p, hp⟩ := h.cyclicPred sb size del
  have adj (x : B) := (hp x).1
  have ne : a z ≠ b z := by
    rw [swap z hz _ (p ⟨z, hz⟩).property (adj ⟨z, hz⟩)]
    exact ha z hz _ (p ⟨z, hz⟩).property (adj ⟨z, hz⟩)
  have orders (x : (B : Set V)) :
      (a x = a z ∧ b x = b z) ∨ (a x = b z ∧ b x = a z) := by
    have path := (SimpleGraph.reachable_iff_reflTransGen _ _).mp
      (connected_of_block_deletions size del ⟨z, hz⟩ x)
    induction path with
    | refl => exact .inl ⟨rfl, rfl⟩
    | @tail i j _ e ih =>
      have f := swap i i.property j j.property e
      have g := swap j j.property i i.property e.symm
      rcases ih with ⟨l, m⟩ | ⟨l, m⟩
      · exact .inr ⟨f.symm.trans m, g.trans l⟩
      · exact .inl ⟨f.symm.trans m, g.trans l⟩
  let W := B.filter fun w => a w = a z
  let U := B.filter fun x => a x ≠ a z
  have same (w : V) (hw : w ∈ W) : a w = a z ∧ b w = b z := by
    obtain ⟨hw, eq⟩ := mem_filter.mp hw
    exact (orders ⟨w, hw⟩).resolve_right fun q => ne (eq.symm.trans q.1)
  have opp (x : V) (hx : x ∈ U) : a x = b z ∧ b x = a z := by
    obtain ⟨hx, diff⟩ := mem_filter.mp hx
    exact (orders ⟨x, hx⟩).resolve_left fun q => diff q.1
  have cross (x : V) (hx : x ∈ U) (w : V) (hw : w ∈ B) (e : G.Adj x w) : w ∈ W :=
    mem_filter.mpr ⟨hw, (swap x (mem_filter.mp hx).1 w hw e).symm.trans (opp x hx).2⟩
  refine ⟨W, U, mem_filter.mpr ⟨hz, rfl⟩, ?_, ?_, ?_, same, opp, ?_, cross⟩
  · ext x
    simp only [W, U, mem_union, mem_filter]
    tauto
  · exact disjoint_left.mpr fun _ hw hu => (mem_filter.mp hu).2 (mem_filter.mp hw).2
  · refine card_bij (fun x hx => (p ⟨x, (mem_filter.mp hx).1⟩).val) ?_ ?_ ?_
    · intro x hx
      let i : B := ⟨x, (mem_filter.mp hx).1⟩
      have e := swap x i.property _ (p i).property (adj i)
      exact mem_filter.mpr ⟨(p i).property, fun eq =>
        ne (eq.symm.trans (e.symm.trans (same x hx).2))⟩
    · intro x hx y hy eq
      exact congrArg Subtype.val (p.injective (Subtype.ext eq))
    · intro y hy
      let i : B := ⟨y, (mem_filter.mp hy).1⟩
      obtain ⟨j, hj⟩ := p.surjective i
      have e := adj j
      rw [hj] at e
      exact ⟨j, cross y hy _ j.property e.symm, congrArg Subtype.val hj⟩
  · intro x hx
    let i : B := ⟨x, (mem_filter.mp hx).1⟩
    exact ⟨p i, cross x hx _ (p i).property (adj i), adj i⟩

/-- At most one member of U touches a given connected exterior set.
The two endpoints of a covering edge cannot both be in U. -/
theorem BlockSides.same_contact (s : BlockSides G B a b z W U) (h : NoncrossingOn G S r)
    (sb : B ⊆ S) (size : 3 ≤ B.card)
    (del : ∀ v ∈ B, (G.induce (B.erase v : Set V)).Connected)
    (so : O ⊆ S) (dis : Disjoint B O) (co : (G.induce (O : Set V)).Connected)
    (hu : u ∈ U) (hv : v ∈ U) (tu : ∃ x ∈ O, G.Adj u x) (tv : ∃ y ∈ O, G.Adj v y) :
    u = v := by
  obtain ⟨i, _, j, _, e, cover⟩ := h.contacts_in_edge sb so dis size
    (connected_of_block_deletions size del) co del
  have no : ¬ G.Adj u v :=
    fun edge => disjoint_left.mp s.dis (s.cross u hu v (s.sub.2 hv) edge) hv
  rcases cover u (s.sub.2 hu) tu with a | a <;> rcases cover v (s.sub.2 hv) tv with b | b
  · exact a.trans b.symm
  · exact (no (by rw [a, b]; exact e)).elim
  · exact (no (by rw [a, b]; exact e.symm)).elim
  · exact a.trans b.symm

def WaitTo (G : SimpleGraph V) (a b : V → K) (u : V) (O : Finset V) : Prop :=
  ∃ v ∈ O, G.Adj u v ∧ b u = a v

variable [DecidableEq K] [DecidableRel G.Adj]

/-- Both the neighbour colours and the degrees are counted in S. -/
def FreeOn (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (a b : V → K) (W : Finset V) : Prop :=
  ∀ w ∈ W, (otherColours G S a b w).card < (S.filter (G.Adj w)).card

omit [DecidableEq V] in
theorem FreeOn.reverse (free : FreeOn G S a b W) : FreeOn G S b a W := by
  intro w hw
  have eq : otherColours G S b a w = otherColours G S a b w := by
    dsimp only [otherColours]
    rw [union_comm, Finset.pair_comm]
  rw [eq]
  exact free w hw

/-- If all waits from U stay in B, take exactly W and U as the
blockers and private waiters in the count criterion. -/
theorem BlockSides.boundary_of_no_exit (s : BlockSides G B a b z W U)
    (sb : B ⊆ S) (free : FreeOn G S a b W)
    (none : ¬ ∃ u ∈ U, WaitTo G a b u (S \ B)) : Boundary G S a b := by
  refine ⟨W, U, a z, s.nonempty.1, s.cover.symm ▸ sb, s.dis, s.balance.le,
    fun w hw => ⟨(s.same w hw).1, free w hw⟩, ?_⟩
  intro x hx
  obtain ⟨w, hw, edge⟩ := s.hit x hx
  refine ⟨⟨w, hw, edge, (s.opposite x hx).2.trans (s.same w hw).1.symm⟩, ?_⟩
  intro y hy e eq
  have mem : y ∈ B := Classical.byContradiction fun out =>
    none ⟨x, hx, y, mem_sdiff.mpr ⟨hy, out⟩, e, eq⟩
  exact s.cross x hx y mem e

/-- No connectivity of the outside is needed to force these two exits.
Reversing the colourings preserves the very same side U. -/
theorem BlockSides.exits (s : BlockSides G B a b z W U) (sb : B ⊆ S)
    (free : FreeOn G S a b W) (nb : ¬ Boundary G S a b) (nr : ¬ Boundary G S b a) :
    (∃ u ∈ U, WaitTo G a b u (S \ B)) ∧ (∃ u ∈ U, WaitTo G b a u (S \ B)) :=
  ⟨Classical.byContradiction fun none => nb (s.boundary_of_no_exit sb free none),
   Classical.byContradiction fun none => nr (s.reverse.boundary_of_no_exit sb free.reverse none)⟩

/-- A terminal block within the digon component of z. The attachment
restriction concerns edges to C outside B. It leaves all edges from B
to S outside C unrestricted. We also allow B = C with any z in B. -/
structure TerminalBlock (G : SimpleGraph V) (S C B : Finset V) (a b : V → K) (z : V) : Prop where
  component : C = part G S a b z
  sub : B ⊆ C
  root : z ∈ B
  size : 3 ≤ B.card
  del : ∀ v ∈ B, (G.induce (B.erase v : Set V)).Connected
  attach : ∀ x ∈ B, x ≠ z → ∀ y ∈ C, G.Adj x y → y ∈ B

variable {C : Finset V}

omit [DecidableEq K] [DecidableRel G.Adj] in
theorem TerminalBlock.active (t : TerminalBlock G S C B a b z) : B ⊆ S :=
  t.sub.trans (t.component.symm ▸ part_subset)

omit [DecidableEq K] [DecidableRel G.Adj] in
/-- Every vertex of B other than z is non-cut in C. When a path leaves
a deleted vertex, restart from z inside the surviving block. -/
theorem TerminalBlock.noncut (t : TerminalBlock G S C B a b z) (hu : u ∈ B) (ne : u ≠ z) :
    (G.induce (C.erase u : Set V)).Connected := by
  have hz := t.sub t.root
  have cc : (G.induce (C : Set V)).Connected := by
    rw [t.component]
    exact part_connected (t.active t.root)
  let root : (C.erase u : Set V) := ⟨z, mem_erase.mpr ⟨ne.symm, hz⟩⟩
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨root, ?_⟩
  have sub : (B.erase u : Set V) ≤ (C.erase u : Set V) := coe_subset.mpr (erase_subset_erase _ t.sub)
  have reach (y : (C : Set V)) : ∀ hy : y.val ∈ C.erase u,
      (G.induce (C.erase u : Set V)).Reachable root ⟨y.val, hy⟩ := by
    have path := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (cc ⟨z, hz⟩ y)
    induction path with
    | refl => exact fun _ => .rfl
    | @tail x y _ e ih =>
      intro hy
      change G.Adj x.val y.val at e
      by_cases eq : x.val = u
      · rw [eq] at e
        have mem := t.attach u hu ne y y.property e
        exact (t.del u hu ⟨z, mem_erase.mpr ⟨ne.symm, t.root⟩⟩
          ⟨y.val, mem_erase.mpr ⟨(mem_erase.mp hy).1, mem⟩⟩).map (G.induceHomOfLE sub).toHom
      · exact (ih (mem_erase.mpr ⟨eq, x.property⟩)).trans
          (SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr e))
  exact fun y => reach ⟨y.val, mem_of_mem_erase y.property⟩ y.property

omit [DecidableRel G.Adj] in
/-- Properness in the digon component supplies the internal swaps. -/
theorem TerminalBlock.sides (t : TerminalBlock G S C B a b z) (h : NoncrossingOn G S r)
    (ha : ProperOn G S a) (hb : ProperOn G S b) : ∃ W U, BlockSides G B a b z W U := by
  have same (x : V) (hx : x ∈ B) : part G S a b z = part G S a b x :=
    (part_eq_iff (t.active hx)).mpr (t.component ▸ t.sub hx)
  refine block_sides h t.active t.size t.del t.root
    (fun x hx y hy => ha x (t.active hx) y (t.active hy)) ?_
  intro x hx y hy e
  exact (internal_mutual ha hb (t.active hx) (t.active hy) e
    ((same x hx).symm.trans (same y hy))).2.2.2.1

/-- The two waits actually leave C. Only the attachment z could use an
edge into the remainder of C, and z belongs to W. -/
theorem TerminalBlock.exits (t : TerminalBlock G S C B a b z) (h : NoncrossingOn G S r)
    (ha : ProperOn G S a) (hb : ProperOn G S b) (free : FreeOn G S a b B)
    (nb : ¬ Boundary G S a b) (nr : ¬ Boundary G S b a) :
    ∃ W U, BlockSides G B a b z W U ∧
      (∃ u ∈ U, WaitTo G a b u (S \ C)) ∧ (∃ u ∈ U, WaitTo G b a u (S \ C)) := by
  obtain ⟨W, U, s⟩ := t.sides h ha hb
  have outside {f g : V → K} (exit : ∃ u ∈ U, WaitTo G f g u (S \ B)) :
      ∃ u ∈ U, WaitTo G f g u (S \ C) := by
    obtain ⟨x, hx, y, hy, e, eq⟩ := exit
    have ne : x ≠ z := fun he => disjoint_left.mp s.dis s.root (he ▸ hx)
    obtain ⟨hy, out⟩ := mem_sdiff.mp hy
    exact ⟨x, hx, y, mem_sdiff.mpr ⟨hy, fun yc => out (t.attach x (s.sub.2 hx) ne y yc e)⟩,
      e, eq⟩
  obtain ⟨f, g⟩ := s.exits t.active (fun w hw => free w (s.sub.1 hw)) nb nr
  exact ⟨W, U, s, outside f, outside g⟩

/-- The same vertex opposite z needs a forward and a reverse blocker
outside C, necessarily distinct. It suffices that S minus B is connected
as in the end-block argument, or just that S minus C is connected. -/
theorem TerminalBlock.common_exit (t : TerminalBlock G S C B a b z) (h : NoncrossingOn G S r)
    (ha : ProperOn G S a) (hb : ProperOn G S b) (free : FreeOn G S a b B)
    (nb : ¬ Boundary G S a b) (nr : ¬ Boundary G S b a)
    (co : (G.induce (↑(S \ B) : Set V)).Connected ∨ (G.induce (↑(S \ C) : Set V)).Connected) :
    ∃ u ∈ B, u ≠ z ∧ a u = b z ∧ b u = a z ∧
      ∃ x ∈ S \ C, ∃ y ∈ S \ C, x ≠ y ∧ G.Adj u x ∧ b u = a x ∧ G.Adj u y ∧ b y = a u := by
  obtain ⟨W, U, s, ⟨u, hu, x, hx, ux, f⟩, v, hv, y, hy, vy, g⟩ :=
    t.exits h ha hb free nb nr
  have eq : u = v := by
    have same (D : Finset V) (sub : B ⊆ D) (dc : D ⊆ C)
        (conn : (G.induce (↑(S \ D) : Set V)).Connected) : u = v := by
      have incl : S \ C ⊆ S \ D := sdiff_subset_sdiff (Subset.refl S) dc
      have dis : Disjoint B (S \ D) := disjoint_left.mpr fun _ hb' hd =>
        (mem_sdiff.mp hd).2 (sub hb')
      exact s.same_contact h t.active t.size t.del sdiff_subset dis conn hu hv
        ⟨x, incl hx, ux⟩ ⟨y, incl hy, vy⟩
    exact co.elim (same B (Subset.refl B) t.sub) (same C t.sub (Subset.refl C))
  subst v
  have diff : x ≠ y := by
    rintro rfl
    have edge : (graph G S a b).Adj u x :=
      ⟨t.active (s.sub.2 hu), (mem_sdiff.mp hx).1, ux, f, g.symm⟩
    have mem := t.sub (s.sub.2 hu)
    rw [t.component] at mem
    apply (mem_sdiff.mp hx).2
    rw [t.component]
    exact mem_part.mpr ⟨edge.2.1, (mem_part.mp mem).2.trans edge.reachable⟩
  exact ⟨u, s.sub.2 hu, fun he => disjoint_left.mp s.dis s.root (he ▸ hu),
    (s.opposite u hu).1, (s.opposite u hu).2, x, hx, y, hy, diff, ux, f, vy, g.symm⟩

/-- When the whole part is a block, it has no prescribed attachment.
Use the first common waiter as the new root to find one on the other side. -/
theorem TerminalBlock.whole_two_exits (t : TerminalBlock G S C C a b z)
    (h : NoncrossingOn G S r) (ha : ProperOn G S a) (hb : ProperOn G S b)
    (free : FreeOn G S a b C) (nb : ¬ Boundary G S a b) (nr : ¬ Boundary G S b a)
    (co : (G.induce (↑(S \ C) : Set V)).Connected) :
    ∃ u ∈ C, ∃ v ∈ C, u ≠ v ∧ a v = b u ∧ b v = a u ∧
      ∀ w ∈ ({u, v} : Finset V), ∃ x ∈ S \ C, ∃ y ∈ S \ C,
        x ≠ y ∧ G.Adj w x ∧ b w = a x ∧ G.Adj w y ∧ b y = a w := by
  obtain ⟨u, hu, _, _, _, out⟩ := t.common_exit h ha hb free nb nr (.inr co)
  have root : TerminalBlock G S C C a b u := by
    have same := (part_eq_iff (t.active hu)).mpr (show u ∈ part G S a b z from t.component ▸ hu)
    exact ⟨t.component.trans same, t.sub, hu, t.size, t.del, fun _ _ _ _ hy _ => hy⟩
  obtain ⟨v, hv, ne, av, bv, out'⟩ := root.common_exit h ha hb free nb nr (.inr co)
  refine ⟨u, hu, v, hv, ne.symm, av, bv, ?_⟩
  intro w hw
  simp only [mem_insert, mem_singleton] at hw
  rcases hw with rfl | rfl
  · exact out
  · exact out'

namespace EndBlockChecks

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem hub {T : Finset V} (hu : u ∈ T)
    (all : ∀ x ∈ T, x = u ∨ G.Adj u x) : (G.induce (T : Set V)).Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨⟨u, hu⟩, ?_⟩
  rintro ⟨x, hx⟩
  rcases all x hx with rfl | e
  · exact .rfl
  · exact SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr e)

private abbrev square : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun x y => (x = 0 ∧ (y = 1 ∨ y = 2 ∨ y = 5)) ∨
    (x = 3 ∧ (y = 2 ∨ y = 4 ∨ y = 5))

private abbrev first : Fin 6 → ℕ := ![0, 1, 1, 0, 2, 1]
private abbrev last : Fin 6 → ℕ := ![1, 2, 0, 1, 0, 0]

/-- The square 0-2-3-5-0 has ranks 0,4,6,10. On the square alone,
the two sides pay in both directions. Restoring the two leaves makes
0 wait for 1 and 3 wait in reverse for 4. These exits have no common
tail on U, illustrating the role of connectivity in same_contact. -/
private theorem fourCycle :
    let B : Finset (Fin 6) := {0, 2, 3, 5}
    let O : Finset (Fin 6) := {1, 4}
    let U : Finset (Fin 6) := {0, 3}
    (∃ p : Equiv.Perm B, ∀ x : B, square.Adj x.val (p x).val ∧
      (p x).val = (![5, 0, 0, 2, 0, 3] : Fin 6 → Fin 6) x) ∧
    BlockSides square B first last 2 {2, 5} U ∧
    Boundary square B first last ∧ Boundary square B last first ∧
    O = univ \ B ∧ ProperOn square univ first ∧ ProperOn square univ last ∧
    WaitTo square first last 0 O ∧ WaitTo square last first 3 O ∧
    (¬ ∃ u ∈ U, WaitTo square first last u O ∧ WaitTo square last first u O) ∧
    ¬ (square.induce (O : Set (Fin 6))).Connected := by
  intro B O U
  let r := fun x : Fin 6 => 2 * x.val
  have h : NoncrossingOn square univ r := by
    constructor
    · intro x _ y _ eq
      unfold r at eq
      omega
    · intro i j k l _ _ _ _ ij jk kl ik jl
      simp only [square, SimpleGraph.fromRel_adj] at ik jl
      unfold r at ij jk kl
      omega
  have del : ∀ v ∈ B, (square.induce (B.erase v : Set (Fin 6))).Connected := by
    have hubs : ∀ v ∈ B, ∃ w ∈ B.erase v, ∀ x ∈ B.erase v, x = w ∨ square.Adj w x := by decide
    intro v hv
    obtain ⟨w, hw, all⟩ := hubs v hv
    exact hub hw all
  obtain ⟨p, hp⟩ := h.cyclicPred (subset_univ B) (by decide) del
  have check : ∀ x ∈ B, ∀ y ∈ B, (∀ w ∈ B, cutRank univ r x w ≤ cutRank univ r x y) →
      y = (![5, 0, 0, 2, 0, 3] : Fin 6 → Fin 6) x := by decide
  have ha : ProperOn square B first := by unfold ProperOn; decide
  have sw : ∀ x ∈ B, ∀ y ∈ B, square.Adj x y → last x = first y := by decide
  obtain ⟨W, T, s⟩ := block_sides h (subset_univ B) (by decide) del
    (z := 2) (by decide) ha sw
  have sizes : W.card = 2 ∧ T.card = 2 := by
    have sum := card_union_of_disjoint s.dis
    rw [s.cover] at sum
    have := s.balance
    have : B.card = 4 := by decide
    omega
  have w : W = {2, 5} := by
    refine eq_of_subset_of_card_le ?_ (sizes.1.symm ▸ card_le_two)
    have same : ∀ x ∈ B, first x = first 2 → x ∈ ({2, 5} : Finset (Fin 6)) := by decide
    exact fun x hx => same x (s.sub.1 hx) (s.same x hx).1
  have t : T = U := by
    refine eq_of_subset_of_card_le ?_ (sizes.2.symm ▸ card_le_two)
    have opposite : ∀ x ∈ B, first x = last 2 → x ∈ U := by decide
    exact fun x hx => opposite x (s.sub.2 hx) (s.opposite x hx).1
  rw [w, t] at s
  have free : FreeOn square B first last {2, 5} := by unfold FreeOn; decide
  refine ⟨⟨p, fun x => ⟨(hp x).1, check x x.property _ (p x).property (hp x).2⟩⟩,
    s, s.boundary_of_no_exit (Subset.refl B) free (by simp [WaitTo]),
    s.reverse.boundary_of_no_exit (Subset.refl B) free.reverse (by simp [WaitTo]),
    by decide, by unfold ProperOn; decide, by unfold ProperOn; decide,
    ⟨1, by decide, by decide, rfl⟩, ⟨4, by decide, by decide, rfl⟩, ?_, ?_⟩
  · simp [WaitTo, U, O, first, last, square, SimpleGraph.fromRel_adj]
  · intro co
    have eq := s.same_contact h (subset_univ B) (by decide) del
      (subset_univ O) (by decide) co (u := 0) (v := 3) (by decide) (by decide)
      ⟨1, by decide, by decide⟩ ⟨4, by decide, by decide⟩
    exact absurd eq (by decide)

private abbrev path : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel fun i _ => i = 1

/-- A connected noncrossing path with all edges mutual. The end
vertices have the same unique neighbour. They outnumber the middle
side, and the wrap from minimum to maximum is missing. -/
private theorem pathFails :
    let B : Finset (Fin 3) := univ
    let a : Fin 3 → ℕ := ![0, 1, 0]
    let b : Fin 3 → ℕ := ![1, 0, 1]
    NoncrossingOn path B Fin.val ∧ (path.induce (B : Set (Fin 3))).Connected ∧
    ProperOn path B a ∧ (∀ x ∈ B, ∀ y ∈ B, path.Adj x y → b x = a y) ∧
    ¬ path.Adj 0 2 ∧ ¬ (path.induce (B.erase 1 : Set (Fin 3))).Connected ∧
    (B.filter fun x => a x = a 0).card = 2 ∧ (B.filter fun x => a x ≠ a 0).card = 1 ∧
    ¬ ∃ p : Equiv.Perm (Fin 3), ∀ x, path.Adj x (p x) := by
  intro B a b
  have h : NoncrossingOn path B Fin.val := by
    refine ⟨Fin.val_injective.injOn, ?_⟩
    intro i j k l _ _ _ _ ij jk kl
    omega
  have connected : (path.induce (B : Set (Fin 3))).Connected :=
    hub (u := 1) (by decide) (by decide)
  have missing : ¬ path.Adj 0 2 := by decide
  refine ⟨h, connected, by unfold ProperOn; decide, by decide, missing, ?_,
    by decide, by decide, ?_⟩
  · intro middle
    have del : ∀ v ∈ B, (path.induce (B.erase v : Set (Fin 3))).Connected := by
      intro v _
      fin_cases v
      · exact hub (u := 1) (by decide) (by decide)
      · exact middle
      · exact hub (u := 1) (by decide) (by decide)
    exact missing (h.extremes_adj (Subset.refl B) (by decide) connected del
      (by decide) (by decide) (by decide) (by decide))
  · rintro ⟨p, edges⟩
    have forced : ∀ i j, path.Adj 0 i → path.Adj 2 j → i = j := by decide
    exact absurd (p.injective (forced _ _ (edges 0) (edges 2))) (by decide)

end EndBlockChecks
end Digon

end AutoMath.OuterplanarRecolouring
