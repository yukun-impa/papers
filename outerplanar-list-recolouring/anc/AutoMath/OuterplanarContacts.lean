import AutoMath.OuterplanarEar

/-!
# Contacts of an outside connected set with a block

Work only with the ranks on the active set. In particular, ranks of block
vertices need not be consecutive, and the two sets need not cover the graph.
-/

namespace AutoMath.OuterplanarRecolouring

open Finset

variable {V : Type*} {G : SimpleGraph V} {S A B O : Finset V} {r : V → ℕ}
  {a b c d v : V}

/-- Follow a path from a vertex satisfying `P` to one failing it. -/
private theorem edgeLeaving (hc : (G.induce (S : Set V)).Connected) (P : V → Prop)
    (ha : a ∈ S) (hb : b ∈ S) (pa : P a) (nb : ¬ P b) :
    ∃ x ∈ S, ∃ y ∈ S, G.Adj x y ∧ P x ∧ ¬ P y := by
  by_contra no
  have all (w : (S : Set V)) : P w.val := by
    have path := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (hc ⟨a, ha⟩ w)
    induction path with
    | refl => exact pa
    | @tail x y _ e ih =>
      by_contra ny
      exact no ⟨_, x.property, _, y.property, e, ih, ny⟩
  exact nb (all ⟨b, hb⟩)

/-- When B leaves the open interval between two members of A, it
must exit strictly on one side. Neither endpoint belongs to B. -/
private theorem NoncrossingOn.exit_interval (h : NoncrossingOn G S r)
    (sa : A ⊆ S) (sb : B ⊆ S) (dis : Disjoint A B)
    (conn : (G.induce (B : Set V)).Connected)
    (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ A) (hd : d ∈ B)
    (ab : r a < r b) (bc : r b < r c) (out : ¬ (r a < r d ∧ r d < r c)) :
    ∃ x ∈ B, ∃ y ∈ B, G.Adj x y ∧ r a < r x ∧ r x < r c ∧ (r y < r a ∨ r c < r y) := by
  obtain ⟨x, hx, y, hy, e, ⟨ax, xc⟩, ny⟩ :=
    edgeLeaving conn (fun u => r a < r u ∧ r u < r c) hb hd ⟨ab, bc⟩ out
  have ay := h.inj.ne (sa ha) (sb hy) (fun eq => disjoint_left.mp dis ha (eq.symm ▸ hy))
  have cy := h.inj.ne (sa hc) (sb hy) (fun eq => disjoint_left.mp dis hc (eq.symm ▸ hy))
  exact ⟨x, hx, y, hy, e, ax, xc, by omega⟩

/-- If the interval endpoints are joined by an edge, the exiting edge
would cross it. -/
private theorem NoncrossingOn.trapped (h : NoncrossingOn G S r)
    (sa : A ⊆ S) (sb : B ⊆ S) (dis : Disjoint A B)
    (conn : (G.induce (B : Set V)).Connected)
    (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ A) (hd : d ∈ B)
    (ab : r a < r b) (bc : r b < r c) (e : G.Adj a c) :
    r a < r d ∧ r d < r c := by
  by_contra out
  obtain ⟨x, hx, y, hy, xy, ax, xc, ya | cy⟩ :=
    h.exit_interval sa sb dis conn ha hb hc hd ab bc out
  · exact h.noncrossing (sb hy) (sa ha) (sb hx) (sa hc) ya ax xc xy.symm e
  · exact h.noncrossing (sa ha) (sb hx) (sa hc) (sb hy) ax xc cy e xy

/-- Two disjoint connected induced sets cannot have alternating vertices.
Follow B out of (a,c), then follow A out of the resulting edge interval. -/
theorem NoncrossingOn.no_alternation (h : NoncrossingOn G S r)
    (sa : A ⊆ S) (sb : B ⊆ S) (dis : Disjoint A B)
    (ca : (G.induce (A : Set V)).Connected) (cb : (G.induce (B : Set V)).Connected)
    (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ A) (hd : d ∈ B)
    (ab : r a < r b) (bc : r b < r c) (cd : r c < r d) : False := by
  obtain ⟨x, hx, y, hy, xy, ax, xc, ya | cy⟩ :=
    h.exit_interval sa sb dis cb ha hb hc hd ab bc (fun p => cd.asymm p.2)
  · exact xc.asymm (h.trapped sb sa dis.symm ca hy ha hx hc ya ax xy.symm).2
  · exact ax.asymm (h.trapped sb sa dis.symm ca hx hc hy ha xc cy xy).1

/-- Cut the circular order at any specified vertex. An offset above every
active rank puts the initial segment at the end, preserving all gaps in
each part. -/
def cutRank (S : Finset V) (r : V → ℕ) (v w : V) : ℕ :=
  if r w < r v then r w + (S.sup r + 1) else r w

theorem NoncrossingOn.cut_first (h : NoncrossingOn G S r) (hv : v ∈ S) :
    NoncrossingOn G S (cutRank S r v) ∧ ∀ w ∈ S, cutRank S r v v ≤ cutRank S r v w := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x hx y hy eq
    apply h.inj hx hy
    have := le_sup (f := r) (show x ∈ S from hx)
    have := le_sup (f := r) (show y ∈ S from hy)
    unfold cutRank at eq
    split_ifs at eq <;> omega
  · intro a b c d ha hb hc hd ab bc cd ac bd
    have cyclic :
        (r a < r b ∧ r b < r c ∧ r c < r d) ∨
        (r b < r c ∧ r c < r d ∧ r d < r a) ∨
        (r c < r d ∧ r d < r a ∧ r a < r b) ∨
        (r d < r a ∧ r a < r b ∧ r b < r c) := by
      have := le_sup (f := r) ha
      have := le_sup (f := r) hb
      have := le_sup (f := r) hc
      have := le_sup (f := r) hd
      unfold cutRank at ab bc cd
      split_ifs at ab bc cd <;> omega
    rcases cyclic with ⟨i, j, k⟩ | ⟨i, j, k⟩ | ⟨i, j, k⟩ | ⟨i, j, k⟩
    · exact h.noncrossing ha hb hc hd i j k ac bd
    · exact h.noncrossing hb hc hd ha i j k bd ac.symm
    · exact h.noncrossing hc hd ha hb i j k ac.symm bd.symm
    · exact h.noncrossing hd ha hb hc i j k bd.symm ac
  · intro w _
    have := le_sup (f := r) hv
    simp only [cutRank, lt_self_iff_false, ite_false]
    split <;> omega

theorem NoncrossingOn.exists_first (h : NoncrossingOn G S r) (hv : v ∈ S) :
    ∃ t : V → ℕ, NoncrossingOn G S t ∧ ∀ w ∈ S, t v ≤ t w :=
  ⟨_, h.cut_first hv⟩

variable [DecidableEq V]

/-- The extreme vertices of a block must be adjacent. If the last
neighbour of the minimum falls short, deleting it still leaves a path
from minimum to maximum. Its exit edge crosses the chosen edge. -/
theorem NoncrossingOn.extremes_adj (h : NoncrossingOn G S r)
    (sb : B ⊆ S) (size : 2 ≤ B.card) (cb : (G.induce (B : Set V)).Connected)
    (del : ∀ w ∈ B, (G.induce (B.erase w : Set V)).Connected)
    (ha : a ∈ B) (hb : b ∈ B) (first : ∀ w ∈ B, r a ≤ r w) (last : ∀ w ∈ B, r w ≤ r b) :
    G.Adj a b := by
  classical
  have : Nontrivial (B : Set V) := Set.nontrivial_coe_sort.mpr (one_lt_card_iff_nontrivial.mp size)
  obtain ⟨u, au⟩ := cb.preconnected.exists_adj_of_nontrivial ⟨a, ha⟩
  have ne : (B.filter (G.Adj a)).Nonempty := ⟨u, mem_filter.mpr ⟨u.property, au⟩⟩
  obtain ⟨w, hw, maxw⟩ := (B.filter (G.Adj a)).exists_max_image r ne
  obtain ⟨hw, aw⟩ := mem_filter.mp hw
  by_cases eq : w = b
  · exact eq ▸ aw
  have lt := lt_of_le_of_ne (first w hw) (h.inj.ne (sb ha) (sb hw) aw.ne)
  obtain ⟨x, hx, y, hy, xy, xw, wy⟩ :=
    edgeLeaving (del w hw) (fun z => r z < r w) (mem_erase.mpr ⟨aw.ne, ha⟩)
      (mem_erase.mpr ⟨Ne.symm eq, hb⟩) lt (not_lt.mpr (last w hw))
  have hx := mem_of_mem_erase hx
  obtain ⟨yw, hy⟩ := mem_erase.mp hy
  have wy' := lt_of_le_of_ne (le_of_not_gt wy) (h.inj.ne (sb hw) (sb hy) yw.symm)
  have ax : a ≠ x := by
    rintro rfl
    exact wy'.not_ge (maxw y (mem_filter.mpr ⟨hy, xy⟩))
  have ax' := lt_of_le_of_ne (first x hx) (h.inj.ne (sb ha) (sb hx) ax)
  exact (h.noncrossing (sb ha) (sb hx) (sb hw) (sb hy) ax' xw wy' aw xy).elim

private theorem connectedInsert (co : (G.induce (O : Set V)).Connected)
    (ha : a ∈ O) (e : G.Adj v a) :
    (G.induce (↑(insert v O) : Set V)).Connected := by
  have sub : (O : Set V) ≤ (↑(insert v O) : Set V) := coe_subset.mpr (subset_insert v O)
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨⟨a, sub ha⟩, ?_⟩
  rintro ⟨y, hy⟩
  rcases mem_insert.mp hy with rfl | hy
  · exact SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr e.symm)
  · exact (co ⟨a, ha⟩ ⟨y, hy⟩).map (G.induceHomOfLE sub).toHom

/-- A contact strictly between two block vertices, with an outside
vertex preceding both, forces a disconnection on deleting the contact. -/
theorem NoncrossingOn.interior_contact_disconnects {o : V} (h : NoncrossingOn G S r)
    (sb : B ⊆ S) (so : O ⊆ S) (dis : Disjoint B O) (co : (G.induce (O : Set V)).Connected)
    (ho : o ∈ O) (ha : a ∈ B) (hv : v ∈ B) (hb : b ∈ B)
    (oa : r o < r a) (av : r a < r v) (vb : r v < r b)
    (contact : ∃ y ∈ O, G.Adj v y) : ¬ (G.induce (B.erase v : Set V)).Connected := by
  intro del
  obtain ⟨y, hy, vy⟩ := contact
  have dj : Disjoint (insert v O) (B.erase v) := by
    refine disjoint_left.mpr ?_
    intro x hx hxb
    rcases mem_insert.mp hx with rfl | hx
    · exact notMem_erase _ _ hxb
    · exact disjoint_left.mp dis (mem_of_mem_erase hxb) hx
  exact h.no_alternation (insert_subset (sb hv) so) ((erase_subset v B).trans sb) dj
    (connectedInsert co hy vy) del (mem_insert_of_mem ho)
    (mem_erase.mpr ⟨ne_of_apply_ne r av.ne, ha⟩) (mem_insert_self v O)
    (mem_erase.mpr ⟨ne_of_apply_ne r vb.ne', hb⟩) oa av vb

/-- One edge of B contains every vertex of B adjacent to O. The edge
exists even when B has at most one contact. Connectedness of O includes
nonemptiness. -/
theorem NoncrossingOn.contacts_in_edge (h : NoncrossingOn G S r)
    (sb : B ⊆ S) (so : O ⊆ S) (dis : Disjoint B O)
    (size : 3 ≤ B.card) (cb : (G.induce (B : Set V)).Connected)
    (co : (G.induce (O : Set V)).Connected)
    (del : ∀ w ∈ B, (G.induce (B.erase w : Set V)).Connected) :
    ∃ a ∈ B, ∃ b ∈ B, G.Adj a b ∧ ∀ v ∈ B, (∃ y ∈ O, G.Adj v y) → v = a ∨ v = b := by
  obtain ⟨⟨o, ho⟩⟩ := co.nonempty
  obtain ⟨t, order, start⟩ := h.exists_first (so ho)
  have ne : B.Nonempty := card_pos.mp (by omega)
  obtain ⟨a, ha, first⟩ := B.exists_min_image t ne
  obtain ⟨b, hb, last⟩ := B.exists_max_image t ne
  refine ⟨a, ha, b, hb, order.extremes_adj sb (by omega) cb del ha hb first last, ?_⟩
  intro v hv touch
  by_contra! interior
  have oa := lt_of_le_of_ne (start a (sb ha))
    (order.inj.ne (so ho) (sb ha) (fun eq => disjoint_left.mp dis ha (eq ▸ ho)))
  have av := lt_of_le_of_ne (first v hv) (order.inj.ne (sb ha) (sb hv) interior.1.symm)
  have vb := lt_of_le_of_ne (last v hv) (order.inj.ne (sb hv) (sb hb) interior.2)
  exact order.interior_contact_disconnects sb so dis co ho ha hv hb oa av vb touch (del v hv)

/-- The same contact bound from the permutation in the list reduction. -/
theorem Circular.contacts_in_edge {n : ℕ} {H : SimpleGraph (Fin n)} (h : Circular H)
    {B O : Finset (Fin n)} (dis : Disjoint B O)
    (size : 3 ≤ B.card) (cb : (H.induce (B : Set (Fin n))).Connected)
    (co : (H.induce (O : Set (Fin n))).Connected)
    (del : ∀ w ∈ B, (H.induce (B.erase w : Set (Fin n))).Connected) :
    ∃ a ∈ B, ∃ b ∈ B, H.Adj a b ∧ ∀ v ∈ B, (∃ y ∈ O, H.Adj v y) → v = a ∨ v = b := by
  obtain ⟨_, order⟩ := h.noncrossingOn univ
  exact order.contacts_in_edge (subset_univ B) (subset_univ O) dis size cb co del

/-! ### Examples -/

omit [DecidableEq V] in
private theorem connectedOfHub (ha : a ∈ S) (cover : ∀ v ∈ S, v = a ∨ G.Adj a v) :
    (G.induce (S : Set V)).Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨⟨a, ha⟩, ?_⟩
  rintro ⟨v, hv⟩
  rcases cover v hv with rfl | e
  · exact .rfl
  · exact SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr e)

private abbrev square : SimpleGraph (Fin 7) :=
  SimpleGraph.fromRel fun x y => y.val = x.val + 1 ∨ (x = 0 ∧ y = 5) ∨ (x = 1 ∧ y = 4)

/-- The block is the four-cycle 0-1-4-5-0. The path 1-2-3-4 touches
the consecutive vertices 1 and 4. Vertex 6 is in neither set. -/
private theorem fourCycle :
    let B : Finset (Fin 7) := {0, 1, 4, 5}
    let O : Finset (Fin 7) := {2, 3}
    (∀ v ∈ B, (∃ y ∈ O, square.Adj v y) ↔ v = 1 ∨ v = 4) ∧
    ∃ a ∈ B, ∃ b ∈ B, square.Adj a b ∧ ({a, b} : Finset _) = {1, 4} := by
  intro B O
  have h : NoncrossingOn square univ (fun i => 2 * i.val) := by
    constructor
    · intro x _ y _ eq
      change 2 * x.val = 2 * y.val at eq
      omega
    · intro i j k l _ _ _ _ ij jk kl ik jl
      simp only [square, SimpleGraph.fromRel_adj] at ik jl
      omega
  have del : ∀ w ∈ B, (square.induce (B.erase w : Set (Fin 7))).Connected := by
    have hubs : ∀ w ∈ B, ∃ x ∈ B.erase w, ∀ y ∈ B.erase w, y = x ∨ square.Adj x y := by decide
    intro w hw
    obtain ⟨x, hx, cover⟩ := hubs w hw
    exact connectedOfHub hx cover
  have cb : (square.induce (B : Set (Fin 7))).Connected := by
    have zero : (0 : Fin 7) ∈ B := by decide
    rw [← insert_erase zero]
    exact connectedInsert (v := 0) (a := 1) (del 0 zero) (by decide) (by decide)
  have co : (square.induce (O : Set (Fin 7))).Connected :=
    connectedOfHub (a := 2) (by decide) (by decide)
  obtain ⟨a, ha, b, hb, e, cover⟩ :=
    h.contacts_in_edge (subset_univ B) (subset_univ O) (by decide) (by decide) cb co del
  refine ⟨by decide, a, ha, b, hb, e, ?_⟩
  have one := cover 1 (by decide) ⟨2, by decide, by decide⟩
  have four := cover 4 (by decide) ⟨3, by decide, by decide⟩
  symm
  apply eq_of_subset_of_card_le _ (card_le_two.trans (by decide))
  simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton]
  exact ⟨one, four⟩

/-- In both cases 1-2-3 is an induced path. Vertex 0 is a pendant
neighbour of 2 in the first case, adjacent to the ends too in the second. -/
private abbrev pathWithContact (extra : Bool) : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun i _ => i = 2 ∨ (extra = true ∧ i = 0)

/-- The pendant contact can be interior. Adding both end contacts
preserves the order but makes the adjacent pair conclusion false. -/
private theorem pathMiddle (extra : Bool) :
    let H := pathWithContact extra
    let B : Finset (Fin 4) := {1, 2, 3}
    let O : Finset (Fin 4) := {0}
    NoncrossingOn H univ Fin.val ∧ (H.induce (B : Set (Fin 4))).Connected ∧
    (H.induce (O : Set (Fin 4))).Connected ∧
    (∀ i, H.Adj 0 i ↔ i = 2 ∨ (extra = true ∧ i ≠ 0)) ∧ ¬ H.Adj 1 3 ∧
    ¬ (H.induce (B.erase 2 : Set (Fin 4))).Connected ∧
    (extra = true → ¬ ∃ a ∈ B, ∃ b ∈ B, H.Adj a b ∧
      ∀ v ∈ B, (∃ y ∈ O, H.Adj v y) → v = a ∨ v = b) := by
  intro H B O
  have nc : NoncrossingOn H univ Fin.val := by
    refine ⟨Fin.val_injective.injOn, ?_⟩
    intro i j k l _ _ _ _ ij jk kl ik jl
    simp only [H, pathWithContact, SimpleGraph.fromRel_adj] at ik jl
    omega
  have co : (H.induce (O : Set (Fin 4))).Connected :=
    connectedOfHub (a := 0) (by decide) (by cases extra <;> decide)
  refine ⟨nc, connectedOfHub (a := 2) (by decide) (by cases extra <;> decide), co,
    by cases extra <;> decide, by cases extra <;> decide, ?_, ?_⟩
  · exact nc.interior_contact_disconnects (o := 0) (a := 1) (b := 3) (subset_univ B)
      (subset_univ O) (by decide) co (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) ⟨0, by decide, by cases extra <;> decide⟩
  · rintro rfl
    decide

end AutoMath.OuterplanarRecolouring
