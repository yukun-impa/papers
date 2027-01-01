import AutoMath.OuterplanarEarDegree

/-!
# Non-free leaves of a digon ear

An internal leaf needs a positive colour surplus somewhere to be
non-free in S. A wait must use a different group. Only in this case
do we need the stronger contact count that assumes two groups.
-/

namespace AutoMath.OuterplanarRecolouring.Digon

open Finset

variable {V K : Type} [DecidableEq V] [DecidableEq K] {G : SimpleGraph V}
  [DecidableRel G.Adj] {S : Finset V} {a b : V → K} {c v w : V} {r : V → ℕ}

section Contacts

variable (ear : Ear G S a b c) (ind : Independent G (markedVertices G S a b))
    (hs : 2 ≤ S.card) (ha : ProperOn G S a) (hb : ProperOn G S b) (h : StrongWait G S a b)
    (hv : v ∈ part G S a b c) (leaf : ((part G S a b c).filter (G.Adj v)).card = 1)
    (nf : (S.filter (G.Adj v)).card ≤ (otherColours G S a b v).card)

include ear ind hs ha hb h hv leaf nf

/-- Count every original contact, including each parallel mark. -/
theorem Ear.nonfree_leaf_positive :
    ∃ x, (J G S a b).Adj c x ∧ Disjoint (pair a b v) (pair a b x) ∧
      ∃ i ∈ part G S a b x, contacts G S a b c v x = {i} := by
  obtain ⟨degree, colours⟩ := ear.contact_totals ind hv
  rw [degree, leaf] at nf
  by_contra none
  have bound (x : V) (edge : (J G S a b).Adj c x) :
      (otherColours G (contacts G S a b c v x) a b v).card ≤ (contacts G S a b c v x).card :=
    le_of_not_gt fun pos =>
      none ⟨x, edge, ((contacts_group hv edge).positive_iff hs ha hb h).mp pos⟩
  exact (Nat.lt_add_of_pos_left (by decide : 0 < 1)).not_ge
    (nf.trans (colours.trans (sum_le_sum fun x hx => bound x (mem_filter.mp hx).2)))

/-- Even one external wait forces two groups, both touched by v.
The contact supplying the surplus cannot support either direction. -/
theorem Ear.nonfree_leaf_groups
    (wait : (waits a b v ((S \ part G S a b c).filter (G.Adj v))).Nonempty) :
    let N := (survivors G S a b).filter ((J G S a b).Adj c)
    N.card = 2 ∧ ∀ x ∈ N, ∃ i ∈ outsideGroup G S a b c x, G.Adj v i := by
  intro N
  obtain ⟨x, ex, dis, i, ix, single⟩ := ear.nonfree_leaf_positive ind hs ha hb h hv leaf nf
  obtain ⟨z, hz⟩ := wait
  obtain ⟨out, arc⟩ := mem_filter.mp hz
  obtain ⟨ext, vz⟩ := mem_filter.mp out
  obtain ⟨y, ey, hit⟩ := ear.external_contact ind hv ext vz
  have ne : x ≠ y := by
    rintro rfl
    rw [single, mem_singleton] at hit
    subst z
    rw [pair_eq (part_eq (mem_part.mp ix).2) (part_subset ix)] at dis
    rcases arc with e | e
    · exact disjoint_left.mp dis (mem_pair.mpr (.inr rfl)) (mem_pair.mpr (.inl e))
    · exact disjoint_left.mp dis (mem_pair.mpr (.inl rfl)) (mem_pair.mpr (.inr e.symm))
  have mem (j : V) (e : (J G S a b).Adj c j) : j ∈ N :=
    mem_filter.mpr ⟨(J_adj.mp e).2.2.1, e⟩
  have size : ({x, y} : Finset V).card = 2 := by simp [ne]
  have eq : {x, y} = N := eq_of_subset_of_card_le
    (insert_subset_iff.mpr ⟨mem x ex, singleton_subset_iff.mpr (mem y ey)⟩)
    (ear.upper.trans size.ge)
  rw [← eq]
  refine ⟨size, ?_⟩
  intro j hj
  rw [mem_insert, mem_singleton] at hj
  rcases hj with rfl | rfl
  · exact ⟨i, mem_filter.mp (show i ∈ contacts G S a b c v j by rw [single]; simp)⟩
  · exact ⟨z, mem_filter.mp hit⟩

/-- With one group there are no external waits. With two, the internal
edge consumes one unit of the bound on colours plus external waits. -/
theorem Ear.nonfree_leaf_waits (ord : NoncrossingOn G S r) :
    (waits a b v ((S \ part G S a b c).filter (G.Adj v))).card <
      ((survivors G S a b).filter ((J G S a b).Adj c)).card := by
  let E := (S \ part G S a b c).filter (G.Adj v)
  by_cases wait : (waits a b v E).Nonempty
  · have two := (ear.nonfree_leaf_groups ind hs ha hb h hv leaf nf wait).1
    have count := (ear.group_counts ord ind hv hs ha hb h).2 two.ge
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < ((part G S a b c).filter (G.Adj v)).card by omega)
    obtain ⟨inside, vi⟩ := mem_filter.mp hi
    have strict : E ⊂ S.filter (G.Adj v) := by
      refine ⟨filter_subset_filter _ sdiff_subset, fun sub => ?_⟩
      have out := sub (mem_filter.mpr ⟨part_subset inside, vi⟩)
      exact (mem_sdiff.mp (mem_filter.mp out).1).2 inside
    have lt := card_lt_card strict
    unfold E at lt
    omega
  · rw [not_nonempty_iff_eq_empty.mp wait, card_empty]
    exact ear.lower

end Contacts

/-! ### The missing orientation and the next wait -/

omit [DecidableEq V] in
private theorem leaf_swap (ha : ProperOn G S a) (hb : ProperOn G S b)
    (hv : v ∈ part G S a b c) (leaf : (part G S a b c).filter (G.Adj v) = {w}) :
    b v = a w ∧ a v = b w := by
  have ⟨hw, vw⟩ := mem_filter.mp (show w ∈ (part G S a b c).filter (G.Adj v) by rw [leaf]; simp)
  have swap := internal_mutual ha hb (part_subset hv) (part_subset hw) vw
    ((part_eq (mem_part.mp hv).2).symm.trans (part_eq (mem_part.mp hw).2))
  exact ⟨swap.2.2.2.1, swap.2.2.2.2.symm⟩

/-- An external edge cannot support both waits. Thus with at most one
waiting contact, in some orientation only the internal neighbour blocks v. -/
theorem leaf_only_of_few_waits (ha : ProperOn G S a) (hb : ProperOn G S b)
    (hv : v ∈ part G S a b c) (leaf : (part G S a b c).filter (G.Adj v) = {w})
    (few : (waits a b v ((S \ part G S a b c).filter (G.Adj v))).card ≤ 1) :
    Only G S a b v w ∨ Only G S b a v w := by
  obtain ⟨forward, reverse⟩ := leaf_swap ha hb hv leaf
  by_cases out : WaitTo G a b v (S \ part G S a b c)
  · right
    apply only_of_no_leaf_exit part_subset hv leaf reverse
    obtain ⟨x, hx, vx, p⟩ := out
    rintro ⟨y, hy, vy, q⟩
    have eq := card_le_one.mp few x (mem_filter.mpr ⟨mem_filter.mpr ⟨hx, vx⟩, .inl p⟩)
      y (mem_filter.mpr ⟨mem_filter.mpr ⟨hy, vy⟩, .inr q.symm⟩)
    subst y
    have e : (graph G S a b).Adj v x := ⟨part_subset hv, (mem_sdiff.mp hx).1, vx, p, q.symm⟩
    apply (mem_sdiff.mp hx).2
    rw [part_eq (mem_part.mp hv).2]
    exact mem_part.mpr ⟨e.2.1, e.reachable⟩
  · exact .inl (only_of_no_leaf_exit part_subset hv leaf forward out)

/-- If v is itself a leaf and the unique blocker of w, it needs
an external wait in the very orientation in which w waits for it.
Otherwise w,v,w is a chain. -/
theorem leaf_wait_of_only (ha : ProperOn G S a) (hb : ProperOn G S b)
    (nc : ¬ Chain G S a b) (nc' : ¬ Chain G S b a)
    (hv : v ∈ part G S a b c) (leaf : (part G S a b c).filter (G.Adj v) = {w})
    (only : Only G S a b w v ∨ Only G S b a w v) :
    (waits a b v ((S \ part G S a b c).filter (G.Adj v))).Nonempty := by
  obtain ⟨forward, reverse⟩ := leaf_swap ha hb hv leaf
  rcases only with f | g
  · have out : WaitTo G a b v (S \ part G S a b c) := by
      by_contra none
      exact nc ⟨w, v, w, f, only_of_no_leaf_exit part_subset hv leaf forward none⟩
    obtain ⟨x, hx, vx, e⟩ := out
    exact ⟨x, mem_filter.mpr ⟨mem_filter.mpr ⟨hx, vx⟩, .inl e⟩⟩
  · have inc : WaitTo G b a v (S \ part G S a b c) := by
      by_contra none
      exact nc' ⟨w, v, w, g, only_of_no_leaf_exit part_subset hv leaf reverse none⟩
    obtain ⟨x, hx, vx, e⟩ := inc
    exact ⟨x, mem_filter.mpr ⟨mem_filter.mpr ⟨hx, vx⟩, .inr e.symm⟩⟩

theorem Ear.nonfree_leaf_only (ear : Ear G S a b c)
    (ord : NoncrossingOn G S r) (ind : Independent G (markedVertices G S a b))
    (hs : 2 ≤ S.card) (ha : ProperOn G S a) (hb : ProperOn G S b) (h : StrongWait G S a b)
    (hv : v ∈ part G S a b c) (leaf : (part G S a b c).filter (G.Adj v) = {w})
    (nf : (S.filter (G.Adj v)).card ≤ (otherColours G S a b v).card) :
    Only G S a b v w ∨ Only G S b a v w :=
  leaf_only_of_few_waits ha hb hv leaf (Nat.le_of_lt_succ
    ((ear.nonfree_leaf_waits ind hs ha hb h hv (by rw [leaf, card_singleton]) nf ord).trans_le
      ear.upper))

section NoPayment

variable (ear : Ear G S a b c) (ord : NoncrossingOn G S r) (hs : 2 ≤ S.card)
    (ha : ProperOn G S a) (hb : ProperOn G S b) (h : StrongWait G S a b)
    (nc : ¬ Chain G S a b) (nc' : ¬ Chain G S b a)
    (nb : ¬ Boundary G S a b) (nr : ¬ Boundary G S b a)

include ear ord hs ha hb h nc nc' nb nr

/-- Transfer non-freeness in S, with no degree restriction on w. -/
theorem Ear.nonfree_leaf_neighbour (hv : v ∈ part G S a b c)
    (leaf : (part G S a b c).filter (G.Adj v) = {w})
    (nf : (S.filter (G.Adj v)).card ≤ (otherColours G S a b v).card) :
    (S.filter (G.Adj w)).card ≤ (otherColours G S a b w).card := by
  have ind := marked_independent hs ha hb h nc nc' nb nr
  rcases ear.nonfree_leaf_only ord ind hs ha hb h hv leaf nf with f | g
  · exact f.nonfree nb
  · have rev := g.nonfree nr
    dsimp only [otherColours] at rev ⊢
    rwa [union_comm, Finset.pair_comm] at rev

/-- Adjacent leaves cannot have a non-free end. Each end would meet
both groups, even when one of its contacts is through a mark. -/
theorem Ear.adjacent_leaves_free (hv : v ∈ part G S a b c)
    (leaf : (part G S a b c).filter (G.Adj v) = {w})
    (back : (part G S a b c).filter (G.Adj w) = {v}) :
    (otherColours G S a b v).card < (S.filter (G.Adj v)).card := by
  by_contra! nf
  have ind := marked_independent hs ha hb h nc nc' nb nr
  have ⟨hw, vw⟩ := mem_filter.mp (show w ∈ (part G S a b c).filter (G.Adj v) by rw [leaf]; simp)
  have nw := ear.nonfree_leaf_neighbour ord hs ha hb h nc nc' nb nr hv leaf nf
  have ov := ear.nonfree_leaf_only ord ind hs ha hb h hv leaf nf
  have ow := ear.nonfree_leaf_only ord ind hs ha hb h hw back nw
  obtain ⟨two, tv⟩ := ear.nonfree_leaf_groups ind hs ha hb h hv (by rw [leaf, card_singleton])
    nf (leaf_wait_of_only ha hb nc nc' hv leaf ow)
  obtain ⟨_, tw⟩ := ear.nonfree_leaf_groups ind hs ha hb h hw (by rw [back, card_singleton])
    nw (leaf_wait_of_only ha hb nc nc' hw back ov)
  obtain ⟨x, hx, y, hy, diff⟩ := one_lt_card.mp (lt_of_lt_of_eq (by decide : 1 < 2) two.symm)
  have rest := mem_erase.mpr ⟨vw.ne.symm, hw⟩
  exact ear.no_shared_groups ord ind hv (Subset.refl _)
    (RootedSide.leaf_noncut (part_connected ear.active) hv leaf)
    (mem_filter.mp hx).2 (mem_filter.mp hy).2 diff (tv x hx) (tv y hy)
    ⟨w, rest, tw x hx⟩ ⟨w, rest, tw y hy⟩

/-- Both vertices of a two-vertex ear part are free in the full active set. -/
theorem Ear.free_of_two (two : (part G S a b c).card = 2) :
    FreeOn G S a b (part G S a b c) := by
  intro v hv
  have cc := part_connected (G := G) (a := a) (b := b) ear.active
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < ((part G S a b c).erase v).card by
    rw [card_erase_of_mem hv, two]; decide)
  obtain ⟨ne, hw⟩ := mem_erase.mp hw
  exact ear.adjacent_leaves_free ord hs ha hb h nc nc' nb nr hv
    (leaf_of_two cc two hv hw ne.symm) (leaf_of_two cc two hw hv ne)

end NoPayment

/-! ### A chainless square with a payment -/

namespace LeafPairChecks

private abbrev square : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun i j => j = i + 1
local instance : DecidableRel square.Adj := fun _ _ => inferInstance

private abbrev first : Fin 4 → ℕ := ![0, 1, 2, 1]
private abbrev last : Fin 4 → ℕ := ![1, 2, 1, 0]
private abbrev C : Finset (Fin 4) := {0, 3}

private theorem chainless {p q : Fin 4 → ℕ}
    (check : ∀ i j k, square.Adj i j → q i = p j → square.Adj j k → q j = p k →
      (∃ l, square.Adj i l ∧ q i = p l ∧ l ≠ j) ∨
      (∃ l, square.Adj j l ∧ q j = p l ∧ l ≠ k)) :
    ¬ Chain square univ p q := by
  rintro ⟨i, j, k, f, g⟩
  rcases check i j k f.adj f.eq g.adj g.eq with ⟨l, e, h, ne⟩ | ⟨l, e, h, ne⟩
  · exact ne (f.unique l (mem_univ _) e h)
  · exact ne (g.unique l (mem_univ _) e h)

/-- The two ends have opposite missing directions. Each unique blocker
has its own external wait. Freeness at 0 allows a singleton payment. -/
private theorem orientations :
    part square univ first last 0 = C ∧
    ¬ Chain square univ first last ∧ ¬ Chain square univ last first ∧
    Only square univ last first 0 3 ∧ Only square univ first last 3 0 ∧
    waits first last 0 ((univ \ C).filter (square.Adj 0)) = {1} ∧
    waits first last 3 ((univ \ C).filter (square.Adj 3)) = {2} ∧
    Boundary square univ first last := by
  have ha : ProperOn square univ first := by unfold ProperOn; decide
  have hb : ProperOn square univ last := by unfold ProperOn; decide
  have nc : ¬ Chain square univ first last := chainless (by decide)
  have nr : ¬ Chain square univ last first := chainless (by decide)
  have e : (graph square univ first last).Adj 0 3 :=
    ⟨mem_univ _, mem_univ _, by decide, rfl, rfl⟩
  have pc : part square univ first last 0 = C := by
    have cover : ∀ i, pair first last 0 = pair first last i → i ∈ C := by decide
    exact Subset.antisymm (fun i hi =>
      cover i (pair_eq (part_eq (mem_part.mp hi).2) (mem_univ _)))
      (insert_subset_iff.mpr ⟨self_mem (mem_univ _),
        singleton_subset_iff.mpr (mem_part.mpr ⟨mem_univ _, e.reachable⟩)⟩)
  have h0 : 0 ∈ part square univ first last 0 := self_mem (mem_univ _)
  have h3 : 3 ∈ part square univ first last 0 := by rw [pc]; decide
  have l0 : (part square univ first last 0).filter (square.Adj 0) = {3} := by rw [pc]; decide
  have l3 : (part square univ first last 0).filter (square.Adj 3) = {0} := by rw [pc]; decide
  have f := (leaf_only_of_few_waits ha hb h0 l0 (by rw [pc]; decide)).resolve_left
    (fun t => (by decide : (1 : Fin 4) ≠ 3) (t.unique 1 (mem_univ _) (by decide) rfl))
  have g := (leaf_only_of_few_waits ha hb h3 l3 (by rw [pc]; decide)).resolve_right
    (fun t => (by decide : (2 : Fin 4) ≠ 0) (t.unique 2 (mem_univ _) (by decide) rfl))
  have left := leaf_wait_of_only ha hb nc nr h0 l0 (.inl g)
  have right := leaf_wait_of_only ha hb nc nr h3 l3 (.inr f)
  rw [pc] at left right
  refine ⟨pc, nc, nr, f, g, eq_of_subset_of_card_le (by decide) ?_,
    eq_of_subset_of_card_le (by decide) ?_, ?_⟩
  · rw [card_singleton]
    exact card_pos.mpr left
  · rw [card_singleton]
    exact card_pos.mpr right
  · exact Classical.byContradiction fun nb => (g.nonfree nb).not_gt (by decide)

end LeafPairChecks

end AutoMath.OuterplanarRecolouring.Digon
