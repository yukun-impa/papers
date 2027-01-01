import AutoMath.OuterplanarLeafPair
import AutoMath.OuterplanarLeafNeighbour

/-!
# The outerplanar list recolouring upper bound

If no chain or payable group exists in either direction, the suppressed
graph gives a nonsingleton ear failing `PartFree`, or one digon part
covering all active vertices. The leaf estimates rule out the former.
In the latter case the smaller initial colour class can be paid for by
the other class, even if the part has cut vertices.
-/

namespace AutoMath.OuterplanarRecolouring

open Finset

variable {V K : Type} [DecidableEq V] [DecidableEq K] {G : SimpleGraph V}
  [DecidableRel G.Adj] {S : Finset V} {a b : V → K} {c : V} {r : V → ℕ}

namespace Digon

/-- Degrees inside the part determine which estimate applies. All three
freeness conclusions count colours and neighbours in the full active set. -/
theorem Ear.partFree (ear : Ear G S a b c) (size : 2 ≤ (part G S a b c).card)
    (ord : NoncrossingOn G S r) (hs : 2 ≤ S.card)
    (ha : ProperOn G S a) (hb : ProperOn G S b) (h : StrongWait G S a b)
    (nc : ¬ Chain G S a b) (nc' : ¬ Chain G S b a)
    (nb : ¬ Boundary G S a b) (nr : ¬ Boundary G S b a) :
    PartFree G S (part G S a b c) a b := by
  rcases size.eq_or_lt with two | big
  · have free := ear.free_of_two ord hs ha hb h nc nc' nb nr two.symm
    exact ⟨fun v hv _ => free v hv, fun v hv _ => free v hv,
      fun _ _ _ v hv _ => free v hv⟩
  have nbr := ear.leafNbr_of_three ord hs ha hb h nc nc' nb nr big
  refine ⟨?_, ear.high ord hs ha hb h nc nc' nb nr, nbr⟩
  intro v hv del
  by_cases deg : 2 ≤ ((part G S a b c).filter (G.Adj v)).card
  · exact ear.noncut_free ord hs ha hb h nc nc' nb nr v hv deg del
  have cc := part_connected (G := G) (a := a) (b := b) ear.active
  have : Nontrivial (part G S a b c : Set V) :=
    Set.nontrivial_coe_sort.mpr (one_lt_card_iff_nontrivial.mp size)
  obtain ⟨w, e⟩ := cc.preconnected.exists_adj_of_nontrivial ⟨v, hv⟩
  have hit : w.val ∈ (part G S a b c).filter (G.Adj v) := mem_filter.mpr ⟨w.property, e⟩
  have leaf : (part G S a b c).filter (G.Adj v) = {w.val} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr hit) (by rw [card_singleton]; omega)).symm
  exact lt_of_not_ge fun nf =>
    (ear.nonfree_leaf_neighbour ord hs ha hb h nc nc' nb nr hv leaf nf).not_gt
      (nbr v hv (by rw [leaf, card_singleton]) w.val w.property e)

/-- In one digon part every vertex sees the same unordered colour pair.
Choose the smaller of the two initial colour classes. Every vertex of
the other class waits for it and has no blocker outside it. -/
theorem boundary_of_whole (whole : part G S a b c = S) (hs : 2 ≤ S.card)
    (ha : ProperOn G S a) (h : StrongWait G S a b) : Boundary G S a b := by
  have same (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S) : pair a b x = pair a b y :=
    pair_eq ((reroot whole.symm hx).symm.trans (reroot whole.symm hy)) hy
  have empty (w : V) (hw : w ∈ S) : otherColours G S a b w = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro d hd
    obtain ⟨⟨v, hv, _, dv⟩, off⟩ := mem_otherColours.mp hd
    exact off (by rw [same w hw v hv]; exact dv)
  let side (x : V) := S.filter fun w => a w = a x
  have pay (x y : V) (hx : x ∈ S) (ne : a x ≠ a y)
      (le : (side x).card ≤ (side y).card) : Boundary G S a b := by
    refine ⟨side x, side y, a x, ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩,
      union_subset (filter_subset _ _) (filter_subset _ _), ?_, le, ?_, ?_⟩
    · exact disjoint_left.mpr fun _ i j =>
        ne ((mem_filter.mp i).2.symm.trans (mem_filter.mp j).2)
    · intro w hw
      obtain ⟨ws, colour⟩ := mem_filter.mp hw
      obtain ⟨v, hv, e, _⟩ := h.outgoing hs ws
      refine ⟨colour, ?_⟩
      rw [empty w ws, card_empty]
      exact card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, e⟩⟩
    · intro u hu
      obtain ⟨us, colour⟩ := mem_filter.mp hu
      have seen : a x ∈ pair a b u := by
        rw [same u us x hx]
        exact mem_pair.mpr (.inl rfl)
      have target : a x = b u := (mem_pair.mp seen).resolve_left fun eq => ne (eq.trans colour)
      have inside (v : V) (hv : v ∈ S) (eq : b u = a v) : v ∈ side x :=
        mem_filter.mpr ⟨hv, (target.trans eq).symm⟩
      obtain ⟨w, hw, e, eq⟩ := h.outgoing hs us
      exact ⟨⟨w, inside w hw eq, e, eq⟩, fun v hv _ => inside v hv⟩
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨y, hy, e, _⟩ := h.outgoing hs hx
  have ne := ha x hx y hy e
  exact (le_total (side x).card (side y).card).elim (pay x y hx ne) (pay y x hy ne.symm)

end Digon

/-- The structural assertion on an arbitrary active set, in either orientation. -/
theorem NoncrossingOn.boundary (ord : NoncrossingOn G S r) (hs : 2 ≤ S.card)
    (ha : Digon.ProperOn G S a) (hb : Digon.ProperOn G S b) (h : StrongWait G S a b)
    (nc : ¬ Chain G S a b) (nc' : ¬ Chain G S b a) :
    Boundary G S a b ∨ Boundary G S b a := by
  by_contra none
  obtain ⟨nb, nr⟩ := not_or.mp none
  rcases Digon.whole_or_nonfree_ear ord hs ha hb h nc nc' nb nr with
    ⟨_, _, _, whole⟩ | ⟨_, ear, size, bad⟩
  · exact nb (Digon.boundary_of_whole whole hs ha h)
  · exact bad (ear.partFree size ord hs ha hb h nc nc' nb nr)

theorem outerplanarBoundary : OuterplanarBoundary := by
  intro n H inst circ k T p q
  obtain ⟨_, ord⟩ := circ.noncrossingOn T
  exact ord.boundary (a := p) (b := q)

theorem outerplanarGroups : OuterplanarGroups := groupsOfBoundary outerplanarBoundary

/-- With lists of size at least degree plus two, any two proper list
colourings are joined within n + μ moves for any matching size bound μ. -/
theorem outerplanarListBound : OuterplanarListBound := listBoundOfBoundary outerplanarBoundary

/-- Ordinary colours, with the matching bound and walk of the frozen problem. -/
theorem ordinaryUpper
    (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (hc : Circular H)
    (μ : ℕ) (hm : ∀ M : Fin n → Fin n, (Function.Involutive M ∧
      ∀ v, M v ≠ v → H.Adj v (M v)) → (univ.filter fun v => M v ≠ v).card ≤ 2 * μ)
    (k : ℕ) (hk : H.maxDegree + 2 ≤ k) (p q : Fin n → Fin k)
    (hp : ∀ u v, H.Adj u v → p u ≠ p v) (hq : ∀ u v, H.Adj u v → q u ≠ q v) :
    ∃ m, m ≤ n + μ ∧ ∃ f : Fin (m + 1) → Fin n → Fin k,
      f 0 = p ∧ f (Fin.last m) = q ∧ (∀ i u v, H.Adj u v → f i u ≠ f i v) ∧
      ∀ i : Fin m, ∃! v, f i.castSucc v ≠ f i.succ v :=
  ordinaryUpperOfGroups outerplanarGroups n H hc μ hm k hk p q hp hq

end AutoMath.OuterplanarRecolouring
