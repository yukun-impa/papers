import AutoMath.Ramsey310CappedCover
import AutoMath.Ramsey310Core99

/-!
# A two-root covering or at least eight endpoints of high-codegree pairs

In the regular leaf let B consist of vertices sharing at least four
neighbours with some other vertex. If a first root v outside B misses
both target ranges, at least two of its codegree-one partners lie in B.
The proof localizes the cap used in Ramsey310CappedCover to v, pairs
of its partners, and partners missing a single chosen neighbour of v.

Each root has at most nine codegree-one partners. Reversing the count
of these pairs across B gives 2(40 - |B|) ≤ 9|B| if every root fails.
-/

open Finset SimpleGraph

namespace AutoMath.Ramsey310HighPairs

open Ramsey310SecondRoot Ramsey310RegularExterior Ramsey310FourRoots
open Ramsey310FullRoot (V links mem_links swap_cards no_tri)

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The endpoints B of distinct pairs with at least four common neighbours. -/
def high : Finset V :=
  univ.filter fun v => ∃ w, v ≠ w ∧ 4 ≤ (common G v w).card

/-- Codegree-one partners of v in S. -/
def partners (S : Finset V) (v : V) : Finset V :=
  S.filter fun x => (common G v x).card = 1

/-- The two target ranges for a fixed first root v. -/
def GoodRoot (v : V) : Prop :=
  let H := core G v
  (∃ x : exterior G v, H.degree x = 7 ∧ (common G v x).card = 2 ∧
    IsExterior38 H x 22 ∧ 45 ≤ (core H x).edgeFinset.card ∧ (core H x).edgeFinset.card ≤ 53) ∨
  (∃ x : exterior G v, H.degree x = 8 ∧ (common G v x).card = 1 ∧
    IsExterior38 H x 21 ∧ 38 ≤ (core H x).edgeFinset.card ∧ (core H x).edgeFinset.card ≤ 50)

variable {G}

theorem cap {v w : V} (hv : v ∉ high G) (hne : v ≠ w) :
    (common G v w).card ≤ 3 := by
  by_contra! h
  exact hv (mem_filter.mpr ⟨mem_univ _, w, hne, h⟩)

/-! ## Counting partners through a single neighbour -/

/-- Partners sharing a neighbour a of v form an independent set and
can replace a in the independent nine N(v). Thus at most one exists. -/
theorem one_per_neighbor (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    {v a : V} (ha : G.Adj v a) (S : Finset V) :
    (links G (partners G S v) a).card ≤ 1 := by
  have adj {b : V} (hb : b ∈ links G (partners G S v) a) := (mem_links.mp hb).1
  refine (Ramsey310PrivateMates.exchange_bound hG hr (v := v) (T := {a})
    (fun _ hb _ hc => no_tri hG (adj hb) (adj hc))
    (fun _ hb hvb => no_tri hG ha hvb (adj hb))
    (singleton_subset_iff.mpr ((G.mem_neighborFinset _ _).mpr ha)) ?_).trans (by simp)
  intro b hb
  have hin : {a} ⊆ common G v b :=
    singleton_subset_iff.mpr (mem_common.mpr ⟨ha, (adj hb).symm⟩)
  have hc : (common G v b).card = 1 := (mem_filter.mp (mem_links.mp hb).2).2
  exact (eq_of_subset_of_card_le hin (by simp [hc])).symm.subset

theorem partner_bound (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (S : Finset V) (v : V) : (partners G S v).card ≤ 9 := by
  calc
    _ = ∑ _x ∈ partners G S v, 1 := by simp
    _ = ∑ x ∈ partners G S v, (links G (G.neighborFinset v) x).card := by
      apply sum_congr rfl
      intro x hx
      rw [links, inter_comm]
      exact (mem_filter.mp hx).2.symm
    _ = ∑ a ∈ G.neighborFinset v, (links G (partners G S v) a).card := swap_cards _ _
    _ ≤ ∑ _a ∈ G.neighborFinset v, 1 :=
      sum_le_sum fun a ha => one_per_neighbor hG hr ((G.mem_neighborFinset _ _).mp ha) S
    _ = 9 := by simp [hr v]

theorem swap_partners (S T : Finset V) :
    ∑ v ∈ S, (partners G T v).card = ∑ w ∈ T, (partners G S w).card := by
  simp only [partners, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  apply sum_congr rfl
  intro v _
  rw [common, inter_comm]
  rfl

/-! ## Localizing the cap -/

/-- Only partners missing a need a cap. For such x, the 24 cross
edges saturate all eight vertices of the v-wing, including a. -/
theorem row_hits (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    {v a : V} (ha : G.Adj v a) (x : exterior G v) (hx : (core G v).degree x = 8)
    (he : (core (core G v) x).edgeFinset.card = 51)
    (hlocal : ¬ G.Adj a x → x.val ∉ high G) :
    (((core G v).neighborFinset x).filter fun z : exterior G v => G.Adj a z).card =
      if G.Adj a x then 0 else 3 := by
  split
  · rename_i hax
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro z hz
    obtain ⟨hz', haz⟩ := mem_filter.mp hz
    exact no_tri hG hax haz (((core G v).mem_neighborFinset _ _).mp hz')
  · rename_i hax
    have hm (b : V) (hb : b ∈ wing G v x) :
        (((core G v).neighborFinset x).filter fun z : exterior G v => G.Adj b z).card ≤ 3 := by
      have hne : x.val ≠ b := by
        rintro rfl
        exact ((mem_exterior G).mp x.property).2 (mem_wing.mp hb).1
      rw [← card_map (Function.Embedding.subtype (· ∈ exterior G v))]
      apply le_trans _ (cap (hlocal hax) hne)
      apply card_le_card
      intro c h
      obtain ⟨z, hz, rfl⟩ := mem_map.mp h
      obtain ⟨hz', hbz⟩ := mem_filter.mp hz
      exact mem_common.mpr ⟨((core G v).mem_neighborFinset _ _).mp hz', hbz⟩
    have hs : ∑ b ∈ wing G v x,
        (((core G v).neighborFinset x).filter fun z : exterior G v => G.Adj b z).card =
          cross G v x := by
      rw [cross, card_filter, sum_product, ← core_neighbors]
      simp only [card_filter, sum_map, Function.Embedding.coe_subtype]
      rfl
    apply (sum_eq_sum_iff_of_le hm).mp _ a (mem_wing.mpr ⟨ha, fun h => hax h.symm⟩)
    rw [hs, sum_const, smul_eq_mul]
    have := degree_add_codegree hr v x
    have := wing_size hr v x
    have := exterior_edges hG hr v x
    omega

private theorem partner_of_eight (hr : G.IsRegularOfDegree 9) {v : V}
    {x : exterior G v} (hx : x ∈ eight (core G v)) {S : Finset V} (hs : x.val ∈ S) :
    x.val ∈ partners G S v := by
  have hd : (core G v).degree x = 8 := (mem_filter.mp hx).2
  have := degree_add_codegree hr v x
  exact mem_filter.mpr ⟨hs, by omega⟩

/-- With at most one partner in B, every distinct pair in X has an
endpoint outside B. The cap descends to the induced graph H. -/
private theorem pair_cap (hr : G.IsRegularOfDegree 9) {v : V}
    (hfew : (partners G (high G) v).card ≤ 1)
    (x : exterior G v) (hx : x ∈ eight (core G v))
    (y : exterior G v) (hy : y ∈ eight (core G v)) (hne : x ≠ y) :
    ((core G v).neighborFinset x ∩ (core G v).neighborFinset y).card ≤ 3 := by
  have hxy : x.val ≠ y.val := fun h => hne (Subtype.ext h)
  have hc : (common G x y).card ≤ 3 := by
    by_cases h : x.val ∈ high G
    · have hout : y.val ∉ high G := fun h' => hxy (card_le_one_iff.mp hfew
        (partner_of_eight hr hx h) (partner_of_eight hr hy h'))
      rw [common, inter_comm]
      exact cap hout hxy.symm
    · exact cap h hxy
  rw [← card_map (Function.Embedding.subtype (· ∈ exterior G v))]
  apply le_trans _ hc
  apply card_le_card
  intro a ha
  obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
  obtain ⟨hb₁, hb₂⟩ := mem_inter.mp hb
  exact mem_common.mpr ⟨((core G v).mem_neighborFinset _ _).mp hb₁,
    ((core G v).mem_neighborFinset _ _).mp hb₂⟩

/-- When X is nonempty, select a neighbour a of v meeting X. Give
priority to its sole member in B if present. -/
private theorem choose_row (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9) {v : V}
    (hfew : (partners G (high G) v).card ≤ 1) (hne : (eight (core G v)).Nonempty) :
    ∃ a, G.Adj v a ∧
      (∃ u ∈ eight (core G v), G.Adj a u.val) ∧
      ∀ x ∈ eight (core G v), ¬ G.Adj a x.val → x.val ∉ high G := by
  obtain ⟨u, hu, hpin⟩ : ∃ u ∈ eight (core G v),
      ∀ x ∈ eight (core G v), x.val ∈ high G → x.val = u.val := by
    by_cases h : ∃ u ∈ eight (core G v), u.val ∈ high G
    · obtain ⟨u, hu, hb⟩ := h
      exact ⟨u, hu, fun _ hx h' => card_le_one_iff.mp hfew
        (partner_of_eight hr hx h') (partner_of_eight hr hu hb)⟩
    · obtain ⟨u, hu⟩ := hne
      exact ⟨u, hu, fun x hx hb => (h ⟨x, hx, hb⟩).elim⟩
  obtain ⟨a, ha⟩ := card_pos.mp (codegree_pos hG hr v u)
  obtain ⟨hva, hua⟩ := mem_common.mp ha
  refine ⟨a, hva, ⟨u, hu, hua.symm⟩, ?_⟩
  intro x hx hax hb
  exact hax (by rw [hpin x hx hb]; exact hua.symm)

/-- At a root outside B, failure of the two upper bounds forces
at least two codegree-one partners in B. -/
theorem two_partners (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    {v : V} (hv : v ∉ high G)
    (h7 : ∀ x, (core G v).degree x = 7 → 53 < (core (core G v) x).edgeFinset.card)
    (h8 : ∀ x, (core G v).degree x = 8 → 50 < (core (core G v) x).edgeFinset.card) :
    2 ≤ (partners G (high G) v).card := by
  by_contra! hfew
  have h1 : (partners G (high G) v).card ≤ 1 := by omega
  let H := core G v
  have h30 : Fintype.card (exterior G v) = 30 := by
    rw [card_exterior, Fintype.card_fin, hr v]
  have h6 (x : exterior G v) : 6 ≤ H.degree x := by
    have := cap hv ((mem_exterior G).mp x.property).1.symm
    have hc : H.degree x + (common G v x).card = 9 := degree_add_codegree hr v x
    omega
  obtain ⟨h4, hl, _, h2, hall⟩ := Ramsey310CappedCover.exceptional H
    (core_triangleFree G hG.1 v) (core_indepSetFree G hG.2 v) h30
    (first_core_edges hG hr v) h6 (pair_cap hr h1) h7 h8
  obtain ⟨a, hva, ⟨u, hu, hau⟩, hlocal⟩ :=
    choose_row hG hr h1 (card_pos.mp (show 0 < (eight H).card by omega))
  let R := (low H).filter fun z : exterior G v => G.Adj a z
  let T := (eight H).filter fun z : exterior G v => G.Adj a z
  refine Ramsey310CappedCover.no_row H h4 hl h2 (fun x hx => (hall x hx).1) R T
    (filter_subset _ _) (filter_subset _ _) ⟨u, mem_filter.mpr ⟨hu, hau⟩⟩ ?_ ?_
  · -- T has at most one member by exchange, so its pair condition is vacuous.
    have ht (x : exterior G v) (hx : x ∈ T) :
        x.val ∈ links G (partners G univ v) a := by
      obtain ⟨hx', hax⟩ := mem_filter.mp hx
      exact mem_links.mpr ⟨hax, partner_of_eight hr hx' (mem_univ _)⟩
    intro x hx y hy hne
    exact (hne (Subtype.ext (card_le_one_iff.mp (one_per_neighbor hG hr hva univ)
      (ht x hx) (ht y hy)))).elim
  · intro x hx
    have h : H.neighborFinset x ∩ R = (H.neighborFinset x).filter fun z : exterior G v => G.Adj a z := by
      ext z
      simp only [R, mem_inter, mem_filter]
      exact ⟨fun e => ⟨e.1, e.2.2⟩, fun e => ⟨e.1, (hall x hx).1 e.1, e.2⟩⟩
    rw [h, row_hits hG hr hva x (mem_filter.mp hx).2 (hall x hx).2 (hlocal x hx)]
    simp [T, hx]

/-! ## The covering and the residual 51-edge layer -/

/-- The regular lower bounds make failure depend only on the ceilings. -/
theorem missed_ceilings (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    {v : V} (hn : ¬ GoodRoot G v) :
    let H := core G v
    (∀ x, H.degree x = 7 → 53 < (core H x).edgeFinset.card) ∧
    (∀ x, H.degree x = 8 → 50 < (core H x).edgeFinset.card) := by
  intro H
  have ht : H.CliqueFree 3 := core_triangleFree G hG.1 v
  have hi : H.IndepSetFree 9 := core_indepSetFree G hG.2 v
  have ext (x : exterior G v) {c : ℕ} (hc : (common G v x).card = c) :
      IsExterior38 H x (20 + c) :=
    ⟨by rw [← hc]; exact exterior_order hr v x, core_triangleFree H ht x, core_indepSetFree H hi x⟩
  have hc (x : exterior G v) : H.degree x + (common G v x).card = 9 := degree_add_codegree hr v x
  constructor
  · intro x hd
    by_contra! he
    have h2 : (common G v x).card = 2 := by have := hc x; omega
    refine hn (Or.inl ⟨x, hd, h2, ext x h2, ?_, he⟩)
    simpa only [h2] using Ramsey310PrivateMates.exterior_floor hG hr v x (by omega)
  · intro x hd
    by_contra! he
    have h1 : (common G v x).card = 1 := by have := hc x; omega
    exact hn (Or.inr ⟨x, hd, h1, ext x h1, Ramsey310ExactCover.exterior_floor hG hr v x h1, he⟩)

/-- A root missing both choices still admits an order-21 exterior with
exactly 51 edges, by the unrestricted 53/51 covering. -/
theorem residual_51 (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    {v : V} (hn : ¬ GoodRoot G v) :
    ∃ x : exterior G v, let H := core G v
      H.degree x = 8 ∧ (common G v x).card = 1 ∧
      IsExterior38 H x 21 ∧ (core H x).edgeFinset.card = 51 := by
  obtain ⟨h7, h8⟩ := missed_ceilings hG hr hn
  obtain ⟨x, ht, hi, hx⟩ := Ramsey310Core99.regular_covering hG hr v
  rcases hx with ⟨hd, _, _, _, he⟩ | ⟨hd, hc, ho, _, he⟩
  · exact ((h7 x hd).not_ge he).elim
  · exact ⟨x, hd, hc, ⟨ho, ht, hi⟩, le_antisymm he (h8 x hd)⟩

/-- Count ordered codegree-one pairs from outside B to B, then reverse
the pairs. Every vertex outside B contributes at least two and each
vertex in B receives at most nine. -/
theorem incidence_bound (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) :
    2 * (40 - (high G).card) ≤ 9 * (high G).card := by
  let S := univ \ high G
  have hs : S.card = 40 - (high G).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  calc
    _ = ∑ _v ∈ S, 2 := by rw [sum_const, smul_eq_mul, hs, Nat.mul_comm]
    _ ≤ ∑ v ∈ S, (partners G (high G) v).card := by
      apply sum_le_sum
      intro v hv
      obtain ⟨h7, h8⟩ := missed_ceilings hG hr (hn v)
      exact two_partners hG hr (mem_sdiff.mp hv).2 h7 h8
    _ = ∑ w ∈ high G, (partners G S w).card := swap_partners _ _
    _ ≤ ∑ _w ∈ high G, 9 := sum_le_sum fun w _ => partner_bound hG hr S w
    _ = 9 * (high G).card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]

/-- In the 9-regular leaf, some root pair gives an induced (3,8)-graph
of order 22 with 45–53 edges or order 21 with 38–50 edges, or at least
eight vertices belong to pairs of distinct vertices of codegree ≥ 4. -/
theorem regular_covering (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9) :
    (∃ v, GoodRoot G v) ∨ 8 ≤ (high G).card := by
  by_cases h : ∃ v, GoodRoot G v
  · exact Or.inl h
  · have := incidence_bound hG hr (not_exists.mp h)
    exact Or.inr (by omega)

end AutoMath.Ramsey310HighPairs
