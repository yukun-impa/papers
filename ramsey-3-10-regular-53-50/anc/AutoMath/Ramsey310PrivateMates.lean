import AutoMath.Ramsey310RegularExterior

/-!
# Private mates in the regular two-root covering for R(3,10)

For nonadjacent roots v,x put A = N(v) ∖ N(x), B = N(x) ∖ N(v),
C = N(v) ∩ N(x). Write c = |C|, p = 9 - c, e(A,B) = p + t.
The degree-one vertices in B have distinct mates in A. At most t
vertices in A lack such a mate. Together with C they must cover the
joint exterior, giving 20 + c ≤ 7c + 7t.
-/

open Finset SimpleGraph

namespace AutoMath.Ramsey310PrivateMates

open Ramsey310SecondRoot Ramsey310RegularExterior
open Ramsey310FullRoot (V stable stable_bound no_tri links mem_links swap_cards)

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The vertices of B with exactly one neighbour in N(v). All such neighbours
lie in A by triangle freedom. -/
def leaves (v x : V) : Finset V :=
  (wing G x v).filter fun b => (common G v b).card = 1

/-- The vertices in A without a private mate in B. -/
def exceptional (v x : V) : Finset V :=
  wing G v x \ (leaves G v x).biUnion (common G v)

variable {G}

/-- Replace T in the independent nine N(v) by S. If every edge from S
to N(v) ends in T then the replacement cannot increase its size. -/
theorem exchange_bound (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    {v : V} {S T : Finset V} (hi : stable G S)
    (hout : ∀ b ∈ S, ¬ G.Adj v b) (ht : T ⊆ G.neighborFinset v)
    (hcover : ∀ b ∈ S, common G v b ⊆ T) : S.card ≤ T.card := by
  let Q := G.neighborFinset v \ T
  have hq {a : V} (ha : a ∈ Q) : G.Adj v a :=
    (G.mem_neighborFinset _ _).mp (mem_sdiff.mp ha).1
  have hd : Disjoint S Q := disjoint_left.mpr fun b hb h => hout b hb (hq h)
  have hmiss {b a : V} (hb : b ∈ S) (ha : a ∈ Q) (e : G.Adj b a) : False :=
    (mem_sdiff.mp ha).2 (hcover b hb (mem_common.mpr ⟨hq ha, e⟩))
  have hu : stable G (S ∪ Q) := by
    intro b hb a ha e
    rcases mem_union.mp hb with hb | hb <;> rcases mem_union.mp ha with ha | ha
    · exact hi b hb a ha e
    · exact hmiss hb ha e
    · exact hmiss ha hb e.symm
    · exact no_tri hG (hq hb) (hq ha) e
  have h := stable_bound hG hu
  rw [card_union_of_disjoint hd] at h
  have hc : Q.card + T.card = 9 := by
    rw [card_sdiff_add_card_eq_card ht, card_neighborFinset_eq_degree, hr v]
  omega

/-- Each b in B can only see A within N(v). -/
theorem mates_in_wing (hG : IsRamsey310 G) {v x b : V} (hb : b ∈ wing G x v) :
    common G v b ⊆ wing G v x := by
  intro a ha
  obtain ⟨hva, hba⟩ := mem_common.mp ha
  exact mem_wing.mpr ⟨hva, fun hxa => no_tri hG (mem_wing.mp hb).1 hxa hba⟩

/-- Every subfamily of leaves has exactly as many distinct mates as leaves. -/
theorem distinct_mates (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    {v x : V} {L : Finset V} (hl : L ⊆ leaves G v x) :
    (L.biUnion (common G v)).card = L.card := by
  have hb {b : V} (h : b ∈ L) := mem_wing.mp (mem_filter.mp (hl h)).1
  apply le_antisymm
  · refine card_biUnion_le.trans ?_
    have h := sum_congr (s₁ := L) rfl fun b h => (mem_filter.mp (hl h)).2
    rw [h]
    simp
  · apply exchange_bound hG hr (v := v)
    · exact fun _ h _ h' => no_tri hG (hb h).1 (hb h').1
    · exact fun _ h => (hb h).2
    · intro a ha
      obtain ⟨b, _, hab⟩ := mem_biUnion.mp ha
      exact (mem_inter.mp hab).1
    · exact fun b h _ ha => mem_biUnion.mpr ⟨b, h, ha⟩

/-- Every non-leaf costs at least one extra cross edge. At equality
each non-leaf has degree exactly two across the wings. -/
theorem exceptional_count (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (v : V) (x : exterior G v) :
    (exceptional G v x).card + (wing G v x).card ≤ cross G v x ∧
    ((exceptional G v x).card + (wing G v x).card = cross G v x →
      ∀ b ∈ wing G x v, (common G v b).card ≤ 2) := by
  have hm : (leaves G v x).biUnion (common G v) ⊆ wing G v x := by
    intro a ha
    obtain ⟨b, hb, hab⟩ := mem_biUnion.mp ha
    exact mates_in_wing hG (mem_filter.mp hb).1 hab
  have he := card_sdiff_add_card_eq_card hm
  rw [distinct_mates hG hr (Subset.refl (leaves G v x))] at he
  have hs : cross G v x = ∑ b ∈ wing G x v, (common G v b).card := by
    rw [cross_sum hG, ← core_neighbors v x, sum_map]
    rfl
  let cost (b : V) := (common G v b).card + if (common G v b).card = 1 then 1 else 0
  have htotal : (∑ b ∈ wing G x v, cost b) = cross G v x + (leaves G v x).card := by
    rw [hs, leaves, card_filter, ← sum_add_distrib]
  have hcost : ∀ b ∈ wing G x v, 2 ≤ cost b := by
    intro b hb
    obtain ⟨hxb, hvb⟩ := mem_wing.mp hb
    have hne : b ≠ v := fun e => ((mem_exterior G).mp x.property).2 (e ▸ hxb.symm)
    have hp : 0 < (common G v b).card :=
      codegree_pos hG hr v ⟨b, (mem_exterior G).mpr ⟨hne, hvb⟩⟩
    unfold cost
    split <;> omega
  have ha := wing_size hr v x
  have hb := wing_size hr x v
  rw [common, inter_comm, ← common] at hb
  unfold exceptional
  constructor
  · have hcount := sum_le_sum hcost
    rw [sum_const, smul_eq_mul, htotal] at hcount
    omega
  · intro heq b hbin
    by_contra! hbig
    have hlt : 2 < cost b := by unfold cost; omega
    have hcount := sum_lt_sum hcost ⟨b, hbin, hlt⟩
    rw [sum_const, smul_eq_mul, htotal] at hcount
    omega

/-- Keep the leaves missed by z. If every neighbour of z in N(v) had
a private mate, triangle freedom would put that mate among the kept
leaves. We could trade their mates for all the kept leaves and z. -/
theorem exterior_touches (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    {v x z : V} (hv : ¬ G.Adj v z) (hx : ¬ G.Adj x z) :
    1 ≤ (links G (common G v x ∪ exceptional G v x) z).card := by
  by_contra h
  let L := (leaves G v x).filter fun b => ¬ G.Adj z b
  have hl : L ⊆ leaves G v x := filter_subset _ _
  have hb {b : V} (h : b ∈ L) := mem_wing.mp (mem_filter.mp (hl h)).1
  have hi : stable G (insert z L) := by
    intro b h₁ a h₂ e
    rcases mem_insert.mp h₁ with rfl | h₁ <;> rcases mem_insert.mp h₂ with rfl | h₂
    · exact G.loopless.irrefl _ e
    · exact (mem_filter.mp h₂).2 e
    · exact (mem_filter.mp h₁).2 e.symm
    · exact no_tri hG (hb h₁).1 (hb h₂).1 e
  have hz : common G v z ⊆ L.biUnion (common G v) := by
    intro a ha
    obtain ⟨hva, hza⟩ := mem_common.mp ha
    have miss : a ∉ common G v x ∪ exceptional G v x :=
      fun hin => h (card_pos.mpr ⟨a, mem_links.mpr ⟨hza, hin⟩⟩)
    have haw : a ∈ wing G v x := mem_wing.mpr ⟨hva, fun hxa =>
      miss (mem_union_left _ (mem_common.mpr ⟨hva, hxa⟩))⟩
    have hm : a ∈ (leaves G v x).biUnion (common G v) := by
      by_contra hn
      exact miss (mem_union_right _ (mem_sdiff.mpr ⟨haw, hn⟩))
    obtain ⟨b, hbl, hab⟩ := mem_biUnion.mp hm
    exact mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨hbl, fun e =>
      no_tri hG e hza (mem_common.mp hab).2⟩, hab⟩
  have hcov : ∀ b ∈ insert z L, common G v b ⊆ L.biUnion (common G v) := by
    intro b hbin
    rcases mem_insert.mp hbin with rfl | hbl
    · exact hz
    · exact fun _ ha => mem_biUnion.mpr ⟨b, hbl, ha⟩
  have hout : ∀ b ∈ insert z L, ¬ G.Adj v b := by
    intro b hbin
    rcases mem_insert.mp hbin with rfl | hbl
    · exact hv
    · exact (hb hbl).2
  have ht : L.biUnion (common G v) ⊆ G.neighborFinset v := by
    intro a ha
    obtain ⟨b, _, hab⟩ := mem_biUnion.mp ha
    exact (mem_inter.mp hab).1
  have he := exchange_bound hG hr hi hout ht hcov
  have hn : z ∉ L := fun hz' => hx (hb hz').1
  rw [card_insert_of_notMem hn, distinct_mates hG hr hl] at he
  omega

/-- Each member of a cover in N(v) has two neighbours outside the joint
exterior. One is v and the other is x or a neighbour of x. -/
theorem cover_capacity (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (v : V) (x : exterior G v) {F : Finset V} (hf : F ⊆ G.neighborFinset v)
    (hit : ∀ z ∈ exterior G v, z ∈ exterior G x → 1 ≤ (links G F z).card) :
    20 + (common G v x).card ≤ 7 * F.card := by
  let D := (exterior (core G v) x).map (Function.Embedding.subtype (· ∈ exterior G v))
  have hd : D.card = 20 + (common G v x).card := by
    rw [← exterior_order hr, Fintype.card_coe]
    exact card_map _
  have outside (z : V) (hz : z ∈ D) :
      z ≠ v ∧ z ≠ x.val ∧ ¬ G.Adj v z ∧ ¬ G.Adj x z := by
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hz
    obtain ⟨hbv, hv⟩ := (mem_exterior G).mp b.property
    obtain ⟨hbx, hx⟩ := (mem_exterior (core G v)).mp hb
    exact ⟨hbv, fun e => hbx (Subtype.ext e), hv, hx⟩
  have cap (a : V) (ha : a ∈ F) : (links G D a).card ≤ 7 := by
    have hva := (G.mem_neighborFinset _ _).mp (hf ha)
    obtain ⟨hxv, hvx⟩ := (mem_exterior G).mp x.property
    have hsecond : ∃ y : V, y ≠ v ∧ G.Adj a y ∧ y ∉ D := by
      by_cases hxa : G.Adj x a
      · exact ⟨x, hxv, hxa.symm, fun h => (outside _ h).2.1 rfl⟩
      · have hne : a ≠ x.val := fun e => hvx (e ▸ hva)
        have hp := codegree_pos hG hr x ⟨a, (mem_exterior G).mpr ⟨hne, hxa⟩⟩
        obtain ⟨y, hy⟩ := card_pos.mp hp
        obtain ⟨hxy, hay⟩ := mem_common.mp hy
        exact ⟨y, fun e => hvx (e ▸ hxy.symm), hay, fun h => (outside _ h).2.2.2 hxy⟩
    obtain ⟨y, hy, hay, hout⟩ := hsecond
    have hs : {y, v} ⊆ G.neighborFinset a :=
      insert_subset ((G.mem_neighborFinset _ _).mpr hay)
        (singleton_subset_iff.mpr ((G.mem_neighborFinset _ _).mpr hva.symm))
    have ht : links G D a ⊆ G.neighborFinset a \ {y, v} := by
      intro z hz
      obtain ⟨haz, hzD⟩ := mem_inter.mp hz
      have hzy : z ≠ y := fun e => hout (e ▸ hzD)
      exact mem_sdiff.mpr ⟨haz, by simp [hzy, (outside z hzD).1]⟩
    refine (card_le_card ht).trans ?_
    rw [card_sdiff_of_subset hs, card_neighborFinset_eq_degree, hr a,
      card_pair_eq_two_iff.mpr hy]
  calc
    20 + (common G v x).card = ∑ _z ∈ D, 1 := by simp [hd]
    _ ≤ ∑ z ∈ D, (links G F z).card := by
      apply sum_le_sum
      intro z hz
      obtain ⟨hzv, hzx, hv, hx⟩ := outside z hz
      exact hit z ((mem_exterior G).mpr ⟨hzv, hv⟩) ((mem_exterior G).mpr ⟨hzx, hx⟩)
    _ = ∑ a ∈ F, (links G D a).card := swap_cards _ _
    _ ≤ ∑ _a ∈ F, 7 := sum_le_sum cap
    _ = _ := by rw [sum_const, smul_eq_mul, Nat.mul_comm]

/-- The singleton constraint counts only vertices of A without private mates. -/
theorem exceptional_capacity (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (v : V) (x : exterior G v) :
    20 + (common G v x).card ≤ 7 * (common G v x).card + 7 * (exceptional G v x).card := by
  have hs : common G v x ∪ exceptional G v x ⊆ G.neighborFinset v :=
    union_subset inter_subset_left (sdiff_subset.trans sdiff_subset)
  have h := cover_capacity hG hr v x hs fun _ hv hx =>
    exterior_touches hG hr ((mem_exterior G).mp hv).2 ((mem_exterior G).mp hx).2
  have := card_union_le (common G v x) (exceptional G v x)
  omega

/-- Uniform capacity bound for every second root. The hypothesis only
names the surplus t above p = |A|. -/
theorem cross_capacity (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (v : V) (x : exterior G v) {t : ℕ} (he : cross G v x = (wing G v x).card + t) :
    20 + (common G v x).card ≤ 7 * (common G v x).card + 7 * t := by
  have hb := (exceptional_count hG hr v x).1
  have h := exceptional_capacity hG hr v x
  omega

/-- One extra edge misses the requirement at c = 2 (22 > 21), but
passes this numerical test at c = 3 (23 ≤ 28). -/
theorem one_extra_threshold (c : ℕ) : 20 + c ≤ 7 * c + 7 * 1 ↔ 3 ≤ c := by omega

theorem two_extra (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (v : V) (x : exterior G v) (hc : (common G v x).card ≤ 2) :
    (wing G v x).card + 2 ≤ cross G v x := by
  have hb := (exceptional_count hG hr v x).1
  have h := exceptional_capacity hG hr v x
  omega

/-- The actual twice-induced graph has at least 37 edges at codegree
one and at least 45 at codegree two. -/
theorem exterior_floor (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (v : V) (x : exterior G v) (hc : (common G v x).card ≤ 2) :
    29 + 8 * (common G v x).card ≤ (core (core G v) x).edgeFinset.card := by
  have he := two_extra hG hr v x hc
  have hw := wing_size hr v x
  rw [exterior_edges hG hr]
  omega

/-- At either new floor the two exceptions exhaust the surplus. In
particular every b in B has at most two neighbours in A. -/
theorem at_floor (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (v : V) (x : exterior G v) (hc : (common G v x).card ≤ 2)
    (he : (core (core G v) x).edgeFinset.card = 29 + 8 * (common G v x).card) :
    (exceptional G v x).card = 2 ∧ ∀ b ∈ wing G x v, (common G v b).card ≤ 2 := by
  rw [exterior_edges hG hr] at he
  have hw := wing_size hr v x
  have h := exceptional_capacity hG hr v x
  obtain ⟨hb, ht⟩ := exceptional_count hG hr v x
  exact ⟨by omega, ht (by omega)⟩

/-- At codegree three, 52 edges correspond to one extra cross edge.
In that case exactly one vertex of A lacks a private mate. -/
theorem codegree_three (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (v : V) (x : exterior G v) (hc : (common G v x).card = 3) :
    ((core (core G v) x).edgeFinset.card = 52 ↔ cross G v x = (wing G v x).card + 1) ∧
    ((core (core G v) x).edgeFinset.card = 52 → (exceptional G v x).card = 1) := by
  have hw := wing_size hr v x
  have hb := (exceptional_count hG hr v x).1
  have h := exceptional_capacity hG hr v x
  rw [exterior_edges hG hr]
  omega

/-- Strengthen the regular second-root covering at any first root. -/
theorem regular_covering (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9) (v : V) :
    ∃ x : exterior G v,
      let H := core G v
      let J := core H x
      J.CliqueFree 3 ∧ J.IndepSetFree 8 ∧
        ((H.degree x = 8 ∧ (common G v x).card = 1 ∧
          Fintype.card (exterior H x) = 21 ∧ 37 ≤ J.edgeFinset.card ∧ J.edgeFinset.card ≤ 52) ∨
         (H.degree x = 7 ∧ (common G v x).card = 2 ∧
          Fintype.card (exterior H x) = 22 ∧ 45 ≤ J.edgeFinset.card ∧ J.edgeFinset.card ≤ 54) ∨
         (H.degree x = 6 ∧ (common G v x).card = 3 ∧
          Fintype.card (exterior H x) = 23 ∧ 52 ≤ J.edgeFinset.card ∧ J.edgeFinset.card ≤ 54)) := by
  obtain ⟨x, ht, hi, h⟩ := Ramsey310RegularExterior.regular_covering hG hr v
  refine ⟨x, ht, hi, ?_⟩
  rcases h with ⟨hd, hc, hn, _, hu⟩ | ⟨hd, hc, hn, _, hu⟩ | h
  · refine Or.inl ⟨hd, hc, hn, ?_, hu⟩
    simpa only [hc] using exterior_floor hG hr v x (by omega)
  · refine Or.inr (Or.inl ⟨hd, hc, hn, ?_, hu⟩)
    simpa only [hc] using exterior_floor hG hr v x (by omega)
  · exact Or.inr (Or.inr h)

end AutoMath.Ramsey310PrivateMates
