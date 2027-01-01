import AutoMath.Ramsey310HighPairs

/-!
# Six high-codegree pairs in the regular leaf if the 53/50 covering fails

At a failed root outside `high G`, two degree-eight vertices share at
least four neighbours *inside the core*. Charge the root to that pair.
A pair of codegree h can receive at most 9 − h such charges in addition
to its two endpoints.
-/

open Finset SimpleGraph

namespace AutoMath.Ramsey310SixPairs

open Ramsey310SecondRoot Ramsey310FourRoots Ramsey310RegularExterior Ramsey310HighPairs
open Ramsey310FullRoot (V links mem_links)

section Core

variable {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]

/-- In the exceptional profile, the eight low vertices missing x all see
two of the other three members of X. Hence they are independent and
adjoining x contradicts the independence bound in H. -/
theorem no_double_cover (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (h4 : (eight H).card = 4) (hl : (low H).card = 16)
    (h2 : ∀ z ∈ low H, (eight H ∩ H.neighborFinset z).card = 2)
    (hsub : ∀ x ∈ eight H, H.neighborFinset x ⊆ low H) : False := by
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (eight H).card by omega)
  have hd : H.degree x = 8 := (mem_filter.mp hx).2
  let R := low H \ H.neighborFinset x
  have hr : R.card = 8 := by
    rw [card_sdiff_of_subset (hsub x hx), hl, card_neighborFinset_eq_degree, hd]
  have hxr : x ∉ R := by
    intro h
    have : H.degree x ≤ 6 := (mem_filter.mp (mem_sdiff.mp h).1).2
    omega
  have miss {z : W} (hz : z ∈ R) : ¬ H.Adj x z :=
    fun e => (mem_sdiff.mp hz).2 ((H.mem_neighborFinset _ _).mpr e)
  have sub {z : W} (hz : z ∈ R) : eight H ∩ H.neighborFinset z ⊆ (eight H).erase x := by
    intro a ha
    obtain ⟨ha', hza⟩ := mem_inter.mp ha
    refine mem_erase.mpr ⟨?_, ha'⟩
    rintro rfl
    exact miss hz ((H.mem_neighborFinset _ _).mp hza).symm
  refine hI (insert x R) ⟨?_, by rw [card_insert_of_notMem hxr, hr]⟩
  intro y hy z hz hyz
  rcases mem_insert.mp hy with rfl | hy <;> rcases mem_insert.mp hz with rfl | hz
  · exact H.irrefl
  · exact miss hz
  · exact fun e => miss hy e.symm
  · have hover : ¬ Disjoint (eight H ∩ H.neighborFinset y) (eight H ∩ H.neighborFinset z) := by
      intro h
      have hu := card_le_card (union_subset (sub hy) (sub hz))
      rw [card_union_of_disjoint h, h2 y (mem_sdiff.mp hy).1, h2 z (mem_sdiff.mp hz).1,
        card_erase_of_mem hx, h4] at hu
      omega
    obtain ⟨a, ha, hb⟩ := not_disjoint_iff.mp hover
    exact H.isIndepSet_neighborSet_of_triangleFree hT a
      ((H.mem_neighborFinset _ _).mp (mem_inter.mp ha).2).symm
      ((H.mem_neighborFinset _ _).mp (mem_inter.mp hb).2).symm hyz

/-- The local obstruction uses only the core, with minimum degree six.
No assumption about intersections outside H is needed. -/
theorem core_pair (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (h30 : Fintype.card W = 30) (hm : H.edgeFinset.card = 99) (h6 : ∀ x, 6 ≤ H.degree x)
    (h7 : ∀ x, H.degree x = 7 → 53 < (core H x).edgeFinset.card)
    (h8 : ∀ x, H.degree x = 8 → 50 < (core H x).edgeFinset.card) :
    ∃ x y, x ≠ y ∧ H.degree x = 8 ∧ H.degree y = 8 ∧
      4 ≤ (H.neighborFinset x ∩ H.neighborFinset y).card := by
  by_contra! hf
  have hc : ∀ x ∈ eight H, ∀ y ∈ eight H, x ≠ y →
      (H.neighborFinset x ∩ H.neighborFinset y).card ≤ 3 :=
    fun x hx y hy hne => Nat.le_of_lt_succ (hf x y hne (mem_filter.mp hx).2 (mem_filter.mp hy).2)
  obtain ⟨h4, hl, _, h2, hall⟩ :=
    Ramsey310CappedCover.exceptional H hT hI h30 hm h6 hc h7 h8
  exact no_double_cover H hT hI h4 hl h2 fun x hx => (hall x hx).1

end Core

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Each unordered pair of distinct vertices of codegree ≥ 4 occurs once. -/
def highPairs : Finset (V × V) :=
  univ.filter fun p => p.1 < p.2 ∧ 4 ≤ (common G p.1 p.2).card

/-- All simultaneous codegree-one partners, even those in `high G`. -/
def served (u w : V) : Finset V := partners G univ u ∩ partners G univ w

variable {G}

/-- A failed root outside the high-codegree endpoints has a high-codegree
pair among its degree-eight vertices, witnessed inside its own core. -/
theorem local_pair (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    {v : V} (hv : v ∉ high G) (hn : ¬ GoodRoot G v) :
    let H := core G v
    ∃ x y : exterior G v, x ≠ y ∧ H.degree x = 8 ∧ H.degree y = 8 ∧
      4 ≤ (H.neighborFinset x ∩ H.neighborFinset y).card := by
  obtain ⟨h7, h8⟩ := missed_ceilings hG hr hn
  refine core_pair (core G v) (core_triangleFree G hG.1 v) (core_indepSetFree G hG.2 v)
    ?_ (first_core_edges hG hr v) ?_ h7 h8
  · rw [card_exterior, Fintype.card_fin, hr v]
  · intro x
    have := cap hv ((mem_exterior G).mp x.property).1.symm
    have := degree_add_codegree hr v x
    omega

private theorem reverse_partner {u v : V} (h : v ∈ partners G univ u) :
    u ∈ partners G univ v := by
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [common, inter_comm]
  exact (mem_filter.mp h).2

/-- Through its unique common neighbour a with u, a root v uses one
place in the u-wing. Exchange at v excludes a from N(w), and exchange
at u permits at most one such v for each a. -/
theorem served_bound (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    {u w : V} (hne : u ≠ w) :
    (served G u w).card ≤ 9 - (common G u w).card := by
  have hsub : served G u w ⊆ (wing G u w).biUnion (links G (partners G univ u)) := by
    intro v hv
    obtain ⟨hu, hw⟩ := mem_inter.mp hv
    have hc : (common G u v).card = 1 := (mem_filter.mp hu).2
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (common G u v).card by omega)
    obtain ⟨hua, hva⟩ := mem_common.mp ha
    have hwa : ¬ G.Adj w a := by
      intro h
      apply hne
      exact card_le_one_iff.mp (one_per_neighbor hG hr hva univ)
        (mem_links.mpr ⟨hua.symm, reverse_partner hu⟩)
        (mem_links.mpr ⟨h.symm, reverse_partner hw⟩)
    exact mem_biUnion.mpr ⟨a, mem_wing.mpr ⟨hua, hwa⟩, mem_links.mpr ⟨hva.symm, hu⟩⟩
  calc
    _ ≤ ∑ a ∈ wing G u w, (links G (partners G univ u) a).card :=
      (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _a ∈ wing G u w, 1 :=
      sum_le_sum fun a ha => one_per_neighbor hG hr (mem_wing.mp ha).1 univ
    _ = _ := by
      rw [sum_const, smul_eq_mul, mul_one]
      have := wing_size hr u w
      omega

/-- Sort the pair before charging it, whichever endpoint comes first. -/
private theorem sort_pair {u w : V} (hne : u ≠ w) (hc : 4 ≤ (common G u w).card) :
    (u, w) ∈ highPairs G ∨ (w, u) ∈ highPairs G := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inl (mem_filter.mpr ⟨mem_univ _, h, hc⟩)
  · rw [common, inter_comm] at hc
    exact Or.inr (mem_filter.mpr ⟨mem_univ _, h, hc⟩)

/-- Allow both endpoints per pair, without assuming the pairs are disjoint. -/
theorem endpoint_bound (G : SimpleGraph V) [DecidableRel G.Adj] :
    (high G).card ≤ 2 * (highPairs G).card := by
  have hsub : high G ⊆ (highPairs G).biUnion fun p => {p.1, p.2} := by
    intro v hv
    obtain ⟨w, hne, hc⟩ := (mem_filter.mp hv).2
    rcases sort_pair hne hc with h | h
    · exact mem_biUnion.mpr ⟨(v, w), h, mem_insert_self _ _⟩
    · exact mem_biUnion.mpr ⟨(w, v), h, mem_insert_of_mem (mem_singleton_self _)⟩
  calc
    _ ≤ ∑ p ∈ highPairs G, ({p.1, p.2} : Finset V).card :=
      (card_le_card hsub).trans card_biUnion_le
    _ = ∑ _p ∈ highPairs G, 2 :=
      sum_congr rfl fun _ hp => card_pair_eq_two_iff.mpr (mem_filter.mp hp).2.1.ne
    _ = _ := by rw [sum_const, smul_eq_mul, Nat.mul_comm]

/-- Each remaining root is a simultaneous partner of an actual high pair. -/
theorem cover_outside (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) :
    univ \ high G ⊆ (highPairs G).biUnion fun p => served G p.1 p.2 := by
  intro v hv
  obtain ⟨x, y, hne, hx, hy, hxy⟩ := local_pair hG hr (mem_sdiff.mp hv).2 (hn v)
  have hc : 4 ≤ (common G x y).card := by
    rw [← card_map (Function.Embedding.subtype (· ∈ exterior G v))] at hxy
    apply hxy.trans
    apply card_le_card
    intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
    obtain ⟨hxb, hyb⟩ := mem_inter.mp hb
    exact mem_common.mpr ⟨((core G v).mem_neighborFinset _ _).mp hxb,
      ((core G v).mem_neighborFinset _ _).mp hyb⟩
  have hp (z : exterior G v) (hz : (core G v).degree z = 8) : v ∈ partners G univ z := by
    have := degree_add_codegree hr v z
    exact reverse_partner (mem_filter.mpr ⟨mem_univ _, by omega⟩)
  rcases sort_pair (fun h => hne (Subtype.ext h)) hc with h | h
  · exact mem_biUnion.mpr ⟨(x.val, y.val), h, mem_inter.mpr ⟨hp x hx, hp y hy⟩⟩
  · exact mem_biUnion.mpr ⟨(y.val, x.val), h, mem_inter.mpr ⟨hp y hy, hp x hx⟩⟩

/-- Beyond the distinct endpoints, each pair contributes at most five
roots, with one place lost per common neighbour beyond four. -/
theorem incidence_bound (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) :
    40 + ∑ p ∈ highPairs G, ((common G p.1 p.2).card - 4) ≤
      (high G).card + 5 * (highPairs G).card := by
  have htot := (card_le_card (cover_outside hG hr hn)).trans card_biUnion_le
  have hsum : ∑ p ∈ highPairs G, ((served G p.1 p.2).card + ((common G p.1 p.2).card - 4)) ≤
      ∑ _p ∈ highPairs G, 5 := by
    apply sum_le_sum
    intro p hp
    obtain ⟨hlt, hc⟩ := (mem_filter.mp hp).2
    have := served_bound hG hr hlt.ne
    have := wing_size hr p.1 p.2
    omega
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hsum
  have hpart := card_sdiff_add_card_eq_card (subset_univ (high G))
  rw [card_univ, Fintype.card_fin] at hpart
  omega

/-- Boundary controls for the unweighted count. Five pairs fall short by
five, while six have two places to spare before losses. -/
theorem count_controls : 7 * 5 + 5 = 40 ∧ 7 * 6 = 40 + 2 := by decide

/-- With exactly six pairs, repeated endpoints and codegree excess
together use at most two of the twelve endpoint places. -/
theorem six_slack (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (h6 : (highPairs G).card = 6) :
    10 + ∑ p ∈ highPairs G, ((common G p.1 p.2).card - 4) ≤ (high G).card ∧
      (high G).card ≤ 12 := by
  have := endpoint_bound G
  have := incidence_bound hG hr hn
  omega

/-- In the absence of a 53/50 root, at least six distinct unordered
pairs have at least four common neighbours. -/
theorem six_pairs (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) : 6 ≤ (highPairs G).card := by
  have := endpoint_bound G
  have := incidence_bound hG hr hn
  omega

end AutoMath.Ramsey310SixPairs
