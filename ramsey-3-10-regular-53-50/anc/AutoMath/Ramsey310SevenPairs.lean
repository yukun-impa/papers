import AutoMath.Ramsey310SixPairs

/-!
# Seven high-codegree pairs if the regular 53/50 covering fails

Count the neighbours of the common set of a high pair in the joint exterior.
A simultaneous codegree-one partner misses the common set. Any overlap
of two rows costs a common neighbour beyond the two roots already shared.
-/

open Finset SimpleGraph

namespace AutoMath.Ramsey310SevenPairs

open Ramsey310SecondRoot Ramsey310RegularExterior Ramsey310HighPairs Ramsey310SixPairs
open Ramsey310FullRoot (V links mem_links swap_cards no_tri)

variable {G : SimpleGraph V} [DecidableRel G.Adj] {u w : V}

theorem partner_exterior (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    {z : V} (hz : z ∈ partners G univ u) : z ∈ exterior G u := by
  have hc : (common G u z).card = 1 := (mem_filter.mp hz).2
  refine (mem_exterior G).mpr ⟨?_, ?_⟩
  · rintro rfl
    simp [common, hr z] at hc
  · obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (common G u z).card by omega)
    exact fun e => no_tri hG e (mem_common.mp ha).1 (mem_common.mp ha).2

/-- Each simultaneous partner lies outside both closed neighbourhoods.
An edge to a common neighbour would give it two partners through that neighbour. -/
theorem served_location (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hne : u ≠ w) {z : V} (hz : z ∈ served G u w) :
    z ∈ exterior G u ∩ exterior G w ∧ links G (common G u w) z = ∅ := by
  obtain ⟨hu, hw⟩ := mem_inter.mp hz
  refine ⟨mem_inter.mpr ⟨partner_exterior hG hr hu, partner_exterior hG hr hw⟩,
    eq_empty_iff_forall_notMem.mpr ?_⟩
  intro a ha
  obtain ⟨hza, hc⟩ := mem_links.mp ha
  have rev {x : V} (hx : z ∈ partners G univ x) : x ∈ partners G univ z := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [common, inter_comm]
    exact (mem_filter.mp hx).2
  exact hne (card_le_one_iff.mp (one_per_neighbor hG hr hza univ)
    (mem_links.mpr ⟨(mem_common.mp hc).1.symm, rev hu⟩)
    (mem_links.mpr ⟨(mem_common.mp hc).2.symm, rev hw⟩))

private theorem joint_order (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hne : u ≠ w) (hc : 4 ≤ (common G u w).card) :
    (exterior G u ∩ exterior G w).card = 20 + (common G u w).card := by
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (common G u w).card by omega)
  let x : exterior G u := ⟨w, (mem_exterior G).mpr ⟨hne.symm,
    fun e => no_tri hG e (mem_common.mp ha).1 (mem_common.mp ha).2⟩⟩
  have hj : exterior G u ∩ exterior G w = Ramsey310ExactCover.joint G u x := by
    refine Subset.antisymm ?_ (fun _ hz => mem_inter.mpr (Ramsey310ExactCover.outside (x := x) hz))
    intro z hz
    obtain ⟨hzu, hzw⟩ := mem_inter.mp hz
    obtain ⟨hne', hn⟩ := (mem_exterior G).mp hzw
    exact mem_map.mpr ⟨⟨z, hzu⟩, (mem_exterior (core G u)).mpr
      ⟨fun e => hne' (congrArg Subtype.val e), hn⟩, rfl⟩
  rw [hj, Ramsey310ExactCover.joint, card_map, ← Fintype.card_coe]
  exact exterior_order hr u x

private theorem roots_subset (a : V) (ha : a ∈ common G u w) :
    {u, w} ⊆ G.neighborFinset a :=
  insert_subset ((G.mem_neighborFinset _ _).mpr (mem_common.mp ha).1.symm)
    (singleton_subset_iff.mpr ((G.mem_neighborFinset _ _).mpr (mem_common.mp ha).2.symm))

/-- Triangle freedom puts every neighbour other than the two roots in J. -/
theorem seven_neighbors (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hne : u ≠ w) {a : V} (ha : a ∈ common G u w) :
    (links G (exterior G u ∩ exterior G w) a).card = 7 := by
  have he : links G (exterior G u ∩ exterior G w) a = G.neighborFinset a \ {u, w} := by
    ext z
    simp only [mem_links, mem_inter, mem_exterior, mem_sdiff, mem_neighborFinset,
      mem_insert, mem_singleton, not_or]
    obtain ⟨hu, hw⟩ := mem_common.mp ha
    exact ⟨fun h => ⟨h.1, h.2.1.1, h.2.2.1⟩, fun h => ⟨h.1,
      ⟨h.2.1, fun e => no_tri hG hu e h.1⟩, h.2.2, fun e => no_tri hG hw e h.1⟩⟩
  rw [he, card_sdiff_of_subset (roots_subset a ha), card_neighborFinset_eq_degree, hr a,
    card_pair_eq_two_iff.mpr hne]

/-! ## Pairs inside the common set -/

def pairs (C : Finset V) : Finset (V × V) := (C ×ˢ C).filter fun q => q.1 < q.2

def excess (G : SimpleGraph V) [DecidableRel G.Adj] (p : V × V) : ℕ :=
  (common G p.1 p.2).card - 4

private theorem pair_count (C : Finset V) : (pairs C).card = C.card.choose 2 :=
  card_product_filter_lt

/-- Count two hits at the same exterior vertex by their sorted pair of rows. -/
theorem duplicates (G : SimpleGraph V) [DecidableRel G.Adj] (J C : Finset V) :
    ∑ z ∈ J, (links G C z).card.choose 2 =
      ∑ q ∈ pairs C, (J ∩ common G q.1 q.2).card := by
  have he (z : V) : pairs (links G C z) =
      (pairs C).filter fun q => z ∈ common G q.1 q.2 := by
    ext q
    simp only [pairs, mem_filter, mem_product, mem_links, mem_common,
      G.adj_comm z q.1, G.adj_comm z q.2]
    tauto
  simp_rw [← pair_count, he, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [← card_filter]
  congr 1

/-- Both roots have already been counted in the codegree of the two
rows. Only a high pair can contribute more than one duplicate. -/
private theorem deduct_roots (hne : u ≠ w) {q : V × V}
    (hq : q ∈ pairs (common G u w)) :
    ((exterior G u ∩ exterior G w) ∩ common G q.1 q.2).card ≤
      1 + if q ∈ highPairs G then 1 + excess G q else 0 := by
  obtain ⟨hab, hlt⟩ := mem_filter.mp hq
  obtain ⟨ha, hb⟩ := mem_product.mp hab
  have hs : {u, w} ⊆ common G q.1 q.2 :=
    subset_inter (roots_subset _ ha) (roots_subset _ hb)
  have hd : (exterior G u ∩ exterior G w) ∩ common G q.1 q.2 ⊆
      common G q.1 q.2 \ {u, w} := by
    intro z hz
    obtain ⟨hj, hc⟩ := mem_inter.mp hz
    obtain ⟨hu, hw⟩ := mem_inter.mp hj
    exact mem_sdiff.mpr ⟨hc, by
      simp [(mem_exterior G).mp hu |>.1, (mem_exterior G).mp hw |>.1]⟩
  refine (card_le_card hd).trans ?_
  rw [card_sdiff_of_subset hs, card_pair_eq_two_iff.mpr hne, excess]
  split
  · omega
  · rename_i h
    have hlow : ¬ 4 ≤ (common G q.1 q.2).card :=
      fun hc => h (mem_filter.mpr ⟨mem_univ _, hlt, hc⟩)
    omega

def internal (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) :=
  pairs C ∩ highPairs G

private theorem duplicate_bound (hne : u ≠ w) (hp : (u, w) ∈ highPairs G) :
    (∑ z ∈ exterior G u ∩ exterior G w, (links G (common G u w) z).card.choose 2) +
      excess G (u, w) ≤ (common G u w).card.choose 2 +
      (internal G (common G u w)).card + ∑ q ∈ highPairs G, excess G q := by
  let C := common G u w
  have hsub : internal G C ⊆ (highPairs G).erase (u, w) := by
    intro q hq
    obtain ⟨h, h'⟩ := mem_inter.mp hq
    refine mem_erase.mpr ⟨?_, h'⟩
    rintro rfl
    exact G.irrefl (mem_common.mp (mem_product.mp (mem_filter.mp h).1).1).1
  have hsum := sum_le_sum (s := pairs C) fun _ hq => deduct_roots hne hq
  have he : (pairs C).filter (· ∈ highPairs G) = internal G C := by
    ext
    simp [internal]
  rw [sum_add_distrib, ← sum_filter, he, sum_add_distrib, sum_const, sum_const,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, pair_count] at hsum
  have hE := sum_le_sum_of_subset (f := excess G) hsub
  rw [duplicates, ← add_sum_erase _ (excess G) hp]
  unfold C at *
  omega

private theorem hits_le (m : ℕ) : m ≤ 1 + m.choose 2 := by
  cases m with
  | zero => omega
  | succ n =>
    rw [Nat.choose_succ_succ n 1, Nat.choose_one_right]
    omega

/-- For h = |C| and E the total excess, the bound in additive form is
|served| + 6h + (h - 4) ≤ 20 + choose(h,2) + |internal| + E. -/
theorem served_common_bound {p : V × V} (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hp : p ∈ highPairs G) :
    let C := common G p.1 p.2
    (served G p.1 p.2).card + 6 * C.card + excess G p ≤
      20 + C.card.choose 2 + (internal G C).card + ∑ q ∈ highPairs G, excess G q := by
  obtain ⟨u, w⟩ := p
  intro C
  let J := exterior G u ∩ exterior G w
  have hne : u ≠ w := (mem_filter.mp hp).2.1.ne
  have hj : J.card = 20 + C.card := joint_order hG hr hne (mem_filter.mp hp).2.2
  have hs : J.filter (· ∈ served G u w) = served G u w := by
    ext z
    exact mem_filter.trans ⟨And.right, fun h => ⟨(served_location hG hr hne h).1, h⟩⟩
  have ht : ∑ z ∈ J, ((if z ∈ served G u w then 1 else 0) + (links G C z).card) ≤
      ∑ z ∈ J, (1 + (links G C z).card.choose 2) := by
    apply sum_le_sum
    intro z _
    split
    · rename_i hz
      rw [show links G C z = ∅ from (served_location hG hr hne hz).2, card_empty]
      omega
    · rw [zero_add]
      exact hits_le _
  have hi : ∑ a ∈ C, (links G J a).card = ∑ _a ∈ C, 7 :=
    sum_congr rfl fun _ ha => seven_neighbors hG hr hne ha
  rw [sum_add_distrib, ← card_filter, hs, swap_cards, hi, sum_const, smul_eq_mul,
    sum_add_distrib, sum_const, smul_eq_mul, mul_one, hj] at ht
  have hd := duplicate_bound hne hp
  dsimp only [J, C] at ht ⊢
  omega

/-! ## Endpoint places -/

private def ends (p : V × V) : Finset V := {p.1, p.2}

private theorem endpoints (G : SimpleGraph V) [DecidableRel G.Adj] :
    (highPairs G).biUnion ends = high G := by
  ext z
  constructor
  · intro hz
    obtain ⟨p, hp, hz⟩ := mem_biUnion.mp hz
    obtain ⟨hlt, hc⟩ := (mem_filter.mp hp).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases mem_insert.mp hz with rfl | hz
    · exact ⟨p.2, hlt.ne, hc⟩
    · rw [mem_singleton.mp hz]
      rw [common, inter_comm] at hc
      exact ⟨p.1, hlt.ne.symm, hc⟩
  · intro hz
    obtain ⟨x, hne, hc⟩ := (mem_filter.mp hz).2
    rcases lt_or_gt_of_ne hne with h | h
    · exact mem_biUnion.mpr ⟨(z, x), mem_filter.mpr ⟨mem_univ _, h, hc⟩, mem_insert_self _ _⟩
    · rw [common, inter_comm] at hc
      exact mem_biUnion.mpr ⟨(x, z), mem_filter.mpr ⟨mem_univ _, h, hc⟩,
        mem_insert_of_mem (mem_singleton_self _)⟩

private theorem places {P : Finset (V × V)} (hP : P ⊆ highPairs G) :
    ∑ p ∈ P, (ends p).card = 2 * P.card := by
  calc
    _ = ∑ _p ∈ P, 2 := sum_congr rfl fun _ hp =>
      card_pair_eq_two_iff.mpr (mem_filter.mp (hP hp)).2.1.ne
    _ = _ := by rw [sum_const, smul_eq_mul, Nat.mul_comm]

private def repeated (G : SimpleGraph V) [DecidableRel G.Adj] (p : V × V) : Prop :=
  ∃ q ∈ highPairs G, q ≠ p ∧ ∃ z ∈ ends p, z ∈ ends q

private theorem choose_repeated (hlt : (high G).card < 2 * (highPairs G).card) :
    ∃ p ∈ highPairs G, repeated G p := by
  by_contra! hn
  have hd : (↑(highPairs G) : Set (V × V)).PairwiseDisjoint ends := by
    intro p hp q hq hne
    exact Finset.disjoint_left.mpr fun z hz hz' => hn p hp ⟨q, hq, hne.symm, z, hz, hz'⟩
  rw [← endpoints G, card_biUnion hd, places (G := G) (Subset.refl _)] at hlt
  exact (lt_irrefl _ hlt)

/-- The internal pairs use two places each. With a repeated endpoint
of p, two of the remaining places coincide outside its common set. -/
private theorem internal_places {p : V × V} (hp : p ∈ highPairs G) :
    let C := common G p.1 p.2
    let L := (high G).card + 2 * (internal G C).card
    let R := C.card + 2 * (highPairs G).card
    L ≤ R ∧ (repeated G p → L < R) := by
  intro C L R
  let Q := highPairs G \ internal G C
  have hsub : internal G C ⊆ highPairs G := inter_subset_right
  have hQ : Q.card + (internal G C).card = (highPairs G).card :=
    card_sdiff_add_card_eq_card hsub
  have hin {q : V × V} (hq : q ∈ internal G C) : ends q ⊆ C := by
    obtain ⟨ha, hb⟩ := mem_product.mp (mem_filter.mp (mem_inter.mp hq).1).1
    exact insert_subset ha (singleton_subset_iff.mpr hb)
  have hout : Disjoint (ends p) C := by
    apply Finset.disjoint_left.mpr
    intro z hz hc
    obtain ⟨ha, hb⟩ := mem_common.mp hc
    rcases mem_insert.mp hz with h | h
    · exact ha.ne h.symm
    · exact hb.ne (mem_singleton.mp h).symm
  have hpQ : p ∈ Q := mem_sdiff.mpr ⟨hp, fun h =>
    Finset.disjoint_left.mp hout (mem_insert_self _ _) (hin h (mem_insert_self _ _))⟩
  let Y := (Q.erase p).biUnion ends
  have hcover : high G ⊆ C ∪ (ends p ∪ Y) := by
    rw [← endpoints G]
    intro z hz
    obtain ⟨q, hq, h⟩ := mem_biUnion.mp hz
    by_cases hi : q ∈ internal G C
    · exact mem_union_left _ (hin hi h)
    by_cases he : q = p
    · exact mem_union_right _ (mem_union_left _ (he ▸ h))
    exact mem_union_right _ (mem_union_right _ (mem_biUnion.mpr
      ⟨q, mem_erase.mpr ⟨he, mem_sdiff.mpr ⟨hq, hi⟩⟩, h⟩))
  have hY : Y.card ≤ 2 * (Q.erase p).card :=
    card_biUnion_le.trans_eq (places (G := G) (erase_subset _ _ |>.trans sdiff_subset))
  have he : (ends p).card = 2 := card_pair_eq_two_iff.mpr (mem_filter.mp hp).2.1.ne
  have hc := (card_le_card hcover).trans (card_union_le _ _)
  have hu := card_union_add_card_inter (ends p) Y
  have hbudget : L + (ends p ∩ Y).card ≤ R := by
    rw [card_erase_of_mem hpQ] at hY
    have : 0 < Q.card := card_pos.mpr ⟨p, hpQ⟩
    unfold L R
    omega
  refine ⟨by omega, ?_⟩
  rintro ⟨q, hq, hne, z, hz, hz'⟩
  have hqQ : q ∈ Q := mem_sdiff.mpr ⟨hq, fun h => Finset.disjoint_left.mp hout hz (hin h hz')⟩
  have : 0 < (ends p ∩ Y).card := card_pos.mpr ⟨z, mem_inter.mpr
    ⟨hz, mem_biUnion.mpr ⟨q, mem_erase.mpr ⟨hne, hqQ⟩, hz'⟩⟩⟩
  omega

/-! ## Exactly six pairs -/

/-- Apply the common-set bound to p and the wing bound to the other five.
Their excess losses cancel the excess allowance for duplicates inside C. -/
private theorem necessary (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (h6 : (highPairs G).card = 6)
    {p : V × V} (hp : p ∈ highPairs G) :
    let C := common G p.1 p.2
    6 * C.card ≤ 5 + (high G).card + C.card.choose 2 + (internal G C).card := by
  have ht := (card_le_card (cover_outside hG hr hn)).trans card_biUnion_le
  have hpart := card_sdiff_add_card_eq_card (subset_univ (high G))
  rw [card_univ, Fintype.card_fin] at hpart
  have hrest : ∑ q ∈ (highPairs G).erase p, ((served G q.1 q.2).card + excess G q) ≤
      ∑ _q ∈ (highPairs G).erase p, 5 := by
    apply sum_le_sum
    intro q hq
    obtain ⟨hlt, hc⟩ := (mem_filter.mp (mem_erase.mp hq).2).2
    have := served_bound hG hr hlt.ne
    have := wing_size hr q.1 q.2
    unfold excess
    omega
  rw [sum_add_distrib, sum_const, smul_eq_mul, card_erase_of_mem hp, h6] at hrest
  rw [← add_sum_erase _ _ hp] at ht
  have hs := served_common_bound hG hr hp
  dsimp only at hs ⊢
  rw [← add_sum_erase _ _ hp] at hs
  omega

private theorem all_four (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (h6 : (highPairs G).card = 6) :
    ∀ p ∈ highPairs G, (common G p.1 p.2).card = 4 := by
  obtain ⟨p, hp, hmax⟩ := (highPairs G).exists_max_image
    (fun q => (common G q.1 q.2).card) (card_pos.mp (by omega))
  have hle : (common G p.1 p.2).card ≤ 4 := by
    obtain ⟨hE, hb⟩ := six_slack hG hr hn h6
    have hsingle := single_le_sum (f := excess G) (fun _ _ => Nat.zero_le _) hp
    change 10 + ∑ q ∈ highPairs G, excess G q ≤ (high G).card at hE
    have hupper : (common G p.1 p.2).card ≤ 6 := by
      unfold excess at hsingle hE
      omega
    have hi := (internal_places hp).1
    have hc := necessary hG hr hn h6 hp
    dsimp only at hc
    by_contra! h
    have : (common G p.1 p.2).card = 5 ∨ (common G p.1 p.2).card = 6 := by omega
    rcases this with he | he
    · rw [he, show Nat.choose 5 2 = 10 by decide] at hc
      omega
    · rw [he, show Nat.choose 6 2 = 15 by decide] at hc
      omega
  exact fun q hq => le_antisymm ((hmax q hq).trans hle) (mem_filter.mp hq).2.2

/-- Ten endpoints would allow three internal pairs in a four-set.
Choose p through a repeated endpoint to reduce this to two. With more
endpoints, every pair already has at most two internal pairs. -/
theorem no_six (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (h6 : (highPairs G).card = 6) : False := by
  have h4 := all_four hG hr hn h6
  obtain ⟨hE, hb⟩ := six_slack hG hr hn h6
  by_cases he : (high G).card = 10
  · obtain ⟨p, hp, hrep⟩ := choose_repeated (G := G) (by omega)
    have hi := (internal_places hp).2 hrep
    have hc := necessary hG hr hn h6 hp
    dsimp only at hc
    rw [h4 p hp, show Nat.choose 4 2 = 6 by decide] at hc
    rw [h4 p hp] at hi
    omega
  have hz : ∑ q ∈ highPairs G, excess G q = 0 :=
    sum_eq_zero fun q hq => by rw [excess, h4 q hq, Nat.sub_self]
  have hsum : ∑ q ∈ highPairs G, (served G q.1 q.2).card ≤ ∑ _q ∈ highPairs G, 4 := by
    apply sum_le_sum
    intro q hq
    have hi := (internal_places hq).1
    have hs := served_common_bound hG hr hq
    dsimp only at hs
    rw [h4 q hq, show Nat.choose 4 2 = 6 by decide, hz] at hs
    rw [h4 q hq] at hi
    omega
  rw [sum_const, smul_eq_mul, h6] at hsum
  have ht := (card_le_card (cover_outside hG hr hn)).trans card_biUnion_le
  have hpart := card_sdiff_add_card_eq_card (subset_univ (high G))
  rw [card_univ, Fintype.card_fin] at hpart
  omega

/-- If every 53/50 root fails, at least seven unordered pairs have
codegree at least four. No restriction on their endpoints is assumed. -/
theorem seven_pairs (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) : 7 ≤ (highPairs G).card := by
  exact Nat.succ_le_of_lt (lt_of_le_of_ne (six_pairs hG hr hn) (Ne.symm (no_six hG hr hn)))

end AutoMath.Ramsey310SevenPairs
