import AutoMath.Ramsey310FiveRoots
import AutoMath.Ramsey310ExactCover

/-!
# Second roots with ceilings 53 and 50 under a codegree cap

Fix a first root v of a 9-regular (3,10)-graph on 40 vertices with
all distinct-pair codegrees at most three. In the 99-edge core H the
vertices X, Y, L have degrees eight, seven, six respectively.

If both choices fail, X sees only L and each vertex of Y sees at least
four vertices of L. Counting edges in L and Y leaves 3 ≤ |X| ≤ 5.
Every three neighbourhoods from X cover at least sixteen vertices.
This forces |X| = 4 and double coverage of L. Counting incidences at a
neighbour of v then contradicts the codegree cap. The conclusion for
every v is `regular_covering`.
-/

open Finset SimpleGraph

namespace AutoMath.Ramsey310CappedCover

open Ramsey310SecondRoot Ramsey310RegularExterior Ramsey310FourRoots

section Core

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-! ## Degree classes and the budget at L -/

def seven : Finset V := univ.filter fun x => H.degree x = 7

omit [DecidableEq V] in
private theorem sum_classes (hd : ∀ x, H.degree x ≤ 8) (f : V → ℕ) :
    ∑ x, f x = (∑ x ∈ low H, f x) + (∑ x ∈ seven H, f x) + ∑ x ∈ eight H, f x := by
  rw [low, seven, eight, sum_filter, sum_filter, sum_filter,
    ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  have := hd x
  split_ifs <;> omega

omit [DecidableEq V] in
theorem class_sizes (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (h30 : Fintype.card V = 30) (hm : H.edgeFinset.card = 99) (h6 : ∀ x, 6 ≤ H.degree x) :
    (low H).card = 12 + (eight H).card ∧ (seven H).card + 2 * (eight H).card = 18 := by
  have hd := degree_le_eight H hT hI
  have h := sum_classes H hd (fun _ => 1)
  simp only [sum_const, smul_eq_mul, mul_one, card_univ, h30] at h
  have hl : ∑ x ∈ low H, H.degree x = ∑ _x ∈ low H, 6 :=
    sum_congr rfl fun x hx => le_antisymm (mem_filter.mp hx).2 (h6 x)
  have hy : ∑ x ∈ seven H, H.degree x = ∑ _x ∈ seven H, 7 :=
    sum_congr rfl fun _ hx => (mem_filter.mp hx).2
  have hx : ∑ x ∈ eight H, H.degree x = ∑ _x ∈ eight H, 8 :=
    sum_congr rfl fun _ ha => (mem_filter.mp ha).2
  have hs := sum_classes H hd (fun x => H.degree x)
  rw [H.sum_degrees_eq_twice_card_edges, hm, hl, hy, hx] at hs
  simp only [sum_const, smul_eq_mul] at hs
  omega

private theorem induced_degree (S : Finset V) (x : S) :
    (H.induce (S : Set V)).degree x = (H.neighborFinset x ∩ S).card := by
  let emb : S ↪ V := Function.Embedding.subtype _
  rw [← card_neighborFinset_eq_degree, ← card_map emb]
  congr 1
  ext y
  rw [mem_map, mem_inter, mem_neighborFinset]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨((H.induce (S : Set V)).mem_neighborFinset _ _).mp hz, z.property⟩
  · rintro ⟨ha, hy⟩
    exact ⟨⟨y, hy⟩, ((H.induce (S : Set V)).mem_neighborFinset _ _).mpr ha, rfl⟩

private theorem total_inside (S : Finset V) :
    ∑ x ∈ S, (H.neighborFinset x ∩ S).card = 2 * (H.induce (S : Set V)).edgeFinset.card := by
  rw [← S.sum_coe_sort, ← sum_degrees_eq_twice_card_edges]
  exact sum_congr rfl fun x _ => (induced_degree H S x).symm

private theorem total_into (S : Finset V) :
    ∑ x, (H.neighborFinset x ∩ S).card = ∑ y ∈ S, H.degree y := by
  have he (x : V) : H.neighborFinset x ∩ S = S.filter (H.Adj x) := by
    ext
    simp [and_comm]
  simp_rw [he, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  simp_rw [show ∀ x, H.Adj x y ↔ H.Adj y x from fun x => H.adj_comm x y]
  rw [← card_filter, ← card_neighborFinset_eq_degree]
  congr 1
  ext
  simp

/-- Every neighbour outside L contributes at least seven, and the rest
contribute six. -/
theorem low_neighbors (hT : H.CliqueFree 3) (hm : H.edgeFinset.card = 99)
    (h6 : ∀ x, 6 ≤ H.degree x) (x : V) :
    7 * H.degree x + (core H x).edgeFinset.card ≤ 99 + (H.neighborFinset x ∩ low H).card := by
  have he : H.neighborFinset x ∩ low H = (H.neighborFinset x).filter (fun y => H.degree y ≤ 6) := by
    ext
    simp [low]
  have hs : ∑ _y ∈ H.neighborFinset x, 7 ≤
      ∑ y ∈ H.neighborFinset x, (H.degree y + if H.degree y ≤ 6 then 1 else 0) := by
    apply sum_le_sum
    intro y _
    have := h6 y
    split <;> omega
  rw [sum_const, smul_eq_mul, card_neighborFinset_eq_degree, sum_add_distrib, ← card_filter, ← he] at hs
  have := core_balance H hT x
  omega

/-- Failure at degree eight forces equality in the neighbour sum. -/
theorem eight_neighbors (hT : H.CliqueFree 3) (hm : H.edgeFinset.card = 99)
    (h6 : ∀ x, 6 ≤ H.degree x)
    (h8 : ∀ x, H.degree x = 8 → 50 < (core H x).edgeFinset.card)
    (x : V) (hx : x ∈ eight H) :
    H.neighborFinset x ⊆ low H ∧ (core H x).edgeFinset.card = 51 := by
  have hd : H.degree x = 8 := (mem_filter.mp hx).2
  have hl := low_neighbors H hT hm h6 x
  have he := h8 x hd
  have hs := card_sdiff_add_card_inter (H.neighborFinset x) (low H)
  rw [card_neighborFinset_eq_degree] at hs
  exact ⟨sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega)), by omega⟩

theorem seven_neighbors (hT : H.CliqueFree 3) (hm : H.edgeFinset.card = 99)
    (h6 : ∀ x, 6 ≤ H.degree x)
    (h7 : ∀ x, H.degree x = 7 → 53 < (core H x).edgeFinset.card)
    (x : V) (hx : x ∈ seven H) : 4 ≤ (H.neighborFinset x ∩ low H).card := by
  have hd : H.degree x = 7 := (mem_filter.mp hx).2
  have hl := low_neighbors H hT hm h6 x
  have he := h7 x hd
  omega

/-- The entire incidence budget at L is six per vertex. X uses eight
per vertex and Y at least four. Internal edges each cost two. -/
theorem low_edges (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (h30 : Fintype.card V = 30) (hm : H.edgeFinset.card = 99) (h6 : ∀ x, 6 ≤ H.degree x)
    (hx : ∀ x ∈ eight H, H.neighborFinset x ⊆ low H)
    (hy : ∀ y ∈ seven H, 4 ≤ (H.neighborFinset y ∩ low H).card) :
    (H.induce (low H : Set V)).edgeFinset.card ≤ 3 * (eight H).card := by
  have hs := sum_classes H (degree_le_eight H hT hI) (fun x => (H.neighborFinset x ∩ low H).card)
  rw [total_into, total_inside] at hs
  have hl : ∑ x ∈ low H, H.degree x ≤ ∑ _x ∈ low H, 6 :=
    sum_le_sum fun _ ha => (mem_filter.mp ha).2
  have hys : ∑ _y ∈ seven H, 4 ≤ ∑ y ∈ seven H, (H.neighborFinset y ∩ low H).card :=
    sum_le_sum hy
  have hxs : ∑ x ∈ eight H, (H.neighborFinset x ∩ low H).card = ∑ _x ∈ eight H, 8 := by
    apply sum_congr rfl
    intro x ha
    rw [inter_eq_left.mpr (hx x ha), card_neighborFinset_eq_degree]
    exact (mem_filter.mp ha).2
  simp only [sum_const, smul_eq_mul] at hl hys hxs
  obtain ⟨hL, hY⟩ := class_sizes H hT hI h30 hm h6
  omega

/-! ## Independent sets in Y and the range of |X| -/

omit [Fintype V] [DecidableEq V] [DecidableRel H.Adj] in
private theorem indep_bound (hI : H.IndepSetFree 9) (S : Finset V) (hi : H.IsIndepSet S) :
    S.card ≤ 8 := by
  by_contra! h
  obtain ⟨T, ht, hc⟩ := exists_subset_card_eq (s := S) (n := 9) h
  exact hI T ⟨fun _ ha _ hb hab => hi (ht ha) (ht hb) hab, hc⟩

omit [DecidableEq V] in
/-- No edge can run from X to X or Y. -/
private theorem misses_high (hx : ∀ x ∈ eight H, H.neighborFinset x ⊆ low H)
    {x y : V} (ha : x ∈ eight H) (hb : 7 ≤ H.degree y) : ¬ H.Adj x y := by
  intro h
  have : H.degree y ≤ 6 := (mem_filter.mp (hx x ha ((H.mem_neighborFinset _ _).mpr h))).2
  omega

omit [DecidableEq V] in
theorem eight_independent (hx : ∀ x ∈ eight H, H.neighborFinset x ⊆ low H) :
    H.IsIndepSet (eight H) := by
  intro x ha y hb _
  exact misses_high H hx ha (by rw [show H.degree y = 8 from (mem_filter.mp hb).2]; decide)

/-- Every independent set in H[Y] extends by the whole of X. -/
theorem extend_seven (hI : H.IndepSetFree 9)
    (hx : ∀ x ∈ eight H, H.neighborFinset x ⊆ low H)
    (T : Finset (seven H)) (ht : (H.induce (seven H : Set V)).IsIndepSet T) :
    (eight H).card + T.card ≤ 8 := by
  let emb : seven H ↪ V := Function.Embedding.subtype _
  have hd (a : V) (ha : a ∈ T.map emb) : H.degree a = 7 := by
    obtain ⟨z, _, rfl⟩ := mem_map.mp ha
    exact (mem_filter.mp z.property).2
  have hdisj : Disjoint (eight H) (T.map emb) := by
    refine disjoint_left.mpr fun a ha hb => ?_
    have h : H.degree a = 8 := (mem_filter.mp ha).2
    exact absurd (hd a hb) (by omega)
  rw [← card_map emb (s := T), ← card_union_of_disjoint hdisj]
  apply indep_bound H hI
  intro a ha b hb hab
  rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
  · exact eight_independent H hx ha hb hab
  · exact misses_high H hx ha (hd b hb).ge
  · exact fun h => misses_high H hx hb (hd a ha).ge h.symm
  · obtain ⟨x, hxt, rfl⟩ := mem_map.mp ha
    obtain ⟨y, hyt, rfl⟩ := mem_map.mp hb
    exact ht hxt hyt (fun e => hab (congrArg emb e))

/-- The two bounds on the degree inside Y come from the cost of deleting
a closed neighbourhood, and from extending an independent neighbourhood by X. -/
theorem seven_degree (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (hx : ∀ x ∈ eight H, H.neighborFinset x ⊆ low H)
    (hy : ∀ y ∈ seven H, 4 ≤ (H.neighborFinset y ∩ low H).card) (y : seven H) :
    (H.induce (seven H : Set V)).degree y ≤ min 3 (8 - (eight H).card) := by
  let J := H.induce (seven H : Set V)
  apply le_min
  · rw [induced_degree]
    have sub : H.neighborFinset y ∩ seven H ⊆ H.neighborFinset y \ low H := by
      intro z hz
      obtain ⟨hz', h7⟩ := mem_inter.mp hz
      refine mem_sdiff.mpr ⟨hz', fun hl => ?_⟩
      have h : H.degree z = 7 := (mem_filter.mp h7).2
      have : H.degree z ≤ 6 := (mem_filter.mp hl).2
      omega
    apply (card_le_card sub).trans
    have hl := hy y y.property
    have hd : H.degree y = 7 := (mem_filter.mp y.property).2
    have hs := card_sdiff_add_card_inter (H.neighborFinset y) (low H)
    rw [card_neighborFinset_eq_degree, hd] at hs
    omega
  · have ht : J.CliqueFree 3 := (cliqueFree_induce_iff H _ 3).mpr hT.cliqueFreeOn
    have hn : J.IsIndepSet (J.neighborFinset y) := by
      simpa using J.isIndepSet_neighborSet_of_triangleFree ht y
    have hb := extend_seven H hI hx _ hn
    rw [card_neighborFinset_eq_degree] at hb
    change J.degree y ≤ _
    omega

theorem seven_edges (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (hx : ∀ x ∈ eight H, H.neighborFinset x ⊆ low H)
    (hy : ∀ y ∈ seven H, 4 ≤ (H.neighborFinset y ∩ low H).card) :
    let J := H.induce (seven H : Set V)
    let k := 8 - (eight H).card
    3 * (seven H).card ≤ J.edgeFinset.card + 5 * k ∧
    2 * J.edgeFinset.card ≤ (seven H).card * min 3 k := by
  intro J k
  have ht : J.CliqueFree 3 := (cliqueFree_induce_iff H _ 3).mpr hT.cliqueFreeOn
  have hi : J.IndepSetFree (k + 1) := by
    intro T h
    have := extend_seven H hI hx T h.isIndepSet
    rw [h.card_eq] at this
    unfold k at this
    omega
  have hc : Fintype.card (seven H : Set V) = (seven H).card := Fintype.card_coe _
  constructor
  · simpa only [hc] using (Ramsey310SparseCover.edge_bounds J k ht hi).2
  · rw [← J.sum_degrees_eq_twice_card_edges, ← hc, ← card_univ, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun y _ => seven_degree H hT hI hx hy y

/-- At the lower end strictness at |L| = 14 removes d = 2. At the
upper end d ≥ 6 makes Y have maximum degree at most two. -/
theorem profile (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (h30 : Fintype.card V = 30) (hm : H.edgeFinset.card = 99) (h6 : ∀ x, 6 ≤ H.degree x)
    (hx : ∀ x ∈ eight H, H.neighborFinset x ⊆ low H)
    (hy : ∀ y ∈ seven H, 4 ≤ (H.neighborFinset y ∩ low H).card) :
    3 ≤ (eight H).card ∧ (eight H).card ≤ 5 := by
  obtain ⟨hl, hn⟩ := class_sizes H hT hI h30 hm h6
  constructor
  · have hu := low_edges H hT hI h30 hm h6 hx hy
    have hb := (Ramsey310SparseCover.induced_bounds H hT hI (low H)).1
    have hs := Ramsey310FiveRoots.strict_bound H (low H) hT hI h30
      (fun _ ha => (mem_filter.mp ha).2) (by omega)
    omega
  · by_contra! h
    have hd := indep_bound H hI _ (eight_independent H hx)
    obtain ⟨hl', hu⟩ := seven_edges H hT hI hx hy
    have h2 := hu.trans (Nat.mul_le_mul_left _ (show min 3 (8 - (eight H).card) ≤ 2 by omega))
    omega

/-! ## Counting triples of degree-eight vertices -/

omit [Fintype V] [DecidableRel H.Adj] in
/-- Three independent eight-sets with pair intersections of size at most
three cannot fit inside fifteen vertices. In that case inclusion-exclusion
would force nine distinct doubly covered vertices, all independent. -/
theorem three_sets (hI : H.IndepSetFree 9) (A B C : Finset V)
    (ha : H.IsIndepSet A) (hb : H.IsIndepSet B) (hc : H.IsIndepSet C)
    (a : A.card = 8) (b : B.card = 8) (c : C.card = 8)
    (ab : (A ∩ B).card ≤ 3) (ac : (A ∩ C).card ≤ 3) (bc : (B ∩ C).card ≤ 3) :
    16 ≤ (A ∪ B ∪ C).card := by
  let D := (A ∩ B) ∪ ((A ∪ B) ∩ C)
  have hi : H.IsIndepSet D := by
    intro x hx y hy hxy
    change x ∈ D at hx
    change y ∈ D at hy
    simp only [D, union_inter_distrib_right, mem_union, mem_inter] at hx hy
    rcases hx with ⟨xa, xb⟩ | ⟨xa, xc⟩ | ⟨xb, xc⟩ <;>
      rcases hy with ⟨ya, yb⟩ | ⟨ya, yc⟩ | ⟨yb, yc⟩ <;>
      first | exact ha xa ya hxy | exact hb xb yb hxy | exact hc xc yc hxy
  have hd := indep_bound H hI D hi
  have h₁ := card_union_add_card_inter A B
  have h₂ := card_union_add_card_inter (A ∪ B) C
  have h₃ := card_union_add_card_inter (A ∩ B) ((A ∪ B) ∩ C)
  have h₄ := card_union_add_card_inter (A ∩ C) (B ∩ C)
  have ht : (A ∩ B) ∩ ((A ∪ B) ∩ C) = (A ∩ C) ∩ (B ∩ C) := by
    ext
    simp only [mem_inter, mem_union]
    tauto
  rw [ht] at h₃
  rw [← union_inter_distrib_right] at h₄
  unfold D at hd
  omega

/-- Count incidences of an arbitrary family of subsets of B. -/
private theorem count_sets {α β : Type*} [DecidableEq β] (A : Finset α) (B : Finset β)
    (f : α → Finset β) (hf : ∀ a ∈ A, f a ⊆ B) :
    ∑ a ∈ A, (f a).card = ∑ b ∈ B, (A.filter fun a => b ∈ f a).card := by
  simp_rw [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [← card_filter]
  apply congrArg Finset.card
  ext b
  rw [mem_filter]
  exact ⟨fun h => ⟨hf a ha h, h⟩, And.right⟩

/-- Each triple of X misses at most |L| − 16 vertices of L. -/
theorem triple_misses (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (hcap : ∀ x ∈ eight H, ∀ y ∈ eight H, x ≠ y →
      (H.neighborFinset x ∩ H.neighborFinset y).card ≤ 3)
    (hx : ∀ x ∈ eight H, H.neighborFinset x ⊆ low H)
    (T : Finset V) (he : T ∈ (eight H).powersetCard 3) :
    16 + ((low H).filter fun z => T ∈ ((eight H) \ H.neighborFinset z).powersetCard 3).card ≤
      (low H).card := by
  obtain ⟨hsub, h3⟩ := mem_powersetCard.mp he
  obtain ⟨a, b, c, hab, hac, hbc, hset⟩ := card_eq_three.mp h3
  have ha : a ∈ T := by simp [hset]
  have hb : b ∈ T := by simp [hset]
  have hc : c ∈ T := by simp [hset]
  have hi (x : V) : H.IsIndepSet (H.neighborFinset x) := by
    simpa using H.isIndepSet_neighborSet_of_triangleFree hT x
  have hd (x : V) (h : x ∈ T) : (H.neighborFinset x).card = 8 :=
    (card_neighborFinset_eq_degree H x).trans (mem_filter.mp (hsub h)).2
  have hmin := three_sets H hI _ _ _ (hi a) (hi b) (hi c) (hd a ha) (hd b hb) (hd c hc)
    (hcap a (hsub ha) b (hsub hb) hab) (hcap a (hsub ha) c (hsub hc) hac)
    (hcap b (hsub hb) c (hsub hc) hbc)
  let U := H.neighborFinset a ∪ H.neighborFinset b ∪ H.neighborFinset c
  have hu : U ⊆ low H :=
    union_subset (union_subset (hx a (hsub ha)) (hx b (hsub hb))) (hx c (hsub hc))
  have hs : ((low H).filter fun z => T ∈ ((eight H) \ H.neighborFinset z).powersetCard 3) ⊆
      low H \ U := by
    intro z hz
    obtain ⟨hzL, hmiss⟩ := mem_filter.mp hz
    have hn (x : V) (h : x ∈ T) : z ∉ H.neighborFinset x := fun hzx =>
      (mem_sdiff.mp ((mem_powersetCard.mp hmiss).1 h)).2
        ((H.mem_neighborFinset _ _).mpr ((H.mem_neighborFinset _ _).mp hzx).symm)
    refine mem_sdiff.mpr ⟨hzL, ?_⟩
    simp only [U, mem_union, hn a ha, hn b hb, hn c hc, or_self, not_false_eq_true]
  have hc' := card_le_card hs
  rw [card_sdiff_of_subset hu] at hc'
  have := card_le_card hu
  change 16 ≤ U.card at hmin
  omega

/-- Count pairs (z, T) with z in L missed by all three members of T. -/
private theorem missed_sum (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (hcap : ∀ x ∈ eight H, ∀ y ∈ eight H, x ≠ y →
      (H.neighborFinset x ∩ H.neighborFinset y).card ≤ 3)
    (hx : ∀ x ∈ eight H, H.neighborFinset x ⊆ low H) :
    ∑ z ∈ low H, ((eight H) \ H.neighborFinset z).card.choose 3 ≤
      (eight H).card.choose 3 * ((low H).card - 16) := by
  have h := count_sets (low H) ((eight H).powersetCard 3)
    (fun z => ((eight H) \ H.neighborFinset z).powersetCard 3)
    (fun _ _ => powersetCard_mono sdiff_subset)
  simp only [card_powersetCard] at h
  rw [h, ← card_powersetCard, ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro T ht
  have := triple_misses H hT hI hcap hx T ht
  omega

private theorem coverage_sum (hx : ∀ x ∈ eight H, H.neighborFinset x ⊆ low H) :
    ∑ z ∈ low H, ((eight H) ∩ H.neighborFinset z).card = (eight H).card * 8 := by
  have h := count_sets (eight H) (low H) (fun x => H.neighborFinset x) hx
  have he (z : V) : ((eight H).filter fun x => z ∈ H.neighborFinset x) =
      eight H ∩ H.neighborFinset z := by
    ext
    simp [adj_comm]
  simp_rw [he] at h
  rw [← h, ← smul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro x ha
  rw [card_neighborFinset_eq_degree]
  exact (mem_filter.mp ha).2

/-- At five, the ten triples can miss at most ten points in total,
whereas the forty incidences on seventeen points force at least eleven.
At four, each point is covered exactly twice. -/
theorem double_coverage (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (hcap : ∀ x ∈ eight H, ∀ y ∈ eight H, x ≠ y →
      (H.neighborFinset x ∩ H.neighborFinset y).card ≤ 3)
    (hx : ∀ x ∈ eight H, H.neighborFinset x ⊆ low H)
    (hl : (low H).card = 12 + (eight H).card)
    (hd : 3 ≤ (eight H).card ∧ (eight H).card ≤ 5) :
    (eight H).card = 4 ∧ ∀ z ∈ low H, (eight H ∩ H.neighborFinset z).card = 2 := by
  obtain ⟨T, ht⟩ := powersetCard_nonempty.mpr hd.1
  have hmin := triple_misses H hT hI hcap hx T ht
  have hm := missed_sum H hT hI hcap hx
  have hs := coverage_sum H hx
  have hpt (z : V) (_ : z ∈ low H) : (eight H).card ≤
      (eight H ∩ H.neighborFinset z).card + 2 + ((eight H) \ H.neighborFinset z).card.choose 3 := by
    have h := card_sdiff_add_card_inter (eight H) (H.neighborFinset z)
    have hsmall (m : ℕ) (hm : m ≤ 5) : m ≤ 2 + m.choose 3 := by
      interval_cases m <;> decide
    have := hsmall ((eight H) \ H.neighborFinset z).card (by omega)
    omega
  have h4 : (eight H).card = 4 := by
    by_contra hn
    have h5 : (eight H).card = 5 := by omega
    have h17 : (low H).card = 17 := by omega
    have ht' := sum_le_sum hpt
    rw [sum_const, smul_eq_mul, sum_add_distrib, sum_add_distrib, hs, sum_const, smul_eq_mul,
      h5, h17] at ht'
    rw [h5, h17, show Nat.choose 5 3 = 10 by decide] at hm
    omega
  have h16 : (low H).card = 16 := by omega
  rw [h16, Nat.sub_self, mul_zero] at hm
  have hge (z : V) (hz : z ∈ low H) : 2 ≤ (eight H ∩ H.neighborFinset z).card := by
    have hz0 := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp
      (Nat.eq_zero_of_le_zero hm) z hz
    have := hpt z hz
    omega
  have he := (sum_eq_sum_iff_of_le hge).mp (by rw [hs, sum_const, smul_eq_mul, h4, h16])
  exact ⟨h4, fun z hz => (he z hz).symm⟩

/-- The reduction in H alone needs the pair cap only inside X. -/
theorem exceptional (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (h30 : Fintype.card V = 30) (hm : H.edgeFinset.card = 99) (h6 : ∀ x, 6 ≤ H.degree x)
    (hcap : ∀ x ∈ eight H, ∀ y ∈ eight H, x ≠ y →
      (H.neighborFinset x ∩ H.neighborFinset y).card ≤ 3)
    (h7 : ∀ x, H.degree x = 7 → 53 < (core H x).edgeFinset.card)
    (h8 : ∀ x, H.degree x = 8 → 50 < (core H x).edgeFinset.card) :
    (eight H).card = 4 ∧ (low H).card = 16 ∧ H.IsIndepSet (eight H) ∧
    (∀ z ∈ low H, (eight H ∩ H.neighborFinset z).card = 2) ∧
    ∀ x ∈ eight H, H.neighborFinset x ⊆ low H ∧ (core H x).edgeFinset.card = 51 := by
  have h := eight_neighbors H hT hm h6 h8
  have hx : ∀ x ∈ eight H, H.neighborFinset x ⊆ low H := fun x ha => (h x ha).1
  have hd := profile H hT hI h30 hm h6 hx (seven_neighbors H hT hm h6 h7)
  have hl := (class_sizes H hT hI h30 hm h6).1
  obtain ⟨h4, h2⟩ := double_coverage H hT hI hcap hx hl hd
  exact ⟨h4, by omega, eight_independent H hx, h2, h⟩

/-! ## Obstruction to attaching a neighbour of the first root -/

private theorem count_twice
    (h2 : ∀ z ∈ low H, (eight H ∩ H.neighborFinset z).card = 2)
    (R : Finset V) (hr : R ⊆ low H) :
    ∑ x ∈ eight H, (H.neighborFinset x ∩ R).card = R.card * 2 := by
  rw [count_sets (eight H) R (fun x => H.neighborFinset x ∩ R) (fun _ _ => inter_subset_right),
    ← smul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro z hz
  rw [← h2 z (hr hz)]
  congr 1
  ext
  simp [hz, adj_comm]

/-- R and T will be the neighbours in L and X of a fixed neighbour
of the first root. Any x outside T sees three vertices of R. Parity
forces at least two vertices of T. They leave room for at most two
vertices of R, so all four would have to be in T. -/
theorem no_row (h4 : (eight H).card = 4) (hl : (low H).card = 16)
    (h2 : ∀ z ∈ low H, (eight H ∩ H.neighborFinset z).card = 2)
    (hx : ∀ x ∈ eight H, H.neighborFinset x ⊆ low H)
    (R T : Finset V) (hr : R ⊆ low H) (ht : T ⊆ eight H) (htp : T.Nonempty)
    (hc : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (H.neighborFinset x ∩ H.neighborFinset y).card ≤ 2)
    (hs : ∀ x ∈ eight H, (H.neighborFinset x ∩ R).card = if x ∈ T then 0 else 3) : False := by
  have ht4 := card_le_card ht
  have he : R.card * 2 + T.card * 3 = 12 := by
    have hfilter : T = (eight H).filter (· ∈ T) := by
      ext x
      exact (mem_filter.trans (and_iff_right_of_imp fun h => ht h)).symm
    rw [← count_twice H h2 R hr, ← smul_eq_mul, ← sum_const, hfilter,
        sum_filter, ← sum_add_distrib]
    calc
      _ = ∑ _x ∈ eight H, 3 := by
        apply sum_congr rfl
        intro x ha
        rw [hs x ha]
        split <;> decide
      _ = _ := by rw [sum_const, smul_eq_mul, h4]
  have hp := card_pos.mpr htp
  obtain ⟨x, hxt⟩ := htp
  obtain ⟨y, hyt, hne⟩ := exists_mem_ne (show 1 < T.card by omega) x
  have hdisj (z : V) (hz : z ∈ T) : Disjoint (H.neighborFinset z) R := by
    have hz' := hs z (ht hz)
    rw [ite_eq_left hz] at hz'
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hz')
  have hd (z : V) (hz : z ∈ T) : (H.neighborFinset z).card = 8 :=
    (card_neighborFinset_eq_degree H z).trans (mem_filter.mp (ht hz)).2
  have hu := card_le_card (union_subset (union_subset (hx x (ht hxt)) (hx y (ht hyt))) hr)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hdisj x hxt, hdisj y hyt⟩)] at hu
  have hi := card_union_add_card_inter (H.neighborFinset x) (H.neighborFinset y)
  rw [hd x hxt, hd y hyt] at hi
  have := hc x hxt y hyt hne.symm
  have hall : T = eight H := eq_of_subset_of_card_le ht (by omega)
  -- Each point of N(x) needs a second covering vertex. The other
  -- three members of T can supply at most six of the eight incidences.
  have hsum := count_twice H h2 _ (hx x (ht hxt))
  rw [← hall, ← sum_erase_add _ _ hxt, inter_self, hd x hxt] at hsum
  have hub : ∑ z ∈ T.erase x, (H.neighborFinset z ∩ H.neighborFinset x).card ≤
      ∑ _z ∈ T.erase x, 2 := by
    apply sum_le_sum
    intro z hz
    exact hc z (mem_erase.mp hz).2 x hxt (mem_erase.mp hz).1
  rw [sum_const, smul_eq_mul, card_erase_of_mem hxt] at hub
  omega

end Core

/-! ## Applying the ambient codegree cap -/

section Regular

variable {G : SimpleGraph (Fin 40)} [DecidableRel G.Adj]

private theorem core_common_subset (v : Fin 40) (x y : exterior G v) :
    ((core G v).neighborFinset x ∩ (core G v).neighborFinset y).map
      (Function.Embedding.subtype (· ∈ exterior G v)) ⊆ common G x y := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
  obtain ⟨hx, hy⟩ := mem_inter.mp hb
  exact mem_common.mpr ⟨((core G v).mem_neighborFinset _ _).mp hx,
    ((core G v).mem_neighborFinset _ _).mp hy⟩

private theorem core_cap (hcap : ∀ a b, a ≠ b → (common G a b).card ≤ 3)
    (v : Fin 40) (x y : exterior G v) (hne : x ≠ y) :
    ((core G v).neighborFinset x ∩ (core G v).neighborFinset y).card ≤ 3 := by
  rw [← card_map (Function.Embedding.subtype (· ∈ exterior G v))]
  exact (card_le_card (core_common_subset v x y)).trans (hcap x y (fun h => hne (Subtype.ext h)))

/-- A shared neighbour a outside H uses up one of the three places. -/
private theorem shared_cap (hcap : ∀ a b, a ≠ b → (common G a b).card ≤ 3)
    {v a : Fin 40} (ha : G.Adj v a) (x y : exterior G v) (hne : x ≠ y)
    (hax : G.Adj a x) (hay : G.Adj a y) :
    ((core G v).neighborFinset x ∩ (core G v).neighborFinset y).card ≤ 2 := by
  have hsub := core_common_subset v x y
  have he := card_le_card (insert_subset (mem_common.mpr ⟨hax.symm, hay.symm⟩) hsub)
  rw [card_insert_of_notMem, card_map] at he
  · have := hcap x y (fun h => hne (Subtype.ext h))
    omega
  · intro h
    obtain ⟨b, _, rfl⟩ := mem_map.mp h
    exact ((mem_exterior G).mp b.property).2 ha

/-- At 51 exterior edges the two exclusive wings of size eight share
24 cross edges. Each first-wing vertex therefore has exactly three
neighbours in the other wing. A common neighbour has none there. -/
theorem row_hits (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hcap : ∀ a b, a ≠ b → (common G a b).card ≤ 3)
    {v a : Fin 40} (ha : G.Adj v a) (x : exterior G v) (hx : (core G v).degree x = 8)
    (he : (core (core G v) x).edgeFinset.card = 51) :
    (((core G v).neighborFinset x).filter fun z : exterior G v => G.Adj a z).card =
      if G.Adj a x then 0 else 3 := by
  split
  · rename_i hax
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro z hz
    obtain ⟨hz', haz⟩ := mem_filter.mp hz
    exact Ramsey310FullRoot.no_tri hG hax haz (((core G v).mem_neighborFinset _ _).mp hz')
  · rename_i hax
    have hc := degree_add_codegree hr v x
    have hw := wing_size hr v x
    have hf := exterior_edges hG hr v x
    have hm (b : Fin 40) (hb : b ∈ wing G v x) :
        (((core G v).neighborFinset x).filter fun z : exterior G v => G.Adj b z).card ≤ 3 := by
      have hne : b ≠ x.val := by
        rintro rfl
        exact ((mem_exterior G).mp x.property).2 (mem_wing.mp hb).1
      rw [← card_map (Function.Embedding.subtype (· ∈ exterior G v))]
      apply le_trans _ (hcap b x hne)
      apply card_le_card
      intro c h
      obtain ⟨z, hz, rfl⟩ := mem_map.mp h
      obtain ⟨hz', hbz⟩ := mem_filter.mp hz
      exact mem_common.mpr ⟨hbz, ((core G v).mem_neighborFinset _ _).mp hz'⟩
    have hs : ∑ b ∈ wing G v x,
        (((core G v).neighborFinset x).filter fun z : exterior G v => G.Adj b z).card =
          cross G v x := by
      rw [cross, card_filter, sum_product, ← core_neighbors]
      simp only [card_filter, sum_map, Function.Embedding.coe_subtype]
      rfl
    apply (sum_eq_sum_iff_of_le hm).mp _ a (mem_wing.mpr ⟨ha, fun h => hax h.symm⟩)
    rw [hs, sum_const, smul_eq_mul]
    omega

/-- The exceptional four cannot occur in a regular lift with the cap.
Choose a neighbour of the first root shared with any member of X. -/
theorem no_exception (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hcap : ∀ a b, a ≠ b → (common G a b).card ≤ 3) (v : Fin 40)
    (h7 : ∀ x, (core G v).degree x = 7 → 53 < (core (core G v) x).edgeFinset.card)
    (h8 : ∀ x, (core G v).degree x = 8 → 50 < (core (core G v) x).edgeFinset.card) : False := by
  let H := core G v
  have h30 : Fintype.card (exterior G v) = 30 := by
    rw [card_exterior, Fintype.card_fin, hr v]
  have h6 (x : exterior G v) : 6 ≤ H.degree x := by
    have h := hcap v x ((mem_exterior G).mp x.property).1.symm
    have hc : H.degree x + (common G v x).card = 9 := degree_add_codegree hr v x
    omega
  obtain ⟨h4, hl, _, h2, hall⟩ := exceptional H (core_triangleFree G hG.1 v)
    (core_indepSetFree G hG.2 v) h30 (first_core_edges hG hr v) h6
    (fun x _ y _ => core_cap hcap v x y) h7 h8
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (eight H).card by omega)
  obtain ⟨a, ha⟩ := card_pos.mp (codegree_pos hG hr v u)
  obtain ⟨hva, hua⟩ := mem_common.mp ha
  let R := (low H).filter fun z : exterior G v => G.Adj a z
  let T := (eight H).filter fun z : exterior G v => G.Adj a z
  refine no_row H h4 hl h2 (fun x hx => (hall x hx).1) R T (filter_subset _ _)
    (filter_subset _ _) ⟨u, mem_filter.mpr ⟨hu, hua.symm⟩⟩ ?_ ?_
  · intro x hx y hy hne
    exact shared_cap hcap hva x y hne (mem_filter.mp hx).2 (mem_filter.mp hy).2
  · intro x hx
    have h : H.neighborFinset x ∩ R = (H.neighborFinset x).filter fun z : exterior G v => G.Adj a z := by
      ext z
      simp only [R, mem_inter, mem_filter]
      exact ⟨fun e => ⟨e.1, e.2.2⟩, fun e => ⟨e.1, (hall x hx).1 e.1, e.2⟩⟩
    rw [h, row_hits hG hr hcap hva x (mem_filter.mp hx).2 (hall x hx).2]
    simp [T, hx]

/-- Under the distinct-pair codegree cap of three, every first root
admits a second root giving order 22 with 45–53 edges or order 21
with 38–50 edges. Both exteriors are induced (3,8)-graphs. -/
theorem regular_covering (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hcap : ∀ a b, a ≠ b → (common G a b).card ≤ 3) (v : Fin 40) :
    let H := core G v
    (∃ x : exterior G v, H.degree x = 7 ∧ (common G v x).card = 2 ∧
      IsExterior38 H x 22 ∧ 45 ≤ (core H x).edgeFinset.card ∧ (core H x).edgeFinset.card ≤ 53) ∨
    (∃ x : exterior G v, H.degree x = 8 ∧ (common G v x).card = 1 ∧
      IsExterior38 H x 21 ∧ 38 ≤ (core H x).edgeFinset.card ∧ (core H x).edgeFinset.card ≤ 50) := by
  intro H
  have ht : H.CliqueFree 3 := core_triangleFree G hG.1 v
  have hi : H.IndepSetFree 9 := core_indepSetFree G hG.2 v
  have h30 : Fintype.card (exterior G v) = 30 := by
    rw [card_exterior, Fintype.card_fin, hr v]
  have ext (x : exterior G v) {i : ℕ} (hx : H.degree x = i) : IsExterior38 H x (30 - (i + 1)) :=
    ⟨by rw [card_exterior, h30, hx], core_triangleFree H ht x, core_indepSetFree H hi x⟩
  have hc (x : exterior G v) : H.degree x + (common G v x).card = 9 := degree_add_codegree hr v x
  by_cases h7 : ∃ x, H.degree x = 7 ∧ (core H x).edgeFinset.card ≤ 53
  · obtain ⟨x, hd, he⟩ := h7
    have h2 : (common G v x).card = 2 := by have := hc x; omega
    refine Or.inl ⟨x, hd, h2, ext x hd, ?_, he⟩
    simpa only [h2] using Ramsey310PrivateMates.exterior_floor hG hr v x (by omega)
  right
  by_cases h8 : ∃ x, H.degree x = 8 ∧ (core H x).edgeFinset.card ≤ 50
  · obtain ⟨x, hd, he⟩ := h8
    have h1 : (common G v x).card = 1 := by have := hc x; omega
    exact ⟨x, hd, h1, ext x hd, Ramsey310ExactCover.exterior_floor hG hr v x h1, he⟩
  push Not at h7 h8
  exact False.elim (no_exception hG hr hcap v h7 h8)

end Regular

end AutoMath.Ramsey310CappedCover
