import AutoMath.Ramsey310SevenPairs

/-!
# Two failed roots served by one high pair

At the 53/50 ceilings, count incidences between a common four-set and
two served roots through the joint exterior of the serving pair. At least
seven overlaps among the four rows remain after accounting for the
overlap of the roots. A repeated pair of rows gives a second high diagonal.
-/

open Finset SimpleGraph

namespace AutoMath.Ramsey310HighDiagonals

open Ramsey310SecondRoot Ramsey310RegularExterior Ramsey310HighPairs
open Ramsey310SixPairs Ramsey310SevenPairs
open Ramsey310FullRoot (V links mem_links swap_cards swap_links no_tri)

variable {G : SimpleGraph V} [DecidableRel G.Adj] {u w v : V}

/-- Increasing both arguments by one adds m + t + 1 to both sides. -/
private theorem pointwise (m t : ℕ) :
    m * t ≤ m.choose 2 + t + t.choose 2 := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    cases t with
    | zero => simp
    | succ t =>
      rw [Nat.succ_mul, Nat.mul_succ, Nat.choose_succ_succ m 1, Nat.choose_succ_succ t 1,
        Nat.choose_one_right, Nat.choose_one_right, show Nat.succ 1 = 2 from rfl]
      have := ih t
      omega

/-- Sum the product of the two hit counts at each z in J. Each unordered
pair within C or S is charged once per common neighbour in J. -/
theorem mixed_incidences (G : SimpleGraph V) [DecidableRel G.Adj] (J C S : Finset V) :
    (∑ v ∈ S, ∑ c ∈ C, (J ∩ common G v c).card) ≤
      (∑ q ∈ pairs C, (J ∩ common G q.1 q.2).card) +
      (∑ v ∈ S, (links G J v).card) +
      ∑ q ∈ pairs S, (J ∩ common G q.1 q.2).card := by
  have he (v c : V) : J ∩ common G v c = links G (links G J v) c := by
    ext z
    simp only [mem_inter, mem_common, mem_links]
    tauto
  have hm : (∑ v ∈ S, ∑ c ∈ C, (J ∩ common G v c).card) =
      ∑ z ∈ J, (links G C z).card * (links G S z).card := by
    simp_rw [he, swap_cards C]
    exact swap_links S J (fun z => (links G C z).card)
  rw [hm, ← duplicates, ← duplicates, swap_cards S, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_le_sum fun _ _ => pointwise _ _

/-- The two unique neighbours shared with u and w are different. They
account for exactly the two neighbours of v missing from J. -/
theorem served_seven (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hne : u ≠ w) (hs : v ∈ served G u w) :
    (links G (exterior G u ∩ exterior G w) v).card = 7 := by
  obtain ⟨hj, hm⟩ := served_location hG hr hne hs
  have hu := ((mem_exterior G).mp (mem_inter.mp hj).1).2
  have hw := ((mem_exterior G).mp (mem_inter.mp hj).2).2
  have hd : Disjoint (common G u v) (common G w v) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    exact eq_empty_iff_forall_notMem.mp hm z (mem_links.mpr ⟨(mem_common.mp hz).2,
      mem_common.mpr ⟨(mem_common.mp hz).1, (mem_common.mp hz').1⟩⟩)
  have he : links G (exterior G u ∩ exterior G w) v =
      G.neighborFinset v \ (common G u v ∪ common G w v) := by
    ext z
    simp only [mem_links, mem_inter, mem_exterior, mem_sdiff, mem_neighborFinset, mem_union,
      mem_common]
    constructor
    · exact fun h => ⟨h.1, fun e => e.elim (fun a => h.2.1.2 a.1) (fun a => h.2.2.2 a.1)⟩
    · rintro ⟨hvz, hn⟩
      exact ⟨hvz, ⟨fun e => hu (e ▸ hvz.symm), fun e => hn (.inl ⟨e, hvz⟩)⟩,
        fun e => hw (e ▸ hvz.symm), fun e => hn (.inr ⟨e, hvz⟩)⟩
  have hsub : common G u v ∪ common G w v ⊆ G.neighborFinset v :=
    union_subset inter_subset_right inter_subset_right
  have h1 : (common G u v).card = 1 := (mem_filter.mp (mem_inter.mp hs).1).2
  have h2 : (common G w v).card = 1 := (mem_filter.mp (mem_inter.mp hs).2).2
  rw [he, card_sdiff_of_subset hsub, card_neighborFinset_eq_degree, hr v,
    card_union_of_disjoint hd, h1, h2]

/-- In the core at v, u has degree eight. Its neighbour c has degree
six, so v and c share three neighbours. All three belong to J. -/
theorem served_three (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hne : u ≠ w) (hs : v ∈ served G u w) (hv : v ∉ high G) (hn : ¬ GoodRoot G v)
    {c : V} (hc : c ∈ common G u w) :
    (common G v c).card = 3 ∧ common G v c ⊆ exterior G u ∩ exterior G w := by
  obtain ⟨hj, hm⟩ := served_location hG hr hne hs
  obtain ⟨hvu, hu⟩ := (mem_exterior G).mp (mem_inter.mp hj).1
  have hw := ((mem_exterior G).mp (mem_inter.mp hj).2).2
  obtain ⟨huc, hwc⟩ := mem_common.mp hc
  constructor
  · let x : exterior G v := ⟨u, (mem_exterior G).mpr ⟨hvu.symm, fun e => hu e.symm⟩⟩
    have hcv : c ∈ exterior G v := (mem_exterior G).mpr
      ⟨fun e => hu (e ▸ huc), fun e => eq_empty_iff_forall_notMem.mp hm c (mem_links.mpr ⟨e, hc⟩)⟩
    let y : exterior G v := ⟨c, hcv⟩
    have h6 (a : exterior G v) : 6 ≤ (core G v).degree a := by
      have := cap hv ((mem_exterior G).mp a.property).1.symm
      have := degree_add_codegree hr v a
      omega
    have hx : (core G v).degree x = 8 := by
      have h1 : (common G v x).card = 1 := by
        rw [common, inter_comm]
        exact (mem_filter.mp (mem_inter.mp hs).1).2
      have := degree_add_codegree hr v x
      omega
    have hlow := (Ramsey310CappedCover.eight_neighbors (core G v)
      (core_triangleFree G hG.1 v) (first_core_edges hG hr v) h6 (missed_ceilings hG hr hn).2
      x (mem_filter.mpr ⟨mem_univ _, hx⟩)).1
    have hy : (core G v).degree y ≤ 6 :=
      (mem_filter.mp (hlow (((core G v).mem_neighborFinset x y).mpr huc))).2
    change (common G v y).card = 3
    have := h6 y
    have := degree_add_codegree hr v y
    omega
  · intro z hz
    obtain ⟨hvz, hcz⟩ := mem_common.mp hz
    exact mem_inter.mpr
      ⟨(mem_exterior G).mpr ⟨fun e => hu (e ▸ hvz.symm), fun e => no_tri hG huc e hcz⟩,
       (mem_exterior G).mpr ⟨fun e => hw (e ▸ hvz.symm), fun e => no_tri hG hwc e hcz⟩⟩

/-- The two roots give 24 mixed incidences. Their two seven-element
neighbourhoods in J overlap in at most three vertices. -/
theorem seven_overlaps (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hne : u ≠ w) {S C : Finset V} (h2 : S.card = 2)
    (hs : ∀ v ∈ S, v ∈ served G u w ∧ v ∉ high G ∧ ¬ GoodRoot G v)
    (hC : C ⊆ common G u w) (h4 : C.card = 4) :
    let J := exterior G u ∩ exterior G w
    7 ≤ ∑ q ∈ pairs C, (J ∩ common G q.1 q.2).card := by
  intro J
  have h24 : (∑ v ∈ S, ∑ c ∈ C, (J ∩ common G v c).card) = 24 := by
    calc
      _ = ∑ _v ∈ S, ∑ _c ∈ C, 3 := by
        refine sum_congr rfl fun v hv => sum_congr rfl fun c hc => ?_
        obtain ⟨hsv, hv', hn⟩ := hs v hv
        obtain ⟨h3, hsub⟩ := served_three hG hr hne hsv hv' hn (hC hc)
        rw [inter_eq_right.mpr hsub, h3]
      _ = 24 := by rw [sum_const, sum_const, h4, h2]; rfl
  have h14 : (∑ v ∈ S, (links G J v).card) = 14 := by
    calc
      _ = ∑ _v ∈ S, 7 := sum_congr rfl fun v hv => served_seven hG hr hne (hs v hv).1
      _ = 14 := by rw [sum_const, h2]; rfl
  have h3 : (∑ q ∈ pairs S, (J ∩ common G q.1 q.2).card) ≤ 3 := by
    calc
      _ ≤ ∑ _q ∈ pairs S, 3 := by
        refine sum_le_sum fun q hq => ?_
        obtain ⟨hp, hlt⟩ := mem_filter.mp hq
        exact (card_le_card inter_subset_right).trans
          (cap (hs q.1 (mem_product.mp hp).1).2.1 hlt.ne)
      _ = 3 := by rw [sum_const, pairs, card_product_filter_lt, h2]; rfl
  have := mixed_incidences G J C S
  omega

/-- The two common neighbours u and w are additional to the ones
counted inside the joint exterior. -/
private theorem add_diagonal (hne : u ≠ w) {a b : V}
    (ha : a ∈ common G u w) (hb : b ∈ common G u w) :
    2 + ((exterior G u ∩ exterior G w) ∩ common G a b).card ≤ (common G a b).card := by
  let J := exterior G u ∩ exterior G w
  have hs : {u, w} ⊆ common G a b :=
    insert_subset (mem_common.mpr ⟨(mem_common.mp ha).1.symm, (mem_common.mp hb).1.symm⟩)
      (singleton_subset_iff.mpr (mem_common.mpr ⟨(mem_common.mp ha).2.symm,
        (mem_common.mp hb).2.symm⟩))
  have hd : J ∩ common G a b ⊆ common G a b \ {u, w} := by
    intro z hz
    obtain ⟨hj, hc⟩ := mem_inter.mp hz
    obtain ⟨hu, hw⟩ := mem_inter.mp hj
    exact mem_sdiff.mpr ⟨hc, by
      simp [((mem_exterior G).mp hu).1, ((mem_exterior G).mp hw).1]⟩
  have h := card_sdiff_add_card_eq_card hs
  rw [card_pair_eq_two_iff.mpr hne] at h
  exact (Nat.add_comm _ _).le.trans ((Nat.add_le_add_right (card_le_card hd) _).trans_eq h)

/-- Every four common neighbours of a pair serving two distinct failed
roots outside the high endpoints contain a high pair. The four-set
itself witnesses codegree at least four for the serving pair. -/
theorem high_pair_in_four (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hne : u ≠ w) {v' : V} (hvv' : v ≠ v')
    (hs : v ∈ served G u w) (hs' : v' ∈ served G u w)
    (hv : v ∉ high G) (hv' : v' ∉ high G)
    (hn : ¬ GoodRoot G v) (hn' : ¬ GoodRoot G v')
    {C : Finset V} (hC : C ⊆ common G u w) (h4 : C.card = 4) :
    ∃ a ∈ C, ∃ b ∈ C, a < b ∧ 4 ≤ (common G a b).card := by
  have hS : ∀ z ∈ ({v, v'} : Finset V), z ∈ served G u w ∧ z ∉ high G ∧ ¬ GoodRoot G z := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact ⟨hs, hv, hn⟩
    · exact ⟨hs', hv', hn'⟩
  let J := exterior G u ∩ exterior G w
  have h7 := seven_overlaps hG hr hne (card_pair_eq_two_iff.mpr hvv') hS hC h4
  by_contra! hf
  have h6 : (∑ q ∈ pairs C, (J ∩ common G q.1 q.2).card) ≤ 6 := by
    calc
      _ ≤ ∑ _q ∈ pairs C, 1 := by
        refine sum_le_sum fun q hq => ?_
        obtain ⟨hp, hlt⟩ := mem_filter.mp hq
        obtain ⟨ha, hb⟩ := mem_product.mp hp
        have := hf q.1 ha q.2 hb hlt
        have := add_diagonal hne (hC ha) (hC hb)
        dsimp only [J]
        omega
      _ = 6 := by rw [sum_const, pairs, card_product_filter_lt, h4]; rfl
  exact (by decide : ¬ (7 : ℕ) ≤ 6) (h7.trans h6)

/-- The four edges form the cycle u,a,w,b,u. Both diagonals are
sorted high pairs, so their endpoints are distinct. The edges exclude
any coincidence between the two pairs. -/
def HasHighDiagonals (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ u w a b, (u, w) ∈ highPairs G ∧ (a, b) ∈ highPairs G ∧
    G.Adj u a ∧ G.Adj a w ∧ G.Adj w b ∧ G.Adj b u

/-- If every root fails and no four-cycle has two high diagonals, a
high pair serves at most one root outside the high endpoints. -/
theorem served_outside_bound (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (hd : ¬ HasHighDiagonals G)
    (hp : (u, w) ∈ highPairs G) : (served G u w \ high G).card ≤ 1 := by
  obtain ⟨hlt, hc⟩ := (mem_filter.mp hp).2
  obtain ⟨C, hC, h4⟩ := exists_subset_card_eq hc
  apply card_le_one_iff.mpr
  intro v v' hv hv'
  obtain ⟨hs, hv⟩ := mem_sdiff.mp hv
  obtain ⟨hs', hv'⟩ := mem_sdiff.mp hv'
  by_contra hne
  obtain ⟨a, ha, b, hb, hab, hhigh⟩ :=
    high_pair_in_four hG hr hlt.ne hne hs hs' hv hv' (hn v) (hn v') hC h4
  obtain ⟨hua, hwa⟩ := mem_common.mp (hC ha)
  obtain ⟨hub, hwb⟩ := mem_common.mp (hC hb)
  exact hd ⟨u, w, a, b, hp, mem_filter.mpr ⟨mem_univ _, hab, hhigh⟩, hua, hwa.symm, hwb, hub.symm⟩

/-- If every first root fails the 53/50 test, there are at least fourteen
unordered high pairs or a four-cycle with both diagonals high. -/
theorem fourteen_or_high_diagonals (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) :
    14 ≤ (highPairs G).card ∨ HasHighDiagonals G := by
  by_cases hd : HasHighDiagonals G
  · exact Or.inr hd
  left
  have hcover : univ \ high G ⊆ (highPairs G).biUnion fun p => served G p.1 p.2 \ high G := by
    intro v hv
    obtain ⟨p, hp, hs⟩ := mem_biUnion.mp (cover_outside hG hr hn hv)
    exact mem_biUnion.mpr ⟨p, hp, mem_sdiff.mpr ⟨hs, (mem_sdiff.mp hv).2⟩⟩
  have hout : (univ \ high G).card ≤ (highPairs G).card := by
    calc
      _ ≤ ∑ p ∈ highPairs G, (served G p.1 p.2 \ high G).card :=
        (card_le_card hcover).trans card_biUnion_le
      _ ≤ ∑ _p ∈ highPairs G, 1 :=
        sum_le_sum fun _ hp => served_outside_bound hG hr hn hd hp
      _ = _ := by simp
  have hpart := card_sdiff_add_card_eq_card (subset_univ (high G))
  rw [card_univ, Fintype.card_fin] at hpart
  have := endpoint_bound G
  omega

end AutoMath.Ramsey310HighDiagonals
