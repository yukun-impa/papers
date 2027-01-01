import AutoMath.Ramsey310EightStability
import AutoMath.Ramsey310PartnerRows

/-!
# A high pair with one endpoint on no other high pair

At a failed regular 53/50 root u with sole high partner w, the
codegree-one partners form an independent set of size at most five.
Three served roots outside the high endpoints would force a fourth
row of eight hits among fifteen vertices of codegree three with u.
These four rows must overlap too often.

Consequently a matching needs at least ten high pairs if every test
fails. This also excludes equality in the earlier eight-pair bound.
-/

open Finset SimpleGraph

namespace AutoMath.Ramsey310NinePairs

open Ramsey310SecondRoot Ramsey310RegularExterior Ramsey310HighPairs Ramsey310SixPairs
open Ramsey310SevenPairs Ramsey310EightStability Ramsey310PartnerRows
open Ramsey310FullRoot (V stable links mem_links swap_cards no_tri core_properties)
open Ramsey310PrivateMates (mates_in_wing)
open Ramsey310EightPairs (HighMatching ends unused_neighbor mate_count cover_count)
open Ramsey310UncappedPairs (eight_pairs served_mates)

variable {G : SimpleGraph V} [DecidableRel G.Adj] {u w x y : V}

/-! ## Covering by unused places -/

/-- At a matched endpoint the only possible high partner is its mate. -/
private theorem sole (hm : HighMatching G) {p : V × V} (hp : p ∈ highPairs G)
    (hx : x ∈ ends p) (hy : y ∉ ends p) :
    (common G x y).card ≤ 3 := by
  by_contra! h
  have forbid (q : V × V) (hq : q ∈ highPairs G) (h₁ : x ∈ ends q)
      (h₂ : y ∈ ends q) : False := by
    have hne : p ≠ q := by rintro rfl; exact hy h₂
    exact Finset.disjoint_left.mp (hm hp hq hne) hx h₁
  rcases lt_or_gt_of_ne (show x ≠ y by rintro rfl; exact hy hx) with hlt | hlt
  · exact forbid (x, y) (mem_filter.mpr ⟨mem_univ _, hlt, h⟩)
      (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
  rw [common, inter_comm] at h
  exact forbid (y, x) (mem_filter.mpr ⟨mem_univ _, hlt, h⟩)
    (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self _ _)

private theorem off_mate (hm : HighMatching G) (hp : (u, w) ∈ highPairs G) :
    ∀ b, b ≠ u → b ≠ w → (common G u b).card ≤ 3 :=
  fun _ hbu hbw => sole hm hp (mem_insert_self _ _) (by simp [ends, hbu, hbw])

private theorem wing_cover (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hm : HighMatching G) (hp : (u, w) ∈ highPairs G)
    {S : Finset V} (hs : S ⊆ partners G univ u) (hi : stable G S)
    (ht : ∀ x ∈ S, common G u x ⊆ wing G u w) :
    (wing G w u \ S).card ≤ ((wing G u w).card - S.card) * 3 := by
  refine unused_cover hG hr hs hi ht
    (fun _ hy => ⟨(mem_wing.mp hy).2, mates_in_wing hG hy⟩) ?_
  intro a ha
  have hua := (mem_wing.mp ha).1
  have haw : a ≠ w := by
    obtain ⟨c, hc⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 4) (mem_filter.mp hp).2.2)
    rintro rfl
    exact no_tri hG hua (mem_common.mp hc).1 (mem_common.mp hc).2
  have sub : links G (wing G w u) a ⊆ common G w a := by
    intro z hz
    obtain ⟨haz, hw⟩ := mem_links.mp hz
    exact mem_common.mpr ⟨(mem_wing.mp hw).1, haz⟩
  exact (card_le_card sub).trans
    (sole hm hp (mem_insert_of_mem (mem_singleton_self _)) (by simp [ends, hua.ne.symm, haw]))

private theorem five_needed {a b c : ℕ} (hu : a + c = 9) (hw : b + c = 9)
    (h4 : 4 ≤ c) (hle : 3 ≤ 9 - c) (he : b ≤ (a - 3) * 3) : c = 4 := by omega

private theorem four_impossible {a b c : ℕ} (hu : a + c = 9) (hw : b + c = 9)
    (hc : c = 4) (he : b - 1 ≤ (a - 4) * 3) : False := by omega

/-- Five places are necessary to leave room for an independent triple
and still cover the opposite wing. -/
theorem high_four (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (h8 : (highPairs G).card = 8)
    (hp : (u, w) ∈ highPairs G) : (common G u w).card = 4 := by
  obtain ⟨_, hm, h3, _⟩ := eight_saturation hG hr hn h8
  obtain ⟨hlt, h4⟩ := (mem_filter.mp hp).2
  change 4 ≤ (common G u w).card at h4
  let S := served G u w \ high G
  have hs : S ⊆ served G u w := sdiff_subset
  have hs3 : S.card = 3 := h3 (u, w) hp
  have hd : Disjoint (wing G w u) S := Finset.disjoint_left.mpr fun x hx h =>
    ((mem_exterior G).mp (mem_inter.mp (served_location hG hr hlt.ne (hs h)).1).2).2
      (mem_wing.mp hx).1
  have he := wing_cover hG hr hm hp (hs.trans inter_subset_left) (stable_of_eight hG hr hn h8 hp)
    (fun _ h => served_mates hG hr hlt.ne (hs h))
  simp only [sdiff_eq_self_of_disjoint hd, hs3] at he
  have hu := wing_size hr u w
  have hw := wing_size hr w u
  rw [common, inter_comm, ← common] at hw
  have hle : 3 ≤ 9 - (common G u w).card :=
    hs3.ge.trans ((card_le_card hs).trans (served_bound hG hr hlt.ne))
  exact five_needed hu hw h4 hle he

/-! ## Codegree-one partners at a failed root -/

/-- The 50 ceiling fails, so the eight core neighbours of x
contribute at least 24 cross edges. If x misses w, the local cap
forces every summand to be three. -/
theorem full_row (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hu : ¬ GoodRoot G u) (hc : ∀ b, b ≠ u → b ≠ w → (common G u b).card ≤ 3)
    (hx : x ∈ partners G univ u) (hwx : ¬ G.Adj w x) :
    ∀ b ∈ wing G x u, (common G u b).card = 3 := by
  have h1 : (common G u x).card = 1 := (mem_filter.mp hx).2
  let z : exterior G u := ⟨x, partner_exterior hG hr hx⟩
  have h8 : (core G u).degree z = 8 := by
    have h := degree_add_codegree hr u z
    change _ + (common G u x).card = 9 at h
    omega
  have h24 : 24 ≤ ∑ b ∈ wing G x u, (common G u b).card := by
    have h := (missed_ceilings hG hr hu).2 z h8
    rw [exterior_edges hG hr] at h
    change 50 < 18 + 9 * (common G u x).card + cross G u z at h
    change 24 ≤ ∑ b ∈ wing G z u, (common G u b).card
    rw [← core_neighbors, sum_map]
    have he := cross_sum hG u z
    exact le_trans (by omega) he.le
  have cap3 (b : V) (hb : b ∈ wing G x u) : (common G u b).card ≤ 3 := by
    have hxb := (mem_wing.mp hb).1
    have hbu : b ≠ u := by
      rintro rfl
      exact ((mem_exterior G).mp (partner_exterior hG hr hx)).2 hxb.symm
    have hbw : b ≠ w := by rintro rfl; exact hwx hxb.symm
    exact hc b hbu hbw
  apply (sum_eq_sum_iff_of_le cap3).mp
  refine le_antisymm (sum_le_sum cap3) ?_
  rw [sum_const, smul_eq_mul]
  have h := wing_size hr x u
  rw [common, inter_comm, ← common] at h
  omega

/-- A partner missing w has no edges to other partners. Two partners
seeing w cannot be adjacent either. -/
theorem partners_stable (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hu : ¬ GoodRoot G u) (hc : ∀ b, b ≠ u → b ≠ w → (common G u b).card ≤ 3) :
    stable G (partners G univ u) := by
  have sees {a b : V} (ha : a ∈ partners G univ u) (hb : b ∈ partners G univ u)
      (e : G.Adj a b) : G.Adj w a := by
    by_contra hwa
    have h := full_row hG hr hu hc ha hwa b
      (mem_wing.mpr ⟨e, ((mem_exterior G).mp (partner_exterior hG hr hb)).2⟩)
    have h1 : (common G u b).card = 1 := (mem_filter.mp hb).2
    omega
  intro a ha b hb e
  exact no_tri hG (sees ha hb e) (sees hb ha e.symm) e

/-- A partner in the opposite wing misses the served triple by full_row.
Adding it to the triple leaves only one place to cover four vertices. -/
theorem partner_misses (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (h8 : (highPairs G).card = 8)
    (hp : (u, w) ∈ highPairs G) (hx : x ∈ partners G univ u) : ¬ G.Adj w x := by
  intro hwx
  obtain ⟨_, hm, h3, _⟩ := eight_saturation hG hr hn h8
  have hne := (mem_filter.mp hp).2.1.ne
  let S := served G u w \ high G
  have hs : S ⊆ served G u w := sdiff_subset
  have hs3 : S.card = 3 := h3 (u, w) hp
  have miss (y : V) (hy : y ∈ S) : ¬ G.Adj w y :=
    ((mem_exterior G).mp (mem_inter.mp (served_location hG hr hne (hs hy)).1).2).2
  have hux := ((mem_exterior G).mp (partner_exterior hG hr hx)).2
  have hxb : x ∈ wing G w u := mem_wing.mpr ⟨hwx, hux⟩
  have sub := insert_subset hx (hs.trans inter_subset_left)
  have hi := partners_stable hG hr (hn u) (off_mate hm hp)
  have hi' : stable G (insert x S) := fun a ha b hb => hi a (sub ha) b (sub hb)
  have he := wing_cover hG hr hm hp sub hi' (by
    intro a ha
    rcases mem_insert.mp ha with rfl | h
    · exact mates_in_wing hG hxb
    exact served_mates hG hr hne (hs h))
  have hd : wing G w u \ insert x S = (wing G w u).erase x := by
    ext b
    rw [mem_sdiff, mem_insert, mem_erase]
    exact ⟨fun h => ⟨fun e => h.2 (.inl e), h.1⟩, fun h => ⟨h.2, fun e => e.elim h.1
      (fun hb => miss b hb (mem_wing.mp h.2).1)⟩⟩
  rw [hd, card_erase_of_mem hxb, card_insert_of_notMem (fun h => miss x h hwx), hs3] at he
  have hu := wing_size hr u w
  have hw := wing_size hr w u
  rw [common, inter_comm, ← common] at hw
  exact four_impossible hu hw (high_four hG hr hn h8 hp) he

/-- The vertices of codegree three with u. -/
def threes (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :=
  (exterior G u).filter fun b => (common G u b).card = 3

/-- There are 72 incidences from the nine neighbours of u into its
core. Charge two per vertex, refund one per partner and charge two
extra at any high partner. -/
theorem three_count_of_high (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hne : u ≠ w) (h4 : 4 ≤ (common G u w).card) :
    (threes G u).card ≤ (partners G univ u).card + 10 := by
  have hw : w ∈ exterior G u := by
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (common G u w).card by omega)
    exact (mem_exterior G).mpr ⟨hne.symm,
      fun e => no_tri hG e (mem_common.mp ha).1 (mem_common.mp ha).2⟩
  have h30 : (exterior G u).card = 30 := (core_properties hG (hr u)).1
  have h72 : (∑ b ∈ exterior G u, (common G u b).card) = 72 := by
    calc
      _ = ∑ b ∈ exterior G u, (links G (G.neighborFinset u) b).card :=
        sum_congr rfl fun _ _ => congrArg card (inter_comm _ _)
      _ = ∑ _a ∈ G.neighborFinset u, 8 :=
        (swap_cards _ _).trans (sum_congr rfl fun _ ha => eight_in_core hG hr ha)
      _ = 72 := by rw [sum_const, smul_eq_mul, card_neighborFinset_eq_degree, hr u]
  have step (b : V) (hb : b ∈ exterior G u) :
      2 + (if (common G u b).card = 3 then 1 else 0) + (if b = w then 2 else 0) ≤
        (common G u b).card + (if (common G u b).card = 1 then 1 else 0) := by
    have hpos : 0 < (common G u b).card := codegree_pos hG hr u ⟨b, hb⟩
    by_cases he : b = w
    · subst b
      split_ifs <;> omega
    rw [ite_eq_right he]
    split_ifs <;> omega
  have h := sum_le_sum step
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_ite_eq', ite_eq_left hw,
    h72, ← sum_filter, ← sum_filter, sum_const, sum_const, sum_const, h30] at h
  simp only [smul_eq_mul, mul_one] at h
  have sub : partners G (exterior G u) u ⊆ partners G univ u :=
    filter_subset_filter _ (subset_univ _)
  have := card_le_card sub
  unfold partners at this
  unfold threes partners
  omega

theorem three_count (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hp : (u, w) ∈ highPairs G) :
    (threes G u).card ≤ (partners G univ u).card + 10 :=
  three_count_of_high hG hr (mem_filter.mp hp).2.1.ne (mem_filter.mp hp).2.2

/-- A failed root with at most one high partner has at most five
codegree-one partners. -/
theorem five_partners (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hu : ¬ GoodRoot G u) (hc : ∀ b, b ≠ u → b ≠ w → (common G u b).card ≤ 3) :
    (partners G univ u).card ≤ 5 :=
  five_of_stable hG hr Subset.rfl (partners_stable hG hr hu hc)

theorem six_partners (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (h8 : (highPairs G).card = 8)
    (hp : (u, w) ∈ highPairs G) : (partners G univ u).card ≤ 6 := by
  have hm := (eight_saturation hG hr hn h8).2.1
  exact (five_partners hG hr (hn u) (off_mate hm hp)).trans (by decide)

theorem eight_hits (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hu : ¬ GoodRoot G u) (hc : ∀ b, b ≠ u → b ≠ w → (common G u b).card ≤ 3)
    (hx : x ∈ partners G univ u) (hwx : ¬ G.Adj w x) :
    (links G (threes G u) x).card = 8 := by
  have hf := full_row hG hr hu hc hx hwx
  have he : links G (threes G u) x = wing G x u := by
    ext b
    constructor
    · intro hb
      obtain ⟨hxb, h⟩ := mem_links.mp hb
      exact mem_wing.mpr ⟨hxb, ((mem_exterior G).mp (mem_filter.mp h).1).2⟩
    intro hb
    obtain ⟨hxb, hub⟩ := mem_wing.mp hb
    have hne : b ≠ u := by
      rintro rfl
      exact ((mem_exterior G).mp (partner_exterior hG hr hx)).2 hxb.symm
    exact mem_links.mpr ⟨hxb, mem_filter.mpr ⟨(mem_exterior G).mpr ⟨hne, hub⟩, hf _ hb⟩⟩
  rw [he]
  have h := wing_size hr x u
  rw [common, inter_comm, ← common] at h
  have h1 : (common G u x).card = 1 := (mem_filter.mp hx).2
  omega

/-! ## Three outside rows force a fourth -/

/-- If all the other partners see w then the five mates exhaust
the u-wing. A point of the opposite wing outside the partners
would have to see an unused mate. -/
private theorem fourth_row (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hne : u ≠ w) (h4 : 4 ≤ (common G u w).card)
    (hi : stable G (partners G univ u)) (h5 : (partners G univ u).card = 5)
    {F : Finset V} (hs : F ⊆ served G u w) (h3 : F.card = 3) :
    ∃ x ∈ partners G univ u, x ∉ F ∧ ¬ G.Adj w x := by
  let Q := partners G univ u
  have hq : F ⊆ Q := hs.trans inter_subset_left
  by_contra! hall
  let T := Q.biUnion (common G u)
  have sub : T ⊆ wing G u w := by
    intro a ha
    obtain ⟨x, hx, hxa⟩ := mem_biUnion.mp ha
    by_cases hf : x ∈ F
    · exact served_mates hG hr hne (hs hf) hxa
    exact mates_in_wing hG (mem_wing.mpr ⟨hall x hx hf,
      ((mem_exterior G).mp (partner_exterior hG hr hx)).2⟩) hxa
  have hT : T.card = 5 := (mate_count hG hr (show Q ⊆ partners G univ u from Subset.rfl)).trans h5
  have hu := wing_size hr u w
  have hw := wing_size hr w u
  rw [common, inter_comm, ← common] at hw
  have he := eq_of_subset_of_card_le sub (by omega)
  have hw5 : (wing G w u).card = 5 := by rw [he] at hT; omega
  have few : (Q \ F).card = 2 := by rw [card_sdiff_of_subset hq, h3, show Q.card = 5 from h5]
  obtain ⟨y, hy, hy'⟩ := exists_mem_notMem_of_card_lt_card
    (show (Q \ F).card < (wing G w u).card by omega)
  obtain ⟨hwy, huy⟩ := mem_wing.mp hy
  have hyn : y ∉ Q := fun h => hy' (mem_sdiff.mpr ⟨h, fun hf =>
    ((mem_exterior G).mp (partner_exterior hG hr (mem_inter.mp (hs hf)).2)).2 hwy⟩)
  obtain ⟨a, ha, ha'⟩ := unused_neighbor hG hr (show Q ⊆ partners G univ u from Subset.rfl)
    hi hyn huy
  exact ha' (he.symm.subset (mates_in_wing hG hy ha))

/-- If w is the only other vertex of codegree at least four with a
failed root u, the pair serves at most two roots outside the high
endpoints. The endpoints may be in either order. -/
theorem served_outside_le_two (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hu : ¬ GoodRoot G u) (hne : u ≠ w) (h4 : 4 ≤ (common G u w).card)
    (honly : ∀ b, b ≠ u → 4 ≤ (common G u b).card → b = w) :
    (served G u w \ high G).card ≤ 2 := by
  have hc (b : V) (hbu : b ≠ u) (hbw : b ≠ w) : (common G u b).card ≤ 3 := by
    by_contra! h
    exact hbw (honly b hbu h)
  by_contra! h
  obtain ⟨F, hf, h3⟩ := exists_subset_card_eq
    (show 3 ≤ (served G u w \ high G).card from h)
  have hs : F ⊆ served G u w := hf.trans sdiff_subset
  have hout (x : V) (hx : x ∈ F) : x ∉ high G := (mem_sdiff.mp (hf hx)).2
  have hits (x : V) (hx : x ∈ F) : (links G (threes G u) x).card = 8 := by
    obtain ⟨ha, hb⟩ := mem_inter.mp (hs hx)
    exact eight_hits hG hr hu hc ha ((mem_exterior G).mp (partner_exterior hG hr hb)).2
  -- Three rows give 24 hits and at most nine overlaps.
  have hd : Disjoint F (high G) := Finset.disjoint_left.mpr fun x hx => hout x hx
  have lower := (row_bounds hits (by simp [Finset.disjoint_iff_inter_eq_empty.mp hd])).1
  rw [h3] at lower
  change 24 ≤ (threes G u).card + 9 at lower
  have upper := three_count_of_high hG hr hne h4
  have hp := five_partners hG hr hu hc
  have h5 : (partners G univ u).card = 5 := by omega
  -- Four rows in at most fifteen places need 19 overlaps, but only 18 are possible.
  obtain ⟨x, hx, hxf, hwx⟩ := fourth_row hG hr hne h4 (partners_stable hG hr hu hc) h5 hs h3
  have hits' (y : V) (hy : y ∈ insert x F) : (links G (threes G u) y).card = 8 := by
    rcases mem_insert.mp hy with rfl | hy
    · exact eight_hits hG hr hu hc hx hwx
    exact hits y hy
  have sub : insert x F ∩ high G ⊆ {x} := by
    intro y hy
    obtain ⟨hy, hh⟩ := mem_inter.mp hy
    exact mem_singleton.mpr ((mem_insert.mp hy).resolve_right fun hf => hout y hf hh)
  have four := (row_bounds hits' ((card_le_card sub).trans_eq (card_singleton _))).2
  rw [card_insert_of_notMem hxf, h3] at four
  change 64 ≤ 3 * (threes G u).card + 18 at four
  omega

/-- Each pair in a matching accounts for its two endpoints and at
most two further roots in the regular 53/50 covering. -/
theorem ten_pairs_of_matching (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (hm : HighMatching G) : 10 ≤ (highPairs G).card := by
  have two (p : V × V) (hp : p ∈ highPairs G) : (served G p.1 p.2 \ high G).card ≤ 2 := by
    obtain ⟨hlt, h4⟩ := (mem_filter.mp hp).2
    apply served_outside_le_two hG hr (hn p.1) hlt.ne h4
    intro b hbu hb
    by_contra hbw
    exact (off_mate hm hp b hbu hbw).not_gt hb
  have hs := sum_le_sum two
  rw [sum_const, smul_eq_mul] at hs
  have := cover_count hG hr hn
  have := endpoint_bound G
  omega

/-- Eight pairs would form a matching, which now needs at least ten. -/
theorem exclude_eight (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (h8 : (highPairs G).card = 8) : False := by
  have := ten_pairs_of_matching hG hr hn (eight_saturation hG hr hn h8).2.1
  omega

/-- Without a codegree, matching or census hypothesis, failure of all
regular 53/50 tests forces at least nine high pairs. -/
theorem nine_pairs (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) : 9 ≤ (highPairs G).card := by
  have := eight_pairs hG hr hn
  by_contra! h
  exact exclude_eight hG hr hn (by omega)

end AutoMath.Ramsey310NinePairs
