import AutoMath.Ramsey310TenEquality

/-!
# Complete cross edges between matched high pairs in the regular 53/50 case

Use the sorted high pairs themselves as vertices. The neighbours of a pair
are exactly the high pairs internal to its common neighbourhood. Two failed
outside roots give both a transversal bound and three linear inequalities
for the overlap count there. A separate argument at both endpoints
excludes two such roots for an isolated high pair. Consequently there
are at least eleven high pairs, and at least fourteen in a matching.
-/

open Finset SimpleGraph

namespace AutoMath.Ramsey310PairQuotient

open Ramsey310SecondRoot Ramsey310RegularExterior Ramsey310HighPairs
open Ramsey310SixPairs Ramsey310SevenPairs Ramsey310HighDiagonals
open Ramsey310FullRoot (V links mem_links swap_cards swap_links no_tri)
open Ramsey310EightPairs (ends HighMatching matching_internal)
open Ramsey310UncappedPairs (weight served_mates)
open Ramsey310TenPairs (highMates mem_highMates pair_mates)
open Ramsey310TenEquality (ten_equality)

variable {G : SimpleGraph V} [DecidableRel G.Adj] {p q : V × V} {u w : V}

/-- Neighbour set in the graph on the sorted high pairs. -/
def around (G : SimpleGraph V) [DecidableRel G.Adj] (p : V × V) :=
  internal G (common G p.1 p.2)

theorem mem_around : q ∈ around G p ↔ q ∈ highPairs G ∧
    G.Adj p.1 q.1 ∧ G.Adj p.2 q.1 ∧ G.Adj p.1 q.2 ∧ G.Adj p.2 q.2 := by
  simp only [around, internal, pairs, highPairs, mem_inter, mem_filter, mem_product,
    mem_common, mem_univ]
  tauto

theorem reverse (hp : p ∈ highPairs G) (h : q ∈ around G p) : p ∈ around G q := by
  obtain ⟨_, ha, hb, hc, hd⟩ := mem_around.mp h
  exact mem_around.mpr ⟨hp, ha.symm, hc.symm, hb.symm, hd.symm⟩

theorem no_loop (G : SimpleGraph V) [DecidableRel G.Adj] (p : V × V) : p ∉ around G p :=
  fun h => G.irrefl (mem_around.mp h).2.1

/-- Adjacent pairs have no common neighbour. -/
theorem no_triangle (hG : IsRamsey310 G) (h : q ∈ around G p) :
    Disjoint (around G p) (around G q) :=
  Finset.disjoint_left.mpr fun _ ha hb =>
    no_tri hG (mem_around.mp h).2.1 (mem_around.mp ha).2.1 (mem_around.mp hb).2.1

private theorem off_mate (hm : HighMatching G)
    (hw : w ∈ highMates G u) (b : V) (hbu : b ≠ u) (hbw : b ≠ w) :
    (common G u b).card ≤ 3 := by
  have h1 : (highMates G u).card ≤ 1 := by
    rw [Ramsey310TenPairs.incident_card]
    apply card_le_one_iff.mpr
    intro a c ha hc
    obtain ⟨ha, hua⟩ := mem_filter.mp ha
    obtain ⟨hc, huc⟩ := mem_filter.mp hc
    by_contra hne
    exact Finset.disjoint_left.mp (hm ha hc hne) hua huc
  by_contra! h
  exact hbw (card_le_one_iff.mp h1 (mem_highMates.mpr ⟨hbu.symm, h⟩) hw)

/-- Two different pairs have at most one common neighbour. Two would
supply four common neighbours of the first endpoints, forcing another
high mate at each. -/
theorem no_square (hm : HighMatching G)
    (hp : p ∈ highPairs G) (hq : q ∈ highPairs G) (hne : p ≠ q) :
    (around G p ∩ around G q).card ≤ 1 := by
  have miss : q.1 ∉ ends p := fun h =>
    Finset.disjoint_left.mp (hm hp hq hne) h (mem_insert_self _ _)
  have bound := off_mate hm (pair_mates hp).1 q.1
    (fun e => miss (mem_insert.mpr (.inl e)))
    (fun e => miss (mem_insert.mpr (.inr (mem_singleton.mpr e))))
  have sub : around G p ∩ around G q ⊆ internal G (common G p.1 q.1) := by
    intro a ha
    obtain ⟨hpa, hqa⟩ := mem_inter.mp ha
    obtain ⟨hh, h₁, _, h₂, _⟩ := mem_around.mp hpa
    obtain ⟨_, h₃, _, h₄, _⟩ := mem_around.mp hqa
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_common.mpr ⟨h₁, h₃⟩, mem_common.mpr ⟨h₂, h₄⟩⟩, (mem_filter.mp hh).2.1⟩, hh⟩
  have := card_le_card sub
  have := matching_internal hm (common G p.1 q.1)
  omega

/-- Delete the smaller endpoint of every internal high pair. Four
survivors would contain an internal high pair with both ends intact. -/
theorem degree_lower (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (hne : u ≠ w)
    (h2 : (served G u w \ high G).card = 2) :
    (common G u w).card - 3 ≤ (around G (u, w)).card := by
  obtain ⟨s, t, hst, he⟩ := card_eq_two.mp h2
  have hs := mem_sdiff.mp (he.symm.subset (mem_insert_self s {t}))
  have ht := mem_sdiff.mp (he.symm.subset (mem_insert_of_mem (mem_singleton_self t)))
  let C := common G u w
  let T := (around G (u, w)).image Prod.fst
  have small : (C \ T).card ≤ 3 := by
    by_contra! h
    obtain ⟨D, hD, h4⟩ := exists_subset_card_eq (show 4 ≤ (C \ T).card from h)
    obtain ⟨a, ha, b, hb, hab, hc⟩ := high_pair_in_four hG hr hne hst hs.1 ht.1
      hs.2 ht.2 (hn s) (hn t) (hD.trans sdiff_subset) h4
    have hi : (a, b) ∈ around G (u, w) := mem_inter.mpr
      ⟨mem_filter.mpr ⟨mem_product.mpr ⟨(mem_sdiff.mp (hD ha)).1,
        (mem_sdiff.mp (hD hb)).1⟩, hab⟩, mem_filter.mpr ⟨mem_univ _, hab, hc⟩⟩
    exact (mem_sdiff.mp (hD ha)).2 (mem_image_of_mem Prod.fst hi)
  have hi : (C ∩ T).card ≤ (around G (u, w)).card :=
    (card_le_card inter_subset_right).trans card_image_le
  have := card_sdiff_add_card_inter C T
  change C.card - 3 ≤ _
  omega

/-! ## Mixed incidences on the entire common set -/

/-- Two more supporting inequalities for a column with m links into
the common set and t links into the two served roots. -/
theorem column (m t : ℕ) (hm : m ≤ 6) (ht : t ≤ 2) :
    2 * (m * t) ≤ m.choose 2 + 3 * t + 4 * t.choose 2 ∧
    3 * (m * t) ≤ 2 * m.choose 2 + 4 * t + 4 * t.choose 2 := by
  interval_cases t <;> interval_cases m <;> decide

/-- Count overlapping rows at the vertices of J. -/
def overlaps (G : SimpleGraph V) [DecidableRel G.Adj] (J C : Finset V) :=
  ∑ q ∈ pairs C, (J ∩ common G q.1 q.2).card

private theorem columns (G : SimpleGraph V) [DecidableRel G.Adj] (J C S : Finset V)
    (hc : C.card ≤ 6) (hs : S.card = 2) :
    let M := ∑ v ∈ S, ∑ c ∈ C, (J ∩ common G v c).card
    let T := ∑ v ∈ S, (links G J v).card
    2 * M ≤ overlaps G J C + 3 * T + 4 * overlaps G J S ∧
    3 * M ≤ 2 * overlaps G J C + 4 * T + 4 * overlaps G J S := by
  intro M T
  have he (v c : V) : J ∩ common G v c = links G (links G J v) c := by
    ext z
    simp only [mem_inter, mem_common, mem_links]
    tauto
  have hm : M = ∑ z ∈ J, (links G C z).card * (links G S z).card := by
    unfold M
    simp_rw [he, swap_cards C]
    exact swap_links S J (fun z => (links G C z).card)
  have step (z : V) := column (links G C z).card (links G S z).card
    ((card_le_card inter_subset_right).trans hc) ((card_le_card inter_subset_right).trans_eq hs)
  have h₂ := sum_le_sum (s := J) fun z _ => (step z).1
  have h₃ := sum_le_sum (s := J) fun z _ => (step z).2
  rw [← mul_sum, ← hm, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    duplicates, duplicates, swap_cards J S] at h₂
  rw [← mul_sum, ← hm, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    ← mul_sum, duplicates, duplicates, swap_cards J S] at h₃
  exact ⟨h₂, h₃⟩

/-- Retain the number r of shared neighbours of the two roots in J.
The three lower bounds attain the balanced column minima for every
h = 4,5,6 and r = 0,1,2,3. -/
theorem overlap_bounds (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (hne : u ≠ w) {S : Finset V}
    (hs : S ⊆ served G u w \ high G) (h2 : S.card = 2)
    (hc : (common G u w).card ≤ 6) :
    let J := exterior G u ∩ exterior G w
    let h := (common G u w).card
    let r := overlaps G J S
    let d := overlaps G J (common G u w)
    r ≤ 3 ∧ 6 * h ≤ d + 14 + r ∧ 12 * h ≤ d + 42 + 4 * r ∧
      9 * h ≤ d + 28 + 2 * r := by
  intro J h r d
  have hm : (∑ v ∈ S, ∑ c ∈ common G u w, (J ∩ common G v c).card) = 6 * h := by
    calc
      _ = ∑ _v ∈ S, ∑ _c ∈ common G u w, 3 := by
        refine sum_congr rfl fun v hv => sum_congr rfl fun c hmem => ?_
        obtain ⟨hsv, hv'⟩ := mem_sdiff.mp (hs hv)
        obtain ⟨h3, hsub⟩ := served_three hG hr hne hsv hv' (hn v) hmem
        rw [inter_eq_right.mpr hsub, h3]
      _ = _ := by rw [sum_const, sum_const, h2, smul_eq_mul, smul_eq_mul]; unfold h; omega
  have ht : (∑ v ∈ S, (links G J v).card) = 14 := by
    calc
      _ = ∑ _v ∈ S, 7 := sum_congr rfl fun _ hv => served_seven hG hr hne (mem_sdiff.mp (hs hv)).1
      _ = 14 := by rw [sum_const, h2]; rfl
  have hr3 : r ≤ 3 := by
    calc
      _ ≤ ∑ _q ∈ pairs S, 3 := by
        refine sum_le_sum fun q hq => ?_
        obtain ⟨hp, hlt⟩ := mem_filter.mp hq
        exact (card_le_card inter_subset_right).trans
          (cap (mem_sdiff.mp (hs (mem_product.mp hp).1)).2 hlt.ne)
      _ = 3 := by rw [sum_const, pairs, card_product_filter_lt, h2]; rfl
  have h₁ := mixed_incidences G J (common G u w) S
  have h₂ := columns G J (common G u w) S hc h2
  dsimp only at h₂
  rw [hm, ht] at h₁ h₂
  change 6 * h ≤ d + 14 + r at h₁
  exact ⟨hr3, h₁, by unfold d r; omega, by unfold d r; omega⟩

/-- The two endpoints of p already contribute two to every codegree
inside C. The remaining budget is one per pair plus the weights of
the quotient neighbours. -/
theorem overlap_budget (G : SimpleGraph V) [DecidableRel G.Adj] (hne : u ≠ w) :
    let C := common G u w
    overlaps G (exterior G u ∩ exterior G w) C ≤
      C.card.choose 2 + ∑ q ∈ around G (u, w), weight G q := by
  intro C
  let J := exterior G u ∩ exterior G w
  have step (q : V × V) (hq : q ∈ pairs C) :
      (J ∩ common G q.1 q.2).card ≤ 1 + if q ∈ highPairs G then weight G q else 0 := by
    obtain ⟨hab, hlt⟩ := mem_filter.mp hq
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    obtain ⟨hua, hwa⟩ := mem_common.mp ha
    obtain ⟨hub, hwb⟩ := mem_common.mp hb
    have hs : {u, w} ⊆ common G q.1 q.2 :=
      insert_subset (mem_common.mpr ⟨hua.symm, hub.symm⟩)
        (singleton_subset_iff.mpr (mem_common.mpr ⟨hwa.symm, hwb.symm⟩))
    have sub : J ∩ common G q.1 q.2 ⊆ common G q.1 q.2 \ {u, w} := by
      intro z hz
      obtain ⟨hj, h⟩ := mem_inter.mp hz
      obtain ⟨hu, hw⟩ := mem_inter.mp hj
      exact mem_sdiff.mpr ⟨h, by
        simp [((mem_exterior G).mp hu).1, ((mem_exterior G).mp hw).1]⟩
    refine (card_le_card sub).trans ?_
    rw [card_sdiff_of_subset hs, card_pair_eq_two_iff.mpr hne]
    simp only [highPairs, mem_filter, mem_univ, true_and, hlt, weight]
    split <;> omega
  have hi : (pairs C).filter (· ∈ highPairs G) = around G (u, w) := by
    ext
    simp [around, internal, C]
  have := sum_le_sum step
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← sum_filter, hi,
    show (pairs C).card = C.card.choose 2 from card_product_filter_lt] at this
  exact this

/-- The lower bound is 1, 3, 5 at h = 4, 5, 6 respectively. This
local version needs no upper bound on codegrees of the neighbours. -/
theorem local_constraints (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (hm : HighMatching G)
    (hp : p ∈ highPairs G) (h2 : (served G p.1 p.2 \ high G).card = 2) :
    let h := (common G p.1 p.2).card
    let d := (around G p).card
    4 ≤ h ∧ h ≤ 6 ∧ h - 3 ≤ d ∧ d ≤ h / 2 ∧
      2 * h - 7 ≤ ∑ q ∈ around G p, weight G q := by
  intro h d
  have hne := (mem_filter.mp hp).2.1.ne
  have h4 : 4 ≤ h := (mem_filter.mp hp).2.2
  have hlo : h - 3 ≤ d := degree_lower hG hr hn hne h2
  have hhi : 2 * d ≤ h := matching_internal hm _
  have h6 : h ≤ 6 := by omega
  refine ⟨h4, h6, hlo, by omega, ?_⟩
  let J := exterior G p.1 ∩ exterior G p.2
  let D := overlaps G J (common G p.1 p.2)
  have hD : 6 * h ≤ D + 17 ∧ 9 * h ≤ D + 34 := by
    obtain ⟨hr3, h₁, _, h₃⟩ := overlap_bounds hG hr hn hne Subset.rfl h2 h6
    unfold D J h
    omega
  have hu : D ≤ h.choose 2 + ∑ q ∈ around G p, weight G q := overlap_budget G hne
  have : h = 4 ∨ h = 5 ∨ h = 6 := by omega
  rcases this with e | e | e <;> rw [e] at hD hu ⊢
  · change D ≤ 6 + _ at hu
    omega
  · change D ≤ 10 + _ at hu
    omega
  · change D ≤ 15 + _ at hu
    omega

/-- The quotient constraints from equality at ten, without a matching,
codegree, edge floor or census assumption. -/
theorem ten_quotient (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (h10 : (highPairs G).card = 10) :
    ∀ p ∈ highPairs G,
      (let h := (common G p.1 p.2).card
       let d := (around G p).card
       4 ≤ h ∧ h ≤ 6 ∧ h - 3 ≤ d ∧ d ≤ h / 2 ∧
         2 * h - 7 ≤ ∑ q ∈ around G p, weight G q) ∧
      (∀ q ∈ around G p, p ∈ around G q ∧ Disjoint (around G p) (around G q)) ∧
      ∀ q ∈ highPairs G, p ≠ q → (around G p ∩ around G q).card ≤ 1 := by
  obtain ⟨_, hm, h2, _⟩ := ten_equality hG hr hn h10
  intro p hp
  exact ⟨local_constraints hG hr hn hm hp (h2 p hp),
    fun _ h => ⟨reverse hp h, no_triangle hG h⟩,
    fun _ hq => no_square hm hp hq⟩

/-! ## Full rows at the two high endpoints -/

open Ramsey310NinePairs (threes full_row five_partners eight_hits)
open Ramsey310FullRoot (stable core_properties)
open Ramsey310EightPairs (mate_count unused_neighbor)
open Ramsey310NinePairs (three_count_of_high partners_stable)

/-- For a served s, its mate a at u sees three vertices of the w-wing.
None can be a partner of u, since s already uses a. The mate b of s
at w is a fourth nonpartner, missed by a. -/
theorem four_nonpartners (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (hne : u ≠ w)
    (hu : ∀ y, y ≠ u → y ≠ w → (common G u y).card ≤ 3)
    (hw : ∀ y, y ≠ w → y ≠ u → (common G w y).card ≤ 3)
    {s : V} (hs : s ∈ served G u w) :
    let R := wing G w u \ partners G univ u
    4 ≤ R.card ∧ (R.card = 4 → ∀ z ∈ R, ¬ G.Adj s z →
      ∀ a ∈ common G u s, G.Adj a z) := by
  intro R
  obtain ⟨hsu, hsw⟩ := mem_inter.mp hs
  have hus := ((mem_exterior G).mp (partner_exterior hG hr hsu)).2
  have hws := ((mem_exterior G).mp (partner_exterior hG hr hsw)).2
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (common G u s).card by
    rw [show (common G u s).card = 1 from (mem_filter.mp hsu).2]; decide)
  obtain ⟨b, hb⟩ := card_pos.mp (show 0 < (common G w s).card by
    rw [show (common G w s).card = 1 from (mem_filter.mp hsw).2]; decide)
  have hau := served_mates hG hr hne hs ha
  have hbw := served_mates hG hr hne.symm (mem_inter.mpr ⟨hsw, hsu⟩) hb
  obtain ⟨hua, hsa⟩ := mem_common.mp ha
  have hsb := (mem_common.mp hb).2
  have h3a : (common G w a).card = 3 :=
    full_row hG hr (hn w) hw hsw hus a
      (mem_wing.mpr ⟨hsa, (mem_wing.mp hau).2⟩)
  have h3b : (common G u b).card = 3 :=
    full_row hG hr (hn u) hu hsu hws b
      (mem_wing.mpr ⟨hsb, (mem_wing.mp hbw).2⟩)
  have sub : insert b (common G w a) ⊆ wing G w u \ partners G univ u := by
    refine insert_subset (mem_sdiff.mpr ⟨hbw, fun h => ?_⟩) ?_
    · have : (common G u b).card = 1 := (mem_filter.mp h).2
      omega
    intro y hy
    obtain ⟨hwy, hay⟩ := mem_common.mp hy
    refine mem_sdiff.mpr ⟨mem_wing.mpr ⟨hwy, fun e => no_tri hG hua e hay⟩, fun h => ?_⟩
    have he : y = s := card_le_one_iff.mp (one_per_neighbor hG hr hua univ)
      (mem_links.mpr ⟨hay, h⟩) (mem_links.mpr ⟨hsa.symm, hsu⟩)
    exact hws (he ▸ hwy)
  have hmiss : b ∉ common G w a := fun h => no_tri hG hsa hsb (mem_common.mp h).2
  have size : (insert b (common G w a)).card = 4 := by rw [card_insert_of_notMem hmiss, h3a]
  refine ⟨size.ge.trans (card_le_card sub), ?_⟩
  intro h4 z hz hsz a' ha'
  have eq : insert b (common G w a) = R := eq_of_subset_of_card_le sub (h4.trans size.symm).le
  have e : a' = a := card_le_one_iff.mp
    (show (common G u s).card = 1 from (mem_filter.mp hsu).2).le ha' ha
  rw [e]
  exact (mem_common.mp ((mem_insert.mp (eq.symm.subset hz)).resolve_left
    (fun he => hsz (he.symm ▸ hsb)))).2

/-- The three-set bound in ambient coordinates. The pairwise intersections
are measured in G, while the independent set of doubly covered vertices
lies in the exterior of u. -/
private theorem three_rows (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    {D : Finset V} (hd : D ⊆ exterior G u) {s t x : V}
    (hs : s ∉ high G) (ht : t ∉ high G) (hst : s ≠ t) (hsx : s ≠ x) (htx : t ≠ x)
    (a : (links G D s).card = 8) (b : (links G D t).card = 8)
    (c : (links G D x).card = 8) : 16 ≤ D.card := by
  let A := links G D s
  let B := links G D t
  let C := links G D x
  let E := (A ∩ B) ∪ ((A ∪ B) ∩ C)
  have sub : A ∪ B ∪ C ⊆ D :=
    union_subset (union_subset inter_subset_right inter_subset_right) inter_subset_right
  have he : E ⊆ exterior G u :=
    (union_subset (inter_subset_left.trans inter_subset_right)
      (inter_subset_right.trans inter_subset_right)).trans hd
  have hi : stable G E := by
    intro i hi j hj
    simp only [E, union_inter_distrib_right, mem_union, mem_inter] at hi hj
    have row {v : V} (h : i ∈ links G D v) (k : j ∈ links G D v) : ¬ G.Adj i j :=
      no_tri hG (mem_links.mp h).1 (mem_links.mp k).1
    rcases hi with ⟨ia, ib⟩ | ⟨ia, ic⟩ | ⟨ib, ic⟩ <;>
      rcases hj with ⟨ja, jb⟩ | ⟨ja, jc⟩ | ⟨jb, jc⟩ <;>
      first | exact row ia ja | exact row ib jb | exact row ic jc
  have bound := (core_properties hG (hr u)).2.2 E he hi
  have pair {v y : V} (hv : v ∉ high G) (hne : v ≠ y) :
      (links G D v ∩ links G D y).card ≤ 3 :=
    (card_le_card (inter_subset_inter inter_subset_left inter_subset_left)).trans (cap hv hne)
  have ab : (A ∩ B).card ≤ 3 := pair hs hst
  have ac : (A ∩ C).card ≤ 3 := pair hs hsx
  have bc : (B ∩ C).card ≤ 3 := pair ht htx
  have h₁ := card_union_add_card_inter A B
  have h₂ := card_union_add_card_inter (A ∪ B) C
  have h₃ := card_union_add_card_inter (A ∩ B) ((A ∪ B) ∩ C)
  have h₄ := card_union_add_card_inter (A ∩ C) (B ∩ C)
  have eq : (A ∩ B) ∩ ((A ∪ B) ∩ C) = (A ∩ C) ∩ (B ∩ C) := by
    ext
    simp only [mem_inter, mem_union]
    tauto
  rw [eq] at h₃
  rw [← union_inter_distrib_right] at h₄
  unfold E at bound
  change A.card = 8 at a
  change B.card = 8 at b
  change C.card = 8 at c
  have := card_le_card sub
  omega

/-- A nonpartner z missed by both served roots sees both their mates
when R has size four. Exchanging mates gives a third common neighbour
of u and z. Thus z is a three outside the two full rows. -/
private theorem extra_three (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (hne : u ≠ w) (h4 : 4 ≤ (common G u w).card)
    (hu : ∀ y, y ≠ u → y ≠ w → (common G u y).card ≤ 3)
    (hw : ∀ y, y ≠ w → y ≠ u → (common G w y).card ≤ 3)
    {S : Finset V} (hs : S ⊆ served G u w) (h2 : S.card = 2)
    (hR : (wing G w u \ partners G univ u).card = 4) :
    ∃ z ∈ threes G u, ∀ v ∈ S, ¬ G.Adj v z := by
  let R := wing G w u \ partners G univ u
  have hsu : S ⊆ partners G univ u := hs.trans inter_subset_left
  have hsw : S ⊆ partners G univ w := hs.trans inter_subset_right
  obtain ⟨z, hz, hm⟩ := exists_mem_notMem_of_card_lt_card
    (show (S.biUnion (common G w)).card < R.card by
      rw [mate_count hG hr hsw, h2, show R.card = 4 from hR]; decide)
  obtain ⟨hzB, hzQ⟩ := mem_sdiff.mp hz
  obtain ⟨hwz, huz⟩ := mem_wing.mp hzB
  have miss (v : V) (hv : v ∈ S) : ¬ G.Adj v z :=
    fun e => hm (mem_biUnion.mpr ⟨v, hv, mem_common.mpr ⟨hwz, e⟩⟩)
  have sub : S.biUnion (common G u) ⊆ common G u z := by
    intro a ha
    obtain ⟨v, hv, hva⟩ := mem_biUnion.mp ha
    have haz := (four_nonpartners hG hr hn hne hu hw (hs hv)).2 hR z hz (miss v hv) a hva
    exact mem_common.mpr ⟨(mem_common.mp hva).1, haz.symm⟩
  have hi : stable G S := fun v hv y hy => partners_stable hG hr (hn u) hu v (hsu hv) y (hsu hy)
  obtain ⟨a, ha, ha'⟩ := unused_neighbor hG hr hsu hi (fun h => hzQ (hsu h)) huz
  have low := card_le_card (insert_subset ha sub)
  rw [card_insert_of_notMem ha', mate_count hG hr hsu, h2] at low
  have hzu : z ≠ u := by
    intro e
    obtain ⟨c, hc⟩ := card_pos.mp (show 0 < (common G u w).card by omega)
    exact no_tri hG (show G.Adj w u from e ▸ hwz) (mem_common.mp hc).2 (mem_common.mp hc).1
  have := hu z hzu hwz.ne.symm
  exact ⟨z, mem_filter.mpr ⟨(mem_exterior G).mpr ⟨hzu, huz⟩, by omega⟩, miss⟩

/-- An isolated high pair (both endpoints have just this high mate)
can serve at most one outside root. No restriction on other high pairs. -/
theorem isolated_pair (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (hne : u ≠ w) (h4 : 4 ≤ (common G u w).card)
    (hu : ∀ y, y ≠ u → y ≠ w → (common G u y).card ≤ 3)
    (hw : ∀ y, y ≠ w → y ≠ u → (common G w y).card ≤ 3) :
    (served G u w \ high G).card ≤ 1 := by
  apply card_le_one_iff.mpr
  intro s t hs ht
  by_contra hst
  let S : Finset V := {s, t}
  let Q := partners G univ u
  let D := threes G u
  let B := wing G w u
  have h2 : S.card = 2 := card_pair_eq_two_iff.mpr hst
  obtain ⟨hs, hs'⟩ := mem_sdiff.mp hs
  obtain ⟨ht, ht'⟩ := mem_sdiff.mp ht
  have hS : S ⊆ served G u w := insert_subset hs (singleton_subset_iff.mpr ht)
  have sub : S ⊆ Q := hS.trans inter_subset_left
  have hD : D.card ≤ Q.card + 10 := three_count_of_high hG hr hne h4
  have hQ : Q.card ≤ 5 := five_partners hG hr (hn u) hu
  have full (v : V) (hv : v ∈ served G u w) : (links G D v).card = 8 :=
    eight_hits hG hr (hn u) hu (mem_inter.mp hv).1
      ((mem_exterior G).mp (partner_exterior hG hr (mem_inter.mp hv).2)).2
  have a := full s hs
  have b := full t ht
  have ab : (links G D s ∩ links G D t).card ≤ 3 :=
    (card_le_card (inter_subset_inter inter_subset_left inter_subset_left)).trans (cap hs' hst)
  have union := card_union_add_card_inter (links G D s) (links G D t)
  have into : links G D s ∪ links G D t ⊆ D := union_subset inter_subset_right inter_subset_right
  have := card_le_card into
  -- A third partner missing w would require sixteen threes.
  have rest : Q \ S ⊆ B ∩ Q := by
    intro x hx
    obtain ⟨hx, hxs⟩ := mem_sdiff.mp hx
    refine mem_inter.mpr ⟨mem_wing.mpr ⟨?_, ((mem_exterior G).mp (partner_exterior hG hr hx)).2⟩, hx⟩
    by_contra hmiss
    have hsx : s ≠ x := fun e => hxs (mem_insert.mpr (.inl e.symm))
    have htx : t ≠ x := fun e => hxs (mem_insert.mpr (.inr (mem_singleton.mpr e.symm)))
    have h16 : 16 ≤ D.card := three_rows hG hr (u := u) (filter_subset _ _) hs' ht' hst hsx htx
      a b (eight_hits hG hr (hn u) hu hx hmiss)
    omega
  have hrest := card_le_card rest
  rw [card_sdiff_of_subset sub, h2] at hrest
  have non : 4 ≤ (B \ Q).card := (four_nonpartners hG hr hn hne hu hw hs).1
  have part := card_sdiff_add_card_inter B Q
  have hB : B.card + (common G u w).card = 9 := by
    rw [common, inter_comm]
    exact wing_size hr w u
  -- Only h = 4, three partners and thirteen threes can remain.
  have hR : (B \ Q).card = 4 := by omega
  obtain ⟨z, hz, miss⟩ := extra_three hG hr hn hne h4 hu hw hS h2 hR
  have hmiss : z ∉ links G D s ∪ links G D t := by
    intro h
    rcases mem_union.mp h with h | h
    · exact miss s (mem_insert_self _ _) (mem_links.mp h).1
    exact miss t (mem_insert_of_mem (mem_singleton_self _)) (mem_links.mp h).1
  have more := card_le_card (insert_subset (show z ∈ D from hz) into)
  rw [card_insert_of_notMem hmiss] at more
  omega

/-- Ten pairs would all be isolated high pairs serving two outside
roots each. Hence simultaneous failure forces at least eleven pairs. -/
theorem eleven_pairs (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) : 11 ≤ (highPairs G).card := by
  have := Ramsey310TenPairs.ten_pairs hG hr hn
  by_contra! h
  have h10 : (highPairs G).card = 10 := by omega
  obtain ⟨p, hp⟩ := card_pos.mp (show 0 < (highPairs G).card by omega)
  obtain ⟨_, hm, ht, _⟩ := ten_equality hG hr hn h10
  have h2 := ht p hp
  obtain ⟨hlt, h4⟩ := (mem_filter.mp hp).2
  have le := isolated_pair hG hr hn hlt.ne h4
    (off_mate hm (pair_mates hp).1)
    (off_mate hm (pair_mates hp).2)
  omega

/-- If the high pairs form a matching, each covers at most its two
endpoints and one outside root. -/
theorem matching_fourteen (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (hm : HighMatching G) : 14 ≤ (highPairs G).card := by
  have one (p : V × V) (hp : p ∈ highPairs G) : (served G p.1 p.2 \ high G).card ≤ 1 := by
    obtain ⟨hlt, h4⟩ := (mem_filter.mp hp).2
    exact isolated_pair hG hr hn hlt.ne h4 (off_mate hm (pair_mates hp).1)
      (off_mate hm (pair_mates hp).2)
  have h := sum_le_sum one
  rw [sum_const, smul_eq_mul, mul_one] at h
  have := Ramsey310EightPairs.cover_count hG hr hn
  have := endpoint_bound G
  omega

end AutoMath.Ramsey310PairQuotient
