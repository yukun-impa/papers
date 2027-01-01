import AutoMath.Ramsey310HighDiagonals

/-!
# Eight high pairs in the regular 53/50 covering under a codegree cap of four

If a high pair serves adjacent failed roots outside the high endpoints,
all six pairs inside its common neighbourhood are high. Otherwise
a wing exchange bounds the number of such served roots by three.
With at most eight high pairs the first alternative costs too many
endpoints. Equality at eight forces a matching.
-/

open Finset SimpleGraph

namespace AutoMath.Ramsey310EightPairs

open Ramsey310SecondRoot Ramsey310RegularExterior Ramsey310HighPairs
open Ramsey310SixPairs Ramsey310SevenPairs Ramsey310HighDiagonals
open Ramsey310FullRoot (V stable links mem_links no_tri)
open Ramsey310PrivateMates (exchange_bound mates_in_wing)

variable {G : SimpleGraph V} [DecidableRel G.Adj] {u w : V}

def ends (p : V × V) : Finset V := {p.1, p.2}

/-- Distinct sorted high pairs have disjoint endpoint sets. -/
def HighMatching (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (↑(highPairs G) : Set (V × V)).PairwiseDisjoint fun p => ({p.1, p.2} : Finset V)

private theorem inside {C : Finset V} {p : V × V} (hp : p ∈ internal G C) :
    p.1 ∈ C ∧ p.2 ∈ C :=
  mem_product.mp (mem_filter.mp (mem_inter.mp hp).1).1

/-- A matching uses two different vertices per internal pair. -/
theorem matching_internal (hm : HighMatching G) (C : Finset V) :
    2 * (internal G C).card ≤ C.card := by
  have hd : (↑(internal G C) : Set (V × V)).PairwiseDisjoint ends :=
    fun _ hp _ hq => hm (mem_inter.mp hp).2 (mem_inter.mp hq).2
  have hsub : (internal G C).biUnion ends ⊆ C := by
    intro a ha
    obtain ⟨p, hp, h⟩ := mem_biUnion.mp ha
    exact insert_subset (inside hp).1 (singleton_subset_iff.mpr (inside hp).2) h
  have he : ∑ p ∈ internal G C, (ends p).card = ∑ _p ∈ internal G C, 2 :=
    sum_congr rfl fun _ hp => card_pair_eq_two_iff.mpr (mem_filter.mp (mem_inter.mp hp).2).2.1.ne
  have := card_le_card hsub
  rwa [card_biUnion hd, he, sum_const, smul_eq_mul, Nat.mul_comm] at this

/-- Each pair in C already shares u and w outside J. Under the cap it
can contribute one overlap in J, plus at most one more if it is high. -/
theorem overlap_bound (hc : ∀ a b, a ≠ b → (common G a b).card ≤ 4)
    (hne : u ≠ w) (h4 : (common G u w).card = 4) :
    let C := common G u w
    let J := exterior G u ∩ exterior G w
    (∑ p ∈ pairs C, (J ∩ common G p.1 p.2).card) ≤ 6 + (internal G C).card := by
  intro C J
  have step (p : V × V) (hp : p ∈ pairs C) :
      (J ∩ common G p.1 p.2).card ≤ 1 + if p ∈ highPairs G then 1 else 0 := by
    obtain ⟨h, hlt⟩ := mem_filter.mp hp
    obtain ⟨ha, hb⟩ := mem_product.mp h
    have hs : {u, w} ⊆ common G p.1 p.2 :=
      insert_subset (mem_common.mpr ⟨(mem_common.mp ha).1.symm, (mem_common.mp hb).1.symm⟩)
        (singleton_subset_iff.mpr (mem_common.mpr ⟨(mem_common.mp ha).2.symm,
          (mem_common.mp hb).2.symm⟩))
    have hd : J ∩ common G p.1 p.2 ⊆ common G p.1 p.2 \ {u, w} := by
      intro z hz
      obtain ⟨hj, hz⟩ := mem_inter.mp hz
      obtain ⟨hu, hw⟩ := mem_inter.mp hj
      exact mem_sdiff.mpr ⟨hz, by
        simp [((mem_exterior G).mp hu).1, ((mem_exterior G).mp hw).1]⟩
    refine (card_le_card hd).trans ?_
    rw [card_sdiff_of_subset hs, card_pair_eq_two_iff.mpr hne]
    have := hc _ _ hlt.ne
    simp only [highPairs, mem_filter, mem_univ, true_and, hlt]
    split <;> omega
  have hi : (pairs C).filter (· ∈ highPairs G) = internal G C := by
    ext
    simp [internal]
  have h6 : (pairs C).card = 6 := by rw [pairs, card_product_filter_lt, show C.card = 4 from h4]; rfl
  have := sum_le_sum step
  rwa [sum_add_distrib, sum_const, smul_eq_mul, mul_one, h6, ← card_filter, hi] at this

/-- Adjacent failed roots have no common neighbour. Of their 14 hits
in J, two fall on the roots themselves, which miss C. Thus 24 mixed
incidences demand twelve overlaps and all six pairs in C are high. -/
theorem adjacent_internal (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hc : ∀ a b, a ≠ b → (common G a b).card ≤ 4)
    (hne : u ≠ w) (h4 : (common G u w).card = 4) {v t : V}
    (hv : v ∈ served G u w \ high G) (ht : t ∈ served G u w \ high G)
    (hnv : ¬ GoodRoot G v) (hnt : ¬ GoodRoot G t) (e : G.Adj v t) :
    6 ≤ (internal G (common G u w)).card := by
  let C := common G u w
  let J := exterior G u ∩ exterior G w
  let S : Finset V := {v, t}
  have hs (z : V) (hz : z ∈ S) : z ∈ served G u w ∧ z ∉ high G ∧ ¬ GoodRoot G z := by
    rcases mem_insert.mp hz with rfl | h
    · exact ⟨(mem_sdiff.mp hv).1, (mem_sdiff.mp hv).2, hnv⟩
    rw [mem_singleton.mp h]
    exact ⟨(mem_sdiff.mp ht).1, (mem_sdiff.mp ht).2, hnt⟩
  have h2 : S.card = 2 := card_pair_eq_two_iff.mpr e.ne
  let D := J \ S
  have h24 : (∑ z ∈ S, ∑ c ∈ C, (D ∩ common G z c).card) = 24 := by
    calc
      _ = ∑ _z ∈ S, ∑ _c ∈ C, 3 := by
        refine sum_congr rfl fun z hz => sum_congr rfl fun c hc' => ?_
        obtain ⟨hsv, hz', hn⟩ := hs z hz
        obtain ⟨h3, hsub⟩ := served_three hG hr hne hsv hz' hn hc'
        have hd : common G z c ⊆ D := by
          intro a ha
          apply mem_sdiff.mpr
          refine ⟨hsub ha, fun h => ?_⟩
          have hm := (served_location hG hr hne (hs a h).1).2
          exact eq_empty_iff_forall_notMem.mp hm c
            (mem_links.mpr ⟨(mem_common.mp ha).2.symm, hc'⟩)
        rw [inter_eq_right.mpr hd, h3]
      _ = 24 := by rw [sum_const, sum_const, show C.card = 4 from h4, h2]; rfl
  have h12 : (∑ z ∈ S, (links G D z).card) ≤ 12 := by
    have step (z : V) (hz : z ∈ S) : (links G D z).card ≤ 6 := by
      have hex : ∃ a ∈ S, G.Adj z a := by
        rcases mem_insert.mp hz with rfl | h
        · exact ⟨t, mem_insert_of_mem (mem_singleton_self _), e⟩
        rw [mem_singleton.mp h]
        exact ⟨v, mem_insert_self _ _, e.symm⟩
      obtain ⟨a, ha, hza⟩ := hex
      have ha' : a ∈ links G J z :=
        mem_links.mpr ⟨hza, (served_location hG hr hne (hs a ha).1).1⟩
      have hsub : links G D z ⊆ (links G J z).erase a := by
        intro b hb
        obtain ⟨hzb, hb⟩ := mem_links.mp hb
        obtain ⟨hj, hn⟩ := mem_sdiff.mp hb
        exact mem_erase.mpr ⟨fun h => hn (h.symm ▸ ha), mem_links.mpr ⟨hzb, hj⟩⟩
      have h7 : (links G J z).card = 7 := served_seven hG hr hne (hs z hz).1
      exact (card_le_card hsub).trans (by rw [card_erase_of_mem ha', h7])
    exact (sum_le_sum step).trans_eq (by rw [sum_const, h2]; rfl)
  have h0 : (∑ p ∈ pairs S, (D ∩ common G p.1 p.2).card) = 0 := by
    refine sum_eq_zero fun p hp => card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
    intro z hz
    obtain ⟨h, hlt⟩ := mem_filter.mp hp
    obtain ⟨ha, hb⟩ := mem_product.mp h
    obtain ⟨haz, hbz⟩ := mem_common.mp (mem_inter.mp hz).2
    have hadj : G.Adj p.1 p.2 := by
      simp only [S, mem_insert, mem_singleton] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at hlt ⊢
      · exact (lt_irrefl _ hlt).elim
      · exact e
      · exact e.symm
      · exact (lt_irrefl _ hlt).elim
    exact no_tri hG hadj haz hbz
  have hi := mixed_incidences G D C S
  rw [h24, h0] at hi
  have hu : (∑ p ∈ pairs C, (D ∩ common G p.1 p.2).card) ≤ 6 + (internal G C).card :=
    (sum_le_sum fun _ _ => card_le_card (inter_subset_inter_right sdiff_subset)).trans
      (overlap_bound hc hne h4)
  change 6 ≤ (internal G C).card
  omega

/-! ## Exchanging the mates of an independent set -/

/-- Each codegree-one partner of u uses a different place in N(u). -/
theorem mate_count (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    {S : Finset V} (hs : S ⊆ partners G univ u) :
    (S.biUnion (common G u)).card = S.card := by
  have hd : (↑S : Set V).PairwiseDisjoint (common G u) := by
    intro s h t k hne
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨hua, hsa⟩ := mem_common.mp ha
    exact hne (card_le_one_iff.mp (one_per_neighbor hG hr hua univ)
      (mem_links.mpr ⟨hsa.symm, hs h⟩) (mem_links.mpr ⟨(mem_common.mp hb).2.symm, hs k⟩))
  rw [card_biUnion hd]
  calc
    _ = ∑ _s ∈ S, 1 := sum_congr rfl fun _ h => (mem_filter.mp (hs h)).2
    _ = _ := by simp

/-- If y missed every unused neighbour of u, exchange the mates of
the roots missed by y for those roots and y. Any mate seen by y is
among those exchanged by triangle freedom. This would give ten vertices. -/
theorem unused_neighbor (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    {S : Finset V} (hs : S ⊆ partners G univ u) (hi : stable G S)
    {y : V} (hy : y ∉ S) (huy : ¬ G.Adj u y) :
    ∃ a ∈ common G u y, a ∉ S.biUnion (common G u) := by
  by_contra! h
  let L := S.filter fun s => ¬ G.Adj y s
  let T := L.biUnion (common G u)
  have hl : L ⊆ partners G univ u := (filter_subset _ _).trans hs
  have ht : T ⊆ G.neighborFinset u := by
    intro a ha
    obtain ⟨s, _, hsa⟩ := mem_biUnion.mp ha
    exact (mem_inter.mp hsa).1
  have hcov : ∀ z ∈ insert y L, common G u z ⊆ T := by
    intro z hz a ha
    rcases mem_insert.mp hz with rfl | hz
    · obtain ⟨s, hs', hsa⟩ := mem_biUnion.mp (h a ha)
      exact mem_biUnion.mpr ⟨s, mem_filter.mpr ⟨hs', fun e =>
        no_tri hG e (mem_common.mp ha).2 (mem_common.mp hsa).2⟩, hsa⟩
    · exact mem_biUnion.mpr ⟨z, hz, ha⟩
  have hind : stable G (insert y L) := by
    intro s h₁ t h₂ e
    rcases mem_insert.mp h₁ with rfl | h₁ <;> rcases mem_insert.mp h₂ with rfl | h₂
    · exact G.irrefl e
    · exact (mem_filter.mp h₂).2 e
    · exact (mem_filter.mp h₁).2 e.symm
    · exact hi s (mem_filter.mp h₁).1 t (mem_filter.mp h₂).1 e
  have hout : ∀ z ∈ insert y L, ¬ G.Adj u z := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact huy
    obtain ⟨a, ha⟩ := card_eq_one.mp (show (common G u z).card = 1 from (mem_filter.mp (hl hz)).2)
    obtain ⟨hua, hza⟩ := mem_common.mp (ha.symm ▸ mem_singleton_self a : a ∈ common G u z)
    exact fun e => no_tri hG e hua hza
  have hle := exchange_bound hG hr hind hout ht hcov
  have hyn : y ∉ L := fun h => hy (mem_filter.mp h).1
  rw [card_insert_of_notMem hyn, show T.card = L.card from mate_count hG hr hl] at hle
  omega

/-- With four independent served roots, the only unused point in the
u-wing would see the entire w-wing, violating the cap at (w,a). -/
theorem no_independent_four (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hc : ∀ a b, a ≠ b → (common G a b).card ≤ 4)
    (hne : u ≠ w) (h4 : (common G u w).card = 4)
    {S : Finset V} (hs : S ⊆ served G u w) (hi : stable G S) (hS : S.card = 4) : False := by
  let T := S.biUnion (common G u)
  have hp : S ⊆ partners G univ u := hs.trans inter_subset_left
  have ht : T ⊆ wing G u w := by
    intro a ha
    obtain ⟨s, h, ha⟩ := mem_biUnion.mp ha
    obtain ⟨hua, hsa⟩ := mem_common.mp ha
    refine mem_wing.mpr ⟨hua, fun hwa => ?_⟩
    exact eq_empty_iff_forall_notMem.mp (served_location hG hr hne (hs h)).2 a
      (mem_links.mpr ⟨hsa, mem_common.mpr ⟨hua, hwa⟩⟩)
  have hu : (wing G u w \ T).card = 1 := by
    rw [card_sdiff_of_subset ht, show T.card = S.card from mate_count hG hr hp, hS]
    have := wing_size hr u w
    omega
  obtain ⟨a, ha⟩ := card_eq_one.mp hu
  have haw : w ≠ a := by
    have hmem : a ∈ wing G u w \ T := by rw [ha]; exact mem_singleton_self _
    have hua := (mem_wing.mp (mem_sdiff.mp hmem).1).1
    obtain ⟨c, h⟩ := card_pos.mp (show 0 < (common G u w).card by omega)
    exact fun e => no_tri hG (e.symm ▸ hua : G.Adj u w) (mem_common.mp h).1 (mem_common.mp h).2
  have hall : wing G w u ⊆ common G w a := by
    intro y hy
    obtain ⟨hwy, huy⟩ := mem_wing.mp hy
    have hyn : y ∉ S := fun h =>
      ((mem_exterior G).mp (mem_inter.mp (served_location hG hr hne (hs h)).1).2).2 hwy
    obtain ⟨b, hb, hbt⟩ := unused_neighbor hG hr hp hi hyn huy
    have hm : b ∈ wing G u w \ T := mem_sdiff.mpr ⟨mates_in_wing hG hy hb, hbt⟩
    rw [ha, mem_singleton] at hm
    subst b
    exact mem_common.mpr ⟨hwy, (mem_common.mp hb).2.symm⟩
  have hw := wing_size hr w u
  rw [common, inter_comm, ← common] at hw
  have := (card_le_card hall).trans (hc w a haw)
  omega

/-! ## Covering the roots outside the high endpoints -/

/-- Even one low pair inside the common four-set prevents any edge
between the served roots outside the high endpoints. -/
theorem served_outside_stable (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hc : ∀ a b, a ≠ b → (common G a b).card ≤ 4)
    (hn : ∀ v, ¬ GoodRoot G v) (hp : (u, w) ∈ highPairs G)
    (hi : (internal G (common G u w)).card ≤ 5) :
    stable G (served G u w \ high G) := by
  obtain ⟨hlt, hge⟩ := (mem_filter.mp hp).2
  have h4 := le_antisymm (hc u w hlt.ne) hge
  intro v hv t ht e
  exact (by decide : ¬ (6 : ℕ) ≤ 5)
    ((adjacent_internal hG hr hc hlt.ne h4 hv ht (hn v) (hn t) e).trans hi)

/-- The wing exchange now rules out four served roots outside the
high endpoints whenever at least one internal pair is low. -/
theorem served_bound_of_internal (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hc : ∀ a b, a ≠ b → (common G a b).card ≤ 4)
    (hn : ∀ v, ¬ GoodRoot G v) (hp : (u, w) ∈ highPairs G)
    (hi : (internal G (common G u w)).card ≤ 5) :
    (served G u w \ high G).card ≤ 3 := by
  obtain ⟨hlt, hge⟩ := (mem_filter.mp hp).2
  have h4 := le_antisymm (hc u w hlt.ne) hge
  by_contra! h
  obtain ⟨S, hs, hS⟩ := exists_subset_card_eq (show 4 ≤ (served G u w \ high G).card from h)
  exact no_independent_four hG hr hc hlt.ne h4 (hs.trans sdiff_subset)
    (fun v hv t ht => served_outside_stable hG hr hc hn hp hi v (hs hv) t (hs ht)) hS

/-- In a matching a high pair serves at most three outside roots. -/
theorem served_outside_le_three (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hc : ∀ a b, a ≠ b → (common G a b).card ≤ 4)
    (hn : ∀ v, ¬ GoodRoot G v) (hm : HighMatching G) (hp : (u, w) ∈ highPairs G) :
    (served G u w \ high G).card ≤ 3 := by
  have := matching_internal hm (common G u w)
  have := hc u w (mem_filter.mp hp).2.1.ne
  exact served_bound_of_internal hG hr hc hn hp (by omega)

theorem outside_cover (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) :
    univ \ high G ⊆ (highPairs G).biUnion fun p => served G p.1 p.2 \ high G := by
  intro v hv
  obtain ⟨p, hp, hs⟩ := mem_biUnion.mp (cover_outside hG hr hn hv)
  exact mem_biUnion.mpr ⟨p, hp, mem_sdiff.mpr ⟨hs, (mem_sdiff.mp hv).2⟩⟩

theorem cover_count (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) :
    40 ≤ (high G).card + ∑ p ∈ highPairs G, (served G p.1 p.2 \ high G).card := by
  have hcover := outside_cover hG hr hn
  have hout := (card_le_card hcover).trans card_biUnion_le
  have hpart := card_sdiff_add_card_eq_card (subset_univ (high G))
  rw [card_univ, Fintype.card_fin] at hpart
  omega

private theorem eight_of_three (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v)
    (h3 : ∀ p ∈ highPairs G, (served G p.1 p.2 \ high G).card ≤ 3) :
    8 ≤ (highPairs G).card := by
  have hs := sum_le_sum h3
  rw [sum_const, smul_eq_mul] at hs
  have := cover_count hG hr hn
  have := endpoint_bound G
  omega

/-- Two endpoints and at most three other roots per high pair. -/
theorem eight_pairs_of_matching (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hc : ∀ a b, a ≠ b → (common G a b).card ≤ 4)
    (hn : ∀ v, ¬ GoodRoot G v) (hm : HighMatching G) :
    8 ≤ (highPairs G).card :=
  eight_of_three hG hr hn fun _ hp => served_outside_le_three hG hr hc hn hm hp

/-! ## Removing the matching hypothesis -/

theorem endpoint_cover (G : SimpleGraph V) [DecidableRel G.Adj] :
    high G ⊆ (highPairs G).biUnion ends := by
  intro a ha
  obtain ⟨b, hne, hc⟩ := (mem_filter.mp ha).2
  apply mem_biUnion.mpr
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨(a, b), mem_filter.mpr ⟨mem_univ _, h, hc⟩, mem_insert_self _ _⟩
  rw [common, inter_comm] at hc
  exact ⟨(b, a), mem_filter.mpr ⟨mem_univ _, h, hc⟩, mem_insert_of_mem (mem_singleton_self _)⟩

/-- Charge endpoints of internal pairs to C and allow two endpoints
per remaining high pair. -/
private theorem endpoints_within (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) :
    (high G).card ≤ C.card + 2 * (highPairs G \ internal G C).card := by
  let Q := highPairs G \ internal G C
  have hs : high G ⊆ C ∪ Q.biUnion ends := by
    intro a ha
    obtain ⟨p, hp, h⟩ := mem_biUnion.mp (endpoint_cover G ha)
    by_cases hi : p ∈ internal G C
    · exact mem_union_left _ (insert_subset (inside hi).1 (singleton_subset_iff.mpr (inside hi).2) h)
    exact mem_union_right _ (mem_biUnion.mpr ⟨p, mem_sdiff.mpr ⟨hp, hi⟩, h⟩)
  have ht : (Q.biUnion ends).card ≤ 2 * Q.card := by
    calc
      _ ≤ ∑ p ∈ Q, (ends p).card := card_biUnion_le
      _ = ∑ _p ∈ Q, 2 := sum_congr rfl fun _ hp =>
        card_pair_eq_two_iff.mpr (mem_filter.mp (mem_sdiff.mp hp).1).2.1.ne
      _ = _ := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left ht _))

/-- The common set C is independent. If q lies inside C, even the first
endpoint of a pair inside the common set of q must lie outside C. -/
theorem internal_separation (hG : IsRamsey310 G) {q : V × V}
    (hq : q ∈ internal G (common G u w)) :
    internal G (common G q.1 q.2) ⊆ highPairs G \ internal G (common G u w) := by
  intro r hr
  refine mem_sdiff.mpr ⟨(mem_inter.mp hr).2, fun h => ?_⟩
  exact no_tri hG (mem_common.mp (inside hq).1).1 (mem_common.mp (inside h).1).1
    (mem_common.mp (inside hr).1).1

/-- With at most eight high pairs, no common set can contain six.
Those six would each have at most two internal pairs of their own,
and their endpoints all lie in a four-set. Even with five outside
roots per remaining pair, this covers at most 4 + 18 + 2·7 = 36. -/
theorem sparse_internal (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hc : ∀ a b, a ≠ b → (common G a b).card ≤ 4)
    (hn : ∀ v, ¬ GoodRoot G v) (hsmall : (highPairs G).card ≤ 8)
    {p : V × V} (hp : p ∈ highPairs G) :
    (internal G (common G p.1 p.2)).card ≤ 5 := by
  by_contra! hmany
  let C := common G p.1 p.2
  let I := internal G C
  let Q := highPairs G \ I
  have hsub : I ⊆ highPairs G := inter_subset_right
  have hsplit : Q.card + I.card = (highPairs G).card := card_sdiff_add_card_eq_card hsub
  have hC : C.card ≤ 4 := hc _ _ (mem_filter.mp hp).2.1.ne
  change 5 < I.card at hmany
  have hq : Q.card ≤ 2 := by omega
  let f (q : V × V) := (served G q.1 q.2 \ high G).card
  have hi : ∑ q ∈ I, f q ≤ ∑ _q ∈ I, 3 := by
    apply sum_le_sum
    intro q hqi
    exact served_bound_of_internal hG hr hc hn (hsub hqi)
      ((card_le_card (internal_separation hG hqi)).trans (hq.trans (by decide)))
  have ho : ∑ q ∈ Q, f q ≤ ∑ _q ∈ Q, 5 := by
    apply sum_le_sum
    intro q hqo
    obtain ⟨hlt, hge⟩ := (mem_filter.mp (mem_sdiff.mp hqo).1).2
    exact (card_le_card sdiff_subset).trans ((served_bound hG hr hlt.ne).trans (by omega))
  rw [sum_const, smul_eq_mul] at hi ho
  have hb : (high G).card ≤ C.card + 2 * Q.card := endpoints_within G C
  have ht : 40 ≤ (high G).card + ∑ q ∈ highPairs G, f q := cover_count hG hr hn
  rw [← sum_sdiff hsub] at ht
  change 40 ≤ (high G).card + ((∑ q ∈ Q, f q) + ∑ q ∈ I, f q) at ht
  omega

/-- A matching is unnecessary for the global eight-pair bound. -/
theorem eight_pairs (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hc : ∀ a b, a ≠ b → (common G a b).card ≤ 4)
    (hn : ∀ v, ¬ GoodRoot G v) :
    8 ≤ (highPairs G).card := by
  by_contra! h
  exact h.not_ge (eight_of_three hG hr hn fun _ hp =>
    served_bound_of_internal hG hr hc hn hp (sparse_internal hG hr hc hn h.le hp))

/-- When a union reaches its full capacity, every set is full and
no two of the sets meet. -/
theorem tight_union {ι : Type} [DecidableEq ι] {P : Finset ι} {f : ι → Finset V} {k : ℕ}
    (h : ∀ p ∈ P, (f p).card ≤ k) (ht : P.card * k ≤ (P.biUnion f).card) :
    (∀ p ∈ P, (f p).card = k) ∧ (↑P : Set ι).PairwiseDisjoint f := by
  have step (p : ι) (hp : p ∈ P) :
      (f p).card = k ∧ Disjoint (f p) ((P.erase p).biUnion f) := by
    have hrest : ((P.erase p).biUnion f).card ≤ (P.erase p).card * k := by
      refine card_biUnion_le.trans ?_
      have := sum_le_sum (s := P.erase p) fun q hq => h q (mem_erase.mp hq).2
      rwa [sum_const, smul_eq_mul] at this
    have hu := card_union_add_card_inter (f p) ((P.erase p).biUnion f)
    rw [← biUnion_insert, insert_erase hp] at hu
    have htot := ht
    rw [← card_erase_add_one hp, Nat.add_mul, one_mul] at htot
    have := h p hp
    rw [Finset.disjoint_iff_inter_eq_empty, ← card_eq_zero]
    omega
  refine ⟨fun p hp => (step p hp).1, ?_⟩
  intro p hp q hq hne
  exact Finset.disjoint_left.mpr fun a ha hb => Finset.disjoint_left.mp (step p hp).2 ha
    (mem_biUnion.mpr ⟨q, mem_erase.mpr ⟨hne.symm, hq⟩, hb⟩)

/-- At equality the eight high pairs form a matching. Their served
sets outside the sixteen endpoints partition the other vertices into triples. -/
theorem saturation_of_three (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (h8 : (highPairs G).card = 8)
    (h3 : ∀ p ∈ highPairs G, (served G p.1 p.2 \ high G).card ≤ 3) :
    (high G).card = 16 ∧ HighMatching G ∧
    (∀ p ∈ highPairs G, (served G p.1 p.2 \ high G).card = 3) ∧
    (↑(highPairs G) : Set (V × V)).PairwiseDisjoint (fun p => served G p.1 p.2 \ high G) := by
  have hs := sum_le_sum h3
  rw [sum_const, smul_eq_mul] at hs
  have h16 : (high G).card = 16 := by
    have := cover_count hG hr hn
    have := endpoint_bound G
    omega
  have he : ∀ p ∈ highPairs G, (ends p).card ≤ 2 :=
    fun _ hp => (card_pair_eq_two_iff.mpr (mem_filter.mp hp).2.1.ne).le
  have hpart := card_sdiff_add_card_eq_card (subset_univ (high G))
  rw [card_univ, Fintype.card_fin] at hpart
  exact ⟨h16, (tight_union he (le_trans (by omega) (card_le_card (endpoint_cover G)))).2,
    tight_union h3 (le_trans (by omega) (card_le_card (outside_cover hG hr hn)))⟩

/-- The codegree cap gives the three-root bound at equality. -/
theorem eight_saturation (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hc : ∀ a b, a ≠ b → (common G a b).card ≤ 4)
    (hn : ∀ v, ¬ GoodRoot G v) (h8 : (highPairs G).card = 8) :
    (high G).card = 16 ∧ HighMatching G ∧
    (∀ p ∈ highPairs G, (served G p.1 p.2 \ high G).card = 3) ∧
    (↑(highPairs G) : Set (V × V)).PairwiseDisjoint (fun p => served G p.1 p.2 \ high G) := by
  have h3 : ∀ p ∈ highPairs G, (served G p.1 p.2 \ high G).card ≤ 3 :=
    fun _ hp => served_bound_of_internal hG hr hc hn hp (sparse_internal hG hr hc hn h8.le hp)
  exact saturation_of_three hG hr hn h8 h3

end AutoMath.Ramsey310EightPairs
