import AutoMath.Ramsey310PartnerMatching
import AutoMath.Ramsey310TwoLeaves

/-!
# Equality at twelve high pairs in the regular 53/50 covering

Move two units of the tripled cover cost from each leaf serving two
outside roots to its neighbour. Equality leaves only the local profiles
of a four-vertex path or a three-leaf star. Counting the endpoints at
each outside root separately rules out repeated service, even through
two edges of the same centre.
-/

open Finset SimpleGraph

namespace AutoMath.Ramsey310TwelveEquality

open Ramsey310SecondRoot Ramsey310RegularExterior Ramsey310HighPairs Ramsey310SixPairs
open Ramsey310TenPairs
open Ramsey310FullRoot (V)
open Ramsey310EightPairs (outside_cover)
open Ramsey310PairQuotient (isolated_pair)
open Ramsey310ElevenPairs (degree_two_four sub_partners weighted_degrees)
open Ramsey310PartnerMatching (degree_three_six)
open Ramsey310TwoLeaves (centre_two)

variable {G : SimpleGraph V} [DecidableRel G.Adj] {u w z : V}

private theorem reverse_mate (hw : w ∈ highMates G u) : u ∈ highMates G w := by
  obtain ⟨hne, h4⟩ := mem_highMates.mp hw
  refine mem_highMates.mpr ⟨hne.symm, ?_⟩
  rw [common, inter_comm]
  exact h4

private theorem endpoint (hw : w ∈ highMates G u) : u ∈ high G :=
  mem_filter.mpr ⟨mem_univ _, w, mem_highMates.mp hw⟩

private theorem singleton_mate (hw : w ∈ highMates G u) (hd : (highMates G u).card = 1) :
    highMates G u = {w} :=
  (eq_of_subset_of_card_le (singleton_subset_iff.mpr hw) (by rw [hd, card_singleton])).symm

private theorem off_leaf (he : highMates G u = {w}) (y : V) (hy : y ≠ u) (hyw : y ≠ w) :
    (common G u y).card ≤ 3 := by
  by_contra! h4
  have hm := mem_highMates.mpr ⟨hy.symm, h4⟩
  rw [he, mem_singleton] at hm
  exact hyw hm

/-- Neighbours that send two units to u. -/
def donors (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :=
  (highMates G u).filter fun w => (highMates G w).card = 1 ∧ (outsideRoots G w).card = 2

private def gift (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : ℕ :=
  if (highMates G u).card = 1 ∧ (outsideRoots G u).card = 2 then 2 else 0

private theorem donor_service (hw : w ∈ donors G u) :
    highMates G w = {u} ∧ (served G u w \ high G).card = 2 := by
  obtain ⟨hm, hd, hs⟩ := mem_filter.mp hw
  have he := singleton_mate (reverse_mate hm) hd
  rw [outsideRoots, he, singleton_biUnion,
    show served G w u = served G u w from inter_comm _ _] at hs
  exact ⟨he, hs⟩

/-- A leaf cannot receive a transfer, as the resulting isolated edge
would have to serve two outside roots. -/
private theorem leaf_receives_zero (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (hd : (highMates G u).card = 1) :
    (donors G u).card = 0 := by
  by_contra! h
  obtain ⟨w, hw⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨he, hs⟩ := donor_service hw
  have hm := (mem_filter.mp hw).1
  obtain ⟨hne, h4⟩ := mem_highMates.mp hm
  have := isolated_pair hG hr hn hne h4 (off_leaf (singleton_mate hm hd)) (off_leaf he)
  omega

private theorem all_donors (hk : (donors G u).card = (highMates G u).card) :
    ∀ w ∈ highMates G u, w ∈ donors G u := by
  have he : donors G u = highMates G u := eq_of_subset_of_card_le (filter_subset _ _) hk.ge
  exact fun _ hw => he.symm.subset hw

private theorem four_leaves (hd : (highMates G u).card = 4) (hk : (donors G u).card = 4) :
    (outsideRoots G u).card ≤ 8 := by
  have step (w : V) (hw : w ∈ highMates G u) : (served G u w \ high G).card = 2 :=
    (donor_service (all_donors (hk.trans hd.symm) w hw)).2
  unfold outsideRoots
  refine card_biUnion_le.trans ?_
  rw [sum_congr rfl step, sum_const, smul_eq_mul, hd]

private theorem two_leaves (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (hd : (highMates G u).card = 2) (hk : (donors G u).card = 2) :
    (outsideRoots G u).card ≤ 2 := by
  obtain ⟨w, z, _, he⟩ := card_eq_two.mp hd
  have hall := all_donors (hk.trans hd.symm)
  exact centre_two hG hr hn (donor_service (hall w (by simp [he]))).1 he
    (donor_service (hall z (by simp [he]))).1

/-- High degree, size of the union of outside service, and number of
neighbouring leaves serving two outside roots. -/
def Profile (d s k : ℕ) : Prop :=
  (d = 1 ∧ s = 2 ∧ k = 0) ∨ (d = 2 ∧ s = 4 ∧ k = 1) ∨ (d = 3 ∧ s = 6 ∧ k = 3)

private theorem costs {d s k : ℕ} (hd : 0 < d) (hk : k ≤ d) (hs : s ≤ 9)
    (h1 : d = 1 → s ≤ 2) (h0 : d = 1 → k = 0)
    (h2 : d = 2 → s ≤ 4) (hc : d = 2 → k = 2 → s ≤ 2)
    (h3 : d = 3 → s ≤ 6) (h4 : d = 4 → k = 4 → s ≤ 8) :
    let a := 3 * (s + 2) + 2 * k
    let b := 10 * d + d * (if d = 1 ∧ s = 2 then 2 else 0)
    a ≤ b ∧ (a = b → Profile d s k) := by
  dsimp only
  unfold Profile
  by_cases h : d = 1 ∧ s = 2
  · rw [ite_eq_left h, h.1, h.2]
    have := h0 h.1
    omega
  rw [ite_eq_right h, Nat.mul_zero]
  by_cases e : d = 2
  · have := h2 e
    have := hc e
    omega
  by_cases f : d = 3
  · have := h3 f
    omega
  omega

private theorem endpoint_cost (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (u : V) (hu : u ∈ high G) :
    let d := (highMates G u).card
    let s := (outsideRoots G u).card
    let k := (donors G u).card
    let a := 3 * (s + 2) + 2 * k
    let b := 10 * d + d * gift G u
    a ≤ b ∧ (a = b → Profile d s k) := by
  obtain ⟨w, hw⟩ := (mem_filter.mp hu).2
  have hpos := card_pos.mpr ⟨w, mem_highMates.mpr hw⟩
  have h9 := (card_le_card (sub_partners G u)).trans (partner_bound hG hr univ u)
  have h1 := endpoint_capacity hG hr hn u hu
  exact costs hpos (card_filter_le _ _) h9 (by omega) (leaf_receives_zero hG hr hn)
    (degree_two_four hG hr hn) (two_leaves hG hr hn) (degree_three_six hG hr hn) four_leaves

/-! ## Balancing transfers and forcing equality -/

/-- Count the same transfers first at their recipients and then on the
sorted pairs. The filter uses the opposite orientation of each mate. -/
private theorem receipts (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ u ∈ high G, 2 * (donors G u).card) =
      ∑ p ∈ highPairs G, (gift G p.1 + gift G p.2) := by
  have inc (u : V) (_ : u ∈ high G) :
      2 * (donors G u).card = ∑ w ∈ high G, if u ∈ highMates G w then gift G w else 0 := by
    have he : (high G).filter (fun w => u ∈ highMates G w) = highMates G u := by
      ext w
      rw [mem_filter]
      exact ⟨fun h => reverse_mate h.2, fun h => ⟨endpoint (reverse_mate h), reverse_mate h⟩⟩
    rw [← sum_filter, he]
    unfold gift
    rw [← sum_filter, sum_const, smul_eq_mul, Nat.mul_comm]
    rfl
  rw [sum_congr rfl inc, sum_comm, weighted_degrees]
  refine sum_congr rfl fun w _ => ?_
  have sub : highMates G w ⊆ high G := fun _ h => endpoint (reverse_mate h)
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr sub, sum_const, smul_eq_mul]

/-- Tightness holds both at every high endpoint and in the doubled cover. -/
theorem tight (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (h12 : (highPairs G).card = 12) :
    (∀ u ∈ high G, Profile (highMates G u).card (outsideRoots G u).card (donors G u).card) ∧
    (∑ u ∈ high G, (outsideRoots G u).card) = 2 * (univ \ high G).card := by
  have step (u : V) (hu : u ∈ high G) :
      3 * ((outsideRoots G u).card + 2) + 2 * (donors G u).card ≤
        10 * (highMates G u).card + (highMates G u).card * gift G u :=
    (endpoint_cost hG hr hn u hu).1
  have total := sum_le_sum step
  have cover := double_cover hG hr hn
  have part := card_sdiff_add_card_eq_card (subset_univ (high G))
  rw [card_univ, Fintype.card_fin] at part
  have exact_sum := sum_eq_sum_iff_of_le step
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_const, smul_eq_mul,
    sum_add_distrib, receipts, ← mul_sum, sum_degrees, ← weighted_degrees] at total exact_sum
  have eq : (∑ u ∈ high G, (outsideRoots G u).card) = 2 * (univ \ high G).card := by omega
  exact ⟨fun u hu => (endpoint_cost hG hr hn u hu).2 (exact_sum.mp (by omega) u hu), eq⟩

/-- The outside service union has size twice the high degree. -/
private theorem twice_degree {d s k : ℕ} (h : Profile d s k) : s = 2 * d := by
  unfold Profile at h
  omega

theorem high_count (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (h12 : (highPairs G).card = 12) :
    (high G).card = 16 := by
  obtain ⟨profiles, cov⟩ := tight hG hr hn h12
  rw [sum_congr rfl (fun u hu => twice_degree (profiles u hu)), ← mul_sum, sum_degrees] at cov
  have part := card_sdiff_add_card_eq_card (subset_univ (high G))
  rw [card_univ, Fintype.card_fin] at part
  omega

/-! ## The multiplicity of an outside root -/

/-- High endpoints which count x, irrespective of the number of
their incident pairs serving x. -/
def counted (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  (high G).filter fun u => x ∈ outsideRoots G u

private theorem both_count {x : V} (hw : w ∈ highMates G u)
    (hx : x ∈ served G u w \ high G) : ({u, w} : Finset V) ⊆ counted G x := by
  refine insert_subset (mem_filter.mpr ⟨endpoint hw, mem_biUnion.mpr ⟨w, hw, hx⟩⟩)
    (singleton_subset_iff.mpr ?_)
  rw [show served G u w = served G w u from inter_comm _ _] at hx
  exact mem_filter.mpr ⟨endpoint (reverse_mate hw), mem_biUnion.mpr ⟨u, reverse_mate hw, hx⟩⟩

theorem counted_two (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (h12 : (highPairs G).card = 12) :
    ∀ x ∈ univ \ high G, (counted G x).card = 2 := by
  have lower (x : V) (hx : x ∈ univ \ high G) : 2 ≤ (counted G x).card := by
    obtain ⟨p, hp, hs⟩ := mem_biUnion.mp (outside_cover hG hr hn hx)
    have h := card_le_card (both_count (pair_mates hp).1 hs)
    rwa [card_pair_eq_two_iff.mpr (mem_filter.mp hp).2.1.ne] at h
  have sub (u : V) : outsideRoots G u ⊆ univ \ high G := by
    intro x hx
    obtain ⟨_, _, h⟩ := mem_biUnion.mp hx
    exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp h).2⟩
  have sum : (∑ x ∈ univ \ high G, (counted G x).card) =
      ∑ u ∈ high G, (outsideRoots G u).card := by
    simp only [counted, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (sub u)]
  intro x hx
  refine ((sum_eq_sum_iff_of_le lower).mp ?_ x hx).symm
  rw [sum_const, smul_eq_mul, sum, (tight hG hr hn h12).2, Nat.mul_comm]

/-- A serving pair in either order exhausts the endpoints counting x. -/
theorem exactly_ends (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (h12 : (highPairs G).card = 12)
    {x : V} (hw : w ∈ highMates G u) (hx : x ∈ served G u w \ high G) :
    counted G x = {u, w} := by
  refine (eq_of_subset_of_card_le (both_count hw hx) ?_).symm
  rw [counted_two hG hr hn h12 x (mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩),
    card_pair_eq_two_iff.mpr (mem_highMates.mp hw).1]

/-- A repeat at u would count the further endpoint z, even though it
would not count u twice. -/
theorem centre_disjoint (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (h12 : (highPairs G).card = 12)
    (hw : w ∈ highMates G u) (hz : z ∈ highMates G u) (hne : w ≠ z) :
    Disjoint (served G u w \ high G) (served G u z \ high G) := by
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  have h : z ∈ counted G x := both_count hz hy (by simp)
  rw [exactly_ends hG hr hn h12 hw hx, mem_insert, mem_singleton] at h
  exact h.elim (mem_highMates.mp hz).1.symm hne.symm

theorem disjoint_services (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (h12 : (highPairs G).card = 12) :
    (↑(highPairs G) : Set (V × V)).PairwiseDisjoint (fun p => served G p.1 p.2 \ high G) := by
  intro p hp q hq hne
  refine Finset.disjoint_left.mpr fun x hx hy => hne ?_
  have he := (exactly_ends hG hr hn h12 (pair_mates hp).1 hx).symm.trans
    (exactly_ends hG hr hn h12 (pair_mates hq).1 hy)
  have left : p.1 ∈ ({q.1, q.2} : Finset V) := he.subset (mem_insert_self _ _)
  have right : p.2 ∈ ({q.1, q.2} : Finset V) := he.subset (by simp)
  simp only [mem_insert, mem_singleton] at left right
  have hlt := (mem_filter.mp (show p ∈ highPairs G from hp)).2.1
  have hlt' := (mem_filter.mp (show q ∈ highPairs G from hq)).2.1
  rcases left with h | h <;> rcases right with k | k <;> rw [h, k] at hlt
  · exact (lt_irrefl _ hlt).elim
  · exact Prod.ext h k
  · exact (hlt'.not_gt hlt).elim
  · exact (lt_irrefl _ hlt).elim

/-! ## Recovering edge sizes and components -/

/-- At degree two exactly one neighbour donates. -/
private theorem split_middle (hd : (highMates G u).card = 2) (hk : (donors G u).card = 1) :
    ∃ a c, a ∈ donors G u ∧ c ∈ highMates G u ∧ c ∉ donors G u ∧ highMates G u = {a, c} := by
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (donors G u).card by omega)
  obtain ⟨c, hc, hnc⟩ := exists_mem_notMem_of_card_lt_card
    (show (donors G u).card < (highMates G u).card by omega)
  have hac : a ≠ c := fun e => hnc (e ▸ ha)
  refine ⟨a, c, ha, hc, hnc, (eq_of_subset_of_card_le
    (insert_subset (mem_filter.mp ha).1 (singleton_subset_iff.mpr hc)) ?_).symm⟩
  rw [hd, card_pair_eq_two_iff.mpr hac]

/-- The middle edge of a path has no leaf endpoint. At either end the
union has size four, and the disjoint leaf edge accounts for two. -/
theorem served_two (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (h12 : (highPairs G).card = 12)
    (hw : w ∈ highMates G u) : (served G u w \ high G).card = 2 := by
  rcases (tight hG hr hn h12).1 u (endpoint hw) with
    ⟨hd, hs, _⟩ | ⟨hd, hs, hk⟩ | ⟨hd, _, hk⟩
  · rwa [outsideRoots, singleton_mate hw hd, singleton_biUnion] at hs
  · obtain ⟨a, c, ha, hc, hnc, he⟩ := split_middle hd hk
    have hne : a ≠ c := fun e => hnc (e ▸ ha)
    have hdis := centre_disjoint hG hr hn h12 (mem_filter.mp ha).1 hc hne
    have h2 := (donor_service ha).2
    rw [outsideRoots, he, biUnion_insert, singleton_biUnion, card_union_of_disjoint hdis, h2] at hs
    rw [he, mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact h2
    omega
  exact (donor_service (all_donors (hk.trans hd.symm) w hw)).2

/-- The four vertices are distinct. The displayed sets are the full
high neighbourhoods, so there are no chords or edges leaving the four.
The order is a–b–c–d for a path, with b central in the star case. -/
def FourComponent (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) : Prop :=
  ∃ a b c d : V, C = {a, b, c, d} ∧
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    highMates G a = {b} ∧
    ((highMates G b = {a, c} ∧ highMates G c = {b, d} ∧ highMates G d = {c}) ∨
     (highMates G b = {a, c, d} ∧ highMates G c = {b} ∧ highMates G d = {b}))

private theorem star {v : V} (hd : (highMates G u).card = 3)
    (hk : (donors G u).card = 3) (hv : v ∈ insert u (highMates G u)) :
    ∃ C, v ∈ C ∧ FourComponent G C := by
  obtain ⟨a, c, d, hac, had, hcd, he⟩ := card_eq_three.mp hd
  have leaf (x : V) (hx : x ∈ highMates G u) : u ≠ x ∧ highMates G x = {u} :=
    ⟨(mem_highMates.mp hx).1, (donor_service (all_donors (hk.trans hd.symm) x hx)).1⟩
  obtain ⟨hua, ha⟩ := leaf a (by simp [he])
  obtain ⟨huc, hc⟩ := leaf c (by simp [he])
  obtain ⟨hud, hd'⟩ := leaf d (by simp [he])
  refine ⟨{a, u, c, d}, ?_, a, u, c, d, rfl, hua.symm, hac, had, huc, hud, hcd, ha, Or.inr ⟨he, hc, hd'⟩⟩
  rw [he, Finset.insert_comm] at hv
  exact hv

/-- The other neighbour c of a degree-two centre b must itself have
degree two. It cannot be a leaf and a star centre sees only leaves. -/
private theorem middle_mate (pr : ∀ x ∈ high G,
    Profile (highMates G x).card (outsideRoots G x).card (donors G x).card)
    (hd : (highMates G u).card = 2) (hw : w ∈ highMates G u) (hnw : w ∉ donors G u) :
    (highMates G w).card = 2 ∧ (donors G w).card = 1 := by
  have hu := reverse_mate hw
  rcases pr w (endpoint hu) with ⟨h1, h2, _⟩ | ⟨h2, _, h1⟩ | ⟨h3, _, hk⟩
  · exact (hnw (mem_filter.mpr ⟨hw, h1, h2⟩)).elim
  · exact ⟨h2, h1⟩
  have := (mem_filter.mp (all_donors (hk.trans h3.symm) u hu)).2.1
  omega

private theorem path {v : V} (pr : ∀ x ∈ high G,
    Profile (highMates G x).card (outsideRoots G x).card (donors G x).card)
    (hd : (highMates G u).card = 2) (hk : (donors G u).card = 1)
    (hv : v ∈ insert u (highMates G u)) :
    ∃ C, v ∈ C ∧ FourComponent G C := by
  obtain ⟨a, c, ha, hc, hnc, he⟩ := split_middle hd hk
  obtain ⟨hc2, hc1⟩ := middle_mate pr hd hc hnc
  obtain ⟨d, e, hd', _, _, he'⟩ := split_middle hc2 hc1
  have hua := (mem_highMates.mp (mem_filter.mp ha).1).1
  have huc := (mem_highMates.mp hc).1
  have hcd := (mem_highMates.mp (mem_filter.mp hd').1).1
  have hud : u ≠ d := by
    have := (mem_filter.mp hd').2.1
    rintro rfl
    omega
  have heu : u = e := by
    have hu := reverse_mate hc
    rw [he', mem_insert, mem_singleton] at hu
    exact hu.resolve_left hud
  subst e
  have hma := (donor_service ha).1
  have hmd := (donor_service hd').1
  have hac : a ≠ c := fun h => hnc (h ▸ ha)
  have had : a ≠ d := by
    rintro rfl
    exact huc (singleton_inj.mp (hma.symm.trans hmd))
  refine ⟨{a, u, c, d}, ?_, a, u, c, d, rfl, hua.symm, hac, had, huc, hud, hcd, hma,
    Or.inl ⟨he, he'.trans (Finset.pair_comm _ _), hmd⟩⟩
  rw [he] at hv
  simp only [mem_insert, mem_singleton] at hv ⊢
  tauto

/-- Every vertex incident to a high pair lies in one of the two
specified components, including when the given vertex is a leaf. -/
theorem components (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (h12 : (highPairs G).card = 12) :
    ∀ v ∈ high G, ∃ C, v ∈ C ∧ FourComponent G C := by
  have pr := (tight hG hr hn h12).1
  intro v hv
  rcases pr v hv with ⟨h1, hs, _⟩ | ⟨hd, _, hk⟩ | ⟨hd, _, hk⟩
  · obtain ⟨u, hu⟩ := (mem_filter.mp hv).2
    have hm := reverse_mate (mem_highMates.mpr hu)
    have donor : v ∈ donors G u := mem_filter.mpr ⟨hm, h1, hs⟩
    have pos := card_pos.mpr ⟨v, donor⟩
    rcases pr u (endpoint hm) with ⟨_, _, hk⟩ | ⟨hd, _, hk⟩ | ⟨hd, _, hk⟩
    · omega
    · exact path pr hd hk (mem_insert_of_mem hm)
    exact star hd hk (mem_insert_of_mem hm)
  · exact path pr hd hk (mem_insert_self _ _)
  exact star hd hk (mem_insert_self _ _)

private theorem component_facts {C : Finset V} (h : FourComponent G C) :
    C.card = 4 ∧ C ⊆ high G ∧ ∀ x ∈ C, highMates G x ⊆ C := by
  obtain ⟨a, b, c, d, rfl, hab, hac, had, hbc, hbd, hcd, ha, shape⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [card_insert_of_notMem (by simp [hab, hac, had]),
      card_insert_of_notMem (by simp [hbc, hbd]), card_pair_eq_two_iff.mpr hcd]
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    have pos : (highMates G x).Nonempty := by
      rcases shape with ⟨hb, hc, hd⟩ | ⟨hb, hc, hd⟩ <;>
        rcases hx with rfl | rfl | rfl | rfl <;> simp [ha, hb, hc, hd]
    obtain ⟨y, hy⟩ := pos
    exact endpoint hy
  intro x hx
  simp only [mem_insert, mem_singleton] at hx
  rcases shape with ⟨hb, hc, hd⟩ | ⟨hb, hc, hd⟩ <;>
    rcases hx with rfl | rfl | rfl | rfl <;> simp [ha, hb, hc, hd, insert_subset_iff]

/-- Membership in a closed set is constant along each of the three
edges, hence constant on the entire component. -/
private theorem component_subset {C D : Finset V} (h : FourComponent G C)
    (closed : ∀ u ∈ D, highMates G u ⊆ D) {x : V} (hx : x ∈ C) (hx' : x ∈ D) :
    C ⊆ D := by
  have edge {u w : V} (hw : w ∈ highMates G u) : u ∈ D ↔ w ∈ D :=
    ⟨fun hu => closed u hu hw, fun hw' => closed w hw' (reverse_mate hw)⟩
  obtain ⟨a, b, c, d, rfl, _, _, _, _, _, _, ha, shape⟩ := h
  have ab : a ∈ D ↔ b ∈ D := edge (by simp [ha])
  have constant (t : V) (ht : t ∈ ({a, b, c, d} : Finset V)) : t ∈ D ↔ b ∈ D := by
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact ab
    · rfl
    · rcases shape with ⟨_, hc, _⟩ | ⟨_, hc, _⟩ <;> exact edge (by simp [hc])
    rcases shape with ⟨_, hc, hd⟩ | ⟨_, _, hd⟩
    · exact (edge (w := c) (by simp [hd])).trans (edge (by simp [hc]))
    exact edge (by simp [hd])
  exact fun y hy => (constant y hy).mpr ((constant x hx).mp hx')

/-- The components partition the sixteen high endpoints into four sets. -/
theorem four_components (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (h12 : (highPairs G).card = 12) :
    ∃ B : Finset (Finset V), B.card = 4 ∧ (∀ C ∈ B, FourComponent G C) ∧
      (↑B : Set (Finset V)).PairwiseDisjoint id ∧ B.biUnion id = high G := by
  classical
  let B := univ.filter (FourComponent G)
  have shape (C : Finset V) (hc : C ∈ B) : FourComponent G C := (mem_filter.mp hc).2
  have facts (C : Finset V) (hc : C ∈ B) := component_facts (shape C hc)
  have disj : (↑B : Set (Finset V)).PairwiseDisjoint id := by
    intro C hc D hd hne
    refine Finset.disjoint_left.mpr fun x hx hy => hne (eq_of_subset_of_card_le
      (component_subset (shape C hc) (facts D hd).2.2 hx hy) ?_)
    rw [(facts C hc).1, (facts D hd).1]
  have cover : B.biUnion id = high G := by
    ext v
    rw [mem_biUnion]
    constructor
    · rintro ⟨C, hc, hv⟩
      exact (facts C hc).2.1 hv
    intro hv
    obtain ⟨C, hvc, h⟩ := components hG hr hn h12 v hv
    exact ⟨C, mem_filter.mpr ⟨mem_univ _, h⟩, hvc⟩
  refine ⟨B, ?_, shape, disj, cover⟩
  have sizes (C : Finset V) (hc : C ∈ B) : (id C).card = 4 := (facts C hc).1
  have total := card_biUnion disj
  rw [cover, high_count hG hr hn h12, sum_congr rfl sizes, sum_const, smul_eq_mul] at total
  omega

/-- Equality in `Ramsey310ElevenPairs.twelve_pairs`. Every nontrivial
high component is a four-vertex path or a three-leaf star. The twelve
sorted pairs partition the twenty-four outside roots into pairs. -/
theorem twelve_equality (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (h12 : (highPairs G).card = 12) :
    (high G).card = 16 ∧
    (∃ B : Finset (Finset V), B.card = 4 ∧ (∀ C ∈ B, FourComponent G C) ∧
      (↑B : Set (Finset V)).PairwiseDisjoint id ∧ B.biUnion id = high G) ∧
    (∀ p ∈ highPairs G, (served G p.1 p.2 \ high G).card = 2) ∧
    (↑(highPairs G) : Set (V × V)).PairwiseDisjoint (fun p => served G p.1 p.2 \ high G) ∧
    ∀ x ∉ high G, ∃! p : V × V, p ∈ highPairs G ∧ x ∈ served G p.1 p.2 := by
  have disj := disjoint_services hG hr hn h12
  refine ⟨high_count hG hr hn h12, four_components hG hr hn h12,
    fun _ hp => served_two hG hr hn h12 (pair_mates hp).1, disj, ?_⟩
  intro x hx
  obtain ⟨p, hp, hxp⟩ := mem_biUnion.mp (outside_cover hG hr hn (mem_sdiff.mpr ⟨mem_univ _, hx⟩))
  refine ⟨p, ⟨hp, (mem_sdiff.mp hxp).1⟩, ?_⟩
  rintro q ⟨hq, hxq⟩
  by_contra hne
  exact Finset.disjoint_left.mp (disj hq hp hne) (mem_sdiff.mpr ⟨hxq, hx⟩) hxp

end AutoMath.Ramsey310TwelveEquality
