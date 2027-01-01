import AutoMath.Ramsey310NinePairs

/-!
# Ten high pairs in the regular 53/50 covering

At a high endpoint u, count each outside root served through u only once.
If d high pairs meet u, at most 4d − 2 outside roots count there. The
key case is d = 2. An edge between the two served sets forces both pairs
to have codegree at least five, leaving room for at most three roots each.

Every outside root counts at both ends of a serving pair. Summing the
local inequality gives 80 ≤ 8 times the number of high pairs.
-/

open Finset SimpleGraph

namespace AutoMath.Ramsey310TenPairs

open Ramsey310SecondRoot Ramsey310RegularExterior Ramsey310HighPairs Ramsey310SixPairs
open Ramsey310FullRoot (V stable)
open Ramsey310SevenPairs (served_location partner_exterior)
open Ramsey310EightPairs (ends outside_cover)
open Ramsey310UncappedPairs (otherPairs other_charges wing_sum independent_four)
open Ramsey310PartnerRows (five_of_stable)
open Ramsey310NinePairs (served_outside_le_two)

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Opposite endpoints of all high pairs through u, in either order. -/
def highMates (u : V) := univ.filter fun w => u ≠ w ∧ 4 ≤ (common G u w).card

/-- Distinct outside roots served through u. -/
def outsideRoots (u : V) :=
  (highMates G u).biUnion fun w => served G u w \ high G

variable {G} {u w z s t : V}

theorem mem_highMates : w ∈ highMates G u ↔ u ≠ w ∧ 4 ≤ (common G u w).card := by
  simp [highMates]

private theorem roots_sub (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    outsideRoots G u ⊆ partners G univ u := by
  intro s hs
  obtain ⟨_, _, hs⟩ := mem_biUnion.mp hs
  exact (mem_inter.mp (mem_sdiff.mp hs).1).1

/-! ## Relating mates to sorted pairs -/

private def pairAt (u w : V) : V × V := if u < w then (u, w) else (w, u)

private theorem pairAt_mem (hw : w ∈ highMates G u) :
    pairAt u w ∈ highPairs G ∧ u ∈ ends (pairAt u w) ∧ w ∈ ends (pairAt u w) := by
  obtain ⟨hne, h4⟩ := mem_highMates.mp hw
  rcases lt_or_gt_of_ne hne with h | h
  · rw [pairAt, ite_eq_left h]
    exact ⟨mem_filter.mpr ⟨mem_univ _, h, h4⟩, by simp [ends]⟩
  rw [pairAt, ite_eq_right h.not_gt]
  rw [common, inter_comm] at h4
  exact ⟨mem_filter.mpr ⟨mem_univ _, h, h4⟩, by simp [ends]⟩

/-- Each sorted pair gives one mate at each endpoint. -/
theorem pair_mates {p : V × V} (hp : p ∈ highPairs G) :
    p.2 ∈ highMates G p.1 ∧ p.1 ∈ highMates G p.2 := by
  obtain ⟨hlt, h4⟩ := (mem_filter.mp hp).2
  refine ⟨mem_highMates.mpr ⟨hlt.ne, h4⟩, mem_highMates.mpr ⟨hlt.ne.symm, ?_⟩⟩
  rw [common, inter_comm]
  exact h4

theorem incident_card (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (highMates G u).card = ((highPairs G).filter fun p => u ∈ ends p).card := by
  refine card_bij (fun w _ => pairAt u w) (fun _ hw =>
    mem_filter.mpr ⟨(pairAt_mem hw).1, (pairAt_mem hw).2.1⟩) ?_ ?_
  · intro a _ b _ h
    unfold pairAt at h
    split at h <;> split at h <;> simp only [Prod.mk.injEq] at h <;> grind
  · intro p hpinc
    obtain ⟨hp, hu⟩ := mem_filter.mp hpinc
    have hlt := (mem_filter.mp hp).2.1
    rcases mem_insert.mp hu with rfl | hu
    · exact ⟨p.2, (pair_mates hp).1, by simp [pairAt, hlt]⟩
    rw [mem_singleton.mp hu]
    exact ⟨p.1, (pair_mates hp).2, by simp [pairAt, hlt.not_gt]⟩

/-! ## Two high pairs at u -/

/-- An edge in a single served set would require two *other* pairs at u. -/
theorem served_stable (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (hd : (highMates G u).card ≤ 2)
    (hw : w ∈ highMates G u) : stable G (served G u w \ high G) := by
  intro s hs t ht e
  have h2 := (other_charges hG hr (mem_highMates.mp hw).1 hs ht (hn s) (hn t) e).1
  have hlt : otherPairs G u w ⊂ (highPairs G).filter fun p => u ∈ ends p := by
    refine ⟨fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩, ?_⟩
    obtain ⟨hp, hu, hw'⟩ := pairAt_mem hw
    exact fun sub => (mem_filter.mp (sub (mem_filter.mpr ⟨hp, hu⟩))).2.2 hw'
  rw [incident_card] at hd
  exact (card_lt_card hlt).not_ge (hd.trans h2)

/-- A row of eight summing to 24 with one entry 1 and at most one
exception to the cap of three must contain that exception. The bound
is attained by 1 + 6 · 3 + 5. -/
private theorem row_exception {R : Finset V} {f : V → ℕ}
    (h8 : R.card = 8) (h24 : ∑ b ∈ R, f b = 24) (ht : t ∈ R) (h1 : f t = 1)
    (hc : ∀ b ∈ R, b ≠ z → f b ≤ 3) : z ∈ R ∧ 5 ≤ f z := by
  have step (b : V) (hb : b ∈ R) :
      f b + (if b = t then 2 else 0) ≤ 3 + if b = z then f z - 3 else 0 := by
    by_cases h : b = t
    · subst b
      simp [h1]
    rw [ite_eq_right h]
    split
    · subst b
      omega
    · exact hc b hb (by assumption)
  have h := sum_le_sum step
  rw [sum_add_distrib, h24, sum_ite_eq', ite_eq_left ht, sum_add_distrib, sum_const,
    smul_eq_mul, h8, sum_ite_eq'] at h
  split at h
  · exact ⟨by assumption, by omega⟩
  · omega

/-- For an edge from s served by u,w to another partner t of u, the
opposite endpoint w is absent from the s-wing. Only z can offset t. -/
theorem cross_five (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hsn : ¬ GoodRoot G s) (hd : highMates G u = {w, z})
    (hs : s ∈ served G u w \ high G) (ht : t ∈ partners G univ u) (e : G.Adj s t) :
    z ∈ wing G s u ∧ 5 ≤ (common G u z).card := by
  have hw : w ∈ highMates G u := by rw [hd]; exact mem_insert_self _ _
  obtain ⟨hs, hso⟩ := mem_sdiff.mp hs
  obtain ⟨hu, hsw⟩ := mem_inter.mp (served_location hG hr (mem_highMates.mp hw).1 hs).1
  have h1 : (common G u s).card = 1 := (mem_filter.mp (mem_inter.mp hs).1).2
  obtain ⟨h8, h24⟩ := wing_sum hG hr hso hsn hu h1
  have htw : t ∈ wing G s u :=
    mem_wing.mpr ⟨e, ((mem_exterior G).mp (partner_exterior hG hr ht)).2⟩
  refine row_exception h8 h24 htw (mem_filter.mp ht).2 ?_
  intro b hb hbz
  have miss (a : V) (ha : s ∈ exterior G a) : a ≠ b := by
    rintro rfl
    exact ((mem_exterior G).mp ha).2 (mem_wing.mp hb).1.symm
  by_contra! h4
  have hm := mem_highMates.mpr ⟨miss u hu, h4⟩
  rw [hd] at hm
  exact (miss w hsw) ((mem_insert.mp hm).resolve_right fun h => hbz (mem_singleton.mp h)).symm

private theorem at_most_three (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hw : w ∈ highMates G u) (hi : stable G (served G u w \ high G))
    (h5 : 5 ≤ (common G u w).card) : (served G u w \ high G).card ≤ 3 := by
  by_contra! h
  obtain ⟨hne, h4⟩ := mem_highMates.mp hw
  have := (independent_four hG hr hne h4 sdiff_subset hi h).1
  omega

/-- Two incident pairs serve at most six distinct outside roots. -/
theorem degree_two (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (hd : (highMates G u).card = 2) :
    (outsideRoots G u).card ≤ 6 := by
  by_cases hi : stable G (outsideRoots G u)
  · exact (five_of_stable hG hr (roots_sub G u) hi).trans (by decide)
  unfold stable at hi
  push Not at hi
  obtain ⟨s, hs, t, ht, e⟩ := hi
  obtain ⟨w, hw, hsw⟩ := mem_biUnion.mp hs
  obtain ⟨z, hz, htz⟩ := mem_biUnion.mp ht
  have iw := served_stable hG hr hn hd.le hw
  have iz := served_stable hG hr hn hd.le hz
  have hwz : w ≠ z := by
    rintro rfl
    exact iw s hsw t htz e
  have he : highMates G u = {w, z} := by
    refine (eq_of_subset_of_card_le (insert_subset hw (singleton_subset_iff.mpr hz)) ?_).symm
    rw [hd, card_pair_eq_two_iff.mpr hwz]
  have h5z := (cross_five hG hr (hn s) he hsw (roots_sub G u ht) e).2
  have h5w := (cross_five hG hr (hn t) (he.trans (Finset.pair_comm w z)) htz
    (roots_sub G u hs) e.symm).2
  rw [outsideRoots, he, biUnion_insert, singleton_biUnion]
  exact (card_union_le _ _).trans (Nat.add_le_add
    (at_most_three hG hr hw iw h5w) (at_most_three hG hr hz iz h5z))

/-- Count each outside root at most once at u, even if several pairs
through u serve it. The two added units account for u itself. -/
theorem endpoint_capacity (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (u : V) (hu : u ∈ high G) :
    (outsideRoots G u).card + 2 ≤ 4 * (highMates G u).card := by
  obtain ⟨w, hne, h4⟩ := (mem_filter.mp hu).2
  have hw : w ∈ highMates G u := mem_highMates.mpr ⟨hne, h4⟩
  have hpos := card_pos.mpr ⟨w, hw⟩
  by_cases h1 : (highMates G u).card = 1
  · have he : highMates G u = {w} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr hw) (by simp [h1])).symm
    have h2 := served_outside_le_two hG hr (hn u) hne h4 fun _ hbu hb =>
      card_le_one_iff.mp h1.le (mem_highMates.mpr ⟨hbu.symm, hb⟩) hw
    rw [outsideRoots, he, singleton_biUnion, card_singleton]
    omega
  by_cases h2 : (highMates G u).card = 2
  · have := degree_two hG hr hn h2
    omega
  have := (card_le_card (roots_sub G u)).trans (partner_bound hG hr univ u)
  omega

/-! ## Double counting -/

private theorem count_by_point {α : Type} (P : Finset α) (B : Finset V) (f : α → Finset V)
    (hf : ∀ a ∈ P, f a ⊆ B) :
    (∑ a ∈ P, (f a).card) = ∑ b ∈ B, (P.filter fun a => b ∈ f a).card := by
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (hf a ha)]

private theorem ends_high {p : V × V} (hp : p ∈ highPairs G) : ends p ⊆ high G := by
  have high_of_mate {a b : V} (hb : b ∈ highMates G a) : a ∈ high G :=
    mem_filter.mpr ⟨mem_univ _, b, mem_highMates.mp hb⟩
  exact insert_subset (high_of_mate (pair_mates hp).1)
    (singleton_subset_iff.mpr (high_of_mate (pair_mates hp).2))

/-- Each high pair occurs exactly twice in the sum of local degrees. -/
theorem sum_degrees (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ u ∈ high G, (highMates G u).card) = 2 * (highPairs G).card := by
  simp_rw [incident_card]
  rw [← count_by_point (highPairs G) (high G) ends (fun _ hp => ends_high hp)]
  have two (p : V × V) (hp : p ∈ highPairs G) : (ends p).card = 2 :=
    card_pair_eq_two_iff.mpr (mem_filter.mp hp).2.1.ne
  rw [sum_congr rfl two, sum_const, smul_eq_mul, Nat.mul_comm]

/-- Both ends of a serving pair count the root, in either order. -/
theorem double_cover (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) :
    2 * (univ \ high G).card ≤ ∑ u ∈ high G, (outsideRoots G u).card := by
  have sub (u : V) (_ : u ∈ high G) : outsideRoots G u ⊆ univ \ high G := by
    intro s hs
    obtain ⟨_, _, h⟩ := mem_biUnion.mp hs
    exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp h).2⟩
  have two (s : V) (hs : s ∈ univ \ high G) :
      2 ≤ ((high G).filter fun u => s ∈ outsideRoots G u).card := by
    obtain ⟨p, hp, h⟩ := mem_biUnion.mp (outside_cover hG hr hn hs)
    have he : (ends p).card = 2 := card_pair_eq_two_iff.mpr (mem_filter.mp hp).2.1.ne
    refine he.ge.trans (card_le_card fun u hu => mem_filter.mpr ⟨ends_high hp hu, ?_⟩)
    rcases mem_insert.mp hu with rfl | hu
    · exact mem_biUnion.mpr ⟨p.2, (pair_mates hp).1, h⟩
    rw [mem_singleton.mp hu]
    rw [show served G p.1 p.2 = served G p.2 p.1 from inter_comm _ _] at h
    exact mem_biUnion.mpr ⟨p.1, (pair_mates hp).2, h⟩
  rw [count_by_point _ _ _ sub, Nat.mul_comm]
  simpa only [sum_const, smul_eq_mul] using sum_le_sum two

/-- Failure of every regular 53/50 test forces at least ten high pairs,
even when different pairs share endpoints. -/
theorem ten_pairs (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) : 10 ≤ (highPairs G).card := by
  have total := sum_le_sum (endpoint_capacity hG hr hn)
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, sum_degrees] at total
  have cover := double_cover hG hr hn
  have part := card_sdiff_add_card_eq_card (subset_univ (high G))
  rw [card_univ, Fintype.card_fin] at part
  omega

end AutoMath.Ramsey310TenPairs
