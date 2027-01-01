import AutoMath.Ramsey310LeafService

/-!
# An isolated high pair serving a single root in the regular 53/50 case

For a served pair uw with no other high mates at either endpoint, at
least four codegree-one partners of u miss w. Their eight neighbours
in the core at u all have codegree three with u. If the served root
is outside the high endpoints, the other such partners are pairwise
high. No global restriction on the high pairs is required.
-/

open Finset SimpleGraph

namespace AutoMath.Ramsey310FourMisses

open Ramsey310Fifteen

section Core

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
  {D X : Finset V}

/-- The six vertices outside one independent eight must meet all seven
edges. Some vertex there has degree at least two. Deleting it leaves
thirteen vertices, so its degree is exactly two. -/
private theorem find_two (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (hd : D.card = 14) (he : (H.induce (D : Set V)).edgeFinset.card = 7)
    {x : V} (hx : H.neighborFinset x ⊆ D) (h8 : H.degree x = 8) :
    (twos H D).Nonempty := by
  have hrow := delete_edges H hx (row_indep H hT x)
  have hs := sum_sdiff hx (f := hits H D)
  rw [handshake, he] at hs
  rw [he] at hrow
  have heavy : ∃ z ∈ D \ H.neighborFinset x, 2 ≤ hits H D z := by
    by_contra! h
    have low := sum_le_sum (fun z hz => Nat.le_of_lt_succ (h z hz))
    rw [sum_const, smul_eq_mul, mul_one, card_sdiff_of_subset hx,
      card_neighborFinset_eq_degree, h8, hd] at low
    omega
  obtain ⟨z, hz, h2⟩ := heavy
  have hzD := (mem_sdiff.mp hz).1
  have sub := singleton_subset_iff.mpr hzD
  have del := delete_edges H sub (by simp [isIndepSet_iff])
  rw [sum_singleton, he] at del
  have floor := (Ramsey310SparseCover.induced_bounds H hT hI (D \ {z})).1
  rw [card_sdiff_of_subset sub, hd, card_singleton] at floor
  exact ⟨z, mem_filter.mpr ⟨hzD, by omega⟩⟩

/-- After a singleton deletion, each of three full rows needs two
residual isolates. The other thirteen outside vertices each need one.
The three isolates can receive at most eighteen hits. -/
theorem no_fourteen (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (h30 : Fintype.card V = 30) (hd : D.card = 14)
    (he : (H.induce (D : Set V)).edgeFinset.card = 7)
    (h6 : ∀ z ∈ D, H.degree z = 6) (hc : X.card = 3)
    (h8 : ∀ x ∈ X, H.neighborFinset x ⊆ D ∧ H.degree x = 8) : False := by
  have hx : X ⊆ univ \ D := by
    intro x h
    exact mem_sdiff.mpr ⟨mem_univ _, fun hin => by
      have := h6 x hin
      have := (h8 x h).2
      omega⟩
  obtain ⟨x, hxX⟩ := card_pos.mp (show 0 < X.card by omega)
  obtain ⟨z, hz⟩ := find_two H hT hI hd he (h8 x hxX).1 (h8 x hxX).2
  have sub := singleton_subset_iff.mpr hz
  have ind : H.IsIndepSet ({z} : Finset V) := by simp [isIndepSet_iff]
  have row := (tight_rows H hT hI h6 hx h8 sub ind
    (by rw [hd, card_singleton]) (by rw [he, card_singleton])).2.2.1
  let R := D \ {z}
  have h13 : R.card = 13 := by
    unfold R
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr
      (mem_filter.mp hz).1), hd, card_singleton]
  have eq : (H.induce (R : Set V)).edgeFinset.card + 8 = R.card := by
    have del := delete_edges H (singleton_subset_iff.mpr (mem_filter.mp hz).1) ind
    rw [sum_singleton, show hits H D z = 2 from (mem_filter.mp hz).2, he] at del
    unfold R at *
    omega
  have count := matching H hI R eq
  have cap := budget H hT hI h6 hx (R := R) sdiff_subset eq
  rw [card_sdiff_of_subset (subset_univ _), card_univ, h30, hd, hc] at cap
  have := card_le_card (inter_subset_left (s₁ := iso H R) (s₂ := iso H D))
  have need : ∑ _x ∈ X, 2 ≤ ∑ x ∈ X, hits H (iso H R) x := by
    apply sum_le_sum
    intro y hy
    have hy3 : 3 ≤ hits H (iso H R) y + hits H {z} y := row y hy
    have hy1 : hits H {z} y ≤ 1 := (card_le_card inter_subset_right).trans (card_singleton _).le
    omega
  rw [sum_const, smul_eq_mul, hc] at need
  omega

/-- Without reciprocity the edge floors leave nine rows. The equation
at w determines t. There are two rows at e = 7, five at e = 9 and
two at e = 10. Only j = 3 leaves fewer than three full rows. -/
private theorem nine_cases {a q y d j t b e : ℕ}
    (ha : 4 ≤ a) (hq : q ≤ 5) (h30 : q + y + d + 1 = 30)
    (h72 : q + 2 * y + 3 * d + a = 72) (hw : j + t + b + a = 9)
    (hb : 1 ≤ b)
    (budget : 2 * e + 8 * q + 4 * y + b ≤ 6 * d + j + (a - 2) * t)
    (floor : d ≤ e + 8) (strict : 14 ≤ d → d ≤ e + 7)
    (fifteen : d = 15 → 9 ≤ e) :
    a = 4 ∧ ((q = 4 ∧ d = 14 ∧ e = 7 ∧ j ≤ 1 ∧ b = 1) ∨
      (q = 5 ∧ d = 15 ∧ ((e = 9 ∧ ((j ≤ 3 ∧ b = 1) ∨ (j = 0 ∧ b = 2))) ∨
        (e = 10 ∧ j ≤ 1 ∧ b = 1)))) := by
  have size : d + a = 14 + q := by omega
  have upper : a ≤ 8 := by omega
  interval_cases a <;> norm_num at budget <;> omega

/-- Vertices of the core with codegree k relative to the first root. -/
def layer (c : V → ℕ) (k : ℕ) := univ.filter fun v => c v = k

variable {c : V → ℕ} {w : V}

/-- Count either vertices or codegree incidences on any part of the core,
including a single neighbourhood. -/
private theorem layers (h4 : 4 ≤ c w) (hpos : ∀ x, 0 < c x)
    (hcap : ∀ x, x ≠ w → c x ≤ 3) (S : Finset V) (f : ℕ → ℕ) :
    ∑ v ∈ S, f (c v) = f 1 * (S ∩ layer c 1).card + f 2 * (S ∩ layer c 2).card +
      f 3 * (S ∩ layer c 3).card + f (c w) * (S ∩ {w}).card := by
  have row (v : V) (_ : v ∈ S) :
      f (c v) = (if v ∈ layer c 1 then f 1 else 0) +
        (if v ∈ layer c 2 then f 2 else 0) + (if v ∈ layer c 3 then f 3 else 0) +
        (if v ∈ ({w} : Finset V) then f (c w) else 0) := by
    simp only [layer, mem_filter, mem_univ, true_and, mem_singleton]
    by_cases hv : v = w
    · subst v
      simp [show c w ≠ 1 by omega, show c w ≠ 2 by omega, show c w ≠ 3 by omega]
    have := hpos v
    have := hcap v hv
    rcases (show c v = 1 ∨ c v = 2 ∨ c v = 3 by omega) with h | h | h <;> simp [hv, h]
  simpa only [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, sum_const, smul_eq_mul,
    mul_comm] using sum_congr rfl row

/-- Sum the Y inequalities and cancel Q–Y against the eight incidences
at each partner, as in LeafService. Keep all three contributions at w. -/
private theorem core_budget (hdeg : ∀ x, H.degree x + c x = 9)
    (h4 : 4 ≤ c w) (hpos : ∀ x, 0 < c x) (hcap : ∀ x, x ≠ w → c x ≤ 3)
    (hi : H.IsIndepSet (layer c 1))
    (hs : ∀ v, c v = 2 → 18 ≤ ∑ x ∈ H.neighborFinset v, c x) :
    let Q := layer c 1
    let Y := layer c 2
    let D := layer c 3
    2 * (H.induce (D : Set V)).edgeFinset.card + 8 * Q.card + 4 * Y.card + hits H D w ≤
      6 * D.card + hits H Q w + (c w - 2) * hits H Y w ∧
    hits H Q w + hits H Y w + hits H D w + c w = 9 := by
  intro Q Y D
  have part (x : V) :
      hits H Q x + hits H Y x + hits H D x + hits H {w} x + c x = 9 := by
    have h := layers h4 hpos hcap (H.neighborFinset x) (fun _ => 1)
    simp only [sum_const, smul_eq_mul, mul_one, one_mul, card_neighborFinset_eq_degree] at h
    exact (congrArg (· + c x) h.symm).trans (hdeg x)
  have seven (x : V) (hx : x ∈ Y) :
      4 + hits H Q x ≤ hits H D x + (c w - 2) * hits H {w} x := by
    have h2 : c x = 2 := (mem_filter.mp hx).2
    have h := hs x h2
    rw [layers h4 hpos hcap _ (fun n => n)] at h
    change 18 ≤ 1 * hits H Q x + 2 * hits H Y x + 3 * hits H D x + c w * hits H {w} x at h
    have := part x
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right (hits H {w} x) (show 2 ≤ c w by omega)
    omega
  have eight (x : V) (hx : x ∈ Q) : hits H Y x + hits H D x + hits H {w} x = 8 := by
    have hz : hits H Q x = 0 := by
      apply card_eq_zero.mpr
      apply disjoint_iff_inter_eq_empty.mp
      exact Finset.disjoint_left.mpr fun y hy hy' =>
        hi hx hy' ((H.mem_neighborFinset _ _).mp hy).ne ((H.mem_neighborFinset _ _).mp hy)
    have h1 : c x = 1 := (mem_filter.mp hx).2
    have := part x
    omega
  have six (x : V) (hx : x ∈ D) :
      hits H Q x + hits H Y x + hits H D x + hits H {w} x = 6 := by
    have h3 : c x = 3 := (mem_filter.mp hx).2
    have := part x
    omega
  have q := sum_congr rfl eight
  rw [sum_add_distrib, sum_add_distrib, hits_comm H Q {w}, sum_singleton,
    sum_const, smul_eq_mul] at q
  have y := sum_le_sum seven
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hits_comm H Y Q, hits_comm H Y {w},
    sum_singleton, sum_const, smul_eq_mul] at y
  have d := sum_congr rfl six
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, hits_comm H D Q, hits_comm H D Y,
    handshake, hits_comm H D {w}, sum_singleton, sum_const, smul_eq_mul] at d
  have hz : hits H {w} w = 0 := by simp [hits]
  have := part w
  omega

/-- Counts and full rows at a failed leaf, before any assumption about
the number of neighbours of w in the third layer. -/
structure LeafCore (c : V → ℕ) (w : V) : Prop where
  triangleFree : H.CliqueFree 3
  indepFree : H.IndepSetFree 9
  order : Fintype.card V = 30
  degree : ∀ x, H.degree x + c x = 9
  high : 4 ≤ c w
  partners : (layer c 1).card ≤ 5
  total : (layer c 1).card + (layer c 2).card + (layer c 3).card + 1 = 30
  incidences : (layer c 1).card + 2 * (layer c 2).card + 3 * (layer c 3).card + c w = 72
  budget : 2 * (H.induce (↑(layer c 3) : Set V)).edgeFinset.card +
    8 * (layer c 1).card + 4 * (layer c 2).card + hits H (layer c 3) w ≤
    6 * (layer c 3).card + hits H (layer c 1) w + (c w - 2) * hits H (layer c 2) w
  split : hits H (layer c 1) w + hits H (layer c 2) w + hits H (layer c 3) w + c w = 9
  full : ∀ x ∈ layer c 1 \ H.neighborFinset w, H.neighborFinset x ⊆ layer c 3

private theorem core_counts (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (h30 : Fintype.card V = 30) (h99 : H.edgeFinset.card = 99)
    (hdeg : ∀ x, H.degree x + c x = 9)
    (h4 : 4 ≤ c w) (hpos : ∀ x, 0 < c x) (hcap : ∀ x, x ≠ w → c x ≤ 3)
    (hq : (layer c 1).card ≤ 5) (hi : H.IsIndepSet (layer c 1))
    (hs : ∀ v, c v = 2 → 18 ≤ ∑ x ∈ H.neighborFinset v, c x)
    (hf : ∀ x ∈ layer c 1 \ H.neighborFinset w, H.neighborFinset x ⊆ layer c 3) :
    LeafCore H c w := by
  let Q := layer c 1
  let Y := layer c 2
  let D := layer c 3
  have total := layers h4 hpos hcap univ (fun _ => 1)
  simp only [univ_inter, card_singleton, sum_const, smul_eq_mul, mul_one, one_mul,
    card_univ, h30] at total
  have inc := sum_congr (s₁ := univ) rfl (fun v _ => hdeg v)
  rw [sum_add_distrib, sum_degrees_eq_twice_card_edges, h99, sum_const, smul_eq_mul,
    card_univ, h30] at inc
  have cols := layers h4 hpos hcap univ (fun n => n)
  simp only [univ_inter, card_singleton, mul_one, one_mul] at cols
  have h72 : Q.card + 2 * Y.card + 3 * D.card + c w = 72 :=
    cols.symm.trans (by omega)
  obtain ⟨budget, hw⟩ := core_budget H hdeg h4 hpos hcap hi hs
  exact ⟨hT, hI, h30, hdeg, h4, hq, total.symm, h72, budget, hw, hf⟩

/-- Use only the one guaranteed hit in D. With three full rows we can
exclude seven and nine edges. Otherwise j = 3 and nine edges remain. -/
private theorem core_profile (facts : LeafCore H c w) (hb : 1 ≤ hits H (layer c 3) w) :
    c w = 4 ∧ (layer c 1).card = 5 ∧ (layer c 3).card = 15 ∧
    hits H (layer c 3) w = 1 ∧
    ((hits H (layer c 1) w ≤ 1 ∧ (H.induce (↑(layer c 3) : Set V)).edgeFinset.card = 10) ∨
     (hits H (layer c 1) w = 3 ∧ (H.induce (↑(layer c 3) : Set V)).edgeFinset.card = 9)) := by
  obtain ⟨hT, hI, h30, hdeg, h4, hq, total, h72, budget, hw, hf⟩ := facts
  let D := layer c 3
  have six (v : V) (hv : v ∈ D) : H.degree v = 6 := by
    have h3 : c v = 3 := (mem_filter.mp hv).2
    have := hdeg v
    omega
  obtain ⟨ha, cases⟩ := nine_cases h4 hq total h72 hw hb budget
    (Ramsey310SparseCover.induced_bounds H hT hI D).1
    (Ramsey310FiveRoots.strict_bound H D hT hI h30 (fun v hv => (six v hv).le))
    (Ramsey310InternalDegrees.internal_edges H D hT hI h30 six).1
  have count : (layer c 1 \ H.neighborFinset w).card + hits H (layer c 1) w =
      (layer c 1).card := by
    rw [hits, inter_comm, card_sdiff_add_card_inter]
  by_cases rows : 3 ≤ (layer c 1 \ H.neighborFinset w).card
  case neg => omega
  obtain ⟨S, hS, hc⟩ := exists_subset_card_eq rows
  have eight (v : V) (hv : v ∈ S) : H.neighborFinset v ⊆ D ∧ H.degree v = 8 := by
    have h1 : c v = 1 := (mem_filter.mp (mem_sdiff.mp (hS hv)).1).2
    have := hdeg v
    exact ⟨hf v (hS hv), by omega⟩
  rcases cases with ⟨_, hd, he, _⟩ | ⟨hq5, hd, h⟩
  · exact (no_fourteen H hT hI h30 hd he six hc eight).elim
  rcases h with ⟨he, _⟩ | ⟨he, hj, hb'⟩
  · exact (no_fifteen H hT hI h30 hd he six hc eight).elim
  exact ⟨ha, hq5, hd, hb', Or.inl ⟨hj, he⟩⟩

end Core

open Ramsey310SecondRoot Ramsey310RegularExterior Ramsey310HighPairs Ramsey310SixPairs
open Ramsey310FullRoot (V)
open Ramsey310SevenPairs (partner_exterior)
open Ramsey310NinePairs (threes full_row partners_stable five_partners)
open Ramsey310TenPairs (highMates mem_highMates)

variable {G : SimpleGraph V} [DecidableRel G.Adj] {u w x y z : V}

private theorem off (hu : highMates G u = {w}) (v : V) (hv : v ≠ u) (hv' : v ≠ w) :
    (common G u v).card ≤ 3 := by
  by_contra! h
  exact hv' (mem_singleton.mp (hu.subset (mem_highMates.mpr ⟨hv.symm, h⟩)))

/-- A full row is the entire core neighbourhood of a partner missing w. -/
theorem full (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ¬ GoodRoot G u) (hu : highMates G u = {w})
    (hx : x ∈ partners G univ u) (hm : ¬ G.Adj w x) :
    wing G x u ⊆ threes G u := by
  intro v hv
  obtain ⟨hxv, huv⟩ := mem_wing.mp hv
  have hne : v ≠ u := by
    rintro rfl
    exact ((mem_exterior G).mp (partner_exterior hG hr hx)).2 hxv.symm
  exact mem_filter.mpr ⟨(mem_exterior G).mpr ⟨hne, huv⟩,
    full_row hG hr hn (off hu) hx hm v hv⟩

/-- The mate of x at w misses u and belongs to the full row of x at u. -/
theorem one_three (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ¬ GoodRoot G u) (hu : highMates G u = {w})
    (hx : x ∈ served G u w) : 1 ≤ (wing G w u ∩ threes G u).card := by
  have hm : w ∈ highMates G u := hu.symm ▸ mem_singleton_self _
  have hne := (mem_highMates.mp hm).1
  obtain ⟨hxu, hxw⟩ := mem_inter.mp hx
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (common G w x).card by
    rw [show (common G w x).card = 1 from (mem_filter.mp hxw).2]; decide)
  have hwv := Ramsey310UncappedPairs.served_mates hG hr hne.symm
    (mem_inter.mpr ⟨hxw, hxu⟩) hv
  have miss := ((mem_exterior G).mp (partner_exterior hG hr hxw)).2
  exact card_pos.mpr ⟨v, mem_inter.mpr ⟨hwv, full hG hr hn hu hxu miss
    (mem_wing.mpr ⟨(mem_common.mp hv).2, (mem_wing.mp hwv).2⟩)⟩⟩

theorem map_partners (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9) (u : V) :
    (layer (fun v : exterior G u => (common G u v).card) 1).map
      (Function.Embedding.subtype (· ∈ exterior G u)) = partners G univ u := by
  ext v
  rw [mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩
  · intro hv
    exact ⟨⟨v, partner_exterior hG hr hv⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩, rfl⟩

theorem map_threes (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (layer (fun v : exterior G u => (common G u v).card) 3).map
      (Function.Embedding.subtype (· ∈ exterior G u)) = threes G u := by
  ext v
  rw [mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact mem_filter.mpr ⟨z.property, (mem_filter.mp hz).2⟩
  · intro hv
    exact ⟨⟨v, (mem_filter.mp hv).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩, rfl⟩

/-- Transfer the third-layer count between the core and the original graph. -/
theorem hits_threes (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (p : exterior G u) :
    hits (core G u) (layer (fun v : exterior G u => (common G u v).card) 3) p =
      (wing G p u ∩ threes G u).card := by
  let E := Function.Embedding.subtype (· ∈ exterior G u)
  have mapD := map_threes G u
  have mapN : ((core G u).neighborFinset p).map E = wing G p u := core_neighbors u p
  rw [hits, ← card_map E, map_inter, mapN, mapD]

/-- Failure at u gives all core constraints without using service. -/
theorem leaf_core (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ¬ GoodRoot G u) (p : exterior G u) (hu : highMates G u = {p.val}) :
    LeafCore (core G u) (fun v => (common G u v).card) p := by
  have hm : p.val ∈ highMates G u := hu.symm ▸ mem_singleton_self _
  have h4 := (mem_highMates.mp hm).2
  let c (v : exterior G u) := (common G u v).card
  have partner (v : exterior G u) (hv : v ∈ layer c 1) : v.val ∈ partners G univ u :=
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩
  have q : (layer c 1).card = (partners G univ u).card := by
    rw [← map_partners hG hr u, card_map]
  refine core_counts (core G u) (w := p) (c := c)
    (core_triangleFree G hG.1 u) (core_indepSetFree G hG.2 u) ?_ (first_core_edges hG hr u)
    (degree_add_codegree hr u) h4 (codegree_pos hG hr u) ?_
    (q.le.trans (five_partners hG hr hn (off hu))) ?_ ?_ ?_
  · rw [card_exterior, Fintype.card_fin, hr u]
  · intro v hv
    exact off hu v ((mem_exterior G).mp v.property).1 (fun e => hv (Subtype.ext e))
  · intro v hv z hz _
    exact partners_stable hG hr hn (off hu) v (partner v hv) z (partner z hz)
  · intro v hv
    change (common G u v).card = 2 at hv
    have h7 : (core G u).degree v = 7 := by have := degree_add_codegree hr u v; omega
    have h := (missed_ceilings hG hr hn).1 v h7
    rw [exterior_edges hG hr, hv, cross_sum hG] at h
    unfold c
    omega
  · intro v hv z hz
    obtain ⟨hvQ, hmv⟩ := mem_sdiff.mp hv
    have miss : ¬ G.Adj p v := fun e => hmv (((core G u).mem_neighborFinset _ _).mpr e)
    have hz' : z.val ∈ wing G v u := mem_wing.mpr
      ⟨((core G u).mem_neighborFinset _ _).mp hz, ((mem_exterior G).mp z.property).2⟩
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp
      (full hG hr hn hu (partner v hvQ) miss hz')).2⟩

/-- A single hit in the third layer suffices for the two alternatives. -/
theorem leaf_profiles_of_hit (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ¬ GoodRoot G u) (hu : highMates G u = {w})
    (hb : 1 ≤ (wing G w u ∩ threes G u).card) :
    let D := univ.filter fun v : exterior G u => (common G u v).card = 3
    (common G u w).card = 4 ∧ (partners G univ u).card = 5 ∧ (threes G u).card = 15 ∧
    (wing G w u ∩ threes G u).card = 1 ∧
    (((wing G w u ∩ partners G univ u).card ≤ 1 ∧
      ((core G u).induce (D : Set (exterior G u))).edgeFinset.card = 10) ∨
     ((wing G w u ∩ partners G univ u).card = 3 ∧
      ((core G u).induce (D : Set (exterior G u))).edgeFinset.card = 9)) := by
  have hm : w ∈ highMates G u := by rw [hu]; exact mem_singleton_self _
  let p : exterior G u := ⟨w, Ramsey310ElevenPairs.high_exterior hG hm⟩
  let c (v : exterior G u) := (common G u v).card
  let E := Function.Embedding.subtype (· ∈ exterior G u)
  have mapQ : (layer c 1).map E = partners G univ u := map_partners hG hr u
  have mapD : (layer c 3).map E = threes G u := map_threes G u
  have mapN : ((core G u).neighborFinset p).map E = wing G w u := core_neighbors u p
  have q : (layer c 1).card = (partners G univ u).card := by rw [← mapQ, card_map]
  have d : (layer c 3).card = (threes G u).card := by rw [← mapD, card_map]
  have b : hits (core G u) (layer c 3) p = (wing G w u ∩ threes G u).card := hits_threes G u p
  have j : hits (core G u) (layer c 1) p = (wing G w u ∩ partners G univ u).card := by
    rw [hits, ← card_map E, map_inter, mapN, mapQ]
  rw [← q, ← d, ← b, ← j]
  exact core_profile (core G u) (leaf_core hG hr hn p hu) (hb.trans b.ge)

/-- The two alternatives at a served leaf. Neither the number of
high mates at w nor the high degree of x is restricted. -/
theorem leaf_profiles (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ¬ GoodRoot G u) (hu : highMates G u = {w})
    (hx : x ∈ served G u w) :
    let D := univ.filter fun v : exterior G u => (common G u v).card = 3
    (common G u w).card = 4 ∧ (partners G univ u).card = 5 ∧ (threes G u).card = 15 ∧
    (wing G w u ∩ threes G u).card = 1 ∧
    (((wing G w u ∩ partners G univ u).card ≤ 1 ∧
      ((core G u).induce (D : Set (exterior G u))).edgeFinset.card = 10) ∨
     ((wing G w u ∩ partners G univ u).card = 3 ∧
      ((core G u).induce (D : Set (exterior G u))).edgeFinset.card = 9)) := by
  exact leaf_profiles_of_hit hG hr hn hu (one_three hG hr hn hu hx)

/-- The one-root profile at u. The root x need only be served. It is
allowed to be a high endpoint itself. -/
theorem profile (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (hu : highMates G u = {w}) (hw : highMates G w = {u})
    (hx : x ∈ served G u w) :
    let D := univ.filter fun v : exterior G u => (common G u v).card = 3
    (common G u w).card = 4 ∧ (partners G univ u).card = 5 ∧ (threes G u).card = 15 ∧
    (wing G w u ∩ threes G u).card = 1 ∧ (wing G w u ∩ partners G univ u).card ≤ 1 ∧
    ((core G u).induce (D : Set (exterior G u))).edgeFinset.card = 10 := by
  obtain ⟨ha, hq, hd, hb, h⟩ := leaf_profiles hG hr (hn u) hu hx
  refine ⟨ha, hq, hd, hb, ?_⟩
  rcases h with h | ⟨hj, _⟩
  · exact h
  have hm : w ∈ highMates G u := hu.symm ▸ mem_singleton_self w
  have lower := (Ramsey310PairQuotient.four_nonpartners hG hr hn
    (mem_highMates.mp hm).1 (off hu) (off hw) hx).1
  have count := card_sdiff_add_card_inter (wing G w u) (partners G univ u)
  have size := wing_size hr w u
  rw [common, inter_comm, ← common] at size
  omega

/-- At least four partners miss w, counted as q − j. In particular
this holds for any x in the served set outside the high endpoints. -/
theorem four_misses (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (hu : highMates G u = {w}) (hw : highMates G w = {u})
    (hx : x ∈ served G u w) :
    4 ≤ (partners G univ u \ G.neighborFinset w).card := by
  obtain ⟨_, hq, _, _, hj, _⟩ := profile hG hr hn hu hw hx
  have eq : partners G univ u ∩ G.neighborFinset w = wing G w u ∩ partners G univ u := by
    ext v
    rw [mem_inter, mem_inter, mem_wing, mem_neighborFinset]
    exact ⟨fun h => ⟨⟨h.2, ((mem_exterior G).mp (partner_exterior hG hr h.1)).2⟩, h.1⟩,
      fun h => ⟨h.2, h.1.1⟩⟩
  have h := card_sdiff_add_card_inter (partners G univ u) (G.neighborFinset w)
  rw [eq] at h
  omega

/-- If x is outside the high endpoints, two other full rows must have
high codegree. Otherwise the three independent eights would occupy at
least sixteen of the fifteen available columns. -/
theorem other_rows_high (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (hu : highMates G u = {w}) (hw : highMates G w = {u})
    (hx : x ∈ served G u w \ high G)
    (hy : y ∈ partners G univ u \ G.neighborFinset w)
    (hz : z ∈ partners G univ u \ G.neighborFinset w)
    (hxy : x ≠ y) (hxz : x ≠ z) : 4 ≤ (common G y z).card := by
  obtain ⟨hs, hout⟩ := mem_sdiff.mp hx
  obtain ⟨hxu, hxw⟩ := mem_inter.mp hs
  obtain ⟨hyu, hyw⟩ := mem_sdiff.mp hy
  obtain ⟨hzu, hzw⟩ := mem_sdiff.mp hz
  let H := core G u
  let E := Function.Embedding.subtype (· ∈ exterior G u)
  let i : exterior G u := ⟨x, partner_exterior hG hr hxu⟩
  let j : exterior G u := ⟨y, partner_exterior hG hr hyu⟩
  let k : exterior G u := ⟨z, partner_exterior hG hr hzu⟩
  have row (v : exterior G u) (hv : v.val ∈ partners G univ u) :
      (H.neighborFinset v).card = 8 := by
    have hv1 : (common G u v).card = 1 := (mem_filter.mp hv).2
    rw [card_neighborFinset_eq_degree]
    have h : H.degree v + (common G u v).card = 9 := degree_add_codegree hr u v
    omega
  have small (p q : exterior G u) (hc : (common G p q).card ≤ 3) :
      (H.neighborFinset p ∩ H.neighborFinset q).card ≤ 3 := by
    rw [← card_map E, map_inter, show (H.neighborFinset p).map E = wing G p u
      from core_neighbors u p, show (H.neighborFinset q).map E = wing G q u from core_neighbors u q]
    exact (card_le_card (inter_subset_inter sdiff_subset sdiff_subset)).trans hc
  by_contra! h
  have ind := row_indep H (core_triangleFree G hG.1 u)
  have bound := Ramsey310CappedCover.three_sets H (core_indepSetFree G hG.2 u)
    _ _ _ (ind i) (ind j) (ind k) (row i hxu) (row j hyu) (row k hzu)
    (small i j (cap hout hxy)) (small i k (cap hout hxz)) (small j k (Nat.le_of_lt_succ h))
  rw [← card_map E, map_union, map_union] at bound
  simp only [H, E, core_neighbors] at bound
  have sub : wing G x u ∪ wing G y u ∪ wing G z u ⊆ threes G u :=
    union_subset (union_subset
      (full hG hr (hn u) hu hxu ((mem_exterior G).mp (partner_exterior hG hr hxw)).2)
      (full hG hr (hn u) hu hyu (fun e => hyw ((G.mem_neighborFinset _ _).mpr e))))
      (full hG hr (hn u) hu hzu (fun e => hzw ((G.mem_neighborFinset _ _).mpr e)))
  have lower : 16 ≤ (threes G u).card := bound.trans (card_le_card sub)
  rw [(profile hG hr hn hu hw hs).2.2.1] at lower
  omega

/-- In particular there is a triangle in the graph of high pairs,
with all three vertices among the partners of u missing w. -/
theorem high_triangle (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (hu : highMates G u = {w}) (hw : highMates G w = {u})
    (hx : x ∈ served G u w \ high G) :
    ∃ S ⊆ (partners G univ u \ G.neighborFinset w).erase x, S.card = 3 ∧
      ∀ y ∈ S, ∀ z ∈ S, y ≠ z → 4 ≤ (common G y z).card := by
  have hs := (mem_sdiff.mp hx).1
  obtain ⟨hxu, hxw⟩ := mem_inter.mp hs
  have hm : x ∈ partners G univ u \ G.neighborFinset w :=
    mem_sdiff.mpr ⟨hxu, fun h => ((mem_exterior G).mp (partner_exterior hG hr hxw)).2
      ((G.mem_neighborFinset _ _).mp h)⟩
  have h3 : 3 ≤ ((partners G univ u \ G.neighborFinset w).erase x).card := by
    rw [card_erase_of_mem hm]
    have := four_misses hG hr hn hu hw hs
    omega
  obtain ⟨S, sub, hc⟩ := exists_subset_card_eq h3
  refine ⟨S, sub, hc, ?_⟩
  intro y hy z hz _
  obtain ⟨hyx, hy'⟩ := mem_erase.mp (sub hy)
  obtain ⟨hzx, hz'⟩ := mem_erase.mp (sub hz)
  exact other_rows_high hG hr hn hu hw hx hy' hz' hyx.symm hzx.symm

end AutoMath.Ramsey310FourMisses
