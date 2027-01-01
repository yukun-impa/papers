import AutoMath.Ramsey310FourteenPairs
import AutoMath.Ramsey310OneMate
import AutoMath.Ramsey310TwoMates

/-!
# The regular 53/50 two-root covering

Four units of slack at fourteen high pairs force at least six saturated
endpoints. A degree count inside a failed core excludes even one such
endpoint. Keeping the equality conditions also rules out universal
failure for arbitrary numbers of high pairs.
-/

open Finset SimpleGraph

namespace AutoMath.Ramsey310Regular5350

open Ramsey310SecondRoot Ramsey310RegularExterior Ramsey310HighPairs
open Ramsey310FullRoot (V)
open Ramsey310SixPairs (highPairs)
open Ramsey310TenPairs (highMates mem_highMates outsideRoots sum_degrees)
open Ramsey310ElevenPairs (freeRows sub_partners high_exterior mass column_count)
open Ramsey310FourteenPairs (endpointSlack endpoint_charge slack_balance fourteen_pairs)
open Ramsey310OneMate (min_high_degree)
open Ramsey310TwoMates (freeRows_le_one joint_places)
open Ramsey310TwelveEquality (counted)

section Saturation

variable {G : SimpleGraph V} [DecidableRel G.Adj] {u w z : V}

def saturated (G : SimpleGraph V) [DecidableRel G.Adj] :=
  (high G).filter fun u => (highMates G u).card = 2 ∧ (outsideRoots G u).card = 4

/-- Each nonsaturated endpoint costs at least a quarter of its high degree.
At degree five or more we use the nine-partner bound. -/
theorem other_degrees (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) :
    ∑ u ∈ high G \ saturated G, (highMates G u).card ≤
      4 * ∑ u ∈ high G, endpointSlack G u := by
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset (s := high G \ saturated G) sdiff_subset)
  apply sum_le_sum
  intro v hv
  obtain ⟨hh, hs⟩ := mem_sdiff.mp hv
  have ne : ¬ ((highMates G v).card = 2 ∧ (outsideRoots G v).card = 4) :=
    fun h => hs (mem_filter.mpr ⟨hh, h⟩)
  have := min_high_degree hG hr hn v hh
  have hc := endpoint_charge hG hr hn v hh
  have := (card_le_card (sub_partners G v)).trans (partner_bound hG hr univ v)
  unfold endpointSlack
  split at hc <;> omega

/-- An extra distinct endpoint counted at an outside root forces two
more saturated endpoints. Multiple services through one endpoint still
count only once there. -/
theorem saturation_bound (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (h14 : (highPairs G).card = 14) :
    6 + 2 * (∑ x ∈ univ \ high G, ((counted G x).card - 2)) ≤ (saturated G).card := by
  have h := sum_sdiff (show saturated G ⊆ high G from filter_subset _ _)
    (f := fun u => (highMates G u).card)
  have eq : ∑ u ∈ saturated G, (highMates G u).card = ∑ _u ∈ saturated G, 2 :=
    sum_congr rfl fun _ hu => (mem_filter.mp hu).2.1
  rw [eq, sum_const, smul_eq_mul, sum_degrees] at h
  have := slack_balance hG hr hn
  have := other_degrees hG hr hn
  omega

/-- At least two neighbours are common to all three vertices. Unless the
mates form a high pair, the two codegrees with u sum to at most nine. -/
theorem shared_neighbours (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hu : ¬ GoodRoot G u) (hs : u ∈ saturated G)
    (hw : w ∈ highMates G u) (hz : z ∈ highMates G u) (hne : w ≠ z) :
    3 ≤ (outsideRoots G u \ freeRows G u).card ∧
    (common G u w ∪ common G u z).card ≤ 6 ∧
    2 ≤ (common G u w ∩ common G u z).card ∧
    (z ∈ highMates G w ∨
      ((common G u w).card + (common G u z).card ≤ 9 ∧
       (common G u w ∩ common G u z).card ≤ 3)) := by
  obtain ⟨hd, h4⟩ := (mem_filter.mp hs).2
  have := freeRows_le_one hG hr hu hd (by omega)
  have := card_sdiff_add_card_eq_card (show freeRows G u ⊆ outsideRoots G u from filter_subset _ _)
  have := joint_places hG hr hd hw hz
  have := (mem_highMates.mp hw).2
  have := (mem_highMates.mp hz).2
  have := card_union_add_card_inter (common G u w) (common G u z)
  refine ⟨by omega, by omega, by omega, ?_⟩
  by_cases hm : 4 ≤ (common G w z).card
  · exact Or.inl (mem_highMates.mpr ⟨hne, hm⟩)
  have sub : common G u w ∩ common G u z ⊆ common G w z :=
    fun _ h => mem_common.mpr ⟨(mem_common.mp (mem_inter.mp h).1).2,
      (mem_common.mp (mem_inter.mp h).2).2⟩
  have := card_le_card sub
  exact Or.inr ⟨by omega, by omega⟩

end Saturation

open Ramsey310FourRoots (low eight degree_le_eight independent_of_edges)
open Ramsey310CappedCover (seven)
open Ramsey310Fifteen (hits hits_comm handshake)
open Ramsey310SixRoots (degree_balance isolate_bound sees_all_isolates)

section Core

variable {X : Type*} [Fintype X] [DecidableEq X] (H : SimpleGraph X) [DecidableRel H.Adj]

/-- Deficit below six, summed over the neighbours of a vertex. -/
private def load (x : X) := ∑ y ∈ H.neighborFinset x, (6 - H.degree y)

private abbrev total := ∑ y, (6 - H.degree y)
private abbrev inside (S : Finset X) := (H.induce (S : Set X)).edgeFinset.card

omit [DecidableEq X] in
private theorem split_sum (hd : ∀ x, H.degree x ≤ 8) (f : X → ℕ) :
    ∑ x, f x = (∑ x ∈ low H, f x) + (∑ x ∈ seven H, f x) + ∑ x ∈ eight H, f x := by
  rw [low, seven, eight, sum_filter, sum_filter, sum_filter,
    ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  have := hd x
  split_ifs <;> omega

private theorem load_sum (S : Finset X) :
    ∑ x ∈ S, load H x = ∑ y, (6 - H.degree y) * hits H S y := by
  have row (x : X) : load H x = ∑ y, if H.Adj x y then 6 - H.degree y else 0 := by
    rw [← sum_filter, load, show univ.filter (H.Adj x) = H.neighborFinset x by ext; simp]
  simp_rw [row]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp_rw [H.adj_comm _ y]
  rw [← sum_filter, sum_const, smul_eq_mul, mul_comm, hits,
    show S.filter (H.Adj y) = H.neighborFinset y ∩ S by ext; simp [and_comm]]

private theorem total_load : ∑ x, load H x ≤ 5 * total H := by
  rw [load_sum, total, mul_sum]
  apply sum_le_sum
  intro x _
  rw [hits, inter_univ, card_neighborFinset_eq_degree]
  by_cases hd : H.degree x ≤ 5
  · rw [mul_comm]
    exact Nat.mul_le_mul_right _ hd
  rw [Nat.sub_eq_zero_of_le (by omega), zero_mul, mul_zero]

private theorem total_low : (∑ x, hits H (low H) x) + total H = 6 * (low H).card := by
  have h : ∑ y ∈ low H, (6 - H.degree y) = total H := by
    exact sum_subset (subset_univ _) fun y _ hy =>
      Nat.sub_eq_zero_of_le (by simp [low] at hy; omega)
  rw [hits_comm, ← h, ← sum_add_distrib]
  have he (x : X) (hx : x ∈ low H) :
      hits H univ x + (6 - H.degree x) = 6 := by
    rw [hits, inter_univ, card_neighborFinset_eq_degree]
    exact Nat.add_sub_of_le (mem_filter.mp hx).2
  rw [sum_congr rfl he, sum_const, smul_eq_mul, mul_comm]

private theorem total_eight : (∑ x, hits H (eight H) x) = 8 * (eight H).card := by
  rw [hits_comm]
  have he (x : X) (hx : x ∈ eight H) : hits H univ x = 8 := by
    rw [hits, inter_univ, card_neighborFinset_eq_degree]
    exact (mem_filter.mp hx).2
  rw [sum_congr rfl he, sum_const, smul_eq_mul, mul_comm]

/-- Compare every neighbour degree to seven. -/
private theorem row (hd : ∀ y, H.degree y ≤ 8) (x : X) :
    (∑ y ∈ H.neighborFinset x, H.degree y) + hits H (low H) x + load H x =
      7 * H.degree x + hits H (eight H) x := by
  have step (y : X) (_ : y ∈ H.neighborFinset x) :
      H.degree y + (if H.degree y ≤ 6 then 1 else 0) + (6 - H.degree y) =
        7 + if H.degree y = 8 then 1 else 0 := by
    have := hd y
    split_ifs <;> omega
  have s := sum_congr rfl step
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← card_filter, ← card_filter,
    sum_const, smul_eq_mul, card_neighborFinset_eq_degree, mul_comm] at s
  have eq (p : X → Prop) [DecidablePred p] :
      H.neighborFinset x ∩ univ.filter p = (H.neighborFinset x).filter p := by ext; simp
  simpa only [hits, low, eight, load, eq] using s

private theorem row_eight (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (hm : H.edgeFinset.card = 99)
    (h8 : ∀ x, H.degree x = 8 → 50 < (core H x).edgeFinset.card)
    {x : X} (hx : x ∈ eight H) :
    8 + hits H (eight H) x ≤ hits H (low H) x + load H x ∧
      2 * hits H (eight H) x ≤ load H x := by
  have h : H.degree x = 8 := (mem_filter.mp hx).2
  have d : Disjoint (H.neighborFinset x ∩ low H) (H.neighborFinset x ∩ eight H) := by
    refine disjoint_left.mpr fun _ ha hb => ?_
    have := (mem_filter.mp (mem_inter.mp ha).2).2
    have := (mem_filter.mp (mem_inter.mp hb).2).2
    omega
  have sub := card_le_card (union_subset
    (show H.neighborFinset x ∩ low H ⊆ H.neighborFinset x from inter_subset_left)
    (show H.neighborFinset x ∩ eight H ⊆ H.neighborFinset x from inter_subset_left))
  rw [card_union_of_disjoint d, card_neighborFinset_eq_degree] at sub
  change hits H (low H) x + hits H (eight H) x ≤ _ at sub
  have := h8 x h
  have := core_balance H hT x
  have := row H (degree_le_eight H hT hI) x
  constructor <;> omega

/-- Sum the inequalities at degree seven. The incidences between low and
eight cancel. An internal edge between eights refunds two, but needs
at least four units of load in their rows. -/
private theorem budget (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (h30 : Fintype.card X = 30) (hm : H.edgeFinset.card = 99)
    (h7 : ∀ x, H.degree x = 7 → 53 < (core H x).edgeFinset.card) :
    2 * inside H (low H) + 6 * total H + (∑ x ∈ low H, load H x) +
      (∑ x ∈ eight H, load H x) ≤ 6 * (eight H).card + 2 * inside H (eight H) := by
  have hd := degree_le_eight H hT hI
  have r (x : X) (hx : x ∈ seven H) :
      4 + hits H (eight H) x ≤ hits H (low H) x + load H x := by
    have h : H.degree x = 7 := (mem_filter.mp hx).2
    have := h7 x h
    have := row H hd x
    have := core_balance H hT x
    omega
  have ys := sum_le_sum r
  rw [sum_add_distrib, sum_const, smul_eq_mul, sum_add_distrib] at ys
  have parts := split_sum H hd (fun _ => 1)
  simp only [sum_const, smul_eq_mul, mul_one, card_univ, h30] at parts
  have lc := total_low H
  have qc := total_eight H
  have wc := total_load H
  rw [split_sum H hd, handshake, hits_comm H (eight H) (low H)] at lc
  rw [split_sum H hd, handshake] at qc
  rw [split_sum H hd] at wc
  have hb := degree_balance H hT hI h30 hm
  unfold total inside at *
  omega

private theorem four_per_edge (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (hm : H.edgeFinset.card = 99)
    (h8 : ∀ x, H.degree x = 8 → 50 < (core H x).edgeFinset.card) :
    4 * inside H (eight H) ≤ ∑ x ∈ eight H, load H x := by
  have h := sum_le_sum (s := eight H) fun _ hx => (row_eight H hT hI hm h8 hx).2
  rw [← mul_sum, handshake, ← mul_assoc] at h
  exact h

/-- The ends of an edge have disjoint neighbourhoods, so their loads
must come from different vertices. -/
private theorem four_total (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (hm : H.edgeFinset.card = 99)
    (h8 : ∀ x, H.degree x = 8 → 50 < (core H x).edgeFinset.card)
    (he : 0 < inside H (eight H)) : 4 ≤ total H := by
  have pos : 0 < ∑ x ∈ eight H, hits H (eight H) x := by
    rw [handshake]
    exact Nat.mul_pos (by decide) he
  obtain ⟨x, hx, hpos⟩ := exists_ne_zero_of_sum_ne_zero pos.ne'
  obtain ⟨y, hy⟩ := card_pos.mp (Nat.pos_of_ne_zero hpos)
  obtain ⟨hxy, hy⟩ := mem_inter.mp hy
  have e := (H.mem_neighborFinset _ _).mp hxy
  have load_two {a b : X} (ha : a ∈ eight H) (hb : b ∈ eight H) (hab : H.Adj a b) :
      2 ≤ load H a := by
    have hp : 0 < hits H (eight H) a :=
      card_pos.mpr ⟨b, mem_inter.mpr ⟨(H.mem_neighborFinset _ _).mpr hab, hb⟩⟩
    have := (row_eight H hT hI hm h8 ha).2
    omega
  have disj : Disjoint (H.neighborFinset x) (H.neighborFinset y) := by
    refine disjoint_left.mpr fun a ha hb => ?_
    have ax := ((H.mem_neighborFinset _ _).mp ha).symm
    have ay := ((H.mem_neighborFinset _ _).mp hb).symm
    exact H.isIndepSet_neighborSet_of_triangleFree hT a ax ay e.ne e
  have bound : load H x + load H y ≤ total H := by
    rw [load, load, ← sum_union disj]
    exact sum_le_sum_of_subset (subset_univ _)
  exact (Nat.add_le_add (load_two hx hy e) (load_two hy hx e.symm)).trans bound

private theorem isolated (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (hm : 2 ≤ total H) (hz : (∑ x ∈ low H, load H x) = 0) :
    3 * (low H).card ≤ inside H (low H) + 38 := by
  obtain ⟨z, _, hp⟩ := exists_ne_zero_of_sum_ne_zero
    (show (∑ z, (6 - H.degree z)) ≠ 0 from Nat.ne_of_gt (lt_of_lt_of_le (by decide) hm))
  have hl : z ∈ low H := mem_filter.mpr ⟨mem_univ _, by omega⟩
  apply isolate_bound H hT hI (low H) hl
  intro y hy e
  have h : 6 - H.degree z ≤ load H y :=
    single_le_sum (f := fun a => 6 - H.degree a) (fun _ _ => Nat.zero_le _)
      ((H.mem_neighborFinset _ _).mpr e.symm)
  have := single_le_sum (f := load H) (fun _ _ => Nat.zero_le _) hy
  omega

/-- l, q count low vertices and eights, e, r count their internal edges.
t and j are the respective load sums. For m ≥ 4 the only possibilities
before the isolate bound have t = 0 and (l,e) = (16,9) or (17,11). -/
private theorem counts {l q m e r t j : ℕ}
    (hm : 2 ≤ m) (hq : q ≤ 9) (hs : q ≤ 5 + r) (hl : l + m = 12 + q)
    (hb : 2 * e + 6 * m + t + j ≤ 6 * q + 2 * r)
    (hr : 4 * r ≤ j) (hedge : 0 < r → 4 ≤ m)
    (he : l ≤ e + 8) (he' : 3 * l ≤ e + 40) (strict : 14 ≤ l → l ≤ e + 7)
    (iso : t = 0 → 3 * l ≤ e + 38) :
    m = 2 ∧ q = 5 ∧ l = 15 ∧ t + j ≤ 2 := by
  by_cases h : r = 0
  · omega
  have := hedge (by omega)
  omega

private theorem full_of_zero (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (hm : H.edgeFinset.card = 99)
    (h8 : ∀ x, H.degree x = 8 → 50 < (core H x).edgeFinset.card)
    {x : X} (hx : x ∈ eight H) (hz : load H x = 0) :
    ∀ y ∈ H.neighborFinset x, H.degree y = 6 := by
  have h := (row_eight H hT hI hm h8 hx).1
  have he : H.neighborFinset x ∩ low H = H.neighborFinset x := by
    apply eq_of_subset_of_card_le inter_subset_left
    rw [card_neighborFinset_eq_degree, show H.degree x = 8 from (mem_filter.mp hx).2]
    unfold hits at h
    omega
  intro y hy
  have hy' := (mem_filter.mp (mem_inter.mp (he.symm.subset hy)).2).2
  have hd : 6 - H.degree y ≤ load H x :=
    single_le_sum (f := fun a => 6 - H.degree a) (fun _ _ => Nat.zero_le _) hy
  omega

/-- One row of eight sixes forces every vertex of positive deficit
to see L. Otherwise that vertex extends the row to an independent nine. -/
private theorem pay_low (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    {x : X} (hx : x ∈ eight H) (hf : ∀ y ∈ H.neighborFinset x, H.degree y = 6) :
    total H ≤ ∑ y ∈ low H, load H y := by
  rw [load_sum]
  have sub : H.neighborFinset x ⊆ low H :=
    fun y hy => mem_filter.mpr ⟨mem_univ _, (hf y hy).le⟩
  apply sum_le_sum
  intro z _
  by_cases hp : 0 < hits H (low H) z
  · exact Nat.le_mul_of_pos_right _ hp
  have hi (a : X) (ha : a ∈ low H) (e : H.Adj z a) : False :=
    hp (card_pos.mpr ⟨a, mem_inter.mpr ⟨(H.mem_neighborFinset _ _).mpr e, ha⟩⟩)
  have := hf z (sees_all_isolates H hT hI (mem_filter.mp hx).2 sub hi)
  omega

/-- A failed core with at least two deficit units has five independent
degree-eight vertices, each with all eight neighbours of degree six. -/
private theorem core_profile (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (h30 : Fintype.card X = 30) (hm : H.edgeFinset.card = 99)
    (h7 : ∀ x, H.degree x = 7 → 53 < (core H x).edgeFinset.card)
    (h8 : ∀ x, H.degree x = 8 → 50 < (core H x).edgeFinset.card)
    (hd : 2 ≤ total H) (hq : (eight H).card ≤ 9)
    (hs : (eight H).card ≤ 5 + inside H (eight H)) :
    total H = 2 ∧ (eight H).card = 5 ∧
      ∀ x ∈ eight H, ∀ y ∈ H.neighborFinset x, H.degree y = 6 := by
  obtain ⟨ha, hb⟩ := Ramsey310SparseCover.induced_bounds H hT hI (low H)
  obtain ⟨h2, h5, _, hle⟩ := counts hd hq hs (degree_balance H hT hI h30 hm)
    (budget H hT hI h30 hm h7) (four_per_edge H hT hI hm h8)
    (four_total H hT hI hm h8) ha hb
    (Ramsey310FiveRoots.strict_bound H (low H) hT hI h30 (fun _ hy => (mem_filter.mp hy).2))
    (isolated H hT hI hd)
  have ex : ∃ x ∈ eight H, load H x = 0 := by
    by_contra! hn
    have hi := sum_le_sum fun x hx => Nat.one_le_iff_ne_zero.mpr (hn x hx)
    rw [sum_const, smul_eq_mul, mul_one] at hi
    omega
  obtain ⟨x, hx, hz⟩ := ex
  have := pay_low H hT hI hx (full_of_zero H hT hI hm h8 hx hz)
  refine ⟨h2, h5, fun y hy => full_of_zero H hT hI hm h8 hy ?_⟩
  have := single_le_sum (f := load H) (fun _ _ => Nat.zero_le _) hy
  omega

end Core

open Ramsey310FullRoot (stable mem_links)
open Ramsey310SevenPairs (partner_exterior)
open Ramsey310PartnerRows (five_of_stable)
open Ramsey310NinePairs (threes)
open Ramsey310ElevenPairs (partner_row)

variable {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}

/-- A core deficit is precisely the excess of a codegree above three. -/
private theorem total_eq (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9) (u : V) :
    total (core G u) = mass G u := by
  let E := Function.Embedding.subtype (· ∈ exterior G u)
  have all : (univ : Finset (exterior G u)).map E = exterior G u := by
    ext v
    exact ⟨fun h => by obtain ⟨z, _, rfl⟩ := mem_map.mp h; exact z.property,
      fun hv => mem_map.mpr ⟨⟨v, hv⟩, mem_univ _, rfl⟩⟩
  calc
    _ = ∑ v ∈ exterior G u, ((common G u v).card - 3) := by
      conv_rhs => rw [← all, sum_map]
      refine sum_congr rfl fun v _ => ?_
      change 6 - (core G u).degree v = (common G u v).card - 3
      have := degree_add_codegree hr u v
      omega
    _ = mass G u := by
      symm
      apply sum_subset (show highMates G u ⊆ exterior G u from fun _ h => high_exterior hG h)
      intro v hv hn
      have hlt : ¬ 4 ≤ (common G u v).card := fun h =>
        hn (mem_highMates.mpr ⟨((mem_exterior G).mp hv).1.symm, h⟩)
      omega

private theorem mass_lower (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (highMates G u).card ≤ mass G u := by
  have h (v : V) (hv : v ∈ highMates G u) : 1 ≤ (common G u v).card - 3 := by
    have := (mem_highMates.mp hv).2
    omega
  simpa only [sum_const, smul_eq_mul, mul_one, mass] using sum_le_sum h

private theorem map_eight (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9) (u : V) :
    (eight (core G u)).map (Function.Embedding.subtype (· ∈ exterior G u)) =
      partners G univ u := by
  ext v
  constructor
  · intro h
    obtain ⟨p, hp, rfl⟩ := mem_map.mp h
    have : (core G u).degree p = 8 := (mem_filter.mp hp).2
    have := degree_add_codegree hr u p
    exact mem_filter.mpr ⟨mem_univ _, show (common G u p).card = 1 by omega⟩
  intro h
  let p : exterior G u := ⟨v, partner_exterior hG hr h⟩
  have : (common G u p).card = 1 := (mem_filter.mp h).2
  have := degree_add_codegree hr u p
  exact mem_map.mpr ⟨p, mem_filter.mpr ⟨mem_univ _, by omega⟩, rfl⟩

/-- Deleting one endpoint per internal edge leaves independent partners. -/
private theorem eight_bound (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9) (u : V) :
    (eight (core G u)).card ≤ 5 + inside (core G u) (eight (core G u)) := by
  let H := core G u
  let E := Function.Embedding.subtype (· ∈ exterior G u)
  by_contra! h
  obtain ⟨A, ha, hi⟩ := independent_of_edges H (eight H) 6 (by unfold inside at h; dsimp only [H]; omega)
  have sub : A.map E ⊆ partners G univ u := (map_subset_map.mpr ha).trans (map_eight hG hr u).subset
  have stab : stable G (A.map E) := by
    intro x hx y hy e
    obtain ⟨i, hi', rfl⟩ := mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
    exact hi.isIndepSet hi' hj (fun h => e.ne (congrArg E h)) e
  have := five_of_stable hG hr sub stab
  rw [card_map, hi.card_eq] at this
  omega

/-- Local failure at a root with at least two high mates forces all
five partner rows into at most thirteen columns of codegree three. -/
theorem high_profile (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hu : ¬ GoodRoot G u) (hd : 2 ≤ (highMates G u).card) :
    (highMates G u).card = 2 ∧ mass G u = 2 ∧ (partners G univ u).card = 5 ∧
    (threes G u).card ≤ 13 ∧ ∀ x ∈ partners G univ u, wing G x u ⊆ threes G u := by
  have h30 : Fintype.card (exterior G u) = 30 := by
    rw [card_exterior, Fintype.card_fin, hr u]
  have hq : (eight (core G u)).card = (partners G univ u).card := by
    rw [← map_eight hG hr u, card_map]
  have hlow := mass_lower G u
  have hm : 2 ≤ total (core G u) := by rw [total_eq hG hr]; omega
  obtain ⟨h7, h8⟩ := missed_ceilings hG hr hu
  obtain ⟨h2, h5, hf⟩ := core_profile (core G u) (core_triangleFree G hG.1 u)
    (core_indepSetFree G hG.2 u) h30 (first_core_edges hG hr u) h7 h8 hm
    (hq.le.trans (partner_bound hG hr univ u)) (eight_bound hG hr u)
  rw [total_eq hG hr] at h2
  have := column_count hG hr u
  refine ⟨by omega, h2, by omega, by omega, ?_⟩
  intro x hx y hy
  rw [← map_eight hG hr u] at hx
  obtain ⟨p, hp, rfl⟩ := mem_map.mp hx
  change y ∈ wing G p u at hy
  rw [← core_neighbors u p] at hy
  obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
  have := hf p hp b hb
  have := degree_add_codegree hr u b
  exact mem_filter.mpr ⟨b.property, show (common G u b).card = 3 by omega⟩

/-- Every outside row is free under the profile. Three served rows
would therefore contradict the two-mate inequality. -/
theorem two_mates_le_two (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hu : ¬ GoodRoot G u) (hd : (highMates G u).card = 2) :
    (outsideRoots G u).card ≤ 2 := by
  by_contra! hs
  have hf := (high_profile hG hr hu hd.ge).2.2.2.2
  have sub : outsideRoots G u ⊆ freeRows G u := by
    intro x hx
    refine mem_filter.mpr ⟨hx, card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)⟩
    intro y hy
    obtain ⟨e, hm⟩ := mem_links.mp hy
    have ht := hf x (sub_partners G u hx) (mem_wing.mpr
      ⟨e, ((mem_exterior G).mp (high_exterior hG hm)).2⟩)
    have : (common G u y).card = 3 := (mem_filter.mp ht).2
    have := (mem_highMates.mp hm).2
    omega
  have := (card_le_card sub).trans (freeRows_le_one hG hr hu hd hs)
  omega

/-- Exclude fourteen pairs by saturation, independently of the stronger
global contradiction below. -/
theorem fifteen_pairs (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) : 15 ≤ (highPairs G).card := by
  by_contra! h
  have := fourteen_pairs hG hr hn
  have hs := saturation_bound hG hr hn (by omega)
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (saturated G).card by omega)
  obtain ⟨hd, h4⟩ := (mem_filter.mp hv).2
  have := two_mates_le_two hG hr (hn v) hd
  omega

/-- Under universal failure every high endpoint has exactly two high
mates, both at codegree four. In particular the cap is a consequence. -/
theorem forced_caps (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (v : V) :
    (highMates G v).card ≤ 2 ∧ ∀ w, v ≠ w → (common G v w).card ≤ 4 := by
  by_cases hv : v ∈ high G
  · obtain ⟨hd, hm, _⟩ := high_profile hG hr (hn v) (min_high_degree hG hr hn v hv)
    refine ⟨hd.le, ?_⟩
    intro w hne
    by_contra! h
    have hw := mem_highMates.mpr (show v ≠ w ∧ 4 ≤ (common G v w).card from ⟨hne, by omega⟩)
    have hs : ∑ _z ∈ highMates G v, 1 < mass G v := by
      apply sum_lt_sum
      · intro z hz
        have := (mem_highMates.mp hz).2
        omega
      exact ⟨w, hw, by omega⟩
    rw [sum_const, smul_eq_mul, mul_one] at hs
    omega
  have he : highMates G v = ∅ := eq_empty_iff_forall_notMem.mpr fun w hw =>
    hv (mem_filter.mpr ⟨mem_univ _, w, mem_highMates.mp hw⟩)
  exact ⟨by rw [he, card_empty]; decide, fun w h => (cap hv h).trans (by decide)⟩

/-- Two eight-sets in thirteen places meeting at most three times fill
the thirteen. Two such companions of the same row share at least five. -/
private theorem row_overlap {D A B C : Finset V} (hd : D.card ≤ 13)
    (ha : A ⊆ D) (hb : B ⊆ D) (hc : C ⊆ D)
    (a : A.card = 8) (b : B.card = 8) (c : C.card = 8)
    (ab : (A ∩ B).card ≤ 3) (ac : (A ∩ C).card ≤ 3) :
    5 ≤ (B ∩ C).card := by
  have fill {S : Finset V} (hs : S ⊆ D) (s : S.card = 8) (h : (A ∩ S).card ≤ 3) :
      D \ A ⊆ S := by
    have := card_union_add_card_inter A S
    have eq := eq_of_subset_of_card_le (union_subset ha hs) (by omega)
    intro x hx
    exact (mem_union.mp (eq.symm.subset (mem_sdiff.mp hx).1)).resolve_left (mem_sdiff.mp hx).2
  have := card_union_add_card_inter A B
  have := card_le_card (union_subset ha hb)
  have := card_sdiff_add_card_eq_card ha
  exact le_trans (by omega) (card_le_card (subset_inter (fill hb b ab) (fill hc c ac)))

/-- Failure at every first root is impossible. Choose a high endpoint.
Of its five partners, at most two can be high mates of a fixed partner.
Two others then share at least five neighbours, against the derived cap. -/
theorem exists_goodRoot (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9) :
    ∃ v, GoodRoot G v := by
  by_contra! hn
  have h15 := fifteen_pairs hG hr hn
  obtain ⟨p, hp⟩ := card_pos.mp (show 0 < (highPairs G).card by omega)
  have hv : p.1 ∈ high G := mem_filter.mpr
    ⟨mem_univ _, p.2, mem_highMates.mp (Ramsey310TenPairs.pair_mates hp).1⟩
  obtain ⟨_, _, h5, h13, rows⟩ := high_profile hG hr (hn p.1) (min_high_degree hG hr hn p.1 hv)
  let Q := partners G univ p.1
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < Q.card by unfold Q; omega)
  let A := Q.erase x \ highMates G x
  have h2 : 2 ≤ A.card := by
    have := (forced_caps hG hr hn x).1
    have h : (Q.erase x).card ≤ A.card + (highMates G x).card := card_le_card_sdiff_add_card
    rw [card_erase_of_mem hx, show Q.card = 5 from h5] at h
    omega
  obtain ⟨S, hs, hc⟩ := exists_subset_card_eq h2
  obtain ⟨y, z, hyz, he⟩ := card_eq_two.mp hc
  have small (a : V) (ha : a ∈ A) :
      a ∈ Q ∧ (wing G x p.1 ∩ wing G a p.1).card ≤ 3 := by
    obtain ⟨ha, hm⟩ := mem_sdiff.mp ha
    obtain ⟨hne, hq⟩ := mem_erase.mp ha
    have h : ¬ 4 ≤ (common G x a).card := fun h => hm (mem_highMates.mpr ⟨hne.symm, h⟩)
    exact ⟨hq, le_trans (card_le_card (inter_subset_inter sdiff_subset sdiff_subset))
      (show (common G x a).card ≤ 3 by omega)⟩
  obtain ⟨hy, hxy⟩ := small y (hs (he.symm.subset (mem_insert_self _ _)))
  obtain ⟨hz, hxz⟩ := small z (hs (he.symm.subset (mem_insert_of_mem (mem_singleton_self _))))
  have size (a : V) (ha : a ∈ Q) := (partner_row hG hr (hn p.1) ha).1
  have low := row_overlap h13 (rows x hx) (rows y hy) (rows z hz)
    (size x hx) (size y hy) (size z hz) hxy hxz
  have high : (wing G y p.1 ∩ wing G z p.1).card ≤ 4 :=
    (card_le_card (inter_subset_inter sdiff_subset sdiff_subset)).trans
      ((forced_caps hG hr hn y).2 z hyz)
  omega

end AutoMath.Ramsey310Regular5350
