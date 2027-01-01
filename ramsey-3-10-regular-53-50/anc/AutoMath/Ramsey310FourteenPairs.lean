import AutoMath.Ramsey310LeafService
import AutoMath.Ramsey310TwelveEquality

/-!
# Fourteen high pairs in the regular 53/50 covering

Count distinct incidences between high endpoints and outside roots. At
an endpoint of high degree d the service union has size at most 3d − 2,
with a strict saving for d ≥ 3. Every outside root counts at least twice.
The two sums of spare units together equal six per high pair minus 80.
-/

open Finset SimpleGraph

namespace AutoMath.Ramsey310FourteenPairs

open Ramsey310FullRoot (V)
open Ramsey310HighPairs Ramsey310SixPairs Ramsey310TenPairs
open Ramsey310EightPairs (outside_cover)
open Ramsey310ElevenPairs (degree_two_four sub_partners)
open Ramsey310PartnerMatching (degree_three_six)
open Ramsey310LeafService (served_outside_le_one)
open Ramsey310TwelveEquality (counted)

variable {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem nine_roots (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9) (u : V) :
    (outsideRoots G u).card ≤ 9 :=
  (card_le_card (sub_partners G u)).trans (partner_bound hG hr univ u)

/-- The caps at degrees one, two and three are 1, 4 and 6. From degree
four onwards the nine-partner cap already saves at least one unit. -/
theorem endpoint_charge (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (u : V) (hu : u ∈ high G) :
    (outsideRoots G u).card + 2 + (if 3 ≤ (highMates G u).card then 1 else 0) ≤
      3 * (highMates G u).card := by
  split
  · by_cases h3 : (highMates G u).card = 3
    · have := degree_three_six hG hr hn h3
      omega
    have := nine_roots hG hr u
    omega
  by_cases h2 : (highMates G u).card = 2
  · have := degree_two_four hG hr hn h2
    omega
  obtain ⟨w, hw⟩ := (mem_filter.mp hu).2
  have hpos := card_pos.mpr ⟨w, mem_highMates.mpr hw⟩
  have h1 : (highMates G u).card = 1 := by omega
  obtain ⟨z, hz⟩ := card_eq_one.mp h1
  have := served_outside_le_one hG hr (hn u) hz
  rw [h1, outsideRoots, hz, singleton_biUnion]
  omega

theorem service_bound (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (u : V) (hu : u ∈ high G) :
    (outsideRoots G u).card + 2 ≤ 3 * (highMates G u).card :=
  (Nat.le_add_right _ _).trans (endpoint_charge hG hr hn u hu)

/-- A serving pair puts both endpoints in the set counting this root. -/
theorem two_le_counted (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (x : V) (hx : x ∈ univ \ high G) :
    2 ≤ (counted G x).card := by
  obtain ⟨p, hp, hs⟩ := mem_biUnion.mp (outside_cover hG hr hn hx)
  have at_end {u w : V} (hw : w ∈ highMates G u) (h : x ∈ served G u w \ high G) :
      u ∈ counted G x :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, w, mem_highMates.mp hw⟩,
      mem_biUnion.mpr ⟨w, hw, h⟩⟩
  obtain ⟨h₁, h₂⟩ := pair_mates hp
  have he : ({p.1, p.2} : Finset V).card = 2 := card_pair_eq_two_iff.mpr (mem_highMates.mp h₁).1
  refine he.ge.trans (card_le_card (insert_subset (at_end h₁ hs) (singleton_subset_iff.mpr ?_)))
  rw [show served G p.1 p.2 = served G p.2 p.1 from inter_comm _ _] at hs
  exact at_end h₂ hs

/-- Reversing distinct endpoint-root incidences also works when several
serving pairs for x share an endpoint. -/
theorem sum_counted (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ x ∈ univ \ high G, (counted G x).card) = ∑ u ∈ high G, (outsideRoots G u).card := by
  have sub (u : V) : outsideRoots G u ⊆ univ \ high G := by
    intro x hx
    obtain ⟨_, _, h⟩ := mem_biUnion.mp hx
    exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp h).2⟩
  simp only [counted, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (sub u)]

def endpointSlack (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) : ℕ :=
  3 * (highMates G u).card - ((outsideRoots G u).card + 2)

/-- Keep 80 on the left so the equality itself rules out fewer than
fourteen pairs. Both local subtractions are exact by the pointwise bounds. -/
theorem slack_balance (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) :
    (∑ u ∈ high G, endpointSlack G u) +
      (∑ x ∈ univ \ high G, ((counted G x).card - 2)) + 80 = 6 * (highPairs G).card := by
  have cap := service_bound hG hr hn
  have total := sum_le_sum cap
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, sum_degrees] at total
  have cover := double_cover hG hr hn
  have part := card_sdiff_add_card_eq_card (subset_univ (high G))
  rw [card_univ, Fintype.card_fin] at part
  unfold endpointSlack
  rw [sum_tsub_distrib _ cap, ← mul_sum, sum_degrees, sum_add_distrib, sum_const, smul_eq_mul,
    sum_tsub_distrib _ (two_le_counted hG hr hn), sum_counted, sum_const, smul_eq_mul]
  omega

theorem slack_identity (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) :
    (∑ u ∈ high G, endpointSlack G u) + (∑ x ∈ univ \ high G, ((counted G x).card - 2)) =
      6 * (highPairs G).card - 80 :=
  Nat.eq_sub_of_add_eq (slack_balance hG hr hn)

/-- No matching condition or restriction on the diagonals of four-cycles. -/
theorem fourteen_pairs (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) : 14 ≤ (highPairs G).card := by
  have := slack_balance hG hr hn
  omega

/-- At fourteen pairs only four units remain. Each high degree at least
three consumes one or more, and degree six would consume at least seven. -/
theorem fourteen_stability (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) (h14 : (highPairs G).card = 14) :
    ((high G).filter fun u => 3 ≤ (highMates G u).card).card ≤ 4 ∧
      ∀ u ∈ high G, (highMates G u).card ≤ 5 := by
  have budget : (∑ u ∈ high G, endpointSlack G u) ≤ 4 := by
    have := slack_identity hG hr hn
    omega
  constructor
  · have step (u : V) (hu : u ∈ high G) :
        (if 3 ≤ (highMates G u).card then 1 else 0) ≤ endpointSlack G u := by
      have := endpoint_charge hG hr hn u hu
      unfold endpointSlack
      omega
    rw [card_filter]
    exact (sum_le_sum step).trans budget
  intro u hu
  have h := (single_le_sum (f := endpointSlack G) (fun _ _ => Nat.zero_le _) hu).trans budget
  have := nine_roots hG hr u
  unfold endpointSlack at h
  omega

end AutoMath.Ramsey310FourteenPairs
