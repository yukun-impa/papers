import AutoMath.Ramsey310EmptyService

/-!
# Empty service at a failed 53/50 root with a single high mate

A hit by w in the third layer would leave five partners, three adjacent to w.
The other two have their full core neighbourhoods in the fifteen
vertices of degree six. Those vertices induce just nine edges.
-/

open Finset SimpleGraph

namespace AutoMath.Ramsey310LeafEmpty

open Ramsey310SecondRoot Ramsey310RegularExterior Ramsey310HighPairs Ramsey310SixPairs
open Ramsey310FullRoot (V)
open Ramsey310SevenPairs (partner_exterior)
open Ramsey310NinePairs (threes)
open Ramsey310TenPairs (highMates)

/-- A neighbour of w in the third layer suffices for the two-row contradiction. -/
theorem no_hit {G : SimpleGraph V} [DecidableRel G.Adj] {u w : V}
    (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ¬ GoodRoot G u) (hu : highMates G u = {w})
    (hb : 1 ≤ (wing G w u ∩ threes G u).card) : False := by
  obtain ⟨_, hq, hd, _, hj, he⟩ := Ramsey310EmptyService.leaf_profile_of_hit hG hr hn hu hb
  let R := partners G univ u \ wing G w u
  have two : R.card = 2 := by
    have := card_sdiff_add_card_inter (partners G univ u) (wing G w u)
    rw [inter_comm] at hj
    unfold R
    omega
  -- Move the two rows and their common set of columns into the core.
  let X := R.subtype (· ∈ exterior G u)
  let D := (threes G u).subtype (· ∈ exterior G u)
  have hX : X.card = 2 := by
    unfold X
    rw [card_subtype, filter_true_of_mem, two]
    exact fun _ h => partner_exterior hG hr (mem_sdiff.mp h).1
  have hD : D.card = 15 := by
    unfold D
    rw [card_subtype, filter_true_of_mem, hd]
    exact fun _ h => (mem_filter.mp h).1
  have eqD : D = univ.filter fun v : exterior G u => (common G u v).card = 3 := by
    ext v
    simp [D, threes, v.property]
  rw [← eqD] at he
  refine Ramsey310Fifteen.no_fifteen_two (core G u) (core_triangleFree G hG.1 u)
    (core_indepSetFree G hG.2 u) ?_ hD he ?_ hX ?_
  · rw [card_exterior, Fintype.card_fin, hr u]
  · intro v hv
    have h3 : (common G u v).card = 3 := (mem_filter.mp (mem_subtype.mp hv)).2
    have := degree_add_codegree hr u v
    omega
  · intro v hv
    obtain ⟨hvQ, hvw⟩ := mem_sdiff.mp (mem_subtype.mp hv)
    have miss : ¬ G.Adj w v :=
      fun e => hvw (mem_wing.mpr ⟨e, ((mem_exterior G).mp v.property).2⟩)
    constructor
    · intro z hz
      exact mem_subtype.mpr (Ramsey310FourMisses.full hG hr hn hu hvQ miss
        (mem_wing.mpr ⟨((core G u).mem_neighborFinset _ _).mp hz,
          ((mem_exterior G).mp z.property).2⟩))
    · have h1 : (common G u v).card = 1 := (mem_filter.mp hvQ).2
      have := degree_add_codegree hr u v
      omega

/-- Failure at u alone excludes every common codegree-one partner of
u and w, with no restriction on the other high mates of w. -/
theorem served_empty {G : SimpleGraph V} [DecidableRel G.Adj] {u w : V}
    (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ¬ GoodRoot G u) (hu : highMates G u = {w}) :
    served G u w = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact no_hit hG hr hn hu (Ramsey310FourMisses.one_three hG hr hn hu hx)

end AutoMath.Ramsey310LeafEmpty
