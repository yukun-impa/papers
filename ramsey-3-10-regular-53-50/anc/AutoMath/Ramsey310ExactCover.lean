import AutoMath.Ramsey310PrivateMates
import AutoMath.Ramsey310TwoOrders

/-!
# Equality in the regular two-root cover for R(3,10)

At codegree one, 37 exterior edges would force the common neighbour
and two exceptional vertices to cover the joint exterior exactly once.
The common neighbour's seven exterior neighbours could then be enlarged
by both exceptions and the second root.
-/

open Finset SimpleGraph

namespace AutoMath.Ramsey310ExactCover

open Ramsey310SecondRoot Ramsey310RegularExterior
open Ramsey310FullRoot (V stable stable_bound no_tri links mem_links swap_cards)
open Ramsey310PrivateMates (exceptional exterior_touches exceptional_capacity at_floor)

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Vertices of the twice-induced graph, viewed in the ambient graph. -/
def joint (v : V) (x : exterior G v) : Finset V :=
  (exterior (core G v) x).map (Function.Embedding.subtype (· ∈ exterior G v))

variable {G} {v : V} {x : exterior G v}

theorem outside {y : V} (hy : y ∈ joint G v x) :
    y ∈ exterior G v ∧ y ∈ exterior G x := by
  obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
  obtain ⟨hne, hmiss⟩ := (mem_exterior (core G v)).mp hb
  exact ⟨b.property, (mem_exterior G).mpr ⟨fun e => hne (Subtype.ext e), hmiss⟩⟩

private theorem add_root {S : Finset V} {r : V} (hi : stable G S)
    (hs : S ⊆ exterior G r) :
    stable G (insert r S) ∧ (insert r S).card = S.card + 1 := by
  have h (y : V) (hy : y ∈ S) := (mem_exterior G).mp (hs hy)
  refine ⟨?_, card_insert_of_notMem (fun hr => (h r hr).1 rfl)⟩
  intro a ha b hb e
  rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
  · exact G.loopless.irrefl _ e
  · exact (h _ hb').2 e
  · exact (h _ ha').2 e.symm
  · exact hi a ha' b hb' e

/-- Every exterior neighbourhood is independent, and both roots can
be adjoined. Thus even a centre outside N(v) sees at most seven vertices. -/
theorem row_bound (hG : IsRamsey310 G) (v : V) (x : exterior G v) (a : V) :
    stable G (links G (joint G v x) a) ∧ (links G (joint G v x) a).card ≤ 7 := by
  have hi : stable G (links G (joint G v x) a) :=
    fun _ hy _ hz => no_tri hG (mem_links.mp hy).1 (mem_links.mp hz).1
  obtain ⟨hv, hvc⟩ := add_root hi (r := v) fun _ hy => (outside (mem_links.mp hy).2).1
  obtain ⟨hne, hmiss⟩ := (mem_exterior G).mp x.property
  have hvx : v ∈ exterior G x := (mem_exterior G).mpr ⟨hne.symm, fun e => hmiss e.symm⟩
  obtain ⟨hx, hxc⟩ := add_root hv (insert_subset hvx fun _ hy => (outside (mem_links.mp hy).2).2)
  have := stable_bound hG hx
  exact ⟨hi, by omega⟩

/-- Equality in the incidence count of `cover_capacity`. Each centre
has an independent seven, and each exterior vertex sees exactly one centre. -/
theorem cover_partition (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    {F : Finset V} (hit : ∀ y ∈ joint G v x, 1 ≤ (links G F y).card)
    (he : 20 + (common G v x).card = 7 * F.card) :
    (∀ a ∈ F, stable G (links G (joint G v x) a) ∧ (links G (joint G v x) a).card = 7) ∧
    ∀ y ∈ joint G v x, (links G F y).card = 1 := by
  have hd : (joint G v x).card = 20 + (common G v x).card := by
    rw [joint, card_map, ← exterior_order hr, Fintype.card_coe]
  have ends : (∑ _y ∈ joint G v x, 1) = ∑ _a ∈ F, 7 := by
    simp [hd, he, Nat.mul_comm]
  have cap (a : V) (_ : a ∈ F) := (row_bound hG v x a).2
  have swap := swap_cards (G := G) (joint G v x) F
  have lower := le_antisymm (sum_le_sum hit) (swap.trans_le ((sum_le_sum cap).trans_eq ends.symm))
  have upper := swap.symm.trans (lower.symm.trans ends)
  exact ⟨fun a ha => ⟨(row_bound hG v x a).1, (sum_eq_sum_iff_of_le cap).mp upper a ha⟩,
    fun y hy => ((sum_eq_sum_iff_of_le hit).mp lower y hy).symm⟩

/-- In an exact cover by the common neighbours and E, the row of any
common neighbour can be extended by all of E and the second root. -/
theorem extend_common_row (hG : IsRamsey310 G) {E : Finset V} (hw : E ⊆ wing G v x)
    {z : V} (hz : z ∈ common G v x)
    (hone : ∀ y ∈ joint G v x, (links G (common G v x ∪ E) y).card = 1) :
    let S := links G (joint G v x) z
    stable G (insert x.val (S ∪ E)) ∧ (insert x.val (S ∪ E)).card = S.card + E.card + 1 := by
  let S := links G (joint G v x) z
  have hs {y : V} (hy : y ∈ S) := outside (mem_links.mp hy).2
  have ha {a : V} (h : a ∈ E) := mem_wing.mp (hw h)
  have hd : Disjoint S E := disjoint_left.mpr fun _ hy h =>
    ((mem_exterior G).mp (hs hy).1).2 (ha h).1
  have miss {y a : V} (hy : y ∈ S) (h : a ∈ E) (e : G.Adj y a) : False := by
    obtain ⟨hzy, hyD⟩ := mem_links.mp hy
    have heq : z = a := card_le_one_iff.mp (hone y hyD).le
      (mem_links.mpr ⟨hzy.symm, mem_union_left _ hz⟩)
      (mem_links.mpr ⟨e, mem_union_right _ h⟩)
    exact (ha h).2 (heq ▸ (mem_common.mp hz).2)
  have hi : stable G (S ∪ E) := by
    intro a h₁ b h₂ e
    rcases mem_union.mp h₁ with h₁ | h₁ <;> rcases mem_union.mp h₂ with h₂ | h₂
    · exact (row_bound hG v x z).1 a h₁ b h₂ e
    · exact miss h₁ h₂ e
    · exact miss h₂ h₁ e.symm
    · exact no_tri hG (ha h₁).1 (ha h₂).1 e
  have he : E ⊆ exterior G x := by
    intro a h
    exact (mem_exterior G).mpr ⟨fun e => ((mem_exterior G).mp x.property).2 (e ▸ (ha h).1),
      (ha h).2⟩
  obtain ⟨hi', hc⟩ := add_root hi (union_subset (fun _ hy => (hs hy).2) he)
  rw [card_union_of_disjoint hd] at hc
  exact ⟨hi', hc⟩

/-- At codegree one, two exceptions would force equality in the cover
and hence an independent ten. This applies at any cross-edge count. -/
theorem three_exceptions (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (v : V) (x : exterior G v) (hc : (common G v x).card = 1) :
    3 ≤ (exceptional G v x).card := by
  by_contra! h
  have hcap := exceptional_capacity hG hr v x
  have hE : (exceptional G v x).card = 2 := by omega
  have hw : exceptional G v x ⊆ wing G v x := sdiff_subset
  have hd : Disjoint (common G v x) (exceptional G v x) :=
    disjoint_left.mpr fun _ hz ha => (mem_wing.mp (hw ha)).2 (mem_common.mp hz).2
  have hit (y : V) (hy : y ∈ joint G v x) :=
    exterior_touches hG hr ((mem_exterior G).mp (outside hy).1).2
      ((mem_exterior G).mp (outside hy).2).2
  obtain ⟨rows, hone⟩ := cover_partition hG hr hit (by rw [card_union_of_disjoint hd, hc, hE])
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (common G v x).card by omega)
  have seven := (rows z (mem_union_left _ hz)).2
  obtain ⟨hi, hsize⟩ := extend_common_row hG hw hz hone
  rw [seven, hE] at hsize
  exact hG.2 _ ⟨fun a ha b hb _ => hi a ha b hb, hsize⟩

/-- Every pair of distinct nonadjacent roots of codegree one leaves
at least 38 edges in the twice-induced graph. -/
theorem exterior_floor (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (v : V) (x : exterior G v) (hc : (common G v x).card = 1) :
    38 ≤ (core (core G v) x).edgeFinset.card := by
  by_contra! h
  have hl := Ramsey310PrivateMates.exterior_floor hG hr v x (by omega)
  have he : (core (core G v) x).edgeFinset.card = 37 := by omega
  have hE := (at_floor hG hr v x (by omega) (by rw [he, hc])).1
  have := three_exceptions hG hr v x hc
  omega

/-- For every first root a single second root suffices in one of the
two indicated ranges. Only this selected pair needs to meet a ceiling. -/
theorem regular_covering (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9) (v : V) :
    ∃ x : exterior G v,
      let H := core G v
      let J := core H x
      J.CliqueFree 3 ∧ J.IndepSetFree 8 ∧
        ((H.degree x = 8 ∧ (common G v x).card = 1 ∧
          Fintype.card (exterior H x) = 21 ∧ 38 ≤ J.edgeFinset.card ∧ J.edgeFinset.card ≤ 53) ∨
         (H.degree x = 7 ∧ (common G v x).card = 2 ∧
          Fintype.card (exterior H x) = 22 ∧ 45 ≤ J.edgeFinset.card ∧ J.edgeFinset.card ≤ 54)) := by
  obtain ⟨x, ht, hi, h⟩ := Ramsey310TwoOrders.regular_covering hG hr v
  refine ⟨x, ht, hi, ?_⟩
  rcases h with ⟨hd, hc, hn, _, hu⟩ | ⟨hd, hc, hn, _, hu⟩
  · refine Or.inr ⟨hd, hc, hn, ?_, hu⟩
    simpa only [hc] using Ramsey310PrivateMates.exterior_floor hG hr v x (by omega)
  · exact Or.inl ⟨hd, hc, hn, exterior_floor hG hr v x hc, hu⟩

end AutoMath.Ramsey310ExactCover
