import AutoMath.Ramsey310LeafEmpty

/-!
# A single high mate gives a good 53/50 root

If the unique high mate w misses the third layer D, every independent
eight in D extends by w. Thus every partner sees w, and the edge bounds
for independence number at most seven leave only fourteen vertices with
seven edges. Adjoining w violates the strict bound for low vertices.
The positive-hit argument then excludes failure at this root alone.
-/

open Finset SimpleGraph

namespace AutoMath.Ramsey310OneMate

open Ramsey310Fifteen (hits row_indep delete_edges)
open Ramsey310FourMisses (layer LeafCore)

section Core

/-- The only integer profile before using the strict bound on D ∪ {w}. -/
private theorem zero_profile {a q y d t e : ℕ}
    (ha : 4 ≤ a) (hq : q ≤ 5) (total : q + y + d + 1 = 30)
    (inc : q + 2 * y + 3 * d + a = 72) (hw : q + t + a = 9)
    (budget : 2 * e + 8 * q + 4 * y ≤ 6 * d + q + (a - 2) * t)
    (floor : d ≤ e + 7) (slope : 3 * d ≤ e + 5 * 7) :
    a = 4 ∧ q = 4 ∧ d = 14 ∧ y = 11 ∧ t = 1 ∧ e = 7 := by
  have size : d + a = 14 + q := by omega
  have upper : a ≤ 9 := by omega
  interval_cases a <;> norm_num at budget <;> omega

variable {X : Type*} [Fintype X] [DecidableEq X] (H : SimpleGraph X) [DecidableRel H.Adj]
  {D : Finset X} {w : X}

/-- A single extension argument covers both a partner's row and an
arbitrary independent eight lifted from the induced graph. -/
private theorem no_eight (hI : H.IndepSetFree 9) (hw : w ∉ D)
    (hb : hits H D w = 0) {S : Finset X} (hs : S ⊆ D) (hi : H.IsIndepSet S)
    (hc : S.card = 8) : False := by
  have miss (x : X) (hx : x ∈ D) : ¬ H.Adj w x := by
    intro e
    have pos : 0 < hits H D w :=
      card_pos.mpr ⟨x, mem_inter.mpr ⟨(H.mem_neighborFinset _ _).mpr e, hx⟩⟩
    omega
  have hsw : w ∉ S := fun h => hw (hs h)
  refine hI (insert w S) ⟨?_, by rw [card_insert_of_notMem hsw, hc]⟩
  intro x hx y hy hne
  rcases mem_insert.mp hx with rfl | hxS <;> rcases mem_insert.mp hy with rfl | hyS
  · exact H.irrefl
  · exact miss _ (hs hyS)
  · exact fun e => miss _ (hs hxS) e.symm
  · exact hi hxS hyS hne

/-- Deleting the isolated vertex w costs no edges. -/
private theorem adjoin (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (h30 : Fintype.card X = 30) (hw : w ∉ D) (hb : hits H D w = 0)
    (h6 : ∀ x ∈ insert w D, H.degree x ≤ 6) (hd : D.card = 14)
    (he : (H.induce (D : Set X)).edgeFinset.card = 7) : False := by
  have sub : {w} ⊆ insert w D := singleton_subset_iff.mpr (mem_insert_self _ _)
  have del := delete_edges H sub (by simp [isIndepSet_iff])
  have zero : hits H (insert w D) w = 0 := by
    rw [hits, inter_insert_of_notMem (by simp)]
    exact hb
  rw [sdiff_singleton_eq_erase, erase_insert hw, sum_singleton, zero, he] at del
  have card : (insert w D).card = 15 := by rw [card_insert_of_notMem hw, hd]
  have bound := Ramsey310FiveRoots.strict_bound H (insert w D) hT hI h30 h6 (by omega)
  omega

/-- Even without service, failure at a leaf forces w to see D. -/
theorem must_hit {c : X → ℕ} (facts : LeafCore H c w) : 1 ≤ hits H (layer c 3) w := by
  obtain ⟨hT, hI, h30, deg, ha, hq, total, inc, budget, split, full⟩ := facts
  let D := layer c 3
  have hw : w ∉ D := by
    intro h
    have : c w = 3 := (mem_filter.mp h).2
    omega
  by_contra! h
  have hb : hits H (layer c 3) w = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
  have sees : layer c 1 ⊆ H.neighborFinset w := by
    intro x hx
    by_contra hn
    have h1 : c x = 1 := (mem_filter.mp hx).2
    refine no_eight H hI hw hb (full x (mem_sdiff.mpr ⟨hx, hn⟩)) (row_indep H hT x) ?_
    rw [card_neighborFinset_eq_degree]
    have := deg x
    omega
  have hj : hits H (layer c 1) w = (layer c 1).card := by
    rw [hits, inter_eq_right.mpr sees]
  rw [hb, add_zero, hj] at budget split
  have hi : (H.induce (D : Set X)).IndepSetFree 8 := by
    intro S hS
    let emb : D ↪ X := Function.Embedding.subtype _
    refine no_eight H hI hw hb (S := S.map emb) ?_ ?_ (by rw [card_map, hS.card_eq])
    · intro v hv
      obtain ⟨x, _, rfl⟩ := mem_map.mp hv
      exact x.property
    · intro v hv z hz hne
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hv
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hz
      exact hS.isIndepSet hx hy (fun e => hne (congrArg emb e))
  have bounds := Ramsey310SparseCover.edge_bounds (H.induce (D : Set X)) 7
    ((cliqueFree_induce_iff H _ 3).mpr hT.cliqueFreeOn) hi
  rw [show Fintype.card (D : Set X) = D.card from Fintype.card_coe D] at bounds
  obtain ⟨_, _, hd, _, _, he⟩ := zero_profile ha hq total inc split budget bounds.1 bounds.2
  refine adjoin H hT hI h30 hw hb ?_ hd he
  intro x hx
  have := deg x
  rcases mem_insert.mp hx with rfl | hx
  · omega
  · have : c x = 3 := (mem_filter.mp hx).2
    omega

end Core

open Ramsey310FullRoot (V)
open Ramsey310SecondRoot Ramsey310HighPairs
open Ramsey310TenPairs (highMates mem_highMates)

variable {G : SimpleGraph V} [DecidableRel G.Adj] {u w : V}

/-- A sole high mate suffices for one of the two exterior ranges at u. -/
theorem goodRoot_of_singleton (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hu : highMates G u = {w}) : GoodRoot G u := by
  by_contra hn
  have hm : w ∈ highMates G u := hu.symm ▸ mem_singleton_self _
  let p : exterior G u := ⟨w, Ramsey310ElevenPairs.high_exterior hG hm⟩
  have hit := must_hit (core G u) (Ramsey310FourMisses.leaf_core hG hr hn p hu)
  rw [Ramsey310FourMisses.hits_threes] at hit
  exact Ramsey310LeafEmpty.no_hit hG hr hn hu hit

/-- Under universal failure, the graph of high pairs has minimum
degree at least two on its endpoints. -/
theorem min_high_degree (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    (hn : ∀ v, ¬ GoodRoot G v) : ∀ v ∈ high G, 2 ≤ (highMates G v).card := by
  intro v hv
  obtain ⟨z, hz⟩ := (mem_filter.mp hv).2
  have pos : 0 < (highMates G v).card := card_pos.mpr ⟨z, mem_highMates.mpr hz⟩
  by_contra! h
  obtain ⟨w, hw⟩ := card_eq_one.mp (show (highMates G v).card = 1 by omega)
  exact hn v (goodRoot_of_singleton hG hr hw)

end AutoMath.Ramsey310OneMate
