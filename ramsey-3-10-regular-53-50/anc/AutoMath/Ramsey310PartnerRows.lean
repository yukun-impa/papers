import AutoMath.Ramsey310EightPairs

/-!
# Independent codegree-one partners and overlaps of rows

For an independent family of partners, the unused neighbours must
cover the rest of the core. Equality for six partners would give three
disjoint rows. Their sources would violate the one-per-neighbour bound.

For rows of eight hits with at most one high endpoint among their
sources, two linear bounds on the overlap count constrain the number
of columns.
-/

open Finset SimpleGraph

namespace AutoMath.Ramsey310PartnerRows

open Ramsey310SecondRoot Ramsey310RegularExterior Ramsey310HighPairs Ramsey310SevenPairs
open Ramsey310FullRoot (V stable links mem_links swap_cards no_tri core_properties)
open Ramsey310EightPairs (unused_neighbor mate_count tight_union)

variable {G : SimpleGraph V} [DecidableRel G.Adj] {u : V}

/-- Removing the mates leaves a cover of B outside S by unused rows. -/
private theorem unused_rows (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    {A B S : Finset V} (hs : S ⊆ partners G univ u) (hi : stable G S)
    (ht : ∀ x ∈ S, common G u x ⊆ A)
    (hb : ∀ y ∈ B, ¬ G.Adj u y ∧ common G u y ⊆ A) :
    ∃ R ⊆ A, R.card = A.card - S.card ∧ B \ S ⊆ R.biUnion (links G B) := by
  let T := S.biUnion (common G u)
  have sub : T ⊆ A := by
    intro a h
    obtain ⟨x, hx, hx'⟩ := mem_biUnion.mp h
    exact ht x hx hx'
  have cov : B \ S ⊆ (A \ T).biUnion (links G B) := by
    intro y hy
    obtain ⟨hy, hn⟩ := mem_sdiff.mp hy
    obtain ⟨a, h, h'⟩ := unused_neighbor hG hr hs hi hn (hb y hy).1
    exact mem_biUnion.mpr ⟨a, mem_sdiff.mpr ⟨(hb y hy).2 h, h'⟩,
      mem_links.mpr ⟨(mem_common.mp h).2.symm, hy⟩⟩
  refine ⟨A \ T, sdiff_subset, ?_, cov⟩
  rw [card_sdiff_of_subset sub, show T.card = S.card from mate_count hG hr hs]

/-- Suppose the mates of S lie in A and each y in B outside S
can find an unused neighbour only in A. If each place in A sees
at most m vertices of B, this bounds the size of B outside S. -/
theorem unused_cover (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    {A B S : Finset V} {m : ℕ} (hs : S ⊆ partners G univ u) (hi : stable G S)
    (ht : ∀ x ∈ S, common G u x ⊆ A)
    (hb : ∀ y ∈ B, ¬ G.Adj u y ∧ common G u y ⊆ A)
    (hm : ∀ a ∈ A, (links G B a).card ≤ m) :
    (B \ S).card ≤ (A.card - S.card) * m := by
  obtain ⟨R, hR, hc, cov⟩ := unused_rows hG hr hs hi ht hb
  calc
    _ ≤ ∑ a ∈ R, (links G B a).card := (card_le_card cov).trans card_biUnion_le
    _ ≤ ∑ _a ∈ R, m := sum_le_sum fun a h => hm a (hR h)
    _ = _ := by rw [sum_const, smul_eq_mul, hc]

theorem eight_in_core (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    {a : V} (ha : a ∈ G.neighborFinset u) : (links G (exterior G u) a).card = 8 := by
  have hua := (G.mem_neighborFinset _ _).mp ha
  have he : links G (exterior G u) a = (G.neighborFinset a).erase u := by
    ext z
    rw [mem_links, mem_exterior, mem_erase, mem_neighborFinset]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, fun e => no_tri hG hua e h.2⟩⟩
  rw [he, card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hua.symm),
    card_neighborFinset_eq_degree, hr a]

/-- If the rows on the core are disjoint then any two sources share
only u. All but a fixed source are its partners through u. -/
private theorem disjoint_rows (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    {R : Finset V} (hR : R ⊆ G.neighborFinset u)
    (hd : (↑R : Set V).PairwiseDisjoint (links G (exterior G u))) :
    R.card ≤ 2 := by
  by_contra! h
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < R.card by omega)
  have hua := (G.mem_neighborFinset _ _).mp (hR ha)
  have sub : R.erase a ⊆ links G (partners G univ a) u := by
    intro b hb
    obtain ⟨hne, hb⟩ := mem_erase.mp hb
    have hub := (G.mem_neighborFinset _ _).mp (hR hb)
    refine mem_links.mpr ⟨hub, mem_filter.mpr ⟨mem_univ _, card_eq_one.mpr ⟨u, ?_⟩⟩⟩
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_common.mpr ⟨hua.symm, hub.symm⟩))
    intro y hy
    obtain ⟨hay, hby⟩ := mem_common.mp hy
    apply mem_singleton.mpr
    by_contra hyu
    have he := (mem_exterior G).mpr ⟨hyu, fun e => no_tri hG hua e hay⟩
    exact Finset.disjoint_left.mp (hd ha hb hne.symm)
      (mem_links.mpr ⟨hay, he⟩) (mem_links.mpr ⟨hby, he⟩)
  have := (card_le_card sub).trans (one_per_neighbor hG hr hua.symm univ)
  rw [card_erase_of_mem ha] at this
  omega

/-- A stable set of partners has size at most five. For six, its
three unused rows must partition the remaining 24 vertices. -/
theorem five_of_stable (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    {S : Finset V} (hs : S ⊆ partners G univ u) (hi : stable G S) : S.card ≤ 5 := by
  obtain ⟨R, hR, hc, cov⟩ := unused_rows (A := G.neighborFinset u) (B := exterior G u)
    hG hr hs hi (fun _ _ => inter_subset_left)
    (fun _ hy => ⟨((mem_exterior G).mp hy).2, inter_subset_left⟩)
  rw [card_neighborFinset_eq_degree, hr u] at hc
  have rows (a : V) (ha : a ∈ R) : (links G (exterior G u) a).card ≤ 8 :=
    (eight_in_core hG hr (hR ha)).le
  have upper := card_biUnion_le.trans (sum_le_sum rows)
  rw [sum_const, smul_eq_mul] at upper
  have lower := card_le_card cov
  have sub : S ⊆ exterior G u := fun _ h => partner_exterior hG hr (hs h)
  have h30 : (exterior G u).card = 30 := (core_properties hG (hr u)).1
  rw [card_sdiff_of_subset sub, h30] at lower
  have := (card_le_card hs).trans (partner_bound hG hr univ u)
  by_contra! h
  have h3 : R.card = 3 := by omega
  have hd := (tight_union rows (by omega)).2
  exact (disjoint_rows hG hr hR hd).not_gt h3.ge

/-! ## Overlaps with at most one high endpoint -/

private theorem tangent (d : ℕ) :
    d ≤ 1 + d.choose 2 ∧ 2 * d ≤ 3 + d.choose 2 := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [Nat.choose_succ_succ d 1, Nat.choose_one_right, show Nat.succ 1 = 2 from rfl]
    rcases d with _ | d
    · decide
    rcases d with _ | d
    · decide
    omega

/-- Lower bounds for the overlaps given the column multiplicities. -/
theorem overlap_lower {α : Type} (D : Finset α) (f : α → ℕ) :
    (∑ b ∈ D, f b) ≤ D.card + ∑ b ∈ D, (f b).choose 2 ∧
    2 * (∑ b ∈ D, f b) ≤ 3 * D.card + ∑ b ∈ D, (f b).choose 2 := by
  have h₁ := sum_le_sum (s := D) fun b _ => (tangent (f b)).1
  have h₂ := sum_le_sum (s := D) fun b _ => (tangent (f b)).2
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at h₁
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, mul_comm _ 3] at h₂
  exact ⟨h₁, h₂⟩

/-- Each row has eight hits in D. Every two rows include a source
outside the high endpoints, so they overlap in at most three columns. -/
theorem row_bounds {S D : Finset V} (hh : ∀ x ∈ S, (links G D x).card = 8)
    (hs : (S ∩ high G).card ≤ 1) :
    8 * S.card ≤ D.card + S.card.choose 2 * 3 ∧
    16 * S.card ≤ 3 * D.card + S.card.choose 2 * 3 := by
  have hits : (∑ b ∈ D, (links G S b).card) = S.card * 8 := by
    rw [swap_cards]
    exact (sum_congr rfl hh).trans (by rw [sum_const, smul_eq_mul])
  have step (p : V × V) (hp : p ∈ pairs S) :
      (D ∩ common G p.1 p.2).card ≤ 3 := by
    refine (card_le_card inter_subset_right).trans ?_
    obtain ⟨hm, hlt⟩ := mem_filter.mp hp
    obtain ⟨ha, hb⟩ := mem_product.mp hm
    by_cases h : p.1 ∈ high G
    · rw [common, inter_comm, ← common]
      exact cap (fun h' => hlt.ne (card_le_one_iff.mp hs (mem_inter.mpr ⟨ha, h⟩)
        (mem_inter.mpr ⟨hb, h'⟩))) hlt.ne.symm
    exact cap h hlt.ne
  have ho : (∑ b ∈ D, (links G S b).card.choose 2) ≤ S.card.choose 2 * 3 := by
    rw [duplicates]
    refine (sum_le_sum step).trans_eq ?_
    rw [sum_const, smul_eq_mul, show (pairs S).card = S.card.choose 2 from card_product_filter_lt]
  have h := overlap_lower D fun b => (links G S b).card
  rw [hits] at h
  omega

end AutoMath.Ramsey310PartnerRows
