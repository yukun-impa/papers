import AutoMath.Cwc2066SectionBound

/-!
# Counting covered singleton heads at both ends of a full pair

The changed lines of a full pair compete with both endpoint families
for missing section blocks. Full pairs whose endpoint counts sum to
more than the one-point bound must therefore form a matching. With
at least five full pairs this bounds the total at twice that bound.
-/

namespace AutoMath.Cwc2066JointHeads

open Finset AutoMath.Cwc2066SixLines AutoMath.Cwc2066TailPairs
  AutoMath.Cwc2066Projection AutoMath.Cwc2066DeletionBound
open AutoMath.Cwc2066HeadBlockers (Section)
open AutoMath.Cwc2066DeletedBlock (no_disjoint_classes)
open AutoMath.Cwc2066SectionBound (covered count_covered)

variable {C : Finset Block} {H : Finset Line} {i j l : Fin 4}

/-- A repeated head would give five common points even with distinct tails. -/
lemma disjoint_heads (hc : Packing C) (H : Finset Line) (hne : i ≠ j) :
    Disjoint (coveredHeads C H i) (coveredHeads C H j) := by
  refine disjoint_left.mpr fun A ha hb => ?_
  have hi := (mem_filter.mp ha).1
  have hit := projected_meet hc hi (mem_filter.mp hb).1 (Or.inr (by simpa using hne))
  rw [inter_self, singleton_size hc hi] at hit
  omega

/-- Heads at different tails also obey the intersection bound of three. -/
lemma union_heads (hc : Packing C) (H : Finset Line) (i j : Fin 4) :
    Heads (missing C H) (coveredHeads C H i ∪ coveredHeads C H j) := by
  have hi := projected_heads hc H i
  have hj := projected_heads hc H j
  refine ⟨fun A ha => (mem_union.mp ha).elim (hi.size A) (hj.size A), ?_,
    fun A ha => (mem_union.mp ha).elim (hi.covered A) (hj.covered A)⟩
  intro A ha B hb ne
  have tail {X : Line} (hx : X ∈ coveredHeads C H i ∪ coveredHeads C H j) :
      ∃ t, X ∈ projected C {t} := by
    rcases mem_union.mp hx with h | h
    · exact ⟨i, (mem_filter.mp h).1⟩
    · exact ⟨j, (mem_filter.mp h).1⟩
  obtain ⟨_, ha'⟩ := tail ha
  obtain ⟨_, hb'⟩ := tail hb
  exact (Nat.le_add_right _ _).trans (projected_meet hc ha' hb' (Or.inl ne))

private lemma ends_ne (he : {i, j} ∈ fullPairs C) : i ≠ j := by
  have two := (mem_powersetCard.mp (mem_filter.mp he).1).2
  intro eq
  simp [eq] at two

/-- Both endpoints share a single design and a single deletion budget. -/
theorem pair_budget (hc : Packing C) (hh : Section H) (he : {i, j} ∈ fullPairs C) :
    (coveredHeads C H i).card + (coveredHeads C H j).card +
      (changed (projected C {i, j})).card ≤ (missing C H).card := by
  have hi := projected_full_class hc hh he (show i ∈ ({i, j} : Finset _) by simp)
  have hj := projected_full_class hc hh he (show j ∈ ({i, j} : Finset _) by simp)
  rw [← card_union_of_disjoint (disjoint_heads hc H (ends_ne he))]
  refine heads_add_changed_le (fun B hb => hh.size B (mem_missing.mp hb).1)
    (union_heads hc H i j) ⟨hi.design, ?_, hi.covered⟩
  exact fun L hl A ha => (mem_union.mp ha).elim (hi.avoids L hl A) (hj.avoids L hl A)

lemma point_bound (hc : Packing C) (hh : Section H)
    (many : 119 ≤ n C 2 + n C 3 + n C 4) (i : Fin 4) :
    (coveredHeads C H i).card ≤ (missing C H).card - 6 := by
  by_cases pos : 0 < (coveredHeads C H i).card
  · obtain ⟨hx, D, E, hd, he, disj⟩ := two_projected_classes hc hh many i
    have cost := deletion_bound (fun B hb =>
      ⟨hh.size B (mem_missing.mp hb).1, hh.zero B (mem_missing.mp hb).1⟩)
      hx (card_pos.mp pos) hd he disj
    omega
  · omega

/-- Exceeding the one-point bound on a full pair forces both endpoints
to be occupied and leaves room for at most five changed lines. -/
theorem over_limit (hc : Packing C) (hh : Section H)
    (many : 119 ≤ n C 2 + n C 3 + n C 4) (he : {i, j} ∈ fullPairs C)
    (over : (missing C H).card - 6 < (coveredHeads C H i).card + (coveredHeads C H j).card) :
    (coveredHeads C H i).Nonempty ∧ (coveredHeads C H j).Nonempty ∧
      (changed (projected C {i, j})).card ≤ 5 := by
  have hi := point_bound hc hh many i
  have hj := point_bound hc hh many j
  have budget := pair_budget hc hh he
  exact ⟨card_pos.mp (by omega), card_pos.mp (by omega), by omega⟩

/-- Of two full edges meeting at i, at least one respects the bound.
A single covered head at i would obstruct both designs simultaneously. -/
theorem incident_bound (hc : Packing C) (hh : Section H)
    (many : 119 ≤ n C 2 + n C 3 + n C 4) (ne : j ≠ l)
    (he : {i, j} ∈ fullPairs C) (hf : {i, l} ∈ fullPairs C) :
    (coveredHeads C H i).card + (coveredHeads C H j).card ≤ (missing C H).card - 6 ∨
    (coveredHeads C H i).card + (coveredHeads C H l).card ≤ (missing C H).card - 6 := by
  by_contra! both
  obtain ⟨⟨A, ha⟩, _, capE⟩ := over_limit hc hh many he both.1
  have capF := (over_limit hc hh many hf both.2).2.2
  have hx := projected_heads hc H i
  obtain ⟨B, hb, sub⟩ := hx.covered A ha
  have hbH := (mem_missing.mp hb).1
  have d := projected_full_class hc hh he (show i ∈ ({i, j} : Finset _) by simp)
  have e := projected_full_class hc hh hf (show i ∈ ({i, l} : Finset _) by simp)
  have distinct : ({i, j} : Finset _) ≠ {i, l} := by
    intro eq
    have : j ∈ ({i, l} : Finset _) := by rw [← eq]; simp
    simp [Ne.symm (ends_ne he), ne] at this
  exact no_disjoint_classes (hh.size B hbH) (hh.zero B hbH) (hx.size A ha) sub
    d.design capE (fun L hl => d.avoids L hl A ha)
    e.design capF (fun L hl => e.avoids L hl A ha)
    (projected_disjoint hc (mem_filter.mp he).1 distinct)

/-- Choose the unique missing pair if there is one, otherwise any pair. -/
private lemma all_other_pairs {P : Finset (Finset (Fin 4))}
    (sub : P ⊆ tailPairs) (five : 5 ≤ P.card) :
    ∃ e ∈ tailPairs, ∀ f ∈ tailPairs, f ≠ e → f ∈ P := by
  by_cases all : tailPairs ⊆ P
  · obtain ⟨e, he⟩ := card_pos.mp (show 0 < tailPairs.card by rw [card_pairs]; decide)
    exact ⟨e, he, fun _ hf _ => all hf⟩
  obtain ⟨e, he, out⟩ := not_subset.mp all
  have one : (tailPairs \ P).card ≤ 1 := by
    rw [card_sdiff_of_subset sub, card_pairs]
    omega
  refine ⟨e, he, fun f hf ne => ?_⟩
  by_contra hn
  exact ne (card_le_one.mp one f (mem_sdiff.mpr ⟨hf, hn⟩) e (mem_sdiff.mpr ⟨he, out⟩))

/-- The cross pairs between {a,b} and its complement {c,d} give two
intact perfect matchings ac/bd and ad/bc. If the total exceeded 2k,
each matching would have an edge over k, and those edges would meet. -/
theorem five_pairs_bound {P : Finset (Finset (Fin 4))}
    (sub : P ⊆ tailPairs) (five : 5 ≤ P.card) (q : Fin 4 → ℕ) (k : ℕ)
    (incident : ∀ i j l, j ≠ l → {i, j} ∈ P → {i, l} ∈ P →
      q i + q j ≤ k ∨ q i + q l ≤ k) :
    (∑ i, q i) ≤ 2 * k := by
  obtain ⟨e, he, rest⟩ := all_other_pairs sub five
  have two := (mem_powersetCard.mp he).2
  have other : (univ \ e).card = 2 := by
    rw [card_sdiff_of_subset (subset_univ e), card_univ, Fintype.card_fin, two]
  have cross (x y : Fin 4) (hx : x ∈ e) (hy : y ∈ univ \ e) : {x, y} ∈ P := by
    have out := (mem_sdiff.mp hy).2
    have ne : x ≠ y := fun eq => out (eq ▸ hx)
    refine rest _ (mem_powersetCard.mpr ⟨subset_univ _, card_eq_two.mpr ⟨x, y, ne, rfl⟩⟩) ?_
    intro eq
    apply out
    rw [← eq]
    simp
  obtain ⟨a, b, ab, hab⟩ := card_eq_two.mp two
  obtain ⟨c, d, cd, hcd⟩ := card_eq_two.mp other
  have ac := cross a c (by simp [hab]) (by rw [hcd]; simp)
  have ad := cross a d (by simp [hab]) (by rw [hcd]; simp)
  have bc := cross b c (by simp [hab]) (by rw [hcd]; simp)
  have bd := cross b d (by simp [hab]) (by rw [hcd]; simp)
  have ha := incident a c d cd ac ad
  have hb := incident b c d cd bc bd
  rw [pair_comm] at ac ad bc bd
  have hc := incident c a b ab ac bc
  have hd := incident d a b ab ad bd
  rw [← sum_sdiff (subset_univ e), hcd, hab, sum_pair cd, sum_pair ab]
  omega

/-- The joint bound holds for every deletion count, with natural subtraction. -/
theorem joint_heads_bound (hc : Packing C) (hh : Section H)
    (many : 119 ≤ n C 2 + n C 3 + n C 4) :
    (∑ i, (coveredHeads C H i).card) ≤ 2 * ((missing C H).card - 6) := by
  exact five_pairs_bound (filter_subset _ _) (near_equality hc many).2
    (fun i => (coveredHeads C H i).card) _ (fun _ _ _ => incident_bound hc hh many)

/-- At eight deletions at most four covered singleton-tail words remain. -/
theorem covered_eight (hc : Packing C) (hh : Section H)
    (many : 119 ≤ n C 2 + n C 3 + n C 4) (eight : (missing C H).card = 8) :
    (covered C H).card ≤ 4 := by
  rw [count_covered]
  simpa [eight] using joint_heads_bound hc hh many

/-- Four twos meet the pointwise cap at d = 8 but exceed the joint cap. -/
theorem four_twos :
    let q : Fin 4 → ℕ := fun _ => 2
    (∀ i, q i ≤ 8 - 6) ∧ 2 * (8 - 6) < ∑ i, q i := by
  decide

/-- Arithmetic only. Dropping pairs 13 and 23 permits a total of six
under the incident inequalities. This does not construct a packing. -/
theorem four_pairs_control :
    let P := tailPairs \ {{1, 3}, {2, 3}}
    let q : Fin 4 → ℕ := ![0, 2, 2, 2]
    P.card = 4 ∧ (∀ i, q i ≤ 2) ∧
      (∀ i j l, j ≠ l → {i, j} ∈ P → {i, l} ∈ P →
        q i + q j ≤ 2 ∨ q i + q l ≤ 2) ∧ (∑ i, q i) = 6 := by
  decide

end AutoMath.Cwc2066JointHeads
