import AutoMath.ZarankiewiczK44SimpleSixtyEight
import Batteries.Tactic.OpenPrivate

/-!
# Two empty quartets at width 68

For the first histogram in `simple_68_iff`, the pair moment attains the
slope-three bound. Thus each pair belongs to three or four retained
triples, leaving two or three omissions. Relabel the two empty quartets
and count incidences in the resulting family of 22 omitted triples.
-/

namespace AutoMath.ZarankiewiczK44Eight.SimpleSixtyEight

open Finset
open K44Simple (R Family level Legal)
open K44Simple.ThirtyFive (holes mask cases35)
open DefectProfile (deg)
open private group_four from AutoMath.ZarankiewiczK44SimpleSixtyEight
open private degree_sum from AutoMath.ZarankiewiczK44DefectProfile
open private line normalize from AutoMath.ZarankiewiczK44ThirtyFive

variable {F : Family}

/-- Count pairs of triples meeting in a pair by their union quartet. -/
private theorem pair_moment (ht : F ⊆ level 3) (hl : Legal F)
    (hh : histogram (K44Simple.load F) = (2, 2, 30, 36)) :
    (∑ P ∈ level 2, (deg F P).choose 2) = 138 := by
  rw [DefectProfile.moment F ht]
  let c := histogram (K44Simple.load F)
  have group (f : ℕ → ℕ) : (∑ Q ∈ level 4, f (K44Simple.load F Q)) =
      c.1 * f 0 + c.2.1 * f 1 + c.2.2.1 * f 2 + c.2.2.2 * f 3 :=
    group_four _ _ 0 (fun Q h => ⟨Nat.zero_le _, hl Q h⟩) f
  have h := group (fun k => k.choose 2)
  rw [show c = (2, 2, 30, 36) from hh] at h
  exact h.trans (by decide)

/-- The 28 intercepts and the moment pay exactly for the 102 incidences,
so no individual pair can incur the strictness penalty in `line`. -/
private theorem retained_degrees (ht : F ⊆ level 3) (hc : F.card = 34) (hl : Legal F)
    (hh : histogram (K44Simple.load F) = (2, 2, 30, 36)) (P : R) (hp : P ∈ level 2) :
    3 ≤ deg F P ∧ deg F P ≤ 4 := by
  have total : (∑ A ∈ level 2, deg F A) = 102 := by rw [degree_sum F ht, hc]
  let penalty (A : R) := if 3 ≤ deg F A ∧ deg F A ≤ 3 + 1 then 0 else 1
  have h := sum_le_sum (s := level 2) fun A _ => line (deg F A) 3 (by decide)
  rw [sum_add_distrib, ← mul_sum, total, sum_add_distrib, pair_moment ht hl hh,
      sum_const, smul_eq_mul, show (level 2).card = 28 by decide,
      show (3 + 1 : ℕ).choose 2 = 6 by decide] at h
  have single : penalty P ≤ ∑ A ∈ level 2, penalty A :=
    single_le_sum (fun _ _ => Nat.zero_le _) hp
  have tight := (Nat.add_le_add_left single (3 * 102)).trans h
  unfold penalty at tight
  split at tight <;> omega

/-- Split any incidence count between the permuted omissions and the
original retained triples, pulling the test back along the permutation. -/
private theorem split_count (ht : F ⊆ level 3) (p : Equiv.Perm (Fin 8))
    (r s : R → Prop) [DecidablePred r] [DecidablePred s]
    (he : ∀ t, s (p.finsetCongr t) ↔ r t) :
    (((level 3 \ F).map p.finsetCongr.toEmbedding).filter s).card +
      (F.filter r).card = ((level 3).filter r).card := by
  have hd : Disjoint (level 3 \ F) F := sdiff_disjoint
  rw [filter_map, card_map]
  have eq : (level 3 \ F).filter (s ∘ p.finsetCongr.toEmbedding) = (level 3 \ F).filter r :=
    filter_congr fun t _ => he t
  rw [eq, ← card_union_of_disjoint (hd.mono (filter_subset r _) (filter_subset r _)),
      ← filter_union, sdiff_union_of_subset ht]

private theorem pair_split (ht : F ⊆ level 3) (p : Equiv.Perm (Fin 8))
    (P : R) (hp : P ∈ level 2) :
    deg ((level 3 \ F).map p.finsetCongr.toEmbedding) (p.finsetCongr P) + deg F P = 6 := by
  have h := (mem_powersetCard.mp hp).2
  rw [deg, deg, split_count ht p (P ⊆ ·) (p.finsetCongr P ⊆ ·) (fun _ => map_subset_map),
      level, card_filter_powersetCard_subset P univ 3 (subset_univ _) (by omega),
      card_univ, Fintype.card_fin, h]
  decide

private theorem quartet_split (ht : F ⊆ level 3) (p : Equiv.Perm (Fin 8))
    (Q : R) (hq : Q ∈ level 4) :
    K44Simple.load ((level 3 \ F).map p.finsetCongr.toEmbedding) (p.finsetCongr Q) +
      K44Simple.load F Q = 4 := by
  rw [K44Simple.load, K44Simple.load,
      split_count ht p (· ⊆ Q) (· ⊆ p.finsetCongr Q) (fun _ => map_subset_map),
      show ((level 3).filter (· ⊆ Q)) = Q.powersetCard 3 by ext; simp [level, and_comm],
      card_powersetCard, (mem_powersetCard.mp hq).2]
  decide

/-- Every family in the two-hole branch of `simple_68_iff` yields one of
four systems on omitted triples. In each mask, bit i denotes row i. -/
theorem two_hole_reduction (ht : F ⊆ level 3) (hc : F.card = 34) (hl : Legal F)
    (hh : histogram (K44Simple.load F) = (2, 2, 30, 36)) :
    ∃ p : Equiv.Perm (Fin 8), ∃ q ∈ [240, 113, 51, 23],
      let E := (level 3 \ F).map p.finsetCongr.toEmbedding
      E ⊆ level 3 ∧ E.card = 22 ∧
      (∀ P ∈ level 2, 2 ≤ deg E P ∧ deg E P ≤ 3) ∧
      K44Simple.load E (mask 15) = 4 ∧ K44Simple.load E (mask q) = 4 ∧
      ∀ Q ∈ level 4, Q ≠ mask 15 → Q ≠ mask q →
        1 ≤ K44Simple.load E Q ∧ K44Simple.load E Q ≤ 3 := by
  have count : (holes F).card = 2 := congrArg Prod.fst hh
  obtain ⟨X, Y, hxy, hholes⟩ := card_eq_two.mp count
  have empty (Q : R) : Q ∈ holes F ↔ Q = X ∨ Q = Y := by simp [hholes]
  obtain ⟨hx, x0⟩ := mem_filter.mp ((empty X).mpr (.inl rfl))
  obtain ⟨hy, y0⟩ := mem_filter.mp ((empty Y).mpr (.inr rfl))
  obtain ⟨q, hq, p, ex, ey⟩ := normalize (mem_powersetCard.mp hx).2 (mem_powersetCard.mp hy).2
  have ne : q ≠ 15 := by
    intro h
    subst q
    exact hxy (p.finsetCongr.injective (ex.trans ey.symm))
  have cases : q ∈ [240, 113, 51, 23] := by simpa [cases35, ne] using hq
  have pre {k : ℕ} {S : R} (h : p.finsetCongr S ∈ level k) : S ∈ level k := by
    have he : (p.finsetCongr S).card = S.card := card_map _
    exact mem_powersetCard.mpr ⟨subset_univ _, he.symm.trans (mem_powersetCard.mp h).2⟩
  have fullX := quartet_split ht p X hx
  have fullY := quartet_split ht p Y hy
  rw [ex, x0, add_zero] at fullX
  rw [ey, y0, add_zero] at fullY
  refine ⟨p, q, cases, ?_, ?_, ?_, fullX, fullY, ?_⟩
  · intro t h
    obtain ⟨u, hu, rfl⟩ := mem_map.mp h
    exact mem_powersetCard.mpr ⟨subset_univ _,
      (card_map _).trans (mem_powersetCard.mp (mem_sdiff.mp hu).1).2⟩
  · rw [card_map, card_sdiff_of_subset ht, hc, show (level 3).card = 56 by decide]
  · intro P hp
    obtain ⟨A, rfl⟩ := p.finsetCongr.surjective P
    have bounds := retained_degrees ht hc hl hh A (pre hp)
    have split := pair_split ht p A (pre hp)
    omega
  · intro Q hQ hn hm
    obtain ⟨S, rfl⟩ := p.finsetCongr.surjective Q
    have hs := pre hQ
    have pos : K44Simple.load F S ≠ 0 := by
      intro h
      rcases (empty S).mp (mem_filter.mpr ⟨hs, h⟩) with rfl | rfl
      · exact hn ex
      · exact hm ey
    have cap := hl S hs
    have split := quartet_split ht p S hs
    omega

end AutoMath.ZarankiewiczK44Eight.SimpleSixtyEight
