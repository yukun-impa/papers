import AutoMath.ZarankiewiczK44SimpleSeventyFour
import AutoMath.ZarankiewiczK44OneException
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Finset.Sort

/-!
# The maximum for 75 distinct columns on eight rows

A family of complementary triples with three holes and a unique load-one
quartet would give a normalized one-exception system. The permutation
matching the three hole colours need not preserve order. Pull back each
face as a set, and use injectivity on four-sets to mark just one row.
-/

namespace AutoMath.ZarankiewiczK44Eight

open Finset
open K44Simple (R Family level Legal)
open K44Simple.ThirtyFive (holes)
open SimpleSixtyEight (histogram)

namespace SimpleSeventyFive

open ThreeHoles (Point Triple Quad colors paint reps)
open ThreeHoleBridge (bits bits_injective count_bits E face_sum pin_iff)
open private meet meet_comm distinct representative relabel from AutoMath.ZarankiewiczK44ThreeHoles

variable {F : Family}

/-- Order AB, AC, BC by decreasing intersection size. The first pair
must be distinct for the bound on the largest intersection. -/
private theorem sort_holes (h0 : (holes F).card = 3) :
    ∃ A B C : R, holes F = {A,B,C} ∧ A ≠ B ∧
      meet (bits A) (bits C) ≤ meet (bits A) (bits B) ∧
      meet (bits B) (bits C) ≤ meet (bits A) (bits C) := by
  obtain ⟨A,B,C,ab,ac,bc,he⟩ := card_eq_three.mp h0
  have ba := meet_comm (bits B) (bits A)
  have ca := meet_comm (bits C) (bits A)
  have cb := meet_comm (bits C) (bits B)
  have order (x y z : ℕ) :
      (x ≥ y ∧ y ≥ z) ∨ (y ≥ x ∧ x ≥ z) ∨ (x ≥ z ∧ z ≥ y) ∨
      (z ≥ x ∧ x ≥ y) ∨ (y ≥ z ∧ z ≥ x) ∨ (z ≥ y ∧ y ≥ x) := by omega
  have acb : holes F = {A,C,B} := by rw [he, pair_comm B C]
  have bac : holes F = {B,A,C} := by rw [he, insert_comm A B]
  have cab : holes F = {C,A,B} := by rw [acb, insert_comm A C]
  rcases order (meet (bits A) (bits B)) (meet (bits A) (bits C)) (meet (bits B) (bits C))
    with h | h | h | h | h | h
  · exact ⟨A,B,C,he,ab,h⟩
  · exact ⟨A,C,B,acb,ac,by omega,by omega⟩
  · exact ⟨B,A,C,bac,ab.symm,by omega,by omega⟩
  · exact ⟨B,C,A,by rw [bac, pair_comm A C],bc,by omega,by omega⟩
  · exact ⟨C,A,B,cab,ac.symm,by omega,by omega⟩
  · exact ⟨C,B,A,by rw [cab, pair_comm A B],bc.symm,by omega,by omega⟩

private def points (q : Quad) := [q.i,q.j,q.k,q.l]

private theorem increasing (q : Quad) : (points q).SortedLT := by
  simp [points, List.sortedLT_iff_isChain, q.lt.1, q.lt.2.1, q.lt.2.2]

/-- The quartet in the original labels. -/
def support (σ : Equiv.Perm Point) (q : Quad) : R := {σ q.i, σ q.j, σ q.k, σ q.l}

private theorem nodup (σ : Equiv.Perm Point) (q : Quad) :
    [σ q.i, σ q.j, σ q.k, σ q.l].Nodup :=
  (increasing q).nodup.map σ.injective

theorem support_mem (σ : Equiv.Perm Point) (q : Quad) : support σ q ∈ level 4 :=
  mem_powersetCard.mpr ⟨subset_univ _, by
    simpa [support] using List.toFinset_card_of_nodup (nodup σ q)⟩

/-- Undo the image on sets first. Sorting recovers the unique increasing
list in the normalized labels, even if the transported list was unsorted. -/
theorem support_injective (σ : Equiv.Perm Point) : Function.Injective (support σ) := by
  intro q r h
  have sets : (points q).toFinset = (points r).toFinset := by
    apply image_injective σ.injective
    simpa [points, support] using h
  have lists : points q = points r := by
    rw [← (increasing q).sort_toFinset, sets, (increasing r).sort_toFinset]
  cases q
  cases r
  simp only [points, List.cons.injEq, and_true] at lists
  obtain ⟨rfl,rfl,rfl,rfl⟩ := lists
  rfl

/-- Only rows mapping to the unique load-one quartet can need a relaxed
cap. If no such row occurs, the choice of exception is immaterial. -/
private theorem exception (σ : Equiv.Perm Point)
    (h1 : ((level 4).filter fun Q => K44Simple.load F Q = 1).card = 1) :
    ∃ x : Quad, ∀ q : Quad, K44Simple.load F (support σ q) = 1 → q = x := by
  obtain ⟨X,hX⟩ := card_eq_one.mp h1
  have one (q : Quad) (h : K44Simple.load F (support σ q) = 1) : support σ q = X := by
    rw [← mem_singleton, ← hX]
    exact mem_filter.mpr ⟨support_mem σ q,h⟩
  by_cases hit : ∃ x : Quad, support σ x = X
  · obtain ⟨x,hx⟩ := hit
    exact ⟨x,fun q h => support_injective σ ((one q h).trans hx.symm)⟩
  · exact ⟨⟨0,1,2,3,by decide⟩,fun q h => (hit ⟨q,one q h⟩).elim⟩

/-- A true variable means that this three-set is absent in the old labels. -/
def pull (F : Family) (σ : Equiv.Perm Point) (t : Triple) : Bool :=
  E F (σ t.i) (σ t.j) (σ t.k)

/-- Interpret the actual relaxed row, including coverage when the cap
is disabled. The four face arguments can be in any distinct order. -/
theorem pull_rule_iff (ht : F ⊆ level 3) (σ : Equiv.Perm Point)
    (p : Point → ThreeHoles.Word) (q : Quad) (cap : Prop) :
    OneException.Rule (ThreeHoles.row p q) cap (pull F σ) ↔
      if ThreeHoles.hole (p q.i) (p q.j) (p q.k) (p q.l) then
        K44Simple.load F (support σ q) = 0
      else K44Simple.load F (support σ q) ≤ 3 ∧
        (cap → 2 ≤ K44Simple.load F (support σ q)) := by
  simp only [OneException.Rule, ThreeHoles.row, pull, face_sum ht (nodup σ q), support]
  split
  · omega
  · exact and_congr (by omega) (imp_congr_right fun _ => by omega)

/-- Transport the pins and the exception by the same permutation.
Only the first two histogram entries are needed. -/
theorem translate (ht : F ⊆ level 3) (hl : Legal F) {c d : ℕ}
    (hh : histogram (K44Simple.load F) = (3, 1, c, d)) :
    ∃ m ∈ reps, ∃ σ : Equiv.Perm Point, ∃ x : Quad,
      OneException.System (paint m) x (pull F σ) := by
  have h0 : (holes F).card = 3 := congrArg Prod.fst hh
  have h1 : ((level 4).filter fun Q => K44Simple.load F Q = 1).card = 1 :=
    congrArg (fun t => t.2.1) hh
  obtain ⟨A,B,C,he,ab,hy,hz⟩ := sort_holes h0
  have four (Q : R) (h : Q ∈ holes F) : Q.card = 4 :=
    (mem_powersetCard.mp (mem_filter.mp h).1).2
  have ha := four A (by simp [he])
  have hb := four B (by simp [he])
  have hc := four C (by simp [he])
  have sa : ThreeHoles.size (bits A) = 4 := (count_bits A).trans ha
  have sb : ThreeHoles.size (bits B) = 4 := (count_bits B).trans hb
  have sc : ThreeHoles.size (bits C) = 4 := (count_bits C).trans hc
  obtain ⟨m,hm,hw⟩ := representative sa sb sc (distinct sa sb (bits_injective.ne ab)) hy hz
  obtain ⟨f,hf,hp⟩ := relabel hw
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp (fun {_ _} => hf _ _))
  have hσ (i : Point) : colors (bits A) (bits B) (bits C) (σ i) = paint m i := hp i
  obtain ⟨x,hx⟩ := exception σ h1
  refine ⟨m,hm,σ,x,?_⟩
  intro q
  have hq := support_mem σ q
  have zero : support σ q ∈ holes F ↔ K44Simple.load F (support σ q) = 0 := by
    simp [holes, hq]
  rw [he, mem_insert, mem_insert, mem_singleton] at zero
  have pin := (pin_iff ha hb hc (nodup σ q)).trans zero
  rw [pull_rule_iff ht]
  simp only [← hσ, pin]
  split
  · assumption
  · refine ⟨hl _ hq,fun ne => ?_⟩
    have noOne := mt (hx q) ne
    omega

/-- With three empty quartets, exactly one load-one quartet is impossible. -/
theorem exclude_one (ht : F ⊆ level 3) (hl : Legal F) {c d : ℕ} :
    histogram (K44Simple.load F) ≠ (3, 1, c, d) := by
  intro hh
  obtain ⟨m,hm,σ,x,hs⟩ := translate ht hl hh
  exact OneException.normalized m hm x (pull F σ) hs

end SimpleSeventyFive

/-- Uniform upper bound for distinct column supports from width 75. -/
theorem simple_upper_ge_75 {n : ℕ} (M : BMat 8 n) (hn : 75 ≤ n)
    (hf : K44Free M) (hs : Function.Injective (col M)) : ones M ≤ 4 * n + 31 := by
  rcases hn.eq_or_lt with rfl | h
  · by_contra! hw
    obtain ⟨F,ht,hl,_,hh⟩ := simple_75_residual M hf hs hw
    exact SimpleSeventyFive.exclude_one ht hl hh
  · exact simple_upper_ge_76 M h hf hs

/-- The distinct-column maximum at width 75 is 331. -/
theorem simple_exact_75 :
    (∃ M : BMat 8 75, K44Free M ∧ Function.Injective (col M) ∧ ones M = 331) ∧
      ∀ M : BMat 8 75, K44Free M → Function.Injective (col M) → ones M ≤ 331 :=
  ⟨simple_lower_75, fun M => simple_upper_ge_75 M le_rfl⟩

end AutoMath.ZarankiewiczK44Eight
