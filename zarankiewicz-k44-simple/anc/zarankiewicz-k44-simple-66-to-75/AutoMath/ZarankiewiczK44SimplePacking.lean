import AutoMath.ZarankiewiczK44SimpleSearch
import Mathlib.Data.Nat.Bitwise

/-!
# The soundness of the triple search

Work in the complementary coordinates. The first four blocks of triples together
comprise all but the triples containing 7 and avoiding 6. Those omitted triples
are bounded by comparing the deletions of 6 and of both points.
-/

namespace AutoMath.K44Simple

open Finset

abbrev R := Finset (Fin 8)
abbrev Family := Finset R
abbrev level (k : ℕ) := (univ : R).powersetCard k

def load (F : Family) (X : R) : ℕ := (F.filter (· ⊆ X)).card

def Legal (F : Family) := ∀ Q ∈ level 4, load F Q ≤ 3

def qs : List R := [{0,1,2,3}, {0,1,2,4}, {0,1,3,4}, {0,2,3,4}, {1,2,3,4}, {0,1,2,5}, {0,1,3,5},
    {0,2,3,5}, {1,2,3,5}, {0,1,4,5}, {0,2,4,5}, {1,2,4,5}, {0,3,4,5}, {1,3,4,5}, {2,3,4,5},
    {0,1,2,6}, {0,1,3,6}, {0,2,3,6}, {1,2,3,6}, {0,1,4,6}, {0,2,4,6}, {1,2,4,6}, {0,3,4,6},
    {1,3,4,6}, {2,3,4,6}, {0,1,5,6}, {0,2,5,6}, {1,2,5,6}, {0,3,5,6}, {1,3,5,6}, {2,3,5,6},
    {0,4,5,6}, {1,4,5,6}, {2,4,5,6}, {3,4,5,6}, {0,1,2,7}, {0,1,3,7}, {0,2,3,7}, {1,2,3,7},
    {0,1,4,7}, {0,2,4,7}, {1,2,4,7}, {0,3,4,7}, {1,3,4,7}, {2,3,4,7}, {0,1,5,7}, {0,2,5,7},
    {1,2,5,7}, {0,3,5,7}, {1,3,5,7}, {2,3,5,7}, {0,4,5,7}, {1,4,5,7}, {2,4,5,7}, {3,4,5,7},
    {0,1,6,7}, {0,2,6,7}, {1,2,6,7}, {0,3,6,7}, {1,3,6,7}, {2,3,6,7}, {0,4,6,7}, {1,4,6,7},
    {2,4,6,7}, {3,4,6,7}, {0,5,6,7}, {1,5,6,7}, {2,5,6,7}, {3,5,6,7}, {4,5,6,7}]

def ts0 : List R := [{0,2,3}, {1,2,3}, {0,1,4}, {0,2,4}, {1,2,4}, {0,3,4}, {1,3,4}, {2,3,4}]

def ts1 : List R := [{0,1,5}, {0,2,5}, {1,2,5}, {0,3,5}, {1,3,5}, {2,3,5}, {0,4,5}, {1,4,5},
    {2,4,5}, {3,4,5}]

def ts2 : List R := [{0,1,6}, {0,2,6}, {1,2,6}, {0,3,6}, {1,3,6}, {2,3,6}, {0,4,6}, {1,4,6},
    {2,4,6}, {3,4,6}, {0,5,6}, {1,5,6}, {2,5,6}, {3,5,6}, {4,5,6}]

def ts3 : List R := [{0,6,7}, {1,6,7}, {2,6,7}, {3,6,7}, {4,6,7}, {5,6,7}]

def ts4 : List R := [{0,1,7}, {0,2,7}, {1,2,7}, {0,3,7}, {1,3,7}, {2,3,7}, {0,4,7}, {1,4,7},
    {2,4,7}, {3,4,7}, {0,5,7}, {1,5,7}, {2,5,7}, {3,5,7}, {4,5,7}]

def pack (f : R → Bool) : List R → ℕ
  | [] => 0
  | q :: l => Nat.bit (f q) (pack f l)

def mask (t : R) := pack (fun q => decide (t ⊆ q)) qs

def plane (H : Family) (n : ℕ) := pack (fun q => decide (n ≤ load H q)) qs

def P : Family := {{0,1,2}, {0,1,3}}
def V5 : R := {0,1,2,3,4}
def V6 : R := {0,1,2,3,4,5}
def V7 : R := {0,1,2,3,4,5,6}
def W7 : R := {0,1,2,3,4,5,7}
def D : Family := (V7.powersetCard 3) ∪ ts3.toFinset

theorem tableQ : qs.Nodup ∧ qs.length = 70 ∧ qs.toFinset = level 4 := by decide +kernel

set_option maxHeartbeats 1500000

theorem masks0 : ts0.map mask = m0 := by decide +kernel
theorem masks1 : ts1.map mask = m1 := by decide +kernel
theorem masks2 : ts2.map mask = m2 := by decide +kernel
theorem masks3 : ts3.map mask = m3 := by decide +kernel
theorem masks4 : ts4.map mask = m4 := by decide +kernel

def Step (S : Family) (l : List R) (U : Family) : Prop :=
  l.Nodup ∧ Disjoint S l.toFinset ∧ S ∪ l.toFinset = U

instance (S : Family) (l : List R) (U : Family) : Decidable (Step S l U) := by
  unfold Step
  infer_instance

theorem step0 : Step P ts0 (V5.powersetCard 3) := by decide +kernel
theorem step1 : Step (V5.powersetCard 3) ts1 (V6.powersetCard 3) := by decide +kernel
theorem step2 : Step (V6.powersetCard 3) ts2 (V7.powersetCard 3) := by decide +kernel
theorem step3 : Step (V7.powersetCard 3) ts3 D := by decide +kernel
theorem step4 : Step D ts4 (level 3) := by decide +kernel

theorem lengths : (V5.powersetCard 3).card = 10 ∧ (V6.powersetCard 3).card = 20 ∧
    (V7.powersetCard 3).card = 35 ∧ D.card = 41 ∧ (level 3).card = 56 := by decide +kernel

theorem missing : level 3 \ D = W7.powersetCard 3 \ V6.powersetCard 3 := by decide +kernel

private theorem packed (f : R → Bool) (l : List R) (i : ℕ) :
    (pack f l).testBit i = if h : i < l.length then f l[i] else false := by
  induction l generalizing i with
  | nil => simp [pack]
  | cons x l ih =>
    cases i with
    | zero => rw [pack, Nat.testBit_bit_zero]; simp
    | succ i => rw [pack, Nat.testBit_bit_succ, ih]; simp

private theorem pop_bit (b : Bool) (x k : ℕ) :
    pop (Nat.bit b x) (k+1) = pop x k + (if b then 1 else 0) := by
  induction k with
  | zero => simp only [pop, Nat.testBit_bit_zero]
  | succ k ih =>
    rw [pop, ih, Nat.testBit_bit_succ, pop]
    omega

theorem pop_pack (f : R → Bool) (l : List R) (h : l.Nodup) :
    pop (pack f l) l.length = (l.toFinset.filter (fun q => f q = true)).card := by
  induction l with
  | nil => simp [pack, pop]
  | cons x l ih =>
    obtain ⟨hx, hd⟩ := List.nodup_cons.mp h
    rw [List.length_cons, pack, pop_bit, ih hd, List.toFinset_cons, filter_insert]
    have hnot : x ∉ l.toFinset.filter (fun q => f q = true) := by simp [hx]
    split
    · rw [card_insert_of_notMem hnot]
    · rfl

private theorem advance (H : Family) (t : R) (ht : t ∉ H)
    (h : Legal (insert t H)) :
    plane H 3 &&& mask t = 0 ∧
    plane H 1 ||| mask t = plane (insert t H) 1 ∧
    plane H 2 ||| (plane H 1 &&& mask t) = plane (insert t H) 2 ∧
    plane H 3 ||| (plane H 2 &&& mask t) = plane (insert t H) 3 := by
  have bit (i : ℕ) :
      (plane H 3 &&& mask t).testBit i = (0 : ℕ).testBit i ∧
      (plane H 1 ||| mask t).testBit i = (plane (insert t H) 1).testBit i ∧
      (plane H 2 ||| (plane H 1 &&& mask t)).testBit i = (plane (insert t H) 2).testBit i ∧
      (plane H 3 ||| (plane H 2 &&& mask t)).testBit i = (plane (insert t H) 3).testBit i := by
    simp only [plane, mask, Nat.testBit_and, Nat.testBit_or, packed, Nat.zero_testBit]
    by_cases hi : i < qs.length
    · simp only [dite_eq_left hi]
      have hq : qs[i] ∈ level 4 := by
        rw [← tableQ.2.2]
        exact List.mem_toFinset.mpr (List.getElem_mem hi)
      have hl := h _ hq
      have hnot : t ∉ H.filter (· ⊆ qs[i]) := by simp [ht]
      by_cases he : t ⊆ qs[i]
      · have ha : load (insert t H) qs[i] = load H qs[i] + 1 := by
          simp [load, filter_insert, he, hnot]
        rw [ha] at hl ⊢
        have hx : load H qs[i] ≤ 2 := by omega
        simp only [decide_eq_true he]
        interval_cases load H qs[i] <;> decide
      · simp [load, filter_insert, he]; exact ⟨rfl, rfl⟩
    · simp [hi]
  exact ⟨Nat.eq_of_testBit_eq fun i => (bit i).1, Nat.eq_of_testBit_eq fun i => (bit i).2.1,
    Nat.eq_of_testBit_eq fun i => (bit i).2.2.1, Nat.eq_of_testBit_eq fun i => (bit i).2.2.2⟩

abbrev Check := ℕ → ℕ → ℕ → ℕ → Bool

/-- Before a block, S is the set already considered and b is the cumulative
budget for omissions. Membership in F determines the branch throughout. -/
def Ready (k : Check) (F S : Family) (b : ℕ) :=
  k (plane (S ∩ F) 1) (plane (S ∩ F) 2) (plane (S ∩ F) 3) (b - (S \ F).card) = true

theorem follow {F S U : Family} {l : List R} {b : ℕ} {k : Check}
    (hf : Legal F) (step : Step S l U) (hbudget : (U \ F).card ≤ b)
    (ok : Ready (walk k (l.map mask)) F S b) : Ready k F U b := by
  induction l generalizing S with
  | nil =>
    obtain ⟨_, _, rfl⟩ := step
    simpa [Ready, walk] using ok
  | cons t l ih =>
    obtain ⟨hn, hd, hu⟩ := step
    rw [List.toFinset_cons] at hd hu
    obtain ⟨ht, hd⟩ := disjoint_insert_right.mp hd
    obtain ⟨hn, hl⟩ := List.nodup_cons.mp hn
    have he : insert t S ∪ l.toFinset = U := by rw [← hu]; ext; simp
    refine ih (S := insert t S) ⟨hl, disjoint_insert_left.mpr ⟨by simpa using hn, hd⟩, he⟩ ?_
    unfold Ready at ok ⊢
    rw [List.map_cons, walk, Bool.and_eq_true] at ok
    by_cases h : t ∈ F
    · have hleg : Legal (insert t (S ∩ F)) := fun q hq =>
        (card_le_card (filter_subset_filter _ (insert_subset h inter_subset_right))).trans (hf q hq)
      obtain ⟨hc,h1,h2,h3⟩ := advance (S ∩ F) t (by simp [ht]) hleg
      have hh := ok.2
      rw [hc, h1, h2, h3] at hh
      rw [insert_inter_of_mem h, insert_sdiff_of_mem _ h]
      exact hh
    · have hb : (insert t S \ F).card ≤ b :=
        le_trans (card_le_card (sdiff_subset_sdiff (he ▸ subset_union_left) Subset.rfl)) hbudget
      have hnot : t ∉ S \ F := by simp [ht]
      rw [insert_sdiff_of_notMem _ h, card_insert_of_notMem hnot] at hb
      have hpos : (b - (S \ F).card == 0) = false := by simp; omega
      have hh := ok.1
      rw [hpos, Bool.false_or] at hh
      rw [insert_inter_of_notMem h, insert_sdiff_of_notMem _ h, card_insert_of_notMem hnot,
          ← Nat.sub_sub]
      exact hh

theorem more {F S : Family} {b : ℕ} {k : Check} (n : ℕ)
    (hb : (S \ F).card ≤ b)
    (h : Ready (fun a d c s => k a d c (s+n)) F S b) : Ready k F S (b+n) := by
  unfold Ready at h ⊢
  rwa [show b + n - (S \ F).card = b - (S \ F).card + n by omega]

theorem sublevel {F : Family} (ht : F ⊆ level 3) (X : R) :
    X.powersetCard 3 ∩ F = F.filter (· ⊆ X) := by
  ext t
  simp only [mem_inter, mem_powersetCard, mem_filter]
  exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, (mem_powersetCard.mp (ht h.1)).2⟩, h.1⟩⟩

/-- The only triples outside the penultimate prefix are in W7 but
not V6. This identity gives the budget for both searches. -/
theorem budgetD {F : Family} (ht : F ⊆ level 3) :
    (D \ F).card + F.card + load F V6 = 41 + load F W7 := by
  have h : F \ D = (W7.powersetCard 3 ∩ F) \ (V6.powersetCard 3 ∩ F) := by
    calc
      _ = (level 3 \ D) ∩ F := by ext; simp; grind
      _ = _ := by rw [missing]; ext; simp; tauto
  have sub : V6.powersetCard 3 ∩ F ⊆ W7.powersetCard 3 ∩ F :=
    inter_subset_inter (by decide) Subset.rfl
  have mono := card_le_card sub
  rw [sublevel ht, sublevel ht] at mono
  have hf := card_sdiff_add_card_inter F D
  have hd := card_sdiff_add_card_inter D F
  rw [h, card_sdiff_of_subset sub, sublevel ht, sublevel ht, inter_comm F D] at hf
  rw [lengths.2.2.2.1] at hd
  unfold load at *
  omega

/-- Normal form checked by the search. Only the second seven-point
deletion needs an upper bound, to limit the size of the last block. -/
theorem normal_bound (F : Family) (ht : F ⊆ level 3) (hf : Legal F) (hc : F.card = 36)
    (hp : Disjoint P F) (h5 : 7 ≤ load F V5) (h6 : 14 ≤ load F V6)
    (h7 : 23 ≤ load F V7) (hw : load F W7 ≤ 23) :
    ((level 4).filter fun q => load F q < 3).card ≤ 22 := by
  obtain ⟨a,b,c,_,d⟩ := lengths
  have bounds (X : R) : (X.powersetCard 3 \ F).card + load F X = (X.powersetCard 3).card := by
    have h := card_sdiff_add_card_inter (X.powersetCard 3) F
    rwa [sublevel ht] at h
  have b0 : (V5.powersetCard 3 \ F).card ≤ 3 := by have := bounds V5; omega
  have b1 : (V6.powersetCard 3 \ F).card ≤ 6 := by have := bounds V6; omega
  have b2 : (V7.powersetCard 3 \ F).card ≤ 12 := by have := bounds V7; omega
  have b3 : (D \ F).card ≤ 14 := by have := budgetD ht; omega
  have b4 : (level 3 \ F).card ≤ 20 := by rw [card_sdiff_of_subset ht, hc, d]
  have init : Ready (walk stage1 (ts0.map mask)) F P 3 := by
    rw [Ready, masks0, disjoint_iff_inter_eq_empty.mp hp, sdiff_eq_self_of_disjoint hp,
      show P.card = 2 by decide, show plane ∅ 1 = 0 by decide +kernel,
      show plane ∅ 2 = 0 by decide +kernel, show plane ∅ 3 = 0 by decide +kernel]
    exact census_ok
  have s0 := follow hf step0 b0 init
  have s1 := follow hf step1 b1 (by
    rw [masks1]
    exact more 3 b0 (k := walk stage2 m1) s0)
  have s2 := follow hf step2 b2 (by
    rw [masks2]
    exact more 6 b1 (k := walk stage3 m2) s1)
  have s3 := follow hf step3 b3 (by
    rw [masks3]
    exact more 2 b2 (k := walk stage4 m3) s2)
  have s4 := follow hf step4 b4 (by
    rw [masks4]
    exact more 6 b3 (k := walk last m4) s3)
  rw [Ready, last, decide_eq_true_eq, inter_eq_right.mpr ht, ← tableQ.2.1,
    plane, pop_pack _ _ tableQ.1, tableQ.2.2] at s4
  simp only [decide_eq_true_eq] at s4
  have h := card_filter_add_card_filter_not (s := level 4) (fun q => 3 ≤ load F q)
  simp only [not_le, show (level 4).card = 70 by decide] at h
  linarith only [h, s4]

end AutoMath.K44Simple
