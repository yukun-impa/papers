import AutoMath.ZarankiewiczK44SimpleDense
import Mathlib.Data.Fintype.EquivFin

/-!
# Thirty-five distinct triples on eight points

The pair-degree second moment counts the same coincidences as the
quartet second moment. A putative 29 open positions force at least
one empty quartet. Across an empty quartet the sum of pair degrees
is at least 64. Two such cuts give a second lower bound on the moment.
-/

namespace AutoMath.K44Simple.ThirtyFive

open Finset

def holes (F : Family) := (level 4).filter fun Q => load F Q = 0

def room (F : Family) := ((level 4).filter fun Q => load F Q < 3).card

-- The double count from SimplePair, now for the unmarked family.
def deg (F : Family) (A : R) := (F.filter (A ⊆ ·)).card

private theorem degree_sum (F : Family) (ht : F ⊆ level 3) (hc : F.card = 35) :
    ∑ A ∈ level 2, deg F A = 105 := by
  simp only [deg, card_filter]
  rw [sum_comm]
  have h (t : R) (h : t ∈ F) :
      (∑ A ∈ level 2, if A ⊆ t then 1 else 0) = 3 := by
    rw [← card_filter, show ((level 2).filter (· ⊆ t)) = t.powersetCard 2 by
      ext; simp [level, and_comm]]
    rw [card_powersetCard, (mem_powersetCard.mp (ht h)).2]
    decide
  rw [sum_const_nat h, hc]

/-- Count unordered pairs of distinct triples at a common pair or quartet. -/
private theorem pairs (F L : Family) (p : R → R → Prop) [DecidableRel p] :
    ∑ X ∈ L, ((F.filter (p X)).card.choose 2) =
      ∑ S ∈ F.powersetCard 2, (L.filter fun X => ∀ t ∈ S, p X t).card := by
  have eq (X : R) : (F.filter (p X)).powersetCard 2 =
      (F.powersetCard 2).filter (fun S => ∀ t ∈ S, p X t) := by
    ext S
    simp only [mem_powersetCard, mem_filter, subset_iff]
    exact ⟨fun h => ⟨⟨fun _ ht => (h.1 ht).1, h.2⟩, fun _ ht => (h.1 ht).2⟩,
      fun h => ⟨fun t ht => ⟨h.1.1 ht, h.2 t ht⟩, h.1.2⟩⟩
  simp only [← card_powersetCard, eq]
  simp only [card_filter]
  rw [sum_comm]

private theorem cofaces (S : R) (hs : S.card ≤ 4) :
    ((level 4).filter (S ⊆ ·)).card = (8-S.card).choose (4-S.card) := by
  simpa using card_filter_powersetCard_subset S (univ : R) 4 (subset_univ _) hs

private theorem moment (F : Family) (ht : F ⊆ level 3) :
    ∑ A ∈ level 2, (deg F A).choose 2 = ∑ Q ∈ level 4, (load F Q).choose 2 := by
  unfold deg load
  rw [pairs F _ (fun A t => A ⊆ t), pairs F _ (fun Q t => t ⊆ Q)]
  refine sum_congr rfl fun S hs => ?_
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hs
  obtain ⟨u,v,huv,rfl⟩ := card_eq_two.mp hc
  have hu := (mem_powersetCard.mp (ht (hs (show u ∈ ({u,v} : Family) by simp)))).2
  have hv := (mem_powersetCard.mp (ht (hs (show v ∈ ({u,v} : Family) by simp)))).2
  have hi := card_inter_add_card_union u v
  have hlt : u.card < (u ∪ v).card := card_lt_card ⟨subset_union_left, fun h =>
    huv (eq_of_subset_of_card_le (subset_union_right.trans h) (by omega)).symm⟩
  rw [show ((level 2).filter fun A => ∀ t ∈ ({u,v} : Family), A ⊆ t) =
        (u ∩ v).powersetCard 2 by ext; simp [level, subset_inter_iff, and_comm],
      show ((level 4).filter fun Q => ∀ t ∈ ({u,v} : Family), t ⊆ Q) =
        (level 4).filter (u ∪ v ⊆ ·) by ext; simp [union_subset_iff], card_powersetCard]
  by_cases h : (u ∪ v).card ≤ 4
  · rw [cofaces _ h, show (u ∩ v).card = 2 by omega, show (u ∪ v).card = 4 by omega]
    decide
  · have he : (level 4).filter (u ∪ v ⊆ ·) = ∅ := filter_eq_empty_iff.mpr fun Q hq hsub =>
      h ((card_le_card hsub).trans_eq (mem_powersetCard.mp hq).2)
    rw [he, card_empty, Nat.choose_eq_zero_of_lt (by omega)]

private theorem slope (d : ℕ) : 3*d ≤ d.choose 2 + 6 := by
  induction d with
  | zero => decide
  | succ d ih =>
    by_cases h : d < 3
    · interval_cases d <;> decide
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    change 3 * (d + 1) ≤ d + d.choose 2 + 6
    omega

def energy (F : Family) := ∑ A ∈ level 2, (deg F A).choose 2

theorem histogram {F : Family} (ht : F ⊆ level 3) (hc : F.card = 35) (hf : Legal F) :
    energy F + room F = 175 + (holes F).card ∧
    room F + 2 * (holes F).card ≤ 35 := by
  have total : ∑ Q ∈ level 4, load F Q = 175 := by
    simp only [load, card_filter]
    rw [sum_comm]
    have point (t) (h : t ∈ F) : (∑ Q ∈ level 4, if t ⊆ Q then 1 else 0) = 5 := by
      have he := (mem_powersetCard.mp (ht h)).2
      rw [← card_filter, cofaces _ (by omega), he]
      decide
    rw [sum_const_nat point, hc]
  have point (l : ℕ) (hl : l ≤ 3) :
      l.choose 2 + (if l < 3 then 1 else 0) = l + (if l = 0 then 1 else 0) ∧
      (if l < 3 then 1 else 0) + 2 * (if l = 0 then 1 else 0) + l ≤ 3 := by
    interval_cases l <;> decide
  have a := sum_congr (s₁ := level 4) rfl fun q h => (point _ (hf q h)).1
  have b := sum_le_sum (s := level 4) fun q h => (point _ (hf q h)).2
  simp only [sum_add_distrib, ← mul_sum, total, ← card_filter, sum_const, smul_eq_mul,
    show (level 4).card = 70 by decide] at a b
  unfold energy room holes
  rw [moment F ht]
  refine ⟨a, ?_⟩
  exact Nat.le_of_add_le_add_right (show _ + 175 ≤ 35 + 175 from b)

theorem lower {F : Family} (ht : F ⊆ level 3) (hc : F.card = 35) :
    147 ≤ energy F := by
  have h := sum_le_sum (s := level 2) fun A _ => slope (deg F A)
  rw [← mul_sum, degree_sum F ht hc, sum_add_distrib, sum_const, smul_eq_mul,
      show (level 2).card = 28 by decide] at h
  unfold energy
  omega

theorem range {F : Family} (ht : F ⊆ level 3) (hc : F.card = 35) (hf : Legal F)
    (bad : 29 ≤ room F) :
    1 ≤ (holes F).card ∧ (holes F).card ≤ 3 ∧ energy F ≤ 146 + (holes F).card := by
  have := lower ht hc
  have := histogram ht hc hf
  omega


def mask (m : ℕ) : R := univ.filter fun v => m.testBit v.val
def cases35 : List ℕ := [240,113,51,23,15]
def base (k : ℕ) := if k = 23 ∨ k = 15 then 11 else 10
def cross (A P : R) : ℕ := if P ⊆ A ∨ P ⊆ Aᶜ then 0 else 1

/-- Integer slopes for the supporting lines of choose(d,2).
The 23 case cuts the union of the two empty quartets from its complement. -/
def weight (k : ℕ) (P : R) : ℕ :=
  if k = 23 then 3 + cross (mask 31) P - (if P ⊆ mask 7 then 1 else 0)
  else if k = 15 then 3 + cross (mask 15) P
  else 2 + cross (mask 15) P + cross (mask k) P

def extras (k : ℕ) : Family :=
  if k = 23 then (mask 7).powersetCard 2 |>.biUnion fun P =>
    ((mask 224).powersetCard 1).image fun S => P ∪ S
  else ∅

def special (k : ℕ) : Family :=
  if k = 23 then {mask 25,mask 26,mask 28,mask 224} else ∅

def fee (k : ℕ) (t : R) :=
  ∑ P ∈ level 2, if P ⊆ t then weight k P else 0

def pay (k : ℕ) : ℕ :=
  ∑ P ∈ level 2, (weight k P + 1).choose 2

def charge (k : ℕ) (t : R) :=
  if k = 240 then 0 else if k = 23 then (if t ∈ extras k then 1 else 0) + 2 * (if t ∈ special k then 1 else 0)
  else 2 * (if t ⊆ (mask 15)ᶜ then 1 else 0) +
    (if k = 15 then 0 else 2) * (if t ⊆ (mask k)ᶜ then 1 else 0)

def budget (k : ℕ) : ℕ := if k = 240 then 0 else if k = 23 then 17 else if k = 15 then 6 else 12
def floor35 (k : ℕ) : ℕ :=
  if k = 15 then 147 else if k = 113 then 148 else if k = 23 then 149 else 150

set_option maxHeartbeats 3000000 in
private theorem checked :
    ∀ k ∈ cases35, (mask k).card = 4 ∧
    (∀ P ∈ level 2, 2 ≤ weight k P ∧ weight k P ≤ 4) ∧
    (∀ t ∈ level 3, ¬ t ⊆ mask 15 → ¬ t ⊆ mask k → base k ≤ fee k t + charge k t) ∧
    pay k + budget k + floor35 k ≤ 35 * base k := by decide +kernel

private theorem line (d w : ℕ) (hw : 2 ≤ w ∧ w ≤ 4) :
    w*d + (if w ≤ d ∧ d ≤ w+1 then 0 else 1) ≤ d.choose 2 + (w+1).choose 2 := by
  obtain ⟨hw1,hw2⟩ := hw
  induction d with
  | zero => interval_cases w <;> decide
  | succ d ih =>
    by_cases h : d < 5
    · interval_cases w <;> interval_cases d <;> decide
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.mul_succ]
    rw [show d.choose (Nat.succ 1) = d.choose 2 by rfl]
    split_ifs at * <;> omega

private theorem cost {F : Family} (hf : Legal F) {k : ℕ} (hk : (mask k).card = 4) :
    ∑ t ∈ F, charge k t ≤ budget k := by
  by_cases h0 : k = 240
  · simp [charge, h0, budget]
  by_cases h : k = 23
  · subst k
    simp only [charge, ite_eq_right (show (23 : ℕ) ≠ 240 by decide), ite_true, sum_add_distrib, ← mul_sum, ← card_filter]
    have a := card_le_card (show F.filter (· ∈ extras 23) ⊆ extras 23 from
      fun _ h => (mem_filter.mp h).2)
    have b := card_le_card (show F.filter (· ∈ special 23) ⊆ special 23 from
      fun _ h => (mem_filter.mp h).2)
    exact (Nat.add_le_add a (Nat.mul_le_mul_left 2 b)).trans (by decide +kernel)
  have a := hf (mask 15)ᶜ (by decide)
  have b := hf (mask k)ᶜ (mem_powersetCard.mpr ⟨subset_univ _,
    by rw [card_compl, Fintype.card_fin, hk]⟩)
  simp only [charge, ite_eq_right h0, ite_eq_right h, sum_add_distrib, ← mul_sum, ← card_filter, budget]
  unfold load at a b
  split <;> omega

def regular (k : ℕ) (F : Family) (P : R) : Prop :=
  weight k P ≤ deg F P ∧ deg F P ≤ weight k P + 1

theorem cut {F : Family} (ht : F ⊆ level 3) (hc : F.card = 35) (hf : Legal F)
    {k : ℕ} (hk : k ∈ cases35) (hx : load F (mask 15) = 0) (hy : load F (mask k) = 0) :
    floor35 k ≤ energy F ∧ (energy F ≤ floor35 k → (∑ t ∈ F, charge k t) = budget k ∧
      ∀ P ∈ level 2, regular k F P) := by
  obtain ⟨h4,hw,hm,hb⟩ := checked k hk
  have no (A : R) (h : load F A = 0) (t : R) (ht : t ∈ F) : ¬ t ⊆ A :=
    fun hs => (card_pos.mpr ⟨t, mem_filter.mpr ⟨ht, hs⟩⟩).ne' h
  have a := sum_le_sum (s := F) fun t h => hm t (ht h) (no _ hx t h) (no _ hy t h)
  rw [sum_const, smul_eq_mul, hc, sum_add_distrib] at a
  have eq : ∑ t ∈ F, fee k t = ∑ P ∈ level 2, weight k P * deg F P := by
    unfold fee deg
    rw [sum_comm]
    simp only [card_filter, mul_sum, mul_ite, mul_one, mul_zero]
  rw [eq] at a
  have b := sum_le_sum (s := level 2) fun P h => line (deg F P) _ (hw P h)
  rw [sum_add_distrib, sum_add_distrib] at b
  have c := cost hf h4
  unfold pay at hb
  unfold energy
  constructor
  · omega
  intro he
  refine ⟨by omega, ?_⟩
  intro P hp
  have d := single_le_sum (f := fun Q => if weight k Q ≤ deg F Q ∧ deg F Q ≤ weight k Q + 1
      then 0 else 1) (fun _ _ => Nat.zero_le _) hp
  unfold regular
  by_contra h
  rw [ite_eq_right h] at d
  have b' := (Nat.add_le_add_left d (∑ P ∈ level 2, weight k P * deg F P)).trans b
  omega

variable {X Y : R}

private def bits (X Y : R) (v : Fin 8) := (decide (v ∈ X), decide (v ∈ Y))

private theorem cells (hx : X.card = 4) (hy : Y.card = 4) (b : Bool × Bool) :
    (univ.filter fun v => bits X Y v = b).card =
      if b.1 = b.2 then (X ∩ Y).card else 4 - (X ∩ Y).card := by
  rcases b with ⟨_ | _, _ | _⟩
  · have hu := card_inter_add_card_union X Y
    rw [show (univ.filter fun i => bits X Y i = (false,false)) = (X ∪ Y)ᶜ by
      ext; simp [bits], card_compl, Fintype.card_fin]
    change 8 - (X ∪ Y).card = (X ∩ Y).card
    omega
  · have hd := card_sdiff_add_card_inter Y X
    rw [inter_comm] at hd
    rw [show (univ.filter fun i => bits X Y i = (false,true)) = Y \ X by
      ext; simp [bits, and_comm]]
    change (Y \ X).card = 4 - (X ∩ Y).card
    omega
  · have hd := card_sdiff_add_card_inter X Y
    rw [show (univ.filter fun i => bits X Y i = (true,false)) = X \ Y by
      ext; simp [bits]]
    change (X \ Y).card = 4 - (X ∩ Y).card
    omega
  · rw [show (univ.filter fun i => bits X Y i = (true,true)) = X ∩ Y by ext; simp [bits]]
    rfl

private theorem normalize (hx : X.card = 4) (hy : Y.card = 4) :
    ∃ k ∈ cases35, ∃ p : Equiv.Perm (Fin 8),
      p.finsetCongr X = mask 15 ∧ p.finsetCongr Y = mask k := by
  have small : (X ∩ Y).card < 5 := Nat.lt_succ_of_le ((card_le_card inter_subset_left).trans_eq hx)
  have reps : ∀ i : Fin 5, ∃ k ∈ cases35,
      (mask k).card = 4 ∧ (mask 15 ∩ mask k).card = i.val := by decide +kernel
  obtain ⟨k,hk,hy',hi⟩ := reps ⟨_,small⟩
  let e (b : Bool × Bool) : {i // bits (mask 15) (mask k) i = b} ≃
      {i // bits X Y i = b} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype, cells hx hy,
          cells (show (mask 15).card = 4 by decide) hy', hi])
  let σ := Equiv.ofFiberEquiv e
  have he (i : Fin 8) : bits X Y (σ i) = bits (mask 15) (mask k) i :=
    Equiv.ofFiberEquiv_map e i
  refine ⟨k,hk,σ.symm,?_,?_⟩
  · ext i
    simpa [Equiv.finsetCongr_apply, mem_map_equiv, bits] using congrArg Prod.fst (he i)
  · ext i
    simpa [Equiv.finsetCongr_apply, mem_map_equiv, bits] using congrArg Prod.snd (he i)


theorem normalized {F : Family} (ht : F ⊆ level 3) (hc : F.card = 35) (hf : Legal F)
    (hx : X ∈ holes F) (hy : Y ∈ holes F) :
    ∃ k ∈ cases35, ∃ G : Family, G ⊆ level 3 ∧ G.card = 35 ∧ Legal G ∧
    load G (mask 15) = 0 ∧ load G (mask k) = 0 ∧
    (k = 15 ↔ X = Y) ∧ energy G = energy F ∧
    (X ∩ Y).card = (mask 15 ∩ mask k).card ∧ (holes F).card ≤ (holes G).card := by
  obtain ⟨hx,ex⟩ := mem_filter.mp hx
  obtain ⟨hy,ey⟩ := mem_filter.mp hy
  obtain ⟨k,hk,p,h1,h2⟩ := normalize (mem_powersetCard.mp hx).2 (mem_powersetCard.mp hy).2
  let e := p.finsetCongr
  let G := F.map e.toEmbedding
  have ce (t : R) : (e t).card = t.card := card_map _
  have hg (Q : R) : load G (e Q) = load F Q := by
    unfold load G
    rw [filter_map, card_map]
    congr 1
    exact filter_congr fun _ _ => map_subset_map
  refine ⟨k,hk,G,?_, (card_map _).trans hc, ?_, h1 ▸ (hg X).trans ex,
    h2 ▸ (hg Y).trans ey, ?_, ?_, ?_, ?_⟩
  · intro t h
    obtain ⟨u,hu,rfl⟩ := mem_map.mp h
    exact mem_powersetCard.mpr ⟨subset_univ _, (ce u).trans (mem_powersetCard.mp (ht hu)).2⟩
  · intro Q h
    obtain ⟨T,rfl⟩ := e.surjective Q
    rw [hg]
    exact hf T (mem_powersetCard.mpr ⟨subset_univ _, (ce T).symm.trans (mem_powersetCard.mp h).2⟩)
  · constructor
    · intro h
      subst k
      exact p.finsetCongr.injective (h1.trans h2.symm)
    · intro h
      subst Y
      exact (show ∀ i ∈ cases35, mask 15 = mask i → i = 15 by decide +kernel) k hk
        (h1.symm.trans h2)
  · unfold energy
    symm
    refine sum_bij' (fun t _ => e t) (fun t _ => e.symm t) ?_ ?_ ?_ ?_ ?_
    · exact fun t h => mem_powersetCard.mpr ⟨subset_univ _, (ce t).trans (mem_powersetCard.mp h).2⟩
    · intro t h
      apply mem_powersetCard.mpr
      refine ⟨subset_univ _, ?_⟩
      rw [← ce, Equiv.apply_symm_apply]
      exact (mem_powersetCard.mp h).2
    · exact fun t _ => e.symm_apply_apply t
    · exact fun t _ => e.apply_symm_apply t
    intro t _
    unfold deg G
    rw [filter_map, card_map]
    congr 2
    exact filter_congr fun _ _ => map_subset_map.symm
  · rw [← h1, ← h2, Equiv.finsetCongr_apply, Equiv.finsetCongr_apply, ← map_inter, card_map]
  · refine card_le_card_of_injOn e ?_ e.injective.injOn
    intro t h
    obtain ⟨h,h0⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨subset_univ _, (ce t).trans (mem_powersetCard.mp h).2⟩, (hg t).trans h0⟩

/-- Two different empty quartets force at least one unit of excess. -/
theorem two_holes {F : Family} (ht : F ⊆ level 3) (hc : F.card = 35) (hf : Legal F)
    (h : 2 ≤ (holes F).card) : 148 ≤ energy F := by
  obtain ⟨S,hs,hs'⟩ := exists_subset_card_eq h
  obtain ⟨x,y,hne,rfl⟩ := card_eq_two.mp hs'
  obtain ⟨k,hk,G,gt,gc,gf,gx,gy,e,he,_,_⟩ := normalized ht hc hf
    (hs (show x ∈ ({x,y} : Family) by simp)) (hs (show y ∈ ({x,y} : Family) by simp))
  have a := (cut gt gc gf hk gx gy).1
  rw [he] at a
  exact (show ∀ i ∈ cases35, i ≠ 15 → 148 ≤ floor35 i by decide +kernel)
    k hk (mt e.mp hne) |>.trans a

theorem upper29 (F : Family) (ht : F ⊆ level 3) (hf : Legal F) (hc : F.card = 35) :
    room F ≤ 29 := by
  have a := lower ht hc
  have b := histogram ht hc hf
  by_contra! h
  have := two_holes ht hc hf (by omega)
  omega


/-- If the total moment is 147 the unweighted slope-three estimate
also has to be tight everywhere. -/
private theorem tight {F : Family} (ht : F ⊆ level 3) (hc : F.card = 35)
    (he : energy F ≤ 147) (P : R) (hp : P ∈ level 2) : deg F P ≤ 4 := by
  let f (Q : R) := if 3 ≤ deg F Q ∧ deg F Q ≤ 3 + 1 then 0 else 1
  have h := sum_le_sum (s := level 2) fun Q _ => line (deg F Q) 3 (by decide)
  rw [sum_add_distrib, ← mul_sum, degree_sum F ht hc, sum_add_distrib, sum_const, smul_eq_mul,
      show (level 2).card = 28 by decide, show (3+1 : ℕ).choose 2 = 6 by decide] at h
  have a : f P ≤ ∑ Q ∈ level 2, f Q := single_le_sum (fun _ _ => Nat.zero_le _) hp
  have b := (Nat.add_le_add_left a (3*105)).trans h
  unfold energy at he
  unfold f at b
  split at b <;> omega

/-- Three quartets on eight points cannot meet pairwise in one point. -/
private theorem pick {S : Family} (hs : S ⊆ level 4) (h : 3 ≤ S.card) :
    ∃ X ∈ S, ∃ Y ∈ S, X ≠ Y ∧ (X ∩ Y).card ≠ 1 := by
  by_contra! no
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq h
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp hc
  have xh := ht (show x ∈ ({x,y,z} : Family) by simp)
  have yh := ht (show y ∈ ({x,y,z} : Family) by simp)
  have zh := ht (show z ∈ ({x,y,z} : Family) by simp)
  have a := no x xh y yh hxy
  have b := no x xh z zh hxz
  have c := no y yh z zh hyz
  have d := card_inter_add_card_union x y
  have e := card_inter_add_card_union (x ∪ y) z
  have g : ((x ∪ y) ∩ z).card ≤ 2 := by
    rw [union_inter_distrib_right]
    exact (card_union_le _ _).trans (by omega)
  have r : (x ∪ y ∪ z).card ≤ 8 := by simpa using card_le_univ (x ∪ y ∪ z)
  have ux := (mem_powersetCard.mp (hs xh)).2
  have uy := (mem_powersetCard.mp (hs yh)).2
  have uz := (mem_powersetCard.mp (hs zh)).2
  omega

def allowed (k : ℕ) := (level 3).filter fun t => ¬ t ⊆ mask 15 ∧ ¬ t ⊆ mask k
def forced (k : ℕ) :=
  (allowed k).filter fun t => k ≠ 15 ∧ 0 < charge k t

private theorem force {F : Family} {k : ℕ} (hk : k ∈ [15,113,23])
    (ht : F ⊆ level 3) (hx : load F (mask 15) = 0) (hy : load F (mask k) = 0)
    (hc : ∑ t ∈ F, charge k t = budget k) : forced k ⊆ F := by
  intro t h
  obtain ⟨ha,hn,ht'⟩ := mem_filter.mp h
  have totals : ∀ i ∈ [15,113,23], i ≠ 15 → ∑ u ∈ allowed i, charge i u = budget i := by
    decide +kernel
  have sub : F ⊆ allowed k := by
    intro u hu
    have no (A : R) (h : load F A = 0) : ¬ u ⊆ A :=
      fun hs => (card_pos.mpr ⟨u,mem_filter.mpr ⟨hu,hs⟩⟩).ne' h
    exact mem_filter.mpr ⟨ht hu, no _ hx, no _ hy⟩
  by_contra hno
  have a := single_le_sum (f := charge k) (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨ha,hno⟩)
  have b := sum_sdiff sub (f := charge k)
  rw [hc, totals k hk hn] at b
  omega

/-- The only remaining normalized searches, including all labelled
links. In the last one it suffices to rule out a third empty quartet. -/
def Residual (k : ℕ) (G : Family) : Prop :=
  G ⊆ level 3 ∧ G.card = 35 ∧ Legal G ∧ load G (mask 15) = 0 ∧ load G (mask k) = 0 ∧
  forced k ⊆ G ∧ (∀ P ∈ level 2, regular k G P) ∧
  (k = 15 → ∀ P ∈ level 2, deg G P ≤ 4) ∧ (k = 23 → 3 ≤ (holes G).card)

theorem reduce29 (F : Family) (ht : F ⊆ level 3) (hf : Legal F) (hc : F.card = 35)
    (bad : 29 ≤ room F) : ∃ k ∈ [15,113,23], ∃ G, Residual k G := by
  obtain ⟨lo,hi,he⟩ := range ht hc hf bad
  have choice : ∃ X ∈ holes F, ∃ Y ∈ holes F,
      (2 ≤ (holes F).card → X ≠ Y) ∧ (3 ≤ (holes F).card → (X ∩ Y).card ≠ 1) := by
    by_cases h3 : 3 ≤ (holes F).card
    · obtain ⟨x,hx,y,hy,ne,hn⟩ := pick (filter_subset _ _) h3
      exact ⟨x,hx,y,hy,fun _ => ne,fun _ => hn⟩
    by_cases h2 : 2 ≤ (holes F).card
    · obtain ⟨T,hs,hc'⟩ := exists_subset_card_eq h2
      obtain ⟨x,y,hne,rfl⟩ := card_eq_two.mp hc'
      exact ⟨x,hs (by simp),y,hs (by simp),fun _ => hne,fun h => (h3 h).elim⟩
    obtain ⟨x,hx⟩ := card_pos.mp lo
    exact ⟨x,hx,x,hx,fun h => (h2 h).elim,fun h => (h3 h).elim⟩
  obtain ⟨x,hx,y,hy,ne,hn⟩ := choice
  obtain ⟨k,hk,G,gt,gc,gf,gx,gy,e,eq,inter,n⟩ := normalized ht hc hf hx hy
  have a := cut gt gc gf hk gx gy
  have b := a.1
  have n1 : k = 15 → (holes F).card ≤ 1 :=
    fun h => Nat.le_of_not_gt fun t => ne t (e.mp h)
  have n2 : k = 113 → (holes F).card ≤ 2 := by
    intro h
    subst k
    exact Nat.le_of_not_gt fun t => hn t (inter.trans (by decide))
  have key : k ∈ [15,113,23] ∧ energy G ≤ floor35 k ∧
      (k = 15 → energy G ≤ 147) ∧ (k = 23 → 3 ≤ (holes G).card) := by
    simp only [cases35, List.mem_cons, List.not_mem_nil, or_false] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false, floor35] at b ⊢
    split_ifs at * <;> omega
  obtain ⟨hk',hb,h15,h23⟩ := key
  obtain ⟨ch,rg⟩ := a.2 hb
  exact ⟨k,hk',G,gt,gc,gf,gx,gy,force hk' gt gx gy ch,rg,fun h => tight gt gc (h15 h),h23⟩

end AutoMath.K44Simple.ThirtyFive
