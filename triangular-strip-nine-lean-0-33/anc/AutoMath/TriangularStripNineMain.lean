import AutoMath.TriangularStripNineRight
import AutoMath.TriangularStripPlane
import AutoMath.TriangularWidthTenMain

/-!
# A Lean lower bound `H₀ ≥ 0.33` via the width-9 (`d = 8`) row transfer

`main` : for every `N ≥ 10¹¹` there is a duplicate-free list `L` of `N × N` patterns,
each extending to an independent dominating set of the triangular lattice
(`TriangularWidthTen.Extends`), with `2 ^ (3300 N²) ≤ L.length ^ 10000`.
Hence `H₀ ≥ 0.33` bits per site.

Assembly (no new combinatorics):

1. `patch_count_gen`: with `n` rows, `m = 2^r` strips of width 9 (`d = 8`), the reviewed
   lemmas T1 (`t1`, `8708^n ≤ 39323·xᵀA₀x`), T2 (`norm_bound`, `100^n·xᵀx ≤ 2·483^n`),
   T3 (`xw_le_pow`), Blakley–Roy (`blakley_roy_chainWeight_concrete`) and
   `chain_mass_le_patch` give, whenever `139587^n·2^52823 ≤ 870800^n`,
   `2^(52806·(m-1)) ≤ 2^16·P`, `P` = number of distinct patch maximal independent sets
   (columns `0..8m`, rows `< n`). `patch_count`: `n = 20000` (`base_ratio`, `decide +kernel`).
2. `patOf_inj`/`fOf_spec`: `A·B` patches, copy `(a, j - qa a)` for `a < A`, `j < B`
   (the offset `qa a = ⌊R a/(n+1)⌋` undoes the shear of `TriangularStripPlane`), are placed by
   `TriangularStripPlane.plane_mis`; each copy lies inside the `N × N` window, so the
   restriction determines the tuple.  No margin is dropped: patch MIS are placed whole.
3. `key_ineq`: with `r = 16` (`m = 65536`, column period `524290`, row period `20001`),
   `3300 N² ≤ 10000·3460641194·A·B` for `N ≥ 10¹¹`.

Init-only. See research/notes/4c540691d045.md.
-/

namespace AutoMath.TriangularStripNineMain

open AutoMath.TriangularWeightedCompletion
open AutoMath.TriangularCompletionFibre
open AutoMath.TriangularStripChain
open AutoMath.TriangularStripTransfer
open AutoMath.TriangularStripShift
open AutoMath.TriangularStripSymmetry
open AutoMath.TriangularStripPatch
open AutoMath.TriangularStripNine

/-! ## Part 1: the patch count -/

/-- Strip height. -/
def nn : Nat := 20000

/-- Base inequality: `(8708·100)^20000 ≥ (483·289)^20000 · 2^52823`. -/
theorem base_ratio : 139587 ^ nn * 2 ^ 52823 ≤ 870800 ^ nn := by
  unfold nn; decide +kernel

theorem patch_count_gen (n r : Nat) (hn : 1 ≤ n) (hbase : 139587 ^ n * 2 ^ 52823 ≤ 870800 ^ n) :
    ∃ Cs : List (Cell → Prop), Cs.Nodup ∧
    (∀ C, C ∈ Cs → PatchMIS 8 n (2 ^ r) C) ∧
    2 ^ (52806 * (2 ^ r - 1)) ≤ 2 ^ 16 * Cs.length := by
  generalize hmdef : 2 ^ r = m
  have hm : 1 ≤ m := hmdef ▸ Nat.one_le_two_pow
  obtain ⟨s, hs⟩ : ∃ s, m = s + 1 := ⟨m - 1, by omega⟩
  have hk : m - 1 = s := by omega
  have hnd : (allChains (n := n) (stripLists 8 n) m).Nodup := by
    show (allChains (n := n) (stripLists 8 n) m).Nodup
    rw [hs]; exact allChains_nodup (mem_stripLists 8 n) (stripLists_nodup 8 n) s
  have hval : ∀ c, c ∈ allChains (n := n) (stripLists 8 n) m → ChainValid 8 n m c := by
    intro c hc; rw [hs] at hc ⊢; exact (mem_allChains (mem_stripLists 8 n) s c).mp hc
  obtain ⟨Cs, hCnd, hCmis, hW⟩ := chain_mass_le_patch (d := 8) (n := n) (m := m) (by decide) hm
    _ hnd hval
  refine ⟨Cs, hCnd, hCmis, ?_⟩
  -- names
  let X := dotVec (pats n) xw (matVec (pats n) (Aof (stripLists 8 n) 8 n 0) xw)
  let Y := dotVec (pats n) xw xw
  let W := sumOver (chainWeight 8 n m) (allChains (n := n) (stripLists 8 n) m)
  let P := Cs.length
  have h1 : 8708 ^ n ≤ 39323 * X := t1 n hn
  have h2 : X ^ m ≤ Y ^ (m - 1) * (2 ^ n * 2 ^ n * W) := by
    have := blakley_roy_chainWeight_concrete (d := 8) (n := n) (r := r) (by decide)
      (fun σ hσ => xw_le_pow n σ hσ)
    rw [hmdef] at this; exact this
  have h3 : 100 ^ n * Y ≤ 2 * 483 ^ n := norm_bound n
  have h4 : W ≤ 17 ^ (2 * n) * 289 ^ ((m - 1) * n) * 4 ^ n * P := hW
  rw [hk] at h2 h4
  rw [hs] at h2
  -- step A: 8708^(n(s+1)) ≤ 39323^(s+1) * X^(s+1)
  have hA : (8708 ^ n) ^ (s + 1) ≤ 39323 ^ (s + 1) * X ^ (s + 1) := by
    rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left h1 _
  -- step B: (100^n)^s * Y^s ≤ 2^s * (483^n)^s
  have hB : (100 ^ n) ^ s * Y ^ s ≤ 2 ^ s * (483 ^ n) ^ s := by
    rw [← Nat.mul_pow, ← Nat.mul_pow]; exact Nat.pow_le_pow_left h3 _
  -- combine
  have hC : (8708 ^ n) ^ (s + 1) * (100 ^ n) ^ s ≤
      39323 ^ (s + 1) * (2 ^ s * (483 ^ n) ^ s) * (2 ^ n * 2 ^ n) *
        (17 ^ (2 * n) * 289 ^ (s * n) * 4 ^ n * P) := by
    have e1 := Nat.mul_le_mul_right ((100 ^ n) ^ s) hA
    have e2 : X ^ (s + 1) * (100 ^ n) ^ s ≤ (2 ^ s * (483 ^ n) ^ s) * (2 ^ n * 2 ^ n * W) := by
      have := Nat.mul_le_mul_right ((100 ^ n) ^ s) h2
      refine Nat.le_trans this ?_
      have e : Y ^ s * (2 ^ n * 2 ^ n * W) * (100 ^ n) ^ s =
          ((100 ^ n) ^ s * Y ^ s) * (2 ^ n * 2 ^ n * W) := by ac_rfl
      rw [e]; exact Nat.mul_le_mul_right _ hB
    have e3 : X ^ (s + 1) * (100 ^ n) ^ s ≤ (2 ^ s * (483 ^ n) ^ s) * (2 ^ n * 2 ^ n) *
        (17 ^ (2 * n) * 289 ^ (s * n) * 4 ^ n * P) := by
      refine Nat.le_trans e2 ?_
      rw [Nat.mul_assoc (2 ^ s * (483 ^ n) ^ s)]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h4)
    refine Nat.le_trans e1 ?_
    have := Nat.mul_le_mul_left (39323 ^ (s + 1)) e3
    refine Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans this (Nat.le_of_eq (by ac_rfl)))
  -- regroup powers
  have L1 : (8708 ^ n) ^ (s + 1) * (100 ^ n) ^ s = 8708 ^ n * (870800 ^ n) ^ s := by
    rw [Nat.pow_succ, show (870800 : Nat) = 8708 * 100 by decide, Nat.mul_pow, Nat.mul_pow]; ac_rfl
  have R1 : 39323 ^ (s + 1) * (2 ^ s * (483 ^ n) ^ s) * (2 ^ n * 2 ^ n) *
        (17 ^ (2 * n) * 289 ^ (s * n) * 4 ^ n * P) =
      (139587 ^ n) ^ s * ((39323 ^ (s + 1) * 2 ^ s) * ((16 * 289) ^ n * P)) := by
    have a1 : 17 ^ (2 * n) = 289 ^ n := by rw [Nat.pow_mul]
    have a2 : 289 ^ (s * n) = (289 ^ n) ^ s := by rw [Nat.mul_comm, Nat.pow_mul]
    have a3 : (139587 : Nat) = 483 * 289 := by decide
    have a4 : (2 : Nat) ^ n * 2 ^ n * 4 ^ n * 289 ^ n = (16 * 289) ^ n := by
      rw [← Nat.mul_pow, ← Nat.mul_pow, ← Nat.mul_pow]
    rw [a1, a2, a3, Nat.mul_pow, Nat.mul_pow, ← a4]; ac_rfl
  rw [L1, R1] at hC
  -- use the base ratio
  have hb : (139587 ^ n) ^ s * 2 ^ (52823 * s) ≤ (870800 ^ n) ^ s := by
    rw [Nat.pow_mul, ← Nat.mul_pow]; exact Nat.pow_le_pow_left hbase s
  have hD : (139587 ^ n) ^ s * (8708 ^ n * 2 ^ (52823 * s)) ≤
      (139587 ^ n) ^ s * ((39323 ^ (s + 1) * 2 ^ s) * ((16 * 289) ^ n * P)) := by
    refine Nat.le_trans ?_ hC
    have := Nat.mul_le_mul_left (8708 ^ n) hb
    have e : (139587 ^ n) ^ s * (8708 ^ n * 2 ^ (52823 * s)) =
        8708 ^ n * ((139587 ^ n) ^ s * 2 ^ (52823 * s)) := by ac_rfl
    rw [e]; exact this
  have hE := Nat.le_of_mul_le_mul_left hD (Nat.pow_pos (Nat.pow_pos (by decide : 0 < 139587)))
  -- small constants
  have c1 : 39323 ^ (s + 1) * 2 ^ s ≤ 2 ^ (17 * s) * 2 ^ 16 := by
    have : 39323 ^ (s + 1) ≤ (2 ^ 16) ^ (s + 1) := Nat.pow_le_pow_left (by decide) _
    have e : 2 ^ (17 * s) * 2 ^ 16 = (2 ^ 16) ^ (s + 1) * 2 ^ s := by
      rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    rw [e]; exact Nat.mul_le_mul_right _ this
  have c2 : (16 * 289) ^ n ≤ 8708 ^ n := Nat.pow_le_pow_left (by decide) _
  have hF : 8708 ^ n * 2 ^ (52823 * s) ≤ 8708 ^ n * (2 ^ (17 * s) * (2 ^ 16 * P)) := by
    refine Nat.le_trans hE ?_
    have := Nat.mul_le_mul c1 (Nat.mul_le_mul_right P c2)
    refine Nat.le_trans this (Nat.le_of_eq ?_); ac_rfl
  have hG := Nat.le_of_mul_le_mul_left hF (Nat.pow_pos (by decide : 0 < 8708))
  have e : 2 ^ (52823 * s) = 2 ^ (17 * s) * 2 ^ (52806 * s) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [e] at hG
  rw [hk]
  exact Nat.le_of_mul_le_mul_left hG (Nat.pow_pos (by decide : 0 < 2))

theorem patch_count (r : Nat) : ∃ Cs : List (Cell → Prop), Cs.Nodup ∧
    (∀ C, C ∈ Cs → PatchMIS 8 nn (2 ^ r) C) ∧
    2 ^ (52806 * (2 ^ r - 1)) ≤ 2 ^ 16 * Cs.length :=
  patch_count_gen nn r (by unfold nn; decide) base_ratio

/-! ## Part 2: generic tuples -/

def tuplesG {α : Type} (l : List α) : Nat → List (List α)
  | 0 => [[]]
  | k + 1 => l.flatMap (fun a => (tuplesG l k).map (a :: ·))

theorem tuplesG_length {α : Type} (l : List α) : ∀ k, (tuplesG l k).length = l.length ^ k
  | 0 => rfl
  | k + 1 => by
    rw [tuplesG, TriangularWidthTen.length_flatMap_const _ (l.length ^ k)
      (fun a => by simp [tuplesG_length l k]), Nat.pow_succ, Nat.mul_comm]

theorem tuplesG_mem {α : Type} (l : List α) : ∀ k T, T ∈ tuplesG l k → T.length = k ∧ ∀ x ∈ T, x ∈ l
  | 0, T, h => by simp [tuplesG] at h; subst h; simp
  | k + 1, T, h => by
    simp only [tuplesG, List.mem_flatMap, List.mem_map] at h
    obtain ⟨a, ha, T', hT', rfl⟩ := h
    have ih := tuplesG_mem l k T' hT'
    refine ⟨by simp [ih.1], ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact ih.2 x hx

theorem tuplesG_nodup {α : Type} (l : List α) (hl : l.Nodup) : ∀ k, (tuplesG l k).Nodup
  | 0 => by simp [tuplesG]
  | k + 1 => by
    unfold List.Nodup
    rw [tuplesG, List.pairwise_flatMap]
    refine ⟨fun a _ => ?_, ?_⟩
    · rw [List.pairwise_map]
      exact (tuplesG_nodup l hl k).imp (fun h e => h (List.cons.inj e).2)
    · refine List.Pairwise.imp ?_ hl
      intro a b hab x hx y hy e
      simp only [List.mem_map] at hx hy
      obtain ⟨_, _, rfl⟩ := hx
      obtain ⟨_, _, rfl⟩ := hy
      exact hab (List.cons.inj e).1

theorem getD_mem_or {α : Type} : ∀ (l : List α) (i : Nat) (x : α), l.getD i x ∈ l ∨ l.getD i x = x
  | [], _, _ => Or.inr rfl
  | a :: l, 0, _ => Or.inl (List.mem_cons_self ..)
  | a :: l, i + 1, x => by
    rw [List.getD_cons_succ]
    rcases getD_mem_or l i x with h | h
    · exact Or.inl (List.mem_cons_of_mem _ h)
    · exact Or.inr h

/-! ## Part 3: placing copies in an `N × N` window -/

section Window

variable (d n m A B : Nat)

/-- Row offset of copy column `a`, chosen to undo the shear `y = k + ⌊x/2⌋`. -/
def qa (a : Nat) : Nat := (TriangularStripPlane.halfPeriod d m * a) / (n + 1)

open Classical in
/-- The family of patch sets indexed by `ℤ²`: copies `(a, j - qa a)` with `a < A`, `j < B`
carry the entries of `T` (index `a * B + j`), all other copies carry `dflt`. -/
noncomputable def Fof (dflt : Cell → Prop) (T : List (Cell → Prop)) (a b : Int) : Cell → Prop :=
  if 0 ≤ a ∧ a < A ∧ 0 ≤ b + (qa d n m a.toNat : Int) ∧ b + (qa d n m a.toNat : Int) < B then
    T.getD (a.toNat * B + (b + (qa d n m a.toNat : Int)).toNat) dflt
  else dflt

open Classical in
noncomputable def fOf (dflt : Cell → Prop) (T : List (Cell → Prop)) : Int → Int → Prop :=
  if h : ∀ a b, PatchMIS d n m (Fof d n m A B dflt T a b) then
    Classical.choose (TriangularStripPlane.plane_mis h)
  else fun _ _ => False

end Window

noncomputable def patOf (f : Int → Int → Prop) (N : Nat) : List (List Bool) :=
  (List.range N).map (fun (i : Nat) => (List.range N).map (fun (j : Nat) =>
    @decide (f i j) (Classical.propDecidable _)))

theorem patOf_entry (f : Int → Int → Prop) (N : Nat) {i j : Nat} (hi : i < N) (hj : j < N) :
    ((patOf f N).getD i []).getD j false = @decide (f i j) (Classical.propDecidable _) := by
  simp [patOf, List.getD_eq_getElem?_getD, hi, hj]

theorem patOf_extends {f : Int → Int → Prop} (hf : TriangularWidthTen.IsMIS f) (N : Nat) :
    TriangularWidthTen.Extends N (patOf f N) := by
  refine ⟨by simp [patOf], ?_, f, hf, ?_⟩
  · intro row hr
    simp only [patOf, List.mem_map] at hr
    obtain ⟨_, _, rfl⟩ := hr
    simp
  · intro i j hi hj
    rw [patOf_entry f N hi hj, @decide_eq_true_iff _ (Classical.propDecidable _)]

section Facts

variable {d n m A B : Nat}

theorem Fof_mis {dflt : Cell → Prop} {T : List (Cell → Prop)} (hd : PatchMIS d n m dflt)
    (hT : ∀ C ∈ T, PatchMIS d n m C) (a b : Int) : PatchMIS d n m (Fof d n m A B dflt T a b) := by
  unfold Fof
  split
  · rcases getD_mem_or T (a.toNat * B + (b + (qa d n m a.toNat : Int)).toNat) dflt with h | h
    · exact hT _ h
    · rw [h]; exact hd
  · exact hd

theorem fOf_spec {dflt : Cell → Prop} {T : List (Cell → Prop)} (hd : PatchMIS d n m dflt)
    (hT : ∀ C ∈ T, PatchMIS d n m C) :
    TriangularWidthTen.IsMIS (fOf d n m A B dflt T) ∧
      ∀ a b (p : Cell), inPatch d n m p →
        (fOf d n m A B dflt T (TriangularStripPlane.globX d m a p.1)
            (TriangularStripPlane.globK n b p.2 + TriangularStripPlane.globX d m a p.1 / 2) ↔
          Fof d n m A B dflt T a b p) := by
  have h : ∀ a b, PatchMIS d n m (Fof d n m A B dflt T a b) := Fof_mis hd hT
  unfold fOf
  rw [dif_pos h]
  exact Classical.choose_spec (TriangularStripPlane.plane_mis h)

theorem Fof_at {dflt : Cell → Prop} {T : List (Cell → Prop)} {i : Nat} (hi : i < A * B) :
    Fof d n m A B dflt T ((i / B : Nat) : Int) (((i % B : Nat) : Int) - (qa d n m (i / B) : Int)) =
      T.getD i dflt := by
  have hB : 0 < B := by
    rcases Nat.eq_zero_or_pos B with h | h
    · rw [h, Nat.mul_zero] at hi; omega
    · exact h
  have ha : i / B < A := (Nat.div_lt_iff_lt_mul hB).mpr hi
  have hj : i % B < B := Nat.mod_lt _ hB
  have e : (((i % B : Nat) : Int) - (qa d n m (i / B) : Int)) + (qa d n m (i / B) : Int) =
      ((i % B : Nat) : Int) := by omega
  unfold Fof
  rw [Int.toNat_natCast, e, Int.toNat_natCast, if_pos ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr ha, Int.natCast_nonneg _, Int.ofNat_lt.mpr hj⟩,
    Nat.mul_comm, Nat.div_add_mod]

/-- Global coordinates of local cell `(u, k)` of copy `(a, j - qa a)`. -/
theorem coords (a j u k : Nat) :
    TriangularStripPlane.globX d m (a : Int) u =
        ((2 * TriangularStripPlane.halfPeriod d m * a + u : Nat) : Int) ∧
    TriangularStripPlane.globK n ((j : Int) - (qa d n m a : Int)) k +
        TriangularStripPlane.globX d m (a : Int) u / 2 =
      (((n + 1) * j + (TriangularStripPlane.halfPeriod d m * a) % (n + 1) + k + u / 2 : Nat) : Int) := by
  have hdm := Nat.div_add_mod (TriangularStripPlane.halfPeriod d m * a) (n + 1)
  unfold TriangularStripPlane.globX TriangularStripPlane.globK qa
  generalize TriangularStripPlane.halfPeriod d m = R at hdm ⊢
  generalize hq : R * a / (n + 1) = q at hdm ⊢
  generalize hr : R * a % (n + 1) = ρ at hdm ⊢
  have c1 : ((R : Int) * (a : Int)) = ((R * a : Nat) : Int) := by simp
  have c2 : ((n : Int) + 1) * ((j : Int) - (q : Int)) = (((n + 1) * j : Nat) : Int) - (((n + 1) * q : Nat) : Int) := by
    rw [Int.mul_sub]; simp
  have c3 : ((2 * R * a + u : Nat) : Int) = 2 * ((R * a : Nat) : Int) + u := by
    simp [Nat.mul_assoc]
  rw [c1, c2, c3]
  constructor
  · rfl
  · generalize R * a = t at hdm ⊢
    generalize (n + 1) * j = J
    generalize (n + 1) * q = Q at hdm ⊢
    omega

theorem coords_lt {N a j u k : Nat} (ha : a < A) (hj : j < B) (hu : u ≤ m * d) (hk : k < n)
    (hA : 2 * TriangularStripPlane.halfPeriod d m * A ≤ N + 1)
    (hB : (n + 1) * B + n + m * d / 2 ≤ N) :
    2 * TriangularStripPlane.halfPeriod d m * a + u < N ∧
      (n + 1) * j + (TriangularStripPlane.halfPeriod d m * a) % (n + 1) + k + u / 2 < N := by
  have hP := TriangularStripPlane.period_ge d m
  have hρ := Nat.mod_lt (TriangularStripPlane.halfPeriod d m * a) (Nat.succ_pos n)
  have h1 : 2 * TriangularStripPlane.halfPeriod d m * (a + 1) ≤ 2 * TriangularStripPlane.halfPeriod d m * A :=
    Nat.mul_le_mul_left _ ha
  have h2 : (n + 1) * (j + 1) ≤ (n + 1) * B := Nat.mul_le_mul_left _ hj
  rw [Nat.mul_succ] at h1 h2
  generalize TriangularStripPlane.halfPeriod d m * a % (n + 1) = ρ at hρ ⊢
  generalize m * d = L at hu hB hP ⊢
  generalize 2 * TriangularStripPlane.halfPeriod d m * a = X at h1 ⊢
  generalize 2 * TriangularStripPlane.halfPeriod d m * A = Y at h1 hA
  generalize (n + 1) * j = J at h2 ⊢
  generalize (n + 1) * B = Z at h2 hB
  have : 2 * TriangularStripPlane.halfPeriod d m = 2 * TriangularStripPlane.halfPeriod d m := rfl
  omega

/-- **Injectivity.** Distinct tuples give distinct `N × N` patterns. -/
theorem patOf_inj {N : Nat} {dflt : Cell → Prop} {T T' : List (Cell → Prop)}
    (hd : PatchMIS d n m dflt) (hT : ∀ C ∈ T, PatchMIS d n m C) (hT' : ∀ C ∈ T', PatchMIS d n m C)
    (hl : T.length = A * B) (hl' : T'.length = A * B)
    (hA : 2 * TriangularStripPlane.halfPeriod d m * A ≤ N + 1)
    (hB : (n + 1) * B + n + m * d / 2 ≤ N)
    (e : patOf (fOf d n m A B dflt T) N = patOf (fOf d n m A B dflt T') N) : T = T' := by
  apply TriangularWidthTen.ext_getD dflt (by rw [hl, hl'])
  intro i hi
  rw [hl] at hi
  have hB0 : 0 < B := by
    rcases Nat.eq_zero_or_pos B with h | h
    · rw [h, Nat.mul_zero] at hi; omega
    · exact h
  have ha : i / B < A := (Nat.div_lt_iff_lt_mul hB0).mpr hi
  have hj : i % B < B := Nat.mod_lt _ hB0
  rw [← Fof_at (d := d) (n := n) (m := m) (A := A) hi, ← Fof_at (d := d) (n := n) (m := m) (A := A) (T := T') hi]
  funext p
  apply propext
  by_cases hp : inPatch d n m p
  · have s1 := (fOf_spec (A := A) (B := B) hd hT).2 ((i / B : Nat) : Int)
      (((i % B : Nat) : Int) - (qa d n m (i / B) : Int)) p hp
    have s2 := (fOf_spec (A := A) (B := B) hd hT').2 ((i / B : Nat) : Int)
      (((i % B : Nat) : Int) - (qa d n m (i / B) : Int)) p hp
    obtain ⟨cx, cy⟩ := coords (d := d) (n := n) (m := m) (i / B) (i % B) p.1 p.2
    rw [cy, cx] at s1 s2
    obtain ⟨lx, ly⟩ := coords_lt (N := N) ha hj hp.1 hp.2 hA hB
    have e' := congrArg (fun q => (q.getD (2 * TriangularStripPlane.halfPeriod d m * (i / B) + p.1) []).getD
      ((n + 1) * (i % B) + (TriangularStripPlane.halfPeriod d m * (i / B)) % (n + 1) + p.2 + p.1 / 2) false) e
    rw [patOf_entry _ N lx ly, patOf_entry _ N lx ly] at e'
    rw [← s1, ← s2]
    constructor
    · intro h1
      have := (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr h1
      rw [e'] at this
      exact (@decide_eq_true_iff _ (Classical.propDecidable _)).mp this
    · intro h1
      have := (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr h1
      rw [← e'] at this
      exact (@decide_eq_true_iff _ (Classical.propDecidable _)).mp this
  · have m1 := Fof_mis (A := A) (B := B) hd hT ((i / B : Nat) : Int) (((i % B : Nat) : Int) - (qa d n m (i / B) : Int))
    have m2 := Fof_mis (A := A) (B := B) hd hT' ((i / B : Nat) : Int) (((i % B : Nat) : Int) - (qa d n m (i / B) : Int))
    exact ⟨fun h => (hp (m1.supp p h)).elim, fun h => (hp (m2.supp p h)).elim⟩

end Facts

/-! ## Part 4: arithmetic and the main theorem -/

theorem halfPeriod_val : TriangularStripPlane.halfPeriod 8 (2 ^ 16) = 262145 := by decide

theorem key_ineq (N A B : Nat) (hN : 100000000000 ≤ N) (hA : N + 1 < 524290 * (A + 1))
    (hB : N < 20001 * (B + 1) + 282144) : 3300 * N ^ 2 ≤ 3460641194 * (A * B) * 10000 := by
  have hA1 : 190000 ≤ A := by omega
  have hB1 : 4990000 ≤ B := by omega
  have h1 : 190000 * B ≤ A * B := Nat.mul_le_mul_right B hA1
  have h2 : 4990000 * A ≤ A * B := by rw [Nat.mul_comm A B]; exact Nat.mul_le_mul_right A hB1
  have h3 : N * N ≤ (524290 * (A + 1)) * (20001 * (B + 1) + 282144) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h4 : (524290 * (A + 1)) * (20001 * (B + 1) + 282144) =
      10486324290 * (A * B) + 158411602050 * A + 10486324290 * B + 158411602050 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm A, Nat.mul_one]
    omega
  rw [Nat.pow_two]
  omega

theorem pow_chain {c E t K P : Nat} (h : c ≤ E * t * K) (hP : 2 ^ E ≤ P) : 2 ^ c ≤ (P ^ t) ^ K := by
  refine Nat.le_trans (Nat.pow_le_pow_right (by decide) h) ?_
  rw [Nat.pow_mul, Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_left hP t) K

theorem strip_off {a E P : Nat} (hP : 2 ^ a ≤ 2 ^ 16 * P) (ha : a = 16 + E) : 2 ^ E ≤ P := by
  subst ha
  rw [Nat.pow_add] at hP
  exact Nat.le_of_mul_le_mul_left hP (by decide)

/-- **Main theorem (`H₀ ≥ 0.3300`).** For every `N ≥ 10¹¹` there is a duplicate-free list
of `N × N` patterns, each the restriction of an independent dominating set of the triangular
lattice, with `2 ^ (3300 N²) ≤ (#list) ^ 10000`. -/
theorem main : ∃ N0 : Nat, ∀ N, N0 ≤ N → ∃ L : List (List (List Bool)),
    L.Nodup ∧ (∀ p ∈ L, TriangularWidthTen.Extends N p) ∧
      2 ^ (3300 * N ^ 2) ≤ L.length ^ 10000 := by
  obtain ⟨Cs, hnd, hmis, hP⟩ := patch_count 16
  have hP' : 2 ^ 3460641194 ≤ Cs.length := strip_off hP (by decide)
  obtain ⟨dflt, hdflt⟩ : ∃ c, c ∈ Cs := by
    cases Cs with
    | nil => exact absurd hP' (Nat.not_le_of_lt (Nat.two_pow_pos _))
    | cons c _ => exact ⟨c, List.mem_cons_self ..⟩
  have hdm := hmis dflt hdflt
  refine ⟨100000000000, fun N hN => ?_⟩
  let A := (N + 1) / 524290
  let B := (N - 282144) / 20001
  have hA : 2 * TriangularStripPlane.halfPeriod 8 (2 ^ 16) * A ≤ N + 1 := by
    rw [halfPeriod_val]; omega
  have hB : (nn + 1) * B + nn + 2 ^ 16 * 8 / 2 ≤ N := by
    have e1 : nn = 20000 := rfl
    have e2 : (2 : Nat) ^ 16 * 8 / 2 = 262144 := by decide
    rw [e1, e2]; omega
  have adm : ∀ T ∈ tuplesG Cs (A * B), T.length = A * B ∧ ∀ C ∈ T, PatchMIS 8 nn (2 ^ 16) C := by
    intro T hT
    obtain ⟨hl, hm⟩ := tuplesG_mem Cs (A * B) T hT
    exact ⟨hl, fun C hC => hmis C (hm C hC)⟩
  refine ⟨(tuplesG Cs (A * B)).map (fun T => patOf (fOf 8 nn (2 ^ 16) A B dflt T) N), ?_, ?_, ?_⟩
  · exact TriangularWidthTen.nodup_map_on _
      (fun T => T.length = A * B ∧ ∀ C ∈ T, PatchMIS 8 nn (2 ^ 16) C)
      (fun T T' hT hT' e => patOf_inj hdm hT.2 hT'.2 hT.1 hT'.1 hA hB e) _ adm
      (tuplesG_nodup Cs hnd (A * B))
  · intro p hp
    obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hp
    exact patOf_extends (fOf_spec hdm (adm T hT).2).1 N
  · rw [List.length_map, tuplesG_length]
    exact pow_chain (key_ineq N A B hN (by omega) (by omega)) hP'

end AutoMath.TriangularStripNineMain
