import AutoMath.TriangularStripNineCheck
import AutoMath.TriangularStripNineCount
import AutoMath.TriangularStripNineNorm

/-!
# Width-9 one-strip row transfer: T1 from the decoder lemma

`t1_of_decoder`: if every accepted walk of the width-9 row transfer decodes to a
valid strip whose weight dominates the walk weight (`DecoderSpec`, step 3 of
research/notes/c9b530d6482c.md, stated exactly below), then for all `n ≥ 1`

  `8708 ^ n ≤ 39323 * dotVec (pats n) xw (matVec (pats n) (Aof (stripLists 8 n) 8 n 0) xw)`.

The certificate (`data_ok`, kernel-checked), the walk-sum bound (`cwalks_mass`),
the injectivity of decoding and the grouping by end columns are proved here; only
`DecoderSpec` is a hypothesis.  See research/notes/a8c2f920f6ee.md.  Init only.
-/

namespace AutoMath.TriangularStripNine

open AutoMath.TriangularCompletionFibre
open AutoMath.TriangularStripChain
open AutoMath.TriangularStripTransfer
open AutoMath.TriangularStripSymmetry

/-- Row `k` of the strip is `w[k]`, bit `x` = column `x`. -/
def decode (w : List Nat) : Cell → Bool := fun p =>
  decide (p.1 ≤ 8) && decide (p.2 < w.length) && (w.getD p.2 0).testBit p.1

/-- End-column-weighted strip weight. -/
def G (n : Nat) (S : Cell → Bool) : Nat :=
  xw (colPat n S (0 * 8)) * xw (colPat n S (0 * 8 + 8)) * stripWeight 8 n 0 S

/-- The decoder lemma (step 3): the one statement left for T1. -/
def DecoderSpec : Prop :=
  ∀ (w : List Nat), Run startSt w →
    StripValid 8 w.length 0 (decode w) ∧ 64 * wprod startSt w ≤ 289 * G w.length (decode w)

/-! ### Rows of a run are 9-bit -/

theorem run_rows : ∀ (q : St) (w : List Nat), Run q w → ∀ s ∈ w, s < 512
  | _, [], _ => by intro s hs; cases hs
  | q, a :: w, h => by
    intro s hs
    obtain ⟨h1, h2⟩ := h
    rcases List.mem_cons.mp hs with rfl | hs
    · simp only [stepOk, Bool.and_eq_true, decide_eq_true_eq] at h1
      exact h1.1.1.1
    · exact run_rows _ w h2 s hs

theorem testBit_eq_false_of_lt512 {s i : Nat} (hs : s < 512) (hi : 8 < i) :
    s.testBit i = false := by
  apply Nat.testBit_lt_two_pow
  calc s < 512 := hs
    _ = 2 ^ 9 := rfl
    _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi

theorem decode_inj {w w' : List Nat} (hw : ∀ s ∈ w, s < 512) (hw' : ∀ s ∈ w', s < 512)
    (hl : w.length = w'.length) (h : decode w = decode w') : w = w' := by
  apply List.ext_getElem hl
  intro k h1 h2
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i ≤ 8
  · have := congrFun h (i, k)
    simp only [decode, hi, h1, h2, decide_true, Bool.true_and,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
      Option.getD_some] at this
    exact this
  · rw [testBit_eq_false_of_lt512 (hw _ (List.getElem_mem h1)) (by omega),
      testBit_eq_false_of_lt512 (hw' _ (List.getElem_mem h2)) (by omega)]

/-! ### Sums over injective images -/

theorem sumOver_image_le {α β : Type} (f : α → β) (g : β → Nat) (l : List α) :
    ∀ (L : List β), l.Nodup → L.Nodup → (∀ a ∈ l, f a ∈ L) →
      (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) →
      sumOver (fun a => g (f a)) l ≤ sumOver g L := by
  classical
  induction l with
  | nil => intro _ _ _ _ _; exact Nat.zero_le _
  | cons a l ih =>
    intro L hl hL hmem hinj
    have hc := List.nodup_cons.mp hl
    have ha : f a ∈ L := hmem a List.mem_cons_self
    have hperm := List.perm_cons_erase ha
    rw [sumOver_perm g hperm]
    simp only [sumOver]
    apply Nat.add_le_add_left
    apply ih (L.erase (f a)) hc.2 (hL.erase _)
    · intro b hb
      apply (List.mem_erase_of_ne _).mpr (hmem b (List.mem_cons_of_mem _ hb))
      intro e
      have := hinj b (List.mem_cons_of_mem _ hb) a List.mem_cons_self e
      subst this
      exact hc.1 hb
    · intro b hb c hc' e
      exact hinj b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc') e

/-! ### All valid strips, grouped by end columns -/

noncomputable def allStrips (n : Nat) : List (Cell → Bool) :=
  (pats n).flatMap fun σ => (pats n).flatMap fun τ => stripLists 8 n 0 σ τ

theorem allStrips_nodup (n : Nat) : (allStrips n).Nodup := by
  unfold allStrips
  apply nodup_flatMap_of _ _ (pats_nodup n)
  · intro σ _
    apply nodup_flatMap_of _ _ (pats_nodup n)
    · intro τ _; exact stripLists_nodup _ _ _ _ _
    · intro a b S _ _ ha hb
      rw [(mem_stripLists _ _ _ _ _ S).mp ha |>.2.2 |>.symm]
      exact ((mem_stripLists _ _ _ _ _ S).mp hb).2.2
  · intro a b S _ _ ha hb
    obtain ⟨τ, _, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨τ', _, hb⟩ := List.mem_flatMap.mp hb
    rw [((mem_stripLists _ _ _ _ _ S).mp ha).2.1.symm]
    exact ((mem_stripLists _ _ _ _ _ S).mp hb).2.1

theorem mem_allStrips {n : Nat} {S : Cell → Bool} (h : StripValid 8 n 0 S) : S ∈ allStrips n := by
  unfold allStrips
  refine List.mem_flatMap.mpr ⟨_, colPat_mem_pats n S (0 * 8), ?_⟩
  refine List.mem_flatMap.mpr ⟨_, colPat_mem_pats n S (0 * 8 + 8), ?_⟩
  exact (mem_stripLists _ _ _ _ _ S).mpr ⟨h, rfl, rfl⟩

theorem sum_allStrips (n : Nat) :
    sumOver (G n) (allStrips n) =
      dotVec (pats n) xw (matVec (pats n) (Aof (stripLists 8 n) 8 n 0) xw) := by
  unfold allStrips dotVec matVec Aof
  rw [sumOver_flatMap]
  apply sumOver_congr
  intro σ _
  rw [sumOver_flatMap, ← sumOver_const_mul]
  apply sumOver_congr
  intro τ _
  rw [← sumOver_mul_const, ← sumOver_const_mul]
  apply sumOver_congr
  intro S hS
  obtain ⟨_, h1, h2⟩ := (mem_stripLists _ _ _ _ _ S).mp hS
  show xw (colPat n S (0 * 8)) * xw (colPat n S (0 * 8 + 8)) * stripWeight 8 n 0 S = _
  rw [h1, h2, Nat.mul_assoc, Nat.mul_comm (xw τ)]

/-! ### T1 from the decoder lemma -/

theorem final_arith (P W D : Nat) (h1 : P ≤ W) (h2 : 64 * W ≤ 289 * D) : P * 8708 ≤ 39323 * D := by
  omega

theorem t1_of_decoder (hdec : DecoderSpec) (n : Nat) (hn : 1 ≤ n) :
    8708 ^ n ≤ 39323 * dotVec (pats n) xw (matVec (pats n) (Aof (stripLists 8 n) 8 n 0) xw) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hstart : inT data startSt = true := start_in
  have hmass := cwalks_mass data_ok k hstart
  have hv : vAt data startSt = 16384 := start_v
  rw [hv] at hmass
  have hruns := cwalks_run data_ok k hstart
  have hlen := cwalks_length (t := data) k (q := startSt)
  -- walk mass ≤ strip mass
  have hW : 64 * sumOver (wprod startSt) (cwalks data k startSt) ≤
      289 * sumOver (G (k + 1)) (allStrips (k + 1)) := by
    rw [← sumOver_const_mul, ← sumOver_const_mul]
    calc sumOver (fun w => 64 * wprod startSt w) (cwalks data k startSt)
        ≤ sumOver (fun w => 289 * G (k + 1) (decode w)) (cwalks data k startSt) := by
          apply sumOver_le
          intro w hw
          have := (hdec w (hruns w hw)).2
          rw [hlen w hw] at this
          exact this
      _ ≤ sumOver (fun S => 289 * G (k + 1) S) (allStrips (k + 1)) := by
          apply sumOver_image_le decode (fun S => 289 * G (k + 1) S)
          · exact cwalks_nodup data_ok k startSt
          · exact allStrips_nodup _
          · intro w hw
            have := (hdec w (hruns w hw)).1
            rw [hlen w hw] at this
            exact mem_allStrips this
          · intro a ha b hb e
            exact decode_inj (run_rows _ a (hruns a ha)) (run_rows _ b (hruns b hb))
              (by rw [hlen a ha, hlen b hb]) e
  rw [sum_allStrips] at hW
  have e1 : lam ^ k * 16384 ≤ 16384 * sumOver (wprod startSt) (cwalks data k startSt) := hmass
  have e2 : 8708 ^ k ≤ sumOver (wprod startSt) (cwalks data k startSt) := by
    rw [Nat.mul_comm] at e1
    exact Nat.le_of_mul_le_mul_left e1 (by decide)
  rw [Nat.pow_succ]
  exact final_arith _ _ _ e2 hW

end AutoMath.TriangularStripNine
