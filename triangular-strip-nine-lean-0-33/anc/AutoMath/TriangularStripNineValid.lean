import AutoMath.TriangularStripNineBits
import AutoMath.TriangularStripNineAssembly

/-!
# Width-9 decoder, validity half

`decode_valid`: every accepted walk of the width-9 row transfer (`Run startSt w`)
decodes (`decode`, row `k` = `w[k]`, bit `x` = column `x`) to a valid strip
`StripValid 8 w.length 0 (decode w)`.  This is the first conjunct of
`DecoderSpec` in `TriangularStripNineAssembly`.

The proof follows the states `stAt startSt w k` along the walk: the step test
`stepOk` gives in-row independence, independence from `down` of the previous
row, and that every missing interior cell of the previous row is covered by the
new row; `Run` at the end says no interior cell is missing.  The bit lemmas of
`TriangularStripNineBits` translate these into cell adjacency.

Init only.  See research/notes/f0e65164b56e.md.
-/

namespace AutoMath.TriangularStripNine

open AutoMath.TriangularStripChain

/-- State after `k` steps of the walk `w` from `q`. -/
def stAt : St → List Nat → Nat → St
  | q, [], _ => q
  | q, _ :: _, 0 => q
  | q, s :: w, k + 1 => stAt (q.next s) w k

theorem stAt_zero (q : St) (w : List Nat) : stAt q w 0 = q := by
  cases w <;> rfl

theorem stAt_succ : ∀ (q : St) (w : List Nat) (k : Nat), k < w.length →
    stAt q w (k + 1) = (stAt q w k).next (w.getD k 0)
  | _, [], _, h => absurd h (Nat.not_lt_zero _)
  | q, s :: w, 0, _ => by
    show stAt (q.next s) w 0 = q.next s
    exact stAt_zero _ _
  | q, s :: w, k + 1, h => by
    show stAt (q.next s) w (k + 1) = (stAt (q.next s) w k).next (w.getD k 0)
    exact stAt_succ (q.next s) w k (by simp only [List.length_cons] at h; omega)

theorem run_step : ∀ (q : St) (w : List Nat), Run q w → ∀ k, k < w.length →
    stepOk (stAt q w k).r (stAt q w k).m (w.getD k 0) = true
  | _, [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | q, s :: w, h, 0, _ => by
    rw [stAt_zero]; exact h.1
  | q, s :: w, h, k + 1, hk => by
    show stepOk (stAt (q.next s) w k).r (stAt (q.next s) w k).m (w.getD k 0) = true
    exact run_step (q.next s) w h.2 k (by simp only [List.length_cons] at hk; omega)

theorem run_end : ∀ (q : St) (w : List Nat), Run q w →
    (stAt q w w.length).m &&& interiorM = 0
  | _, [], h => h
  | q, s :: w, h => run_end (q.next s) w h.2

/-! ### Bit facts -/

theorem full_bit (i : Nat) : full.testBit i = decide (i < 9) := by
  rw [show full = 2 ^ 9 - 1 from rfl, Nat.testBit_two_pow_sub_one]

theorem nM_bit {r s i : Nat} (hi : i < 9) :
    (nM r s).testBit i = !((down r).testBit i || (sh s).testBit i) := by
  simp [nM, sh, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, full_bit, hi, Bool.or_assoc]

theorem and_zero_bit {a b i : Nat} (h : a &&& b = 0) (ha : a.testBit i = true) :
    b.testBit i = false := by
  have e := congrArg (fun x => x.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit, ha, Bool.true_and] at e
  exact e

theorem indep_bit {c : Nat} (h : c &&& (c <<< 1) = 0) {i : Nat} (hb : c.testBit i = true) :
    c.testBit (i + 1) = false := by
  have e := congrArg (fun x => x.testBit (i + 1)) h
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit, Nat.add_sub_cancel] at e
  simp [hb] at e
  exact e

theorem interior_bit : ∀ i, i < 9 → (interiorM.testBit i = true ↔ 1 ≤ i ∧ i ≤ 7) := by
  decide

theorem cover_bit {m c i : Nat} (h : (m &&& interiorM) &&& c = m &&& interiorM)
    (hm : m.testBit i = true) (hi : interiorM.testBit i = true) : c.testBit i = true := by
  have e := congrArg (fun x => x.testBit i) h
  simp only [Nat.testBit_and, hm, hi, Bool.true_and] at e
  exact e

theorem stepOk_iff {r m s : Nat} : stepOk r m s = true ↔
    s < 512 ∧ s &&& (s <<< 1) = 0 ∧ s &&& down r = 0 ∧
      (m &&& interiorM) &&& cov s = m &&& interiorM := by
  simp only [stepOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc]

theorem lt9_of_bit {r x : Nat} (hr : r < 512) (hx : r.testBit x = true) : x < 9 := by
  apply Classical.byContradiction
  intro h
  rw [testBit_eq_false_of_lt512 hr (by omega)] at hx
  cases hx

theorem down_of {r x i : Nat} (hr : r < 512) (hx : r.testBit x = true) (hi : i < 9)
    (hd : dn x i = true) : (down r).testBit i = true := by
  rw [down_bit_all r hr i hi, List.any_eq_true]
  exact ⟨x, List.mem_range.mpr (lt9_of_bit hr hx), by rw [hx, hd]; rfl⟩

theorem of_down {r i : Nat} (hr : r < 512) (hi : i < 9) (h : (down r).testBit i = true) :
    ∃ x, r.testBit x = true ∧ dn x i = true := by
  rw [down_bit_all r hr i hi, List.any_eq_true] at h
  obtain ⟨x, _, h⟩ := h
  rw [Bool.and_eq_true] at h
  exact ⟨x, h.1, h.2⟩

theorem of_cov {s i : Nat} (hs : s < 512) (hi : i < 9) (h : (cov s).testBit i = true) :
    ∃ y, s.testBit y = true ∧ upA y i = true := by
  rw [cov_bit_all s hs i hi, List.any_eq_true] at h
  obtain ⟨y, _, h⟩ := h
  rw [Bool.and_eq_true] at h
  exact ⟨y, h.1, h.2⟩

theorem of_sh {s i : Nat} (hs : s < 512) (hi : i < 9) (h : (sh s).testBit i = true) :
    s.testBit i = true ∨ ∃ y, s.testBit y = true ∧ (i = y + 1 ∨ y = i + 1) := by
  rw [sh_bit_all s hs i hi, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with h | ⟨y, _, h⟩
  · exact Or.inl h
  · rw [Bool.and_eq_true] at h
    exact Or.inr ⟨y, h.1, of_decide_eq_true h.2⟩

theorem down_zero (i : Nat) : (down 0).testBit i = false := by
  rw [show down 0 = 0 from rfl]; exact Nat.zero_testBit i

/-! ### Rows of an accepted walk -/

section
variable {w : List Nat} (hw : Run startSt w)
include hw

theorem row_lt (k : Nat) : w.getD k 0 < 512 := by
  by_cases hk : k < w.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    exact run_rows _ w hw _ (List.getElem_mem hk)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    decide

theorem idx_of_bit {x k : Nat} (h : (w.getD k 0).testBit x = true) :
    k < w.length ∧ x < 9 := by
  refine ⟨?_, lt9_of_bit (row_lt hw k) h⟩
  apply Classical.byContradiction
  intro hk
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at h
  simp at h

theorem decode_eq (x k : Nat) : decode w (x, k) = (w.getD k 0).testBit x := by
  show (decide (x ≤ 8) && decide (k < w.length) && (w.getD k 0).testBit x) = _
  by_cases hk : k < w.length
  · by_cases hx : x ≤ 8
    · simp [hk, hx]
    · rw [testBit_eq_false_of_lt512 (row_lt hw k) (by omega)]
      simp
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    simp

omit hw in
theorem P_succ {k : Nat} (hk : k < w.length) : (stAt startSt w (k + 1)).r = w.getD k 0 := by
  rw [stAt_succ _ _ _ hk]; rfl

omit hw in
theorem M_succ {k : Nat} (hk : k < w.length) :
    (stAt startSt w (k + 1)).m = nM (stAt startSt w k).r (w.getD k 0) := by
  rw [stAt_succ _ _ _ hk]; rfl

theorem no_same {x k : Nat} (h1 : (w.getD k 0).testBit x = true)
    (h2 : (w.getD k 0).testBit (x + 1) = true) : False := by
  have hk := (idx_of_bit hw h1).1
  have := (stepOk_iff.mp (run_step _ _ hw k hk)).2.1
  rw [indep_bit this h1] at h2
  cases h2

theorem no_down {x y k : Nat} (h1 : (w.getD k 0).testBit x = true)
    (h2 : (w.getD (k + 1) 0).testBit y = true) (ha : adj (x, k) (y, k + 1)) : False := by
  have hk := (idx_of_bit hw h2).1
  have hs := (stepOk_iff.mp (run_step _ _ hw (k + 1) hk)).2.2.1
  rw [P_succ (by omega)] at hs
  have := and_zero_bit hs h2
  rw [down_of (row_lt hw k) h1 (idx_of_bit hw h2).2
    (decide_eq_true ((adj_down _ _ _).mp ha))] at this
  cases this

theorem dom_row {i k : Nat} (hi1 : 0 < i) (hi8 : i < 8) (hk : k < w.length)
    (h0 : (w.getD k 0).testBit i = false) :
    ∃ u : Cell, decode w u = true ∧ adj u (i, k) := by
  have hi9 : i < 9 := by omega
  cases hM : (nM (stAt startSt w k).r (w.getD k 0)).testBit i with
  | false =>
    rw [nM_bit hi9] at hM
    have hab : ((down (stAt startSt w k).r).testBit i || (sh (w.getD k 0)).testBit i) = true := by
      revert hM
      cases (down (stAt startSt w k).r).testBit i <;> cases (sh (w.getD k 0)).testBit i <;> simp
    rw [Bool.or_eq_true] at hab
    rcases hab with hd | hsh
    · cases k with
      | zero =>
        rw [stAt_zero, show startSt.r = 0 from rfl, down_zero] at hd
        cases hd
      | succ j =>
        rw [P_succ (by omega)] at hd
        obtain ⟨x, hx, hdn⟩ := of_down (row_lt hw j) hi9 hd
        exact ⟨(x, j), by rw [decode_eq hw]; exact hx,
          (adj_down _ _ _).mpr (of_decide_eq_true hdn)⟩
    · rcases of_sh (row_lt hw k) hi9 hsh with h | ⟨y, hy, hyi⟩
      · rw [h0] at h; cases h
      · exact ⟨(y, k), by rw [decode_eq hw]; exact hy, (adj_same _ _ _).mpr hyi⟩
  | true =>
    have hint : interiorM.testBit i = true := (interior_bit i hi9).mpr ⟨by omega, by omega⟩
    by_cases hk1 : k + 1 < w.length
    · have hs := (stepOk_iff.mp (run_step _ _ hw (k + 1) hk1)).2.2.2
      rw [M_succ hk] at hs
      have hc := cover_bit hs hM hint
      obtain ⟨y, hy, hup⟩ := of_cov (row_lt hw (k + 1)) hi9 hc
      exact ⟨(y, k + 1), by rw [decode_eq hw]; exact hy,
        (adj_up _ _ _).mpr (of_decide_eq_true hup)⟩
    · have he := run_end _ _ hw
      have hlen : w.length = k + 1 := by omega
      rw [hlen, M_succ hk] at he
      rw [and_zero_bit he hM] at hint
      cases hint

/-- **Validity half of the decoder.** -/
theorem decode_valid : StripValid 8 w.length 0 (decode w) where
  supp p hp := by
    rcases p with ⟨x, k⟩
    rw [decode_eq hw] at hp
    have := idx_of_bit hw hp
    show 0 * 8 ≤ x ∧ x ≤ 0 * 8 + 8 ∧ k < w.length
    omega
  indep p q hp hq ha := by
    rcases p with ⟨x, k⟩
    rcases q with ⟨y, l⟩
    rw [decode_eq hw] at hp hq
    have hc := (adj_cell _ _ _ _).mp ha
    have : (l = k ∧ y = x + 1) ∨ (l = k ∧ x = y + 1) ∨ l = k + 1 ∨ k = l + 1 := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl | rfl
    · exact no_same hw hp hq
    · exact no_same hw hq hp
    · exact no_down hw hp hq ha
    · exact no_down hw hq hp (adj_symm _ _ ha)
  dom v h1 h2 h3 := by
    rcases v with ⟨i, k⟩
    have h1' : 0 * 8 < i := h1
    have h2' : i < 0 * 8 + 8 := h2
    have h3' : k < w.length := h3
    rw [decode_eq hw]
    cases h0 : (w.getD k 0).testBit i
    · exact Or.inr (dom_row hw (by omega) (by omega) h3' h0)
    · exact Or.inl rfl

end

end AutoMath.TriangularStripNine
