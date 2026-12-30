import AutoMath.TriangularStripNineLeftE

/-!
# Width-9 decoder: `LeftSpec` is proved

The hypotheses of `charge_bound` for the left end charges `chL` of
`TriangularStripNineLeftE`: charges go backwards (`chL_back`), each edge charges
at most one cell (`chL_uniq`, by independence), each cell is charged at most once
(`chL_inj`), the charged edge pays the cell's `factor` (`EL_val`), an uncharging
edge pays `17` (`EL_none`), and every cell of rows `< n-1` with `factor ≠ 17`
is charged (`chL_comp`).  Hence `leftE_spec : LeftESpec` and
`left_spec : LeftSpec`.  Init only.  See research/notes/f0e65164b56e.md.
-/

namespace AutoMath.TriangularStripNine

open AutoMath.TriangularStripChain

section
variable {w : List Nat} (hw : Run startSt w)
include hw

theorem chL_back {k j : Nat} (h : chL w k j = true) : j ≤ k := by
  obtain ⟨_, hc⟩ := chL_facts hw h
  rcases hc with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

theorem chL_inj {k k' j : Nat} (h : chL w k j = true) (h' : chL w k' j = true) : k = k' := by
  obtain ⟨_, hc⟩ := chL_facts hw h
  obtain ⟨_, hc'⟩ := chL_facts hw h'
  rcases hc with ⟨e, a1, a2⟩ | ⟨e, a1⟩ | ⟨e, a1, a2, a3⟩ | ⟨e, a1, a2, a3⟩ <;>
  rcases hc' with ⟨e', b1, b2⟩ | ⟨e', b1⟩ | ⟨e', b1, b2, b3⟩ | ⟨e', b1, b2, b3⟩ <;>
  first
    | omega
    | (rw [a1] at b1; cases b1; done)
    | (rw [a2] at b2; cases b2; done)
    | (rw [a3] at b3; cases b3; done)

theorem chL_uniq {k j j' : Nat} (h : chL w k j = true) (h' : chL w k j' = true) : j = j' := by
  obtain ⟨hk, hc⟩ := chL_cases hw h
  obtain ⟨_, hc'⟩ := chL_cases hw h'
  have x01 : B0 w k = true → Bf w k = true → False := fun h0 hf => by
    unfold B0 at h0
    unfold Bf at hf
    simp only [Bool.and_eq_true] at h0 hf
    obtain ⟨i, rfl, a, _, _⟩ := fB_spec hw hk hf.1
    exact nvert hw a h0.1
  have x02 : B0 w k = true → Bh w k = true → False := fun h0 hh => by
    unfold B0 at h0
    unfold Bh at hh
    simp only [Bool.and_eq_true] at h0 hh
    exact nsame hw hh.2 h0.2
  have x12 : Bf w k = true → Bh w k = true → False := fun hf hh => by
    unfold Bf at hf
    unfold Bh at hh
    simp only [Bool.and_eq_true] at hf hh
    exact nsame hw hh.2 hf.2
  rcases hc with ⟨a, e⟩ | ⟨a, b, e⟩ | ⟨a, b, e⟩ | ⟨a, b, e⟩ <;>
  rcases hc' with ⟨a', e'⟩ | ⟨a', b', e'⟩ | ⟨a', b', e'⟩ | ⟨a', b', e'⟩ <;>
  first
    | omega
    | (rw [a] at a'; cases a'; done)
    | exact (x01 b b').elim
    | exact (x01 b' b).elim
    | exact (x02 b b').elim
    | exact (x02 b' b).elim
    | exact (x12 b b').elim
    | exact (x12 b' b).elim

theorem EL_none {k : Nat} (h : ∀ j, chL w k j = false) : EL w k = 17 := by
  by_cases hk : k < w.length
  · rw [EL_walk hw hk]
    have hA : Aq w k = false := by
      cases hA : Aq w k
      · rfl
      · exfalso
        have hm : mB w k = true := by
          unfold Aq at hA; simp only [Bool.and_eq_true] at hA; exact hA.1.1
        obtain ⟨i, rfl, _⟩ := mB_spec hw hk hm
        have := h i
        unfold chL at this
        simp [hk, hA] at this
    have h0 : B0 w k = false := by
      cases hb : B0 w k
      · rfl
      · exfalso
        have := h k
        unfold chL at this
        simp [hk, hA, hb] at this
    have hf : Bf w k = false := by
      cases hb : Bf w k
      · rfl
      · exfalso
        have hfb : fB w k = true := by
          unfold Bf at hb; simp only [Bool.and_eq_true] at hb; exact hb.1
        obtain ⟨i, rfl, _⟩ := fB_spec hw hk hfb
        have := h (i + 1)
        unfold chL at this
        simp [hk, hA, hb] at this
    have hh : Bh w k = false := by
      cases hb : Bh w k
      · rfl
      · exfalso
        have hhb : hB w k = true := by
          unfold Bh at hb; simp only [Bool.and_eq_true] at hb; exact hb.1
        obtain ⟨i, rfl, _⟩ := hB_spec hw hk hhb
        have := h (i + 1)
        unfold chL at this
        simp [hk, hA, hb] at this
    simp [hA, h0, hf, hh]
  · unfold EL
    rw [if_neg hk]

theorem EL_val {k j : Nat} (h : chL w k j = true) : EL w k = FL w j := by
  obtain ⟨hk, hc⟩ := chL_cases hw h
  rw [EL_walk hw hk]
  rcases hc with ⟨hA, e⟩ | ⟨hA, hb, e⟩ | ⟨hA, hb, e⟩ | ⟨hA, hb, e⟩
  · rw [if_pos hA]
    have hA' := hA
    unfold Aq at hA'
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hA'
    obtain ⟨i, rfl, a0, a1, a2⟩ := mB_spec hw hk hA'.1.1
    have : j = i := by omega
    subst this
    exact (FL_fifteen hw a0 hA'.1.2 (fun _ => a2 (j - 1) (by omega)) a1 hA'.2).symm
  · rw [if_neg (by rw [hA]; decide), if_pos (by rw [hb]; rfl)]
    subst e
    unfold B0 at hb
    simp only [Bool.and_eq_true] at hb
    exact (FL_eight hw hk hb.1 (Or.inl hb.2) (Or.inr (Or.inl hb.2))).symm
  · rw [if_neg (by rw [hA]; decide), if_pos (by rw [hb]; simp)]
    unfold Bf at hb
    simp only [Bool.and_eq_true] at hb
    obtain ⟨i, rfl, a, b, _⟩ := fB_spec hw hk hb.1
    have : j = i + 1 := by omega
    subst this
    exact (FL_eight hw (by omega) a (Or.inr ⟨by omega, by simpa using b⟩)
      (Or.inr (Or.inr (Or.inl hb.2)))).symm
  · rw [if_neg (by rw [hA]; decide), if_pos (by rw [hb]; simp)]
    unfold Bh at hb
    simp only [Bool.and_eq_true] at hb
    obtain ⟨i, rfl, a, b, _, _⟩ := hB_spec hw hk hb.1
    have : j = i + 1 := by omega
    subst this
    exact (FL_eight hw (by omega) a (Or.inr ⟨by omega, by simpa using b⟩)
      (Or.inr (Or.inr (Or.inr hb.2)))).symm

theorem chL_comp {j : Nat} (hj : j + 1 < w.length) (hF : FL w j ≠ 17) :
    ∃ k, k < w.length ∧ chL w k j = true := by
  have hV := decode_valid hw
  have hj0 : j < w.length := by omega
  unfold FL factor at hF
  by_cases hu : uncovB 8 w.length 0 (decode w) (0, j) = true
  · obtain ⟨h0, h1, h2, h3, h4⟩ := (uncovB_left8 hV j).mp hu
    simp only [dq hw] at h0 h1 h2 h3 h4
    refine ⟨j + 1, hj, ?_⟩
    have hm : mB w (j + 1) = true := by
      rw [mB_succ hw hj0]
      cases j with
      | zero => simp [pb_zero, h0, h3]
      | succ i =>
        rw [pb_succ (by omega)]
        have := h2 (by omega)
        simp only [Nat.add_sub_cancel] at this
        simp [this, h0, h3]
    have hA : Aq w (j + 1) = true := by unfold Aq; simp [hm, h1, h4]
    unfold chL
    simp [hj, hA]
  · rw [if_neg hu] at hF
    by_cases hr : (decode w (0, j) && redB 8 w.length 0 (decode w) (0, j)) = true
    · rw [Bool.and_eq_true] at hr
      obtain ⟨hs, hred⟩ := hr
      have hc := (redB_left8 hV hj0 hs).mp hred
      rw [dq hw] at hs
      simp only [dq hw] at hc
      obtain ⟨c1, c2⟩ := hc
      have hAj : Aq w j = false := by unfold Aq; simp [hs]
      cases h2j : bb w 2 j
      · -- `(2,j)` vacant: the test is pending at `j+1`
        rcases c1 with c1 | ⟨hjpos, c1⟩
        · rw [h2j] at c1; cases c1
        obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        simp only [Nat.add_sub_cancel] at c1
        have hfB : fB w (i + 1 + 1) = true := by
          rw [fB_succ hw hj0, pb_succ (by omega), pb_succ (by omega)]
          rcases c1 with c1 | c1 <;> simp [hs, h2j, c1]
        have hA1 : Aq w (i + 1 + 1) = false := by
          unfold Aq; rw [mB_succ hw hj0]; simp [hs]
        cases h2j1 : bb w 2 (i + 1 + 1)
        · rcases c2 with c2 | c2 | c2 | c2
          · omega
          · rw [h2j] at c2; cases c2
          · rw [h2j1] at c2; cases c2
          · have hk2 : i + 1 + 2 < w.length := bb_idx hw c2
            have hhB : hB w (i + 1 + 2) = true := by
              rw [hB_succ hw (by omega)]; simp [hfB, h2j1]
            have hA2 : Aq w (i + 1 + 2) = false := by unfold Aq; simp [c2]
            have hBh : Bh w (i + 1 + 2) = true := by unfold Bh; simp [hhB, c2]
            refine ⟨i + 1 + 2, hk2, ?_⟩
            unfold chL
            simp [hk2, hA2, hBh]
        · have hBf : Bf w (i + 1 + 1) = true := by unfold Bf; simp [hfB, h2j1]
          refine ⟨i + 1 + 1, hj, ?_⟩
          unfold chL
          simp [hj, hA1, hBf]
      · have hb : B0 w j = true := by unfold B0; simp [hs, h2j]
        refine ⟨j, hj0, ?_⟩
        unfold chL
        simp [hj0, hAj, hb]
    · rw [if_neg hr] at hF
      exact absurd rfl hF

theorem FL_bounds (j : Nat) : 8 ≤ FL w j ∧ FL w j ≤ 17 := by
  rcases FL_cases hw j with h | h | h <;> omega

theorem leftE_of_run : 8 * eprodL startSt w ≤ 17 * leftW 8 w.length 0 (decode w) := by
  rw [eprodL_eq, leftW_eq]
  by_cases hn : 1 ≤ w.length
  · exact charge_bound (EL w) (FL w) (chL w) (fun _ _ h => chL_back hw h)
      (fun _ h => EL_none hw h) (fun _ _ h => EL_val hw h) (fun _ _ _ h h' => chL_inj hw h h')
      (fun _ _ _ h h' => chL_uniq hw h h') w.length hn (fun _ hj hF => chL_comp hw hj hF)
      (fun j => FL_bounds hw j)
  · have h0 : w.length = 0 := by omega
    rw [h0]
    exact (by decide : 8 * 1 ≤ 17 * 1)

end

theorem leftE_spec : LeftESpec := fun _ hw => leftE_of_run hw

/-- **Left half of the weight inequality.** -/
theorem left_spec : LeftSpec := leftSpec_of_E leftE_spec

end AutoMath.TriangularStripNine
