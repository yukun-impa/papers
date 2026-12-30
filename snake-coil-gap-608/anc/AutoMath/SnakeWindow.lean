import AutoMath.SnakeReturnArm
/-
Window step of the proposed theorem project snake-coil-gap-608 (task 7c62d82bba4f).
This is ONE part of an open formalization.  It does not prove the 608 bound, the covers,
the count of non-intact windows or the assembly.

Setting: arXiv:2612.22880v1 Section 2 and Appendix A (Lemma 1); research/notes/1d10a07de47a.md
Section 3.  A `Window S v w` is `v 0, …, v 9` in S with `v (i+1) = flip (v i) (w i)`,
injective, and with `v j` (1 ≤ j ≤ 8) having exactly the S-neighbours in directions
`w (j-1)`, `w j`.  `v 0` and `v 9` may be adjacent.

Results:
* Step 1: `Window.three_distinct`, `Window.no_abcab`, `Window.chord2`.
* Step 2: `Window.star`: some admissible translate has three admissible translates as
  neighbours in distinct directions (the ten-star case split, reversal `Window.rev`).
* Step 3: `window_arm_weak` (from TY, Zdef, degZ only) and `window_arm` (from Hyp): every
  intact window has an `ArmAt` an edge `{v m, v (m+1)}`, 1 ≤ m ≤ 7.
* Step 4: `intact_windows_le_28`: `|W| ≤ 28 |Tl|`, from Hyp, degS, `nxt` injective on S,
  the windows and the two lists.
* Controls: `control_window`, `count_nonvacuous`.
-/
namespace SnakeWindow
open SnakeReturnArm

section
variable {n : Nat} {S T Z D X : Vtx n → Prop}

/-- A window: `v 0, …, v 9` on S joined by edges with labels `w 0, …, w 8`, injective,
and each of `v 1, …, v 8` has exactly the two S-neighbours `v (j-1)`, `v (j+1)`.
Adjacency of `v 0` and `v 9` is not excluded. -/
structure Window (S : Vtx n → Prop) (v : Nat → Vtx n) (w : Nat → Fin n) : Prop where
  step : ∀ i, i ≤ 8 → v (i + 1) = flip (v i) (w i)
  inj : ∀ i j, i ≤ 9 → j ≤ 9 → v i = v j → i = j
  inS : ∀ i, i ≤ 9 → S (v i)
  nbr : ∀ j c, 1 ≤ j → j ≤ 8 → (S (flip (v j) c) ↔ c = w (j - 1) ∨ c = w j)

/-- The window proper `v 1, …, v 8` lies in X. -/
def Intact (X : Vtx n → Prop) (v : Nat → Vtx n) : Prop := ∀ i, 1 ≤ i → i ≤ 8 → X (v i)

theorem flip_flip (x : Vtx n) (c : Fin n) : flip (flip x c) c = x := by flipeq

theorem flip_eq_symm {x y : Vtx n} {c : Fin n} (h : flip x c = y) : flip y c = x := by
  rw [← h]; exact flip_flip x c

/-! ### Step 1: labels -/

/-- Chord lemma: a vertex adjacent to an interior vertex `v a` is `v (a-1)` or `v (a+1)`. -/
theorem Window.chord {v : Nat → Vtx n} {w : Nat → Fin n} (W : Window S v w) {a b : Nat}
    {c : Fin n} (ha1 : 1 ≤ a) (ha8 : a ≤ 8) (hb : b ≤ 9) (h : flip (v a) c = v b) :
    b + 1 = a ∨ b = a + 1 := by
  have hs : S (flip (v a) c) := by rw [h]; exact W.inS b hb
  rcases (W.nbr a c ha1 ha8).1 hs with e | e
  · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    have st := W.step a' (by omega)
    have : flip (v (a' + 1)) c = v a' := by
      rw [st, e]; exact flip_flip _ _
    rw [this] at h
    have := W.inj a' b (by omega) hb h
    omega
  · have st := W.step a (by omega)
    rw [e, ← st] at h
    have := W.inj (a + 1) b (by omega) hb h
    omega

/-- Symmetric chord lemma: two adjacent window vertices are consecutive unless they
are `v 0` and `v 9`. -/
theorem Window.chord2 {v : Nat → Vtx n} {w : Nat → Fin n} (W : Window S v w) {a b : Nat}
    {c : Fin n} (ha : a ≤ 9) (hb : b ≤ 9) (hint : (1 ≤ a ∧ a ≤ 8) ∨ (1 ≤ b ∧ b ≤ 8))
    (h : flip (v a) c = v b) : b + 1 = a ∨ a + 1 = b := by
  rcases hint with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases W.chord h1 h2 hb h with e | e <;> omega
  · rcases W.chord h1 h2 ha (flip_eq_symm h) with e | e <;> omega

/-- Consecutive labels differ. -/
theorem Window.ne1 {v : Nat → Vtx n} {w : Nat → Fin n} (W : Window S v w) {i : Nat}
    (hi : i ≤ 7) : w i ≠ w (i + 1) := by
  intro e
  have s1 := W.step i (by omega)
  have s2 : v (i + 2) = flip (v (i + 1)) (w (i + 1)) := W.step (i + 1) (by omega)
  have : v (i + 2) = v i := by rw [s2, s1, ← e]; exact flip_flip _ _
  have := W.inj _ _ (by omega) (by omega) this
  omega

/-- Labels at distance two differ. -/
theorem Window.ne2 {v : Nat → Vtx n} {w : Nat → Fin n} (W : Window S v w) {i : Nat}
    (hi : i ≤ 6) : w i ≠ w (i + 2) := by
  intro e
  have s1 := W.step i (by omega)
  have s2 : v (i + 2) = flip (v (i + 1)) (w (i + 1)) := W.step (i + 1) (by omega)
  have s3 : v (i + 3) = flip (v (i + 2)) (w (i + 2)) := W.step (i + 2) (by omega)
  have : flip (v i) (w (i + 1)) = v (i + 3) := by rw [s3, s2, s1, ← e]; flipeq
  have := W.chord2 (by omega) (by omega) (by omega) this
  omega

/-- Any three consecutive labels are distinct. -/
theorem Window.three_distinct {v : Nat → Vtx n} {w : Nat → Fin n} (W : Window S v w) {i : Nat}
    (hi : i ≤ 6) : w i ≠ w (i + 1) ∧ w i ≠ w (i + 2) ∧ w (i + 1) ≠ w (i + 2) :=
  ⟨W.ne1 (by omega), W.ne2 hi, W.ne1 (by omega)⟩

/-- The pattern `a, b, c, a, b` does not occur. -/
theorem Window.no_abcab {v : Nat → Vtx n} {w : Nat → Fin n} (W : Window S v w) {i : Nat}
    (hi : i ≤ 4) (e1 : w i = w (i + 3)) (e2 : w (i + 1) = w (i + 4)) : False := by
  have s1 := W.step i (by omega)
  have s2 : v (i + 2) = flip (v (i + 1)) (w (i + 1)) := W.step (i + 1) (by omega)
  have s3 : v (i + 3) = flip (v (i + 2)) (w (i + 2)) := W.step (i + 2) (by omega)
  have s4 : v (i + 4) = flip (v (i + 3)) (w (i + 3)) := W.step (i + 3) (by omega)
  have s5 : v (i + 5) = flip (v (i + 4)) (w (i + 4)) := W.step (i + 4) (by omega)
  have : flip (v i) (w (i + 2)) = v (i + 5) := by
    rw [s5, s4, s3, s2, s1, ← e1, ← e2]; flipeq
  have := W.chord2 (by omega) (by omega) (by omega) this
  omega

theorem Window.v9_ne_v1 {v : Nat → Vtx n} {w : Nat → Fin n} (W : Window S v w) : v 9 ≠ v 1 :=
  fun e => by have := W.inj 9 1 (by omega) (by omega) e; omega

theorem Window.v8_ne_v0 {v : Nat → Vtx n} {w : Nat → Fin n} (W : Window S v w) : v 8 ≠ v 0 :=
  fun e => by have := W.inj 8 0 (by omega) (by omega) e; omega

/-! ### Step 2: the star -/

/-- `v j + w r` is an admissible translate: `1 ≤ j ≤ 8`, `1 ≤ r ≤ 7`,
`w r ∉ {w (j-1), w j}` and `min(|j-r|, |j-r-1|) ≤ 3` (equivalently `r ≤ j+3 ∧ j ≤ r+4`). -/
def Adm (v : Nat → Vtx n) (w : Nat → Fin n) (j r : Nat) : Prop :=
  1 ≤ j ∧ j ≤ 8 ∧ 1 ≤ r ∧ r ≤ 7 ∧ w r ≠ w (j - 1) ∧ w r ≠ w j ∧
    ((j ≤ r + 3 ∧ r ≤ j + 3) ∨ (j ≤ r + 4 ∧ r + 1 ≤ j + 3))

/-- `x` is an admissible translate. -/
def AT (v : Nat → Vtx n) (w : Nat → Fin n) (x : Vtx n) : Prop :=
  ∃ j r, Adm v w j r ∧ flip (v j) (w r) = x

/-- A three-leaf star of admissible translates. -/
def Star (v : Nat → Vtx n) (w : Nat → Fin n) : Prop :=
  ∃ c, AT v w c ∧ ∃ d1 d2 d3 : Fin n, d1 ≠ d2 ∧ d1 ≠ d3 ∧ d2 ≠ d3 ∧
    AT v w (flip c d1) ∧ AT v w (flip c d2) ∧ AT v w (flip c d3)

/-- Admissible translates lie outside S. -/
theorem Window.AT_notS {v : Nat → Vtx n} {w : Nat → Fin n} (W : Window S v w) {x : Vtx n}
    (h : AT v w x) : ¬ S x := by
  obtain ⟨j, r, ⟨h1, h2, -, -, a1, a2, -⟩, rfl⟩ := h
  intro hs
  rcases (W.nbr j (w r) h1 h2).1 hs with e | e
  · exact a1 e
  · exact a2 e

/-- The first family of stars, centre `v (i+3) + w i` with `i = k+1`. -/
theorem Window.fwd_star {v : Nat → Vtx n} {w : Nat → Fin n} (W : Window S v w) {k : Nat}
    (hk : k ≤ 3) (hD0 : w k ≠ w (k + 3)) (hD1 : w (k + 1) ≠ w (k + 4))
    (hG : w (k + 5) ≠ w (k + 1)) : Star v w := by
  have s2 : v (k + 2) = flip (v (k + 1)) (w (k + 1)) := W.step (k + 1) (by omega)
  have s3 : v (k + 3) = flip (v (k + 2)) (w (k + 2)) := W.step (k + 2) (by omega)
  have s4 : v (k + 4) = flip (v (k + 3)) (w (k + 3)) := W.step (k + 3) (by omega)
  have s5 : v (k + 5) = flip (v (k + 4)) (w (k + 4)) := W.step (k + 4) (by omega)
  have n12 : w (k + 1) ≠ w (k + 2) := W.ne1 (by omega)
  have n13 : w (k + 1) ≠ w (k + 3) := W.ne2 (by omega)
  have n23 : w (k + 2) ≠ w (k + 3) := W.ne1 (by omega)
  have n24 : w (k + 2) ≠ w (k + 4) := W.ne2 (by omega)
  have n34 : w (k + 3) ≠ w (k + 4) := W.ne1 (by omega)
  refine ⟨flip (v (k + 4)) (w (k + 1)),
    ⟨k + 4, k + 1, ⟨by omega, by omega, by omega, by omega, n13, hD1, by omega⟩, rfl⟩,
    w (k + 3), w (k + 2), w (k + 4), Ne.symm n23, n34, n24, ?_, ?_, ?_⟩
  · exact ⟨k + 3, k + 1, ⟨by omega, by omega, by omega, by omega, n12, n13, by omega⟩,
      by rw [s4]; flipeq⟩
  · exact ⟨k + 1, k + 3, ⟨by omega, by omega, by omega, by omega, Ne.symm hD0, Ne.symm n13,
      by omega⟩, by rw [s4, s3, s2]; flipeq⟩
  · exact ⟨k + 5, k + 1, ⟨by omega, by omega, by omega, by omega, hD1, Ne.symm hG, by omega⟩,
      by rw [s5]; flipeq⟩

/-- The alternating star (`D₀ = D₂ = D₄ = 1`, `D₁ = D₃ = 0`): centre `v 2 + w 4`, leaves
`v 1 + w 4`, `v 3 + w 4`, `v 7 + w 3`. -/
theorem Window.alt_star {v : Nat → Vtx n} {w : Nat → Fin n} (W : Window S v w)
    (e03 : w 0 = w 3) (n14 : w 1 ≠ w 4) (e25 : w 2 = w 5) (n36 : w 3 ≠ w 6)
    (e47 : w 4 = w 7) : Star v w := by
  have s1 : v 1 = flip (v 0) (w 0) := W.step 0 (by omega)
  have s2 : v 2 = flip (v 1) (w 1) := W.step 1 (by omega)
  have s3 : v 3 = flip (v 2) (w 2) := W.step 2 (by omega)
  have s4 : v 4 = flip (v 3) (w 3) := W.step 3 (by omega)
  have s5 : v 5 = flip (v 4) (w 4) := W.step 4 (by omega)
  have s6 : v 6 = flip (v 5) (w 5) := W.step 5 (by omega)
  have s7 : v 7 = flip (v 6) (w 6) := W.step 6 (by omega)
  have n12 : w 1 ≠ w 2 := W.ne1 (i := 1) (by omega)
  have n24 : w 2 ≠ w 4 := W.ne2 (i := 2) (by omega)
  have n34 : w 3 ≠ w 4 := W.ne1 (i := 3) (by omega)
  have n56 : w 5 ≠ w 6 := W.ne1 (i := 5) (by omega)
  have n16 : w 1 ≠ w 6 := by
    intro e
    have : flip (v 0) (w 4) = v 7 := by
      rw [s7, s6, s5, s4, s3, s2, s1, ← e, ← e25, ← e03]; flipeq
    have := W.chord2 (a := 0) (b := 7) (by omega) (by omega) (by omega) this
    omega
  refine ⟨flip (v 2) (w 4),
    ⟨2, 4, ⟨by omega, by omega, by omega, by omega, Ne.symm n14, Ne.symm n24, by omega⟩, rfl⟩,
    w 1, w 2, w 6, n12, n16, by rw [e25]; exact n56, ?_, ?_, ?_⟩
  · exact ⟨1, 4, ⟨by omega, by omega, by omega, by omega,
      by show w 4 ≠ w 0; rw [e03]; exact Ne.symm n34, Ne.symm n14, by omega⟩,
      by rw [s2]; flipeq⟩
  · exact ⟨3, 4, ⟨by omega, by omega, by omega, by omega, Ne.symm n24, Ne.symm n34, by omega⟩,
      by rw [s3]; flipeq⟩
  · exact ⟨7, 3, ⟨by omega, by omega, by omega, by omega, n36,
      by show w 3 ≠ w 7; rw [← e47]; exact n34, by omega⟩,
      by rw [s7, s6, s5, s4, s3, ← e25]; flipeq⟩

/-! #### Reversal `(j, r) ↦ (9 - j, 8 - r)` -/

/-- The reversed window. -/
def rv (v : Nat → Vtx n) : Nat → Vtx n := fun i => v (9 - i)
/-- The reversed labels. -/
def rl (w : Nat → Fin n) : Nat → Fin n := fun i => w (8 - i)

theorem Window.rev {v : Nat → Vtx n} {w : Nat → Fin n} (W : Window S v w) :
    Window S (rv v) (rl w) where
  step i hi := by
    show v (9 - (i + 1)) = flip (v (9 - i)) (w (8 - i))
    rw [show 9 - (i + 1) = 8 - i by omega, show 9 - i = 8 - i + 1 by omega,
      W.step (8 - i) (by omega), flip_flip]
  inj i j hi hj e := by
    have := W.inj (9 - i) (9 - j) (by omega) (by omega) e
    omega
  inS i hi := W.inS (9 - i) (by omega)
  nbr j c h1 h2 := by
    show S (flip (v (9 - j)) c) ↔ c = w (8 - (j - 1)) ∨ c = w (8 - j)
    rw [W.nbr (9 - j) c (by omega) (by omega), show 9 - j - 1 = 8 - j by omega,
      show 8 - (j - 1) = 9 - j by omega, Or.comm]

theorem AT_of_rev {v : Nat → Vtx n} {w : Nat → Fin n} {x : Vtx n} (h : AT (rv v) (rl w) x) :
    AT v w x := by
  obtain ⟨j, r, ⟨h1, h2, h3, h4, a1, a2, hd⟩, e⟩ := h
  have a1' : w (8 - r) ≠ w (8 - (j - 1)) := a1
  have a2' : w (8 - r) ≠ w (8 - j) := a2
  refine ⟨9 - j, 8 - r, ⟨by omega, by omega, by omega, by omega, ?_, ?_, by omega⟩, e⟩
  · rw [show 9 - j - 1 = 8 - j by omega]; exact a2'
  · rw [show 9 - j = 8 - (j - 1) by omega]; exact a1'

theorem star_of_rev {v : Nat → Vtx n} {w : Nat → Fin n} (h : Star (rv v) (rl w)) :
    Star v w := by
  obtain ⟨c, hc, d1, d2, d3, h12, h13, h23, l1, l2, l3⟩ := h
  exact ⟨c, AT_of_rev hc, d1, d2, d3, h12, h13, h23, AT_of_rev l1, AT_of_rev l2, AT_of_rev l3⟩

/-- **Step 2.** Every window contains a three-leaf star of admissible translates. -/
theorem Window.star {v : Nat → Vtx n} {w : Nat → Fin n} (W : Window S v w) : Star v w := by
  have R := W.rev
  have nx := fun (i : Nat) (hi : i ≤ 7) => W.ne1 (i := i) hi
  by_cases E0 : w 0 = w 3
  · have E1 : w 1 ≠ w 4 := fun e => W.no_abcab (i := 0) (by omega) E0 e
    by_cases E2 : w 2 = w 5
    · have E3 : w 3 ≠ w 6 := fun e => W.no_abcab (i := 2) (by omega) E2 e
      by_cases E4 : w 4 = w 7
      · exact W.alt_star E0 E1 E2 E3 E4
      · by_cases G4 : w 8 = w 4
        · -- reversed star k = 1: ¬E4, ¬E3, ¬G2
          refine star_of_rev (R.fwd_star (k := 1) (by omega) (fun e => E4 e.symm)
            (fun e => E3 e.symm) ?_)
          intro e
          have e' : w 2 = w 6 := e
          exact nx 5 (by omega) (by rw [← E2]; exact e')
        · exact W.fwd_star (k := 3) (by omega) E3 E4 G4
    · -- reversed star k = 3: ¬E2, ¬E1, ¬G0
      refine star_of_rev (R.fwd_star (k := 3) (by omega) (fun e => E2 e.symm)
        (fun e => E1 e.symm) ?_)
      intro e
      exact nx 3 (by omega) (by rw [← E0]; exact e)
  · by_cases E1 : w 1 = w 4
    · have E2 : w 2 ≠ w 5 := fun e => W.no_abcab (i := 1) (by omega) E1 e
      by_cases E3 : w 3 = w 6
      · have E4 : w 4 ≠ w 7 := fun e => W.no_abcab (i := 3) (by omega) E3 e
        by_cases E5 : w 5 = w 8
        · exact star_of_rev (R.alt_star E5.symm (fun e => E4 e.symm) E3.symm
            (fun e => E2 e.symm) E1.symm)
        · -- reversed star k = 0: ¬E5, ¬E4, ¬G3
          refine star_of_rev (R.fwd_star (k := 0) (by omega) (fun e => E5 e.symm)
            (fun e => E4 e.symm) ?_)
          intro e
          exact nx 6 (by omega) (by rw [← E3]; exact e)
      · -- reversed star k = 2: ¬E3, ¬E2, ¬G1
        refine star_of_rev (R.fwd_star (k := 2) (by omega) (fun e => E3 e.symm)
          (fun e => E2 e.symm) ?_)
        intro e
        have e' : w 1 = w 5 := e
        exact nx 4 (by omega) (by rw [← E1]; exact e')
    · by_cases G1 : w 5 = w 1
      · have E2 : w 2 ≠ w 5 := fun e => nx 1 (by omega) (by rw [← G1, e])
        by_cases G2 : w 6 = w 2
        · have E3 : w 3 ≠ w 6 := fun e => nx 2 (by omega) (by rw [← G2, e])
          by_cases G3 : w 7 = w 3
          · have E4 : w 4 ≠ w 7 := fun e => nx 3 (by omega) (by rw [← G3, e])
            by_cases G4 : w 8 = w 4
            · exfalso
              apply W.v9_ne_v1
              rw [W.step 8 (by omega), W.step 7 (by omega), W.step 6 (by omega),
                W.step 5 (by omega), W.step 4 (by omega), W.step 3 (by omega),
                W.step 2 (by omega), W.step 1 (by omega), G1, G2, G3, G4]
              flipeq
            · exact W.fwd_star (k := 3) (by omega) E3 E4 G4
          · exact W.fwd_star (k := 2) (by omega) E2 E3 G3
        · exact W.fwd_star (k := 1) (by omega) E1 E2 G2
      · exact W.fwd_star (k := 0) (by omega) E0 E1 G1

/-! ### Step 3: the arm -/

/-- A star outside S has a vertex in T (uses only `Zdef` and `degZ`). -/
theorem Window.exists_T {v : Nat → Vtx n} {w : Nat → Fin n} (W : Window S v w)
    (Zdef : ∀ x, Z x ↔ (¬ S x ∧ ¬ T x)) (degZ : ∀ x, Z x → AtMostTwo Z x) :
    ∃ x, AT v w x ∧ T x := by
  obtain ⟨c, hc, d1, d2, d3, h12, h13, h23, l1, l2, l3⟩ := W.star
  by_cases tc : T c
  · exact ⟨c, hc, tc⟩
  have zc := (Zdef c).2 ⟨W.AT_notS hc, tc⟩
  by_cases t1 : T (flip c d1)
  · exact ⟨_, l1, t1⟩
  by_cases t2 : T (flip c d2)
  · exact ⟨_, l2, t2⟩
  by_cases t3 : T (flip c d3)
  · exact ⟨_, l3, t3⟩
  exfalso
  rcases degZ c zc d1 d2 d3 ((Zdef _).2 ⟨W.AT_notS l1, t1⟩) ((Zdef _).2 ⟨W.AT_notS l2, t2⟩)
    ((Zdef _).2 ⟨W.AT_notS l3, t3⟩) with e | e | e
  · exact h12 e
  · exact h13 e
  · exact h23 e

/-- A non-backtracking walk `U₀ U₁ U₂ U₃` in X whose ν-translate starts in T and
reaches S after one, two or three steps gives an arm. -/
theorem walk_arm (TY : ∀ x, T x → ¬ S x) {U0 U1 U2 U3 : Vtx n} {l0 l1 l2 ν : Fin n}
    (h1 : U1 = flip U0 l0) (h2 : U2 = flip U1 l1) (h3 : U3 = flip U2 l2)
    (n01 : l1 ≠ l0) (n12 : l2 ≠ l1) (x0 : X U0) (x1 : X U1) (hT : T (flip U0 ν))
    (hend : S (flip U1 ν) ∨ (X U2 ∧ S (flip U2 ν)) ∨ (X U2 ∧ X U3 ∧ S (flip U3 ν))) :
    Arm S T X (flip U0 ν) l0 ν := by
  subst h1 h2 h3
  refine ⟨U0, rfl, hT, x0, x1, TY _ hT, ?_⟩
  by_cases a : S (flip (flip U0 l0) ν)
  · exact Or.inl a
  by_cases b : X (flip (flip U0 l0) l1) ∧ S (flip (flip (flip U0 l0) l1) ν)
  · exact Or.inr (Or.inl ⟨l1, n01, b.1, a, b.2⟩)
  rcases hend with e | e | ⟨y2, y3, e⟩
  · exact absurd e a
  · exact absurd e b
  · exact Or.inr (Or.inr ⟨l1, l2, n01, n12, y2, y3, a, fun hs => b ⟨y2, hs⟩, e⟩)

/-- An arm attached to the window edge `{v m, v (m+1)}`, `1 ≤ m ≤ 7`, with
`V₀ = s + ν` and `V₁ = V₀ + p`. -/
def ArmAt (S T X : Vtx n → Prop) (v : Nat → Vtx n) (m : Nat) (s : Vtx n) (p ν : Fin n) :
    Prop :=
  1 ≤ m ∧ m ≤ 7 ∧ ∃ V0 V1 : Vtx n,
    ((V0 = v m ∧ V1 = v (m + 1)) ∨ (V0 = v (m + 1) ∧ V1 = v m)) ∧
    s = flip V0 ν ∧ V1 = flip V0 p ∧ Arm S T X s p ν

/-- An admissible translate in T gives an arm inside an intact window. -/
theorem Window.armAt_of_T {v : Nat → Vtx n} {w : Nat → Fin n} (W : Window S v w)
    (hI : Intact X v) (TY : ∀ x, T x → ¬ S x) {x : Vtx n} (hx : AT v w x) (hT : T x) :
    ∃ m s p ν, ArmAt S T X v m s p ν := by
  obtain ⟨j, r, ⟨h1, h2, h3, h4, a1, a2, hd⟩, rfl⟩ := hx
  have hjr : j ≠ r := fun e => a2 (by rw [e])
  have hjr1 : j ≠ r + 1 := fun e => a1 (by rw [e]; rfl)
  by_cases up : j < r
  · -- walk v j, v (j+1), … towards v r; the translate of v r is v (r+1) ∈ S
    have st0 : v (j + 1) = flip (v j) (w j) := W.step j (by omega)
    have st1 : v (j + 2) = flip (v (j + 1)) (w (j + 1)) := W.step (j + 1) (by omega)
    have st2 : v (j + 3) = flip (v (j + 2)) (w (j + 2)) := W.step (j + 2) (by omega)
    have arm := walk_arm (X := X) (U0 := v j) (U1 := v (j + 1)) (U2 := v (j + 2))
      (U3 := v (j + 3)) TY st0 st1 st2 (Ne.symm (W.ne1 (by omega)))
      (Ne.symm (W.ne1 (by omega))) (hI j h1 (by omega)) (hI (j + 1) (by omega) (by omega))
      hT (by
        obtain ⟨d, rfl⟩ : ∃ d, r = j + d := ⟨r - j, by omega⟩
        have hd3 : d = 1 ∨ d = 2 ∨ d = 3 := by omega
        rcases hd3 with rfl | rfl | rfl
        · left
          have : flip (v (j + 1)) (w (j + 1)) = v (j + 2) := W.step (j + 1) (by omega) ▸ rfl
          rw [this]; exact W.inS _ (by omega)
        · right; left
          refine ⟨hI _ (by omega) (by omega), ?_⟩
          have : flip (v (j + 2)) (w (j + 2)) = v (j + 3) := W.step (j + 2) (by omega) ▸ rfl
          rw [this]; exact W.inS _ (by omega)
        · right; right
          refine ⟨hI _ (by omega) (by omega), hI _ (by omega) (by omega), ?_⟩
          have : flip (v (j + 3)) (w (j + 3)) = v (j + 4) := W.step (j + 3) (by omega) ▸ rfl
          rw [this]; exact W.inS _ (by omega))
    exact ⟨j, _, _, _, h1, by omega, v j, v (j + 1), Or.inl ⟨rfl, rfl⟩, rfl, st0, arm⟩
  · -- walk v j, v (j-1), … towards v (r+1); its translate is v r ∈ S
    obtain ⟨t, rfl⟩ : ∃ t, j = t + 3 := ⟨j - 3, by omega⟩
    have b2 : v (t + 3) = flip (v (t + 2)) (w (t + 2)) := W.step (t + 2) (by omega)
    have b1 : v (t + 2) = flip (v (t + 1)) (w (t + 1)) := W.step (t + 1) (by omega)
    have b0 : v (t + 1) = flip (v t) (w t) := W.step t (by omega)
    have e1 : v (t + 2) = flip (v (t + 3)) (w (t + 2)) := (flip_eq_symm b2.symm).symm
    have e2 : v (t + 1) = flip (v (t + 2)) (w (t + 1)) := (flip_eq_symm b1.symm).symm
    have e3 : v t = flip (v (t + 1)) (w t) := (flip_eq_symm b0.symm).symm
    have arm := walk_arm (X := X) (U0 := v (t + 3)) (U1 := v (t + 2)) (U2 := v (t + 1))
      (U3 := v t) TY e1 e2 e3 (W.ne1 (by omega)) (W.ne1 (by omega))
      (hI (t + 3) (by omega) (by omega)) (hI (t + 2) (by omega) (by omega)) hT (by
        have hr : r = t + 1 ∨ r = t ∨ r + 1 = t := by omega
        rcases hr with rfl | rfl | hr
        · left
          rw [flip_eq_symm b1.symm]; exact W.inS _ (by omega)
        · right; left
          refine ⟨hI _ (by omega) (by omega), ?_⟩
          rw [flip_eq_symm b0.symm]; exact W.inS _ (by omega)
        · right; right
          subst hr
          refine ⟨hI _ (by omega) (by omega), hI _ (by omega) (by omega), ?_⟩
          rw [flip_eq_symm (W.step r (by omega)).symm]; exact W.inS _ (by omega))
    exact ⟨t + 2, _, _, _, by omega, by omega, v (t + 3), v (t + 2), Or.inr ⟨rfl, rfl⟩, rfl,
      e1, arm⟩

/-- **Step 3 (weak hypotheses).** Every intact window contains an arm on one of its
edges `{v m, v (m+1)}`, `1 ≤ m ≤ 7`.  Only `TY`, `Zdef` and `degZ` are used. -/
theorem window_arm_weak {v : Nat → Vtx n} {w : Nat → Fin n} (W : Window S v w)
    (hI : Intact X v) (TY : ∀ x, T x → ¬ S x) (Zdef : ∀ x, Z x ↔ (¬ S x ∧ ¬ T x))
    (degZ : ∀ x, Z x → AtMostTwo Z x) : ∃ m s p ν, ArmAt S T X v m s p ν := by
  obtain ⟨x, hx, hT⟩ := W.exists_T Zdef degZ
  exact W.armAt_of_T hI TY hx hT

/-- **Step 3.** The same from `Hyp`. -/
theorem window_arm (h : Hyp S T Z D X) {v : Nat → Vtx n} {w : Nat → Fin n}
    (W : Window S v w) (hI : Intact X v) : ∃ m s p ν, ArmAt S T X v m s p ν :=
  window_arm_weak W hI h.TY h.Zdef h.degZ

/-! ### Step 4: the count -/

/-- Iteration, `iter f (k+1) x = f (iter f k x)`. -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iter f k x)

/-- Injectivity on S is enough to cancel iterates that stay in S. -/
theorem iter_cancel (nxt : Vtx n → Vtx n) (hinj : ∀ x y, S x → S y → nxt x = nxt y → x = y) :
    ∀ k u u', (∀ i, i ≤ k → S (iter nxt i u)) → (∀ i, i ≤ k → S (iter nxt i u')) →
      iter nxt k u = iter nxt k u' → u = u'
  | 0, _, _, _, _, e => e
  | k + 1, u, u', hu, hu', e =>
    iter_cancel nxt hinj k u u' (fun i hi => hu i (by omega)) (fun i hi => hu' i (by omega))
      (hinj _ _ (hu k (by omega)) (hu' k (by omega)) e)

/-- Keys: from a duplicate-free list and a relation in which a key determines its
source, a duplicate-free list of keys of the same length. -/
theorem keys_exist {α κ : Type} (R : α → κ → Prop)
    (huniq : ∀ u u' k, R u k → R u' k → u = u') :
    ∀ W : List α, W.Nodup → (∀ u ∈ W, ∃ k, R u k) →
      ∃ L : List κ, L.length = W.length ∧ L.Nodup ∧ ∀ k ∈ L, ∃ u ∈ W, R u k
  | [], _, _ => ⟨[], rfl, List.Pairwise.nil, fun _ h => absurd h (List.not_mem_nil)⟩
  | u :: W, hW, hk => by
    have hu : ∀ y ∈ W, u ≠ y := fun y hy => List.rel_of_pairwise_cons hW hy
    obtain ⟨L, hlen, hnd, hmem⟩ := keys_exist R huniq W (List.Pairwise.of_cons hW)
      (fun y hy => hk y (List.mem_cons_of_mem _ hy))
    obtain ⟨k, rk⟩ := hk u (List.mem_cons_self ..)
    refine ⟨k :: L, by simp [hlen], List.Pairwise.cons ?_ hnd, ?_⟩
    · intro k' hk' e
      subst e
      obtain ⟨y, hy, ry⟩ := hmem k hk'
      exact hu y hy (huniq _ _ _ rk ry)
    · intro k' hk'
      rcases List.mem_cons.1 hk' with e | hk'
      · exact ⟨u, List.mem_cons_self .., e ▸ rk⟩
      · obtain ⟨y, hy, ry⟩ := hmem k' hk'
        exact ⟨y, List.mem_cons_of_mem _ hy, ry⟩

/-- Fibre counting: values in `B`, every fibre of size at most `k`. -/
theorem fiber_bound {α β : Type} [DecidableEq β] (f : α → β) (k : Nat) :
    ∀ (B : List β) (l : List α), l.Nodup → (∀ x ∈ l, f x ∈ B) →
      (∀ b (m : List α), m.Nodup → (∀ x ∈ m, x ∈ l) → (∀ x ∈ m, f x = b) → m.length ≤ k) →
      l.length ≤ k * B.length
  | [], l, _, hB, _ => by
    cases l with
    | nil => simp
    | cons x _ => exact absurd (hB x (List.mem_cons_self ..)) (List.not_mem_nil)
  | b :: B, l, hnd, hB, hfib => by
    let P : α → Bool := fun x => decide (f x = b)
    have h1 := hfib b (l.filter P) (pairwise_filter P l hnd)
      (fun x hx => (List.mem_filter.1 hx).1)
      (fun x hx => by have := (List.mem_filter.1 hx).2; simpa [P] using this)
    have h2 := fiber_bound f k B (l.filter (fun x => !P x)) (pairwise_filter _ l hnd)
      (fun x hx => by
        have hx' := List.mem_filter.1 hx
        have hne : f x ≠ b := by simpa [P] using hx'.2
        rcases List.mem_cons.1 (hB x hx'.1) with e | e
        · exact absurd e hne
        · exact e)
      (fun b' m hm hsub hb => hfib b' m hm (fun x hx => (List.mem_filter.1 (hsub x hx)).1) hb)
    have := length_filter_split P l
    simp only [List.length_cons, Nat.mul_succ]
    omega

theorem nodup_map_on {α β : Type} (f : α → β) :
    ∀ l : List α, l.Nodup → (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup
  | [], _, _ => List.Pairwise.nil
  | a :: l, hnd, hinj => by
    rw [List.map_cons]
    refine List.Pairwise.cons ?_ (nodup_map_on f l (List.Pairwise.of_cons hnd)
      (fun x hx y hy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)))
    intro b hb e
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb
    exact List.rel_of_pairwise_cons hnd hy
      (hinj a (List.mem_cons_self ..) y (List.mem_cons_of_mem _ hy) e)

/-- A duplicate-free list of keys `(s, (p, ν), m)` with `1 ≤ m ≤ 7` and an arm
`(s, p, ν)` has length at most `28 · |Tl|`. -/
theorem keys_le (h : Hyp S T Z D X) (degS : ∀ v, S v → AtMostTwo S v)
    (Tl : List (Vtx n)) (hTl : ∀ x, T x → x ∈ Tl)
    (L : List (Vtx n × (Fin n × Fin n) × Nat)) (hL : L.Nodup)
    (hk : ∀ k ∈ L, 1 ≤ k.2.2 ∧ k.2.2 ≤ 7 ∧ Arm S T X k.1 k.2.1.1 k.2.1.2) :
    L.length ≤ 28 * Tl.length := by
  apply fiber_bound Prod.fst 28 Tl L hL
  · intro k hkL
    obtain ⟨-, -, ⟨_, _, hT, _⟩⟩ := hk k hkL
    exact hTl _ hT
  · intro b m hm hsub hb
    have : m.length ≤ 4 * [1, 2, 3, 4, 5, 6, 7].length := by
      apply fiber_bound (fun k : Vtx n × (Fin n × Fin n) × Nat => k.2.2) 4 _ m hm
      · intro k hkm
        obtain ⟨h1, h7, -⟩ := hk k (hsub k hkm)
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
      · intro c m' hm' hsub' hc
        have hnd := nodup_map_on (fun k : Vtx n × (Fin n × Fin n) × Nat => k.2.1) m' hm'
          (by
            intro x hx y hy e
            have bx := hb x (hsub' x hx)
            have by' := hb y (hsub' y hy)
            have cx := hc x hx
            have cy := hc y hy
            obtain ⟨x1, x2, x3⟩ := x
            obtain ⟨y1, y2, y3⟩ := y
            simp only at bx by' cx cy e
            subst bx by' cx cy e
            rfl)
        have := arm_pairs_le_four h degS b _ hnd (by
          intro e he
          obtain ⟨k, hkm, rfl⟩ := List.mem_map.1 he
          have := (hk k (hsub k (hsub' k hkm))).2.2
          rw [hb k (hsub' k hkm)] at this
          exact this)
        simpa using this
    simpa using this

/-- Two windows along `nxt` that carry an arm with the same key `(s, (p, ν), m)`
start at the same vertex.  Uses only injectivity of `nxt` on S. -/
theorem key_unique (nxt : Vtx n → Vtx n) (hinj : ∀ x y, S x → S y → nxt x = nxt y → x = y)
    {u u' s : Vtx n} {p ν : Fin n} {m : Nat} {w w' : Nat → Fin n}
    (Wu : Window S (fun i => iter nxt i u) w) (Wu' : Window S (fun i => iter nxt i u') w')
    (Au : ArmAt S T X (fun i => iter nxt i u) m s p ν)
    (Au' : ArmAt S T X (fun i => iter nxt i u') m s p ν) : u = u' := by
  obtain ⟨m1, m7, V0, V1, hc, hs, hp, -⟩ := Au
  obtain ⟨-, -, V0', V1', hc', hs', hp', -⟩ := Au'
  have e0 : V0' = V0 := by
    have a : V0 = flip s ν := by rw [hs, flip_flip]
    have b : V0' = flip s ν := by rw [hs', flip_flip]
    rw [a, b]
  subst e0
  have e1 : V1' = V1 := by rw [hp, hp']
  subst e1
  have cu : ∀ k, k ≤ 9 → ∀ i, i ≤ k → S (iter nxt i u) := fun k hk i hi => Wu.inS i (by omega)
  have cu' : ∀ k, k ≤ 9 → ∀ i, i ≤ k → S (iter nxt i u') :=
    fun k hk i hi => Wu'.inS i (by omega)
  rcases hc with ⟨a0, a1⟩ | ⟨a0, a1⟩ <;> rcases hc' with ⟨b0, b1⟩ | ⟨b0, b1⟩ <;>
    dsimp only at a0 a1 b0 b1
  · exact iter_cancel nxt hinj m u u' (cu m (by omega)) (cu' m (by omega)) (a0.symm.trans b0)
  · -- V0 = u_m, V1 = u_{m+1}, V0 = u'_{m+1}, V1 = u'_m: then u_{m+2} = u_m
    exfalso
    have : iter nxt (m + 2) u = iter nxt m u := by
      show nxt (iter nxt (m + 1) u) = iter nxt m u
      rw [← a1, b1, ← a0, b0]; rfl
    have := Wu.inj (m + 2) m (by omega) (by omega) this
    omega
  · exfalso
    have : iter nxt (m + 2) u' = iter nxt m u' := by
      show nxt (iter nxt (m + 1) u') = iter nxt m u'
      rw [← b1, a1, ← b0, a0]; rfl
    have := Wu'.inj (m + 2) m (by omega) (by omega) this
    omega
  · exact iter_cancel nxt hinj (m + 1) u u' (cu (m + 1) (by omega)) (cu' (m + 1) (by omega))
      (a0.symm.trans b0)

/-- **Step 4.** If every start `u ∈ W` (a duplicate-free list) begins an intact window
`v i = nxt^i u`, and `Tl` lists every vertex of T, then `|W| ≤ 28 |Tl|`.  The map `nxt` is
only required to be injective on S. -/
theorem intact_windows_le_28 (h : Hyp S T Z D X) (degS : ∀ v, S v → AtMostTwo S v)
    (nxt : Vtx n → Vtx n) (hinj : ∀ x y, S x → S y → nxt x = nxt y → x = y)
    (W : List (Vtx n)) (hW : W.Nodup)
    (hwin : ∀ u ∈ W, ∃ w, Window S (fun i => iter nxt i u) w ∧
      Intact X (fun i => iter nxt i u))
    (Tl : List (Vtx n)) (hTl : ∀ x, T x → x ∈ Tl) : W.length ≤ 28 * Tl.length := by
  let R : Vtx n → Vtx n × (Fin n × Fin n) × Nat → Prop := fun u k =>
    ∃ w, Window S (fun i => iter nxt i u) w ∧
      ArmAt S T X (fun i => iter nxt i u) k.2.2 k.1 k.2.1.1 k.2.1.2
  obtain ⟨L, hlen, hnd, hmem⟩ := keys_exist R
    (fun u u' k ⟨w, Wu, Au⟩ ⟨w', Wu', Au'⟩ => key_unique nxt hinj Wu Wu' Au Au') W hW
    (fun u hu => by
      obtain ⟨w, Wu, hI⟩ := hwin u hu
      obtain ⟨m, s, p, ν, A⟩ := window_arm h Wu hI
      exact ⟨(s, (p, ν), m), w, Wu, A⟩)
  rw [← hlen]
  apply keys_le h degS Tl hTl L hnd
  intro k hk
  obtain ⟨u, -, w, -, m1, m7, -, -, -, -, -, A⟩ := hmem k hk
  exact ⟨m1, m7, A⟩

/-- The same with `nxt` injective everywhere (coil successor, snake successor closed up). -/
theorem intact_windows_le_28' (h : Hyp S T Z D X) (degS : ∀ v, S v → AtMostTwo S v)
    (nxt : Vtx n → Vtx n) (hinj : ∀ x y, nxt x = nxt y → x = y)
    (W : List (Vtx n)) (hW : W.Nodup)
    (hwin : ∀ u ∈ W, ∃ w, Window S (fun i => iter nxt i u) w ∧
      Intact X (fun i => iter nxt i u))
    (Tl : List (Vtx n)) (hTl : ∀ x, T x → x ∈ Tl) : W.length ≤ 28 * Tl.length :=
  intact_windows_le_28 h degS nxt (fun x y _ _ e => hinj x y e) W hW hwin Tl hTl

/-! ### Controls

A concrete induced path in the 5-cube, codes `0, 1, 3, 7, 6, 14, 12, 28, 20, 21`, labels
`0,1,2,0,3,1,4,3,0`, with `nxt` the successor along it, `21 ↦ 0`, identity off the path.
`T, Z, D` were found by research/search/snake-window/window_count_instance.py (cadical,
deterministic) and are checked here by `decide +kernel`. -/

def pathC : List Nat := [0, 1, 3, 7, 6, 14, 12, 28, 20, 21]
def xC : List Nat := [1, 3, 7, 6, 14, 12, 28, 20]
def zC : List Nat := [2, 4, 5, 10, 11, 13, 15, 22, 30]
def dC : List Nat := [10, 11, 13, 22]
def tC : List Nat := [8, 9, 16, 17, 18, 19, 23, 24, 25, 26, 27, 29, 31]

/-- Look-up of a finite map given by pairs of codes; identity elsewhere. -/
def lookup : List (Nat × Nat) → Vtx 5 → Vtx 5
  | [], x => x
  | (a, b) :: ps, x => if x = mk a then mk b else lookup ps x

def nxtC : Vtx 5 → Vtx 5 :=
  lookup [(0, 1), (1, 3), (3, 7), (7, 6), (6, 14), (14, 12), (12, 28), (28, 20), (20, 21),
    (21, 0)]

def wC (i : Nat) : Fin 5 := ([0, 1, 2, 0, 3, 1, 4, 3, 0] : List (Fin 5)).getD i 0

def vC (i : Nat) : Vtx 5 := iter nxtC i (mk 0)

/-- Every vertex of the 5-cube is determined by its five coordinates. -/
theorem vtx5_eq (x : Vtx 5) :
    x = fun i => [x 0, x 1, x 2, x 3, x 4].getD i.val false := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl
  | ⟨k + 5, h⟩ => exact absurd h (by omega)

theorem forall_vtx5 (P : Vtx 5 → Prop)
    (h : ∀ b0 b1 b2 b3 b4 : Bool, P (fun i => [b0, b1, b2, b3, b4].getD i.val false))
    (x : Vtx 5) : P x := by
  rw [vtx5_eq x]; exact h _ _ _ _ _

theorem windowC : Window (inL pathC) vC wC where
  step i hi := (by decide +kernel :
    ∀ i, i < 9 → vC (i + 1) = flip (vC i) (wC i)) i (by omega)
  inj i j hi hj := (by decide +kernel :
    ∀ i, i < 10 → ∀ j, j < 10 → vC i = vC j → i = j) i (by omega) j (by omega)
  inS i hi := (by decide +kernel : ∀ i, i < 10 → inL pathC (vC i)) i (by omega)
  nbr j c h1 h2 := (by decide +kernel :
    ∀ j, j < 9 → 1 ≤ j → ∀ c : Fin 5,
      (inL pathC (flip (vC j) c) ↔ c = wC (j - 1) ∨ c = wC j)) j (by omega) h1 c

theorem intactC : Intact (inL xC) vC := fun i h1 h2 =>
  (by decide +kernel : ∀ i, i < 9 → 1 ≤ i → inL xC (vC i)) i (by omega) h1

/-- **Control (i).** The hypotheses of Steps 1–3 hold for an explicit window with
`T` the complement of S and `Z` empty, so `window_arm_weak` is not vacuous. -/
theorem control_window :
    ∃ (S T Z X : Vtx 5 → Prop) (v : Nat → Vtx 5) (w : Nat → Fin 5),
      Window S v w ∧ Intact X v ∧ (∀ x, T x → ¬ S x) ∧ (∀ x, Z x ↔ (¬ S x ∧ ¬ T x)) ∧
      (∀ x, Z x → AtMostTwo Z x) ∧ (∀ x, X x → S x) ∧
      ∃ m s p ν, ArmAt S T X v m s p ν := by
  have TY : ∀ x : Vtx 5, ¬ inL pathC x → ¬ inL pathC x := fun _ h => h
  have Zdef : ∀ x : Vtx 5, False ↔ (¬ inL pathC x ∧ ¬ ¬ inL pathC x) :=
    fun _ => ⟨False.elim, fun ⟨a, b⟩ => b a⟩
  have degZ : ∀ x : Vtx 5, False → AtMostTwo (fun _ => False) x := fun _ h => h.elim
  have XS : ∀ x : Vtx 5, inL xC x → inL pathC x := by
    have : ∀ x ∈ xC.map (mk (n := 5)), inL pathC x := by decide +kernel
    exact fun x hx => this x hx
  exact ⟨inL pathC, fun x => ¬ inL pathC x, fun _ => False, inL xC, vC, wC, windowC, intactC,
    TY, Zdef, degZ, XS, window_arm_weak windowC intactC TY Zdef degZ⟩

theorem certC : Cert 5 pathC xC zC dC := by
  unfold Cert; decide +kernel

/-- **Control (iii).** Every hypothesis of `intact_windows_le_28` (and of the variant with
`nxt` injective everywhere) holds with `W = [v 0]` nonempty. -/
theorem count_nonvacuous :
    ∃ (S T Z D X : Vtx 5 → Prop) (nxt : Vtx 5 → Vtx 5) (W Tl : List (Vtx 5)),
      Hyp S T Z D X ∧ (∀ v, S v → AtMostTwo S v) ∧ (∀ x y, nxt x = nxt y → x = y) ∧
      W.Nodup ∧ W ≠ [] ∧
      (∀ u ∈ W, ∃ w, Window S (fun i => iter nxt i u) w ∧ Intact X (fun i => iter nxt i u)) ∧
      (∀ x, T x → x ∈ Tl) := by
  refine ⟨inL pathC, Tof pathC zC, inL zC, inL dC, inL xC, nxtC, [mk 0], tC.map mk,
    hyp_of_cert certC, ?_, ?_, by decide, by simp, ?_, ?_⟩
  · have : ∀ v ∈ pathC.map (mk (n := 5)), AtMostTwo (inL pathC) v := by decide +kernel
    exact fun v hv => this v hv
  · intro x y
    revert y
    apply forall_vtx5 (fun x => ∀ y, nxtC x = nxtC y → x = y)
    intro b0 b1 b2 b3 b4
    apply forall_vtx5
    revert b0 b1 b2 b3 b4
    decide +kernel
  · intro u hu
    rw [List.mem_singleton.1 hu]
    exact ⟨wC, windowC, intactC⟩
  · apply forall_vtx5 (fun x => Tof pathC zC x → x ∈ tC.map mk)
    decide +kernel

end
end SnakeWindow
