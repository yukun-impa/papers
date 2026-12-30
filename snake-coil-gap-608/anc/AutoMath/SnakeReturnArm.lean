/-
Return-arm step of the proposed theorem project snake-coil-gap-608
(task 24ba1941e03f).  This is ONE lemma of an open formalization; it does not
prove the 608 bound, the two cover bounds, the window lemma or the assembly.

Setting (arXiv:2612.22880v1, Sections 2, 3, 5; research/notes/1d10a07de47a.md
Section 3).  Vertices of the n-cube are `Fin n → Bool`; the neighbour of `v` in
direction `i` is `flip v i`.  Sets are predicates.
* `S` the path or cycle, `Y = ¬ S` its complement,
* `T ⊆ Y`, `Z = Y \ T`,
* `D` the first cover, `K = T ∪ (D ∩ Z)`,
* `X ⊆ S` the retained vertices.

Hypotheses (`Hyp`, plus the separate degree bound `degS` on all of `S`):
(1) `degS`: every vertex of S has at most two S-neighbours; every vertex of X has
    exactly two (`Xtwo`, `Xle`);
(2) `cover1`: if A ∈ S and y ∈ Z share a neighbour in T, then A ∈ D or y ∈ D;
(3) `XD`, `XnbD`: vertices of X and their S-neighbours are outside D;
(4) `sameType`: two vertices of X adjacent to a common site of K have the same
    set of S-directions (= the same unordered pair of edge labels, by (1));
(5) `degZ`: every vertex of Z has at most two Z-neighbours.

Results:
(A) `corner_in_K`: implication (7) of the paper with K = T ∪ (D ∩ Z);
(B) `two_translations`: for fixed s and first label p, among any three arms
    two have the same direction ν;
(C) `two_first_labels` and `arm_pairs_le_four`: at most two first labels, and
    any duplicate-free list of realised pairs (p, ν) has length ≤ 4.
Controls: `control_no_terminal_degree` (B fails without `degS`) and
`instance_nonvacuous` (all hypotheses hold and an arm exists).
-/
namespace SnakeReturnArm

abbrev Vtx (n : Nat) := Fin n → Bool

/-- The neighbour of `v` in direction `i`. -/
def flip {n : Nat} (v : Vtx n) (i : Fin n) : Vtx n := fun j => xor (v j) (decide (j = i))

theorem xor_cancel_left (a b : Bool) : xor a (xor a b) = b := by
  cases a <;> cases b <;> rfl

/-- Normalises an equation between iterated flips (they commute and are involutions). -/
macro "flipeq" : tactic => `(tactic| (funext j; simp only [flip, Bool.xor_assoc, Bool.xor_comm,
  Bool.xor_left_comm, xor_cancel_left, Bool.xor_self, Bool.xor_false, Bool.false_xor]))

theorem flip_ne {n : Nat} (v : Vtx n) {i j : Fin n} (h : i ≠ j) : flip v i ≠ flip v j := by
  intro e
  have := congrFun e i
  simp [flip, h] at this

/-- `v` has at most two neighbours in `P` (directions are distinct neighbours). -/
def AtMostTwo {n : Nat} (P : Vtx n → Prop) (v : Vtx n) : Prop :=
  ∀ a b c : Fin n, P (flip v a) → P (flip v b) → P (flip v c) → a = b ∨ a = c ∨ b = c

theorem dir_of_two {n : Nat} {P : Vtx n → Prop} {v : Vtx n} (h : AtMostTwo P v)
    {a b c : Fin n} (hab : a ≠ b) (ha : P (flip v a)) (hb : P (flip v b)) (hc : P (flip v c)) :
    c = a ∨ c = b := by
  rcases h a b c ha hb hc with e | e | e
  · exact absurd e hab
  · exact Or.inl e.symm
  · exact Or.inr e.symm

/-- `K = T ∪ (D ∩ Z)`. -/
def K {n : Nat} (T Z D : Vtx n → Prop) (v : Vtx n) : Prop := T v ∨ (D v ∧ Z v)

/-- Forbidden directions of `A`: labels of S-edges at `A` or at an S-neighbour of `A`. -/
def F {n : Nat} (S : Vtx n → Prop) (A : Vtx n) (c : Fin n) : Prop :=
  S (flip A c) ∨ ∃ d, S (flip A d) ∧ S (flip (flip A d) c)

/-- Hypotheses (1) (for X), (2), (3), (4), (5).  The degree bound on all of S
is kept separate (`degS`) so that the control can drop it. -/
structure Hyp {n : Nat} (S T Z D X : Vtx n → Prop) : Prop where
  XS : ∀ v, X v → S v
  Xtwo : ∀ v, X v → ∃ a b, a ≠ b ∧ S (flip v a) ∧ S (flip v b)
  Xle : ∀ v, X v → AtMostTwo S v
  TY : ∀ v, T v → ¬ S v
  Zdef : ∀ v, Z v ↔ (¬ S v ∧ ¬ T v)
  cover1 : ∀ L a b, T L → S (flip L a) → Z (flip L b) → D (flip L a) ∨ D (flip L b)
  XD : ∀ v, X v → ¬ D v
  XnbD : ∀ v a, X v → S (flip v a) → ¬ D (flip v a)
  sameType : ∀ x a b c, K T Z D x → X (flip x a) → X (flip x b) →
    (S (flip (flip x a) c) ↔ S (flip (flip x b) c))
  degZ : ∀ v, Z v → AtMostTwo Z v

section
variable {n : Nat} {S T Z D X : Vtx n → Prop}

theorem Hyp.split (h : Hyp S T Z D X) (v : Vtx n) (hv : ¬ S v) : T v ∨ Z v := by
  by_cases ht : T v
  · exact Or.inl ht
  · exact Or.inr ((h.Zdef v).2 ⟨hv, ht⟩)

/-- Leaf step of the paper's proof of (7): if `A ∈ X`, `y = A + e ∈ Z` and the
leaf `y + c` lies in `T` with `A + c ∈ S`, then `y ∈ D`. -/
theorem leaf_forces_D (h : Hyp S T Z D X) {A : Vtx n} {e c : Fin n} (hA : X A)
    (hc : S (flip A c)) (hy : Z (flip A e)) (hL : T (flip (flip A e) c)) : D (flip A e) := by
  have h1 := h.cover1 (flip (flip A e) c) e c hL (by
    have : flip (flip (flip A e) c) e = flip A c := by flipeq
    rw [this]; exact hc) (by
    have : flip (flip (flip A e) c) c = flip A e := by flipeq
    rw [this]; exact hy)
  have e1 : flip (flip (flip A e) c) e = flip A c := by flipeq
  have e2 : flip (flip (flip A e) c) c = flip A e := by flipeq
  rw [e1, e2] at h1
  rcases h1 with h1 | h1
  · exact absurd h1 (h.XnbD A c hA hc)
  · exact h1

/-- **(A)** Implication (7) of arXiv:2612.22880v1 with `K = T ∪ (D ∩ Z)`:
two vertices `A = x + a`, `B = x + b` of X with different types, `b ∉ F(A)`,
`a ∉ F(B)`, have their second common neighbour `x + a + b` in K. -/
theorem corner_in_K (h : Hyp S T Z D X) {x : Vtx n} {a b : Fin n}
    (hA : X (flip x a)) (hB : X (flip x b))
    (hdiff : ¬ ∀ c, (S (flip (flip x a) c) ↔ S (flip (flip x b) c)))
    (hbA : ¬ F S (flip x a) b) (haB : ¬ F S (flip x b) a) :
    K T Z D (flip (flip x a) b) := by
  -- y = A + b = B + a
  have hyB : flip (flip x a) b = flip (flip x b) a := by flipeq
  -- a direction is "good" if its leaf at y is in Y, and a T-leaf forces y ∈ D
  let good : Fin n → Prop := fun c =>
    ¬ S (flip (flip (flip x a) b) c) ∧
      (T (flip (flip (flip x a) b) c) → Z (flip (flip x a) b) → D (flip (flip x a) b))
  have goodA : ∀ c, S (flip (flip x a) c) → good c := by
    intro c hc
    refine ⟨?_, fun hL hy => leaf_forces_D h hA hc hy hL⟩
    have : flip (flip (flip x a) b) c = flip (flip (flip x a) c) b := by flipeq
    rw [this]
    exact fun hs => hbA (Or.inr ⟨c, hc, hs⟩)
  have goodB : ∀ c, S (flip (flip x b) c) → good c := by
    intro c hc
    show ¬ S (flip (flip (flip x a) b) c) ∧
      (T (flip (flip (flip x a) b) c) → Z (flip (flip x a) b) → D (flip (flip x a) b))
    rw [hyB]
    refine ⟨?_, fun hL hy => leaf_forces_D h hB hc hy hL⟩
    have : flip (flip (flip x b) a) c = flip (flip (flip x b) c) a := by flipeq
    rw [this]
    exact fun hs => haB (Or.inr ⟨c, hc, hs⟩)
  -- three distinct good directions
  have three : ∃ c1 c2 c3, c1 ≠ c2 ∧ c1 ≠ c3 ∧ c2 ≠ c3 ∧ good c1 ∧ good c2 ∧ good c3 := by
    obtain ⟨a1, a2, ha12, ha1, ha2⟩ := h.Xtwo _ hA
    obtain ⟨b1, b2, hb12, hb1, hb2⟩ := h.Xtwo _ hB
    apply Classical.byContradiction
    intro hno
    apply hdiff
    intro c
    constructor
    · intro hc
      apply Classical.byContradiction
      intro hc'
      apply hno
      refine ⟨c, b1, b2, ?_, ?_, hb12, goodA c hc, goodB b1 hb1, goodB b2 hb2⟩
      · intro e; subst e; exact hc' hb1
      · intro e; subst e; exact hc' hb2
    · intro hc
      apply Classical.byContradiction
      intro hc'
      apply hno
      refine ⟨a1, a2, c, ha12, ?_, ?_, goodA a1 ha1, goodA a2 ha2, goodB c hc⟩
      · intro e; subst e; exact hc' ha1
      · intro e; subst e; exact hc' ha2
  obtain ⟨c1, c2, c3, h12, h13, h23, g1, g2, g3⟩ := three
  have hyS : ¬ S (flip (flip x a) b) := fun hs => hbA (Or.inl hs)
  rcases h.split _ hyS with hT | hZ
  · exact Or.inl hT
  · -- y ∈ Z: some leaf is not in Z, hence in T
    refine Or.inr ⟨?_, hZ⟩
    have leafT : ∀ c, good c → ¬ Z (flip (flip (flip x a) b) c) → D (flip (flip x a) b) := by
      intro c gc hz
      rcases h.split _ gc.1 with hT' | hZ'
      · exact gc.2 hT' hZ
      · exact absurd hZ' hz
    by_cases z1 : Z (flip (flip (flip x a) b) c1)
    · by_cases z2 : Z (flip (flip (flip x a) b) c2)
      · by_cases z3 : Z (flip (flip (flip x a) b) c3)
        · rcases h.degZ _ hZ c1 c2 c3 z1 z2 z3 with e | e | e
          · exact absurd e h12
          · exact absurd e h13
          · exact absurd e h23
        · exact leafT c3 g3 z3
      · exact leafT c2 g2 z2
    · exact leafT c1 g1 z1

/-! ### Return arms -/

/-- An arm from `s`: a non-backtracking walk `V₀,…,V_k` (`1 ≤ k ≤ 3`) in X with
first label `p` and further labels `q`, `b`, and a direction `ν` with `V₀ + ν = s`,
`s ∈ T`, `Vᵢ + ν ∈ Y` for `i < k` and `V_k + ν ∈ S`. -/
def Arm (S T X : Vtx n → Prop) (s : Vtx n) (p ν : Fin n) : Prop :=
  ∃ V0 : Vtx n, flip V0 ν = s ∧ T s ∧ X V0 ∧ X (flip V0 p) ∧ ¬ S (flip V0 ν) ∧
    ( S (flip (flip V0 p) ν)
    ∨ (∃ q, q ≠ p ∧ X (flip (flip V0 p) q) ∧ ¬ S (flip (flip V0 p) ν) ∧
        S (flip (flip (flip V0 p) q) ν))
    ∨ (∃ q b, q ≠ p ∧ b ≠ q ∧ X (flip (flip V0 p) q) ∧ X (flip (flip (flip V0 p) q) b) ∧
        ¬ S (flip (flip V0 p) ν) ∧ ¬ S (flip (flip (flip V0 p) q) ν) ∧
        S (flip (flip (flip (flip V0 p) q) b) ν)))

/-- The same arm written through its translates `x₁ = s + p`, `x₂ = x₁ + q`,
`x₃ = x₂ + b`, with `Vᵢ = xᵢ + ν`. -/
def ArmX (S T X : Vtx n → Prop) (s : Vtx n) (p ν : Fin n) : Prop :=
  T s ∧ ¬ S s ∧ X (flip s ν) ∧ X (flip (flip s p) ν) ∧
    ( S (flip s p)
    ∨ (∃ q, q ≠ p ∧ ¬ S (flip s p) ∧ X (flip (flip (flip s p) q) ν) ∧ S (flip (flip s p) q))
    ∨ (∃ q b, q ≠ p ∧ b ≠ q ∧ ¬ S (flip s p) ∧ ¬ S (flip (flip s p) q) ∧
        X (flip (flip (flip s p) q) ν) ∧ X (flip (flip (flip (flip s p) q) b) ν) ∧
        S (flip (flip (flip s p) q) b)))

theorem Arm.toX {s : Vtx n} {p ν : Fin n} (h : Arm S T X s p ν) : ArmX S T X s p ν := by
  obtain ⟨V0, rfl, hT, h0, h1, hs, hk⟩ := h
  have e0 : flip (flip V0 ν) ν = V0 := by flipeq
  have e1 : flip (flip (flip V0 ν) p) ν = flip V0 p := by flipeq
  have x1 : flip (flip V0 p) ν = flip (flip V0 ν) p := by flipeq
  refine ⟨hT, hs, by rw [e0]; exact h0, by rw [e1]; exact h1, ?_⟩
  rcases hk with hk | ⟨q, hqp, h2, hs1, hs2⟩ | ⟨q, b, hqp, hbq, h2, h3, hs1, hs2, hs3⟩
  · exact Or.inl (by rw [← x1]; exact hk)
  · refine Or.inr (Or.inl ⟨q, hqp, by rw [← x1]; exact hs1, ?_, ?_⟩)
    · have : flip (flip (flip (flip V0 ν) p) q) ν = flip (flip V0 p) q := by flipeq
      rw [this]; exact h2
    · have : flip (flip (flip V0 ν) p) q = flip (flip (flip V0 p) q) ν := by flipeq
      rw [this]; exact hs2
  · refine Or.inr (Or.inr ⟨q, b, hqp, hbq, by rw [← x1]; exact hs1, ?_, ?_, ?_, ?_⟩)
    · have : flip (flip (flip V0 ν) p) q = flip (flip (flip V0 p) q) ν := by flipeq
      rw [this]; exact hs2
    · have : flip (flip (flip (flip V0 ν) p) q) ν = flip (flip V0 p) q := by flipeq
      rw [this]; exact h2
    · have : flip (flip (flip (flip (flip V0 ν) p) q) b) ν = flip (flip (flip V0 p) q) b := by
        flipeq
      rw [this]; exact h3
    · have : flip (flip (flip (flip V0 ν) p) q) b = flip (flip (flip (flip V0 p) q) b) ν := by
        flipeq
      rw [this]; exact hs3

/-- **(C), first half.** At most two first labels occur at `s`. -/
theorem two_first_labels (h : Hyp S T Z D X) {s : Vtx n} {p1 p2 p3 ν1 ν2 ν3 : Fin n}
    (a1 : Arm S T X s p1 ν1) (a2 : Arm S T X s p2 ν2) (a3 : Arm S T X s p3 ν3) :
    p1 = p2 ∨ p1 = p3 ∨ p2 = p3 := by
  obtain ⟨hT, -, h01, h11, -⟩ := a1.toX
  obtain ⟨-, -, h02, h12, -⟩ := a2.toX
  obtain ⟨-, -, h03, h13, -⟩ := a3.toX
  have hK : K T Z D s := Or.inl hT
  have lab : ∀ (ν p : Fin n), X (flip (flip s p) ν) → S (flip (flip s ν) p) := by
    intro ν p hx
    have : flip (flip s ν) p = flip (flip s p) ν := by flipeq
    rw [this]; exact h.XS _ hx
  have s2 := (h.sameType s ν1 ν2 p2 hK h01 h02).2 (lab ν2 p2 h12)
  have s3 := (h.sameType s ν1 ν3 p3 hK h01 h03).2 (lab ν3 p3 h13)
  exact h.Xle _ h01 p1 p2 p3 (lab ν1 p1 h11) s2 s3

/-- Data of a length-three arm in translated form, for fixed `s, p, q`. -/
structure Arm3 (S X : Vtx n → Prop) (s : Vtx n) (p q b ν : Fin n) : Prop where
  hqp : q ≠ p
  hbq : b ≠ q
  ns : ¬ S s
  n1 : ¬ S (flip s p)
  n2 : ¬ S (flip (flip s p) q)
  V0 : X (flip s ν)
  V1 : X (flip (flip s p) ν)
  V2 : X (flip (flip (flip s p) q) ν)
  V3 : X (flip (flip (flip (flip s p) q) b) ν)
  x3 : S (flip (flip (flip s p) q) b)

theorem Arm3.nu_ne_p (h : Hyp S T Z D X) {s : Vtx n} {p q b ν : Fin n}
    (a : Arm3 S X s p q b ν) : ν ≠ p := by
  intro e; subst e
  have : flip (flip s ν) ν = s := by flipeq
  have h1 := h.XS _ a.V1
  rw [this] at h1; exact a.ns h1

theorem Arm3.nu_ne_q (h : Hyp S T Z D X) {s : Vtx n} {p q b ν : Fin n}
    (a : Arm3 S X s p q b ν) : ν ≠ q := by
  intro e; subst e
  have : flip (flip (flip s p) ν) ν = flip s p := by flipeq
  have h1 := h.XS _ a.V2
  rw [this] at h1; exact a.n1 h1

theorem Arm3.nu_ne_b (h : Hyp S T Z D X) {s : Vtx n} {p q b ν : Fin n}
    (a : Arm3 S X s p q b ν) : ν ≠ b := by
  intro e; subst e
  have : flip (flip (flip (flip s p) q) ν) ν = flip (flip s p) q := by flipeq
  have h1 := h.XS _ a.V3
  rw [this] at h1; exact a.n2 h1

/-- S-directions of `V₂ = x₂ + ν` are exactly `q` and `b`. -/
theorem Arm3.V2_dirs (h : Hyp S T Z D X) {s : Vtx n} {p q b ν : Fin n}
    (a : Arm3 S X s p q b ν) :
    S (flip (flip (flip (flip s p) q) ν) q) ∧ S (flip (flip (flip (flip s p) q) ν) b) := by
  constructor
  · have : flip (flip (flip (flip s p) q) ν) q = flip (flip s p) ν := by flipeq
    rw [this]; exact h.XS _ a.V1
  · have : flip (flip (flip (flip s p) q) ν) b = flip (flip (flip (flip s p) q) b) ν := by flipeq
    rw [this]; exact h.XS _ a.V3

/-- Forbidden directions at `V₂ = x₂ + ν` lie in `{p, q, b, ν}`. -/
theorem Arm3.F_V2 (h : Hyp S T Z D X) {s : Vtx n} {p q b ν c : Fin n}
    (a : Arm3 S X s p q b ν) (hc : F S (flip (flip (flip s p) q) ν) c) :
    c = p ∨ c = q ∨ c = b ∨ c = ν := by
  have ⟨d1, d2⟩ := a.V2_dirs h
  have hle := h.Xle _ a.V2
  rcases hc with hc | ⟨d, hd, hdc⟩
  · rcases dir_of_two hle (Ne.symm a.hbq) d1 d2 hc with e | e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl e))
  · rcases dir_of_two hle (Ne.symm a.hbq) d1 d2 hd with e | e
    · -- d = q: the S-neighbour is V₁, whose S-directions are p and q
      rw [e] at hdc
      have ev : flip (flip (flip (flip s p) q) ν) q = flip (flip s p) ν := by flipeq
      rw [ev] at hdc
      have p1 : S (flip (flip (flip s p) ν) p) := by
        have : flip (flip (flip s p) ν) p = flip s ν := by flipeq
        rw [this]; exact h.XS _ a.V0
      have p2 : S (flip (flip (flip s p) ν) q) := by
        have : flip (flip (flip s p) ν) q = flip (flip (flip s p) q) ν := by flipeq
        rw [this]; exact h.XS _ a.V2
      rcases dir_of_two (h.Xle _ a.V1) (Ne.symm a.hqp) p1 p2 hdc with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
    · -- d = b: the S-neighbour is V₃, whose S-directions are b and ν
      rw [e] at hdc
      have ev : flip (flip (flip (flip s p) q) ν) b = flip (flip (flip (flip s p) q) b) ν := by
        flipeq
      rw [ev] at hdc
      have p1 : S (flip (flip (flip (flip (flip s p) q) b) ν) b) := by
        have : flip (flip (flip (flip (flip s p) q) b) ν) b = flip (flip (flip s p) q) ν := by
          flipeq
        rw [this]; exact h.XS _ a.V2
      have p2 : S (flip (flip (flip (flip (flip s p) q) b) ν) ν) := by
        have : flip (flip (flip (flip (flip s p) q) b) ν) ν = flip (flip (flip s p) q) b := by
          flipeq
        rw [this]; exact a.x3
      rcases dir_of_two (h.Xle _ a.V3) (Ne.symm (a.nu_ne_b h)) p1 p2 hdc with e | e
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr e))

/-- One direction of the exchange: if `νⱼ ∈ F(V₂ᵢ)` then `νⱼ = bᵢ` and `νᵢ = bⱼ`. -/
theorem exchange_of_F (h : Hyp S T Z D X) {s : Vtx n} {p q bi bj νi νj : Fin n}
    (ai : Arm3 S X s p q bi νi) (aj : Arm3 S X s p q bj νj) (hν : νi ≠ νj)
    (hF : F S (flip (flip (flip s p) q) νi) νj) : νj = bi ∧ νi = bj := by
  have hji : νj = bi := by
    rcases ai.F_V2 h hF with e | e | e | e
    · exact absurd e (aj.nu_ne_p h)
    · exact absurd e (aj.nu_ne_q h)
    · exact e
    · exact absurd e.symm hν
  refine ⟨hji, ?_⟩
  -- V₂ⱼ = x₃ᵢ, and V₃ᵢ = x₃ᵢ + νᵢ is in S
  have hs : S (flip (flip (flip (flip s p) q) νj) νi) := by
    subst hji
    exact h.XS _ ai.V3
  have ⟨d1, d2⟩ := aj.V2_dirs h
  rcases dir_of_two (h.Xle _ aj.V2) (Ne.symm aj.hbq) d1 d2 hs with e | e
  · exact absurd e (ai.nu_ne_q h)
  · exact e

/-- **Exchange lemma.** Two length-three arms with different translations and
different last labels satisfy `νⱼ = bᵢ` and `νᵢ = bⱼ`.  Uses (A). -/
theorem exchange (h : Hyp S T Z D X) {s : Vtx n} {p q bi bj νi νj : Fin n}
    (ai : Arm3 S X s p q bi νi) (aj : Arm3 S X s p q bj νj) (hν : νi ≠ νj)
    (hb : bi ≠ bj) : νj = bi ∧ νi = bj := by
  -- the types of V₂ᵢ and V₂ⱼ differ
  have hdiff : ¬ ∀ c, (S (flip (flip (flip (flip s p) q) νi) c) ↔
      S (flip (flip (flip (flip s p) q) νj) c)) := by
    intro hall
    obtain ⟨d1, d2⟩ := ai.V2_dirs h
    obtain ⟨-, e2⟩ := aj.V2_dirs h
    rcases h.Xle _ ai.V2 q bi bj d1 d2 ((hall bj).2 e2) with e | e | e
    · exact ai.hbq e.symm
    · exact aj.hbq e.symm
    · exact hb e
  by_cases hF1 : F S (flip (flip (flip s p) q) νi) νj
  · exact exchange_of_F h ai aj hν hF1
  by_cases hF2 : F S (flip (flip (flip s p) q) νj) νi
  · have := exchange_of_F h aj ai (Ne.symm hν) hF2
    exact ⟨this.2, this.1⟩
  -- otherwise (A) puts the second corner in K, contradicting (4)
  have hK := corner_in_K h ai.V2 aj.V2 hdiff hF1 hF2
  exfalso
  apply hdiff
  intro c
  have st := h.sameType _ νj νi c hK
  have e1 : flip (flip (flip (flip (flip s p) q) νi) νj) νj = flip (flip (flip s p) q) νi := by
    flipeq
  have e2 : flip (flip (flip (flip (flip s p) q) νi) νj) νi = flip (flip (flip s p) q) νj := by
    flipeq
  rw [e1, e2] at st
  exact st ai.V2 aj.V2

/-- After a first step into Y, an arm continues with a second label `q`, and either
stops at `x₂ ∈ S` or is a length-three arm. -/
theorem ArmX.cont {s : Vtx n} {p ν : Fin n} (a : ArmX S T X s p ν) (hx1 : ¬ S (flip s p)) :
    ∃ q, q ≠ p ∧ X (flip (flip (flip s p) q) ν) ∧
      (S (flip (flip s p) q) ∨ ∃ b, Arm3 S X s p q b ν) := by
  obtain ⟨-, hs, h0, h1, hk⟩ := a
  rcases hk with hk | ⟨q, hqp, -, h2, hs2⟩ | ⟨q, b, hqp, hbq, n1, n2, h2, h3, hs3⟩
  · exact absurd hk hx1
  · exact ⟨q, hqp, h2, Or.inl hs2⟩
  · exact ⟨q, hqp, h2, Or.inr ⟨b, ⟨hqp, hbq, hs, n1, n2, h0, h1, h2, h3, hs3⟩⟩⟩

/-- The second label is common to all arms once `x₁ ∈ K`. -/
theorem same_q (h : Hyp S T Z D X) {s : Vtx n} {p νi νj qi qj : Fin n}
    (hK1 : K T Z D (flip s p)) (h0i : X (flip s νi))
    (h1i : X (flip (flip s p) νi)) (h1j : X (flip (flip s p) νj))
    (hqi : qi ≠ p) (hqj : qj ≠ p)
    (h2i : X (flip (flip (flip s p) qi) νi)) (h2j : X (flip (flip (flip s p) qj) νj)) :
    qi = qj := by
  have d1 : S (flip (flip (flip s p) νi) p) := by
    have : flip (flip (flip s p) νi) p = flip s νi := by flipeq
    rw [this]; exact h.XS _ h0i
  have d2 : S (flip (flip (flip s p) νi) qi) := by
    have : flip (flip (flip s p) νi) qi = flip (flip (flip s p) qi) νi := by flipeq
    rw [this]; exact h.XS _ h2i
  have d3 : S (flip (flip (flip s p) νi) qj) := by
    apply (h.sameType _ νi νj qj hK1 h1i h1j).2
    have : flip (flip (flip s p) νj) qj = flip (flip (flip s p) qj) νj := by flipeq
    rw [this]; exact h.XS _ h2j
  rcases h.Xle _ h1i p qi qj d1 d2 d3 with e | e | e
  · exact absurd e.symm hqi
  · exact absurd e.symm hqj
  · exact e

/-- Three length-three arms with common `s, p, q` and pairwise distinct
translations cannot exist.  The case of a common last label uses `degS` at the
terminal vertex `x₃`; otherwise the exchange lemma applies. -/
theorem three_arm3 (h : Hyp S T Z D X) (degS : ∀ v, S v → AtMostTwo S v)
    {s : Vtx n} {p q b1 b2 b3 ν1 ν2 ν3 : Fin n}
    (a1 : Arm3 S X s p q b1 ν1) (a2 : Arm3 S X s p q b2 ν2) (a3 : Arm3 S X s p q b3 ν3) :
    ν1 = ν2 ∨ ν1 = ν3 ∨ ν2 = ν3 := by
  by_cases e12 : ν1 = ν2
  · exact Or.inl e12
  by_cases e13 : ν1 = ν3
  · exact Or.inr (Or.inl e13)
  by_cases e23 : ν2 = ν3
  · exact Or.inr (Or.inr e23)
  exfalso
  by_cases b12 : b1 = b2
  · by_cases b13 : b1 = b3
    · subst b12; subst b13
      rcases degS _ a1.x3 ν1 ν2 ν3 (h.XS _ a1.V3) (h.XS _ a2.V3) (h.XS _ a3.V3) with e | e | e
      · exact e12 e
      · exact e13 e
      · exact e23 e
    · have x13 := exchange h a1 a3 e13 b13
      have x23 := exchange h a2 a3 e23 (by rw [← b12]; exact b13)
      exact e12 (x13.2.trans (x23.2.symm))
  · have x12 := exchange h a1 a2 e12 b12
    by_cases b31 : b3 = b1
    · have x23 := exchange h a2 a3 e23 (by rw [b31]; exact Ne.symm b12)
      exact e13 (x12.2.trans x23.1.symm)
    · have x13 := exchange h a1 a3 e13 (Ne.symm b31)
      exact e23 (x12.1.trans x13.1.symm)

/-- **(B)** For fixed `s` and first label `p`, among any three arms two have the
same translating direction: at most two directions `ν` occur. -/
theorem two_translations (h : Hyp S T Z D X) (degS : ∀ v, S v → AtMostTwo S v)
    {s : Vtx n} {p ν1 ν2 ν3 : Fin n}
    (a1 : Arm S T X s p ν1) (a2 : Arm S T X s p ν2) (a3 : Arm S T X s p ν3) :
    ν1 = ν2 ∨ ν1 = ν3 ∨ ν2 = ν3 := by
  have A1 := a1.toX
  have A2 := a2.toX
  have A3 := a3.toX
  obtain ⟨hT, -, h01, h11, -⟩ := A1
  obtain ⟨-, -, h02, h12, -⟩ := A2
  obtain ⟨-, -, h03, h13, -⟩ := A3
  by_cases hx1 : S (flip s p)
  · -- all arms have length one; the terminal vertex x₁ has ≤ 2 S-neighbours
    exact degS _ hx1 ν1 ν2 ν3 (h.XS _ h11) (h.XS _ h12) (h.XS _ h13)
  -- x₁ ∈ K: it is in T, or in Z and then in D by the first cover
  have hK1 : K T Z D (flip s p) := by
    rcases h.split _ hx1 with hT1 | hZ1
    · exact Or.inl hT1
    · refine Or.inr ⟨?_, hZ1⟩
      rcases h.cover1 s ν1 p hT (h.XS _ h01) hZ1 with hd | hd
      · exact absurd hd (h.XD _ h01)
      · exact hd
  obtain ⟨q1, hq1, h21, k1⟩ := a1.toX.cont hx1
  obtain ⟨q2, hq2, h22, k2⟩ := a2.toX.cont hx1
  obtain ⟨q3, hq3, h23, k3⟩ := a3.toX.cont hx1
  have e2 : q2 = q1 := same_q h hK1 h02 h12 h11 hq2 hq1 h22 h21
  have e3 : q3 = q1 := same_q h hK1 h03 h13 h11 hq3 hq1 h23 h21
  subst q2; subst q3
  by_cases hx2 : S (flip (flip s p) q1)
  · -- all arms stop at x₂, which has ≤ 2 S-neighbours
    exact degS _ hx2 ν1 ν2 ν3 (h.XS _ h21) (h.XS _ h22) (h.XS _ h23)
  obtain ⟨b1, c1⟩ := k1.resolve_left hx2
  obtain ⟨b2, c2⟩ := k2.resolve_left hx2
  obtain ⟨b3, c3⟩ := k3.resolve_left hx2
  exact three_arm3 h degS c1 c2 c3

/-! ### Counting pairs -/

/-- A duplicate-free list in which no three members are pairwise distinct has
length at most two. -/
theorem length_le_two {γ : Type} (l : List γ) (hnd : l.Pairwise (· ≠ ·))
    (h : ∀ x ∈ l, ∀ y ∈ l, ∀ z ∈ l, x = y ∨ x = z ∨ y = z) : l.length ≤ 2 := by
  match l, hnd, h with
  | [], _, _ => simp
  | [_], _, _ => simp
  | [_, _], _, _ => simp
  | x :: y :: z :: rest, hnd, h =>
    exfalso
    have hxy : x ≠ y := List.rel_of_pairwise_cons hnd (by simp)
    have hxz : x ≠ z := List.rel_of_pairwise_cons hnd (by simp)
    have hyz : y ≠ z := List.rel_of_pairwise_cons (List.Pairwise.of_cons hnd) (by simp)
    rcases h x (by simp) y (by simp) z (by simp) with e | e | e
    · exact hxy e
    · exact hxz e
    · exact hyz e

theorem pairwise_filter {γ : Type} (P : γ → Bool) :
    ∀ l : List γ, l.Pairwise (· ≠ ·) → (l.filter P).Pairwise (· ≠ ·)
  | [], _ => by simp
  | a :: l, h => by
    have ih := pairwise_filter P l (List.Pairwise.of_cons h)
    rw [List.filter_cons]
    split
    · refine List.Pairwise.cons ?_ ih
      intro b hb
      exact List.rel_of_pairwise_cons h (List.mem_filter.1 hb).1
    · exact ih

theorem length_filter_split {γ : Type} (P : γ → Bool) :
    ∀ l : List γ, l.length = (l.filter P).length + (l.filter (fun x => !P x)).length
  | [] => by simp
  | a :: l => by
    have ih := length_filter_split P l
    cases hp : P a <;> simp [hp] <;> omega

/-- Abstract counting: if among any three members two share the first
component, and among any three with a common first component two share the
second, a duplicate-free list of pairs has length at most four. -/
theorem pairs_le_four {α β : Type} [DecidableEq α] (l : List (α × β))
    (hnd : l.Pairwise (· ≠ ·))
    (h1 : ∀ x ∈ l, ∀ y ∈ l, ∀ z ∈ l, x.1 = y.1 ∨ x.1 = z.1 ∨ y.1 = z.1)
    (h2 : ∀ x ∈ l, ∀ y ∈ l, ∀ z ∈ l, x.1 = y.1 → x.1 = z.1 →
      x.2 = y.2 ∨ x.2 = z.2 ∨ y.2 = z.2) : l.length ≤ 4 := by
  match l with
  | [] => simp
  | e :: rest =>
    -- members with the same first component are determined up to two choices
    have same : ∀ m : List (α × β), m.Pairwise (· ≠ ·) → (∀ x ∈ m, x ∈ e :: rest) →
        (∀ x ∈ m, ∀ y ∈ m, x.1 = y.1) → m.length ≤ 2 := by
      intro m hm hsub hfst
      apply length_le_two m hm
      intro x hx y hy z hz
      have exy := hfst x hx y hy
      have exz := hfst x hx z hz
      have eyz := hfst y hy z hz
      rcases h2 x (hsub x hx) y (hsub y hy) z (hsub z hz) exy exz with e | e | e
      · exact Or.inl (Prod.ext exy e)
      · exact Or.inr (Or.inl (Prod.ext exz e))
      · exact Or.inr (Or.inr (Prod.ext eyz e))
    let P : α × β → Bool := fun x => decide (x.1 = e.1)
    have hA := same ((e :: rest).filter P) (pairwise_filter P _ hnd)
      (fun x hx => (List.mem_filter.1 hx).1) (by
        intro x hx y hy
        have := (List.mem_filter.1 hx).2
        have := (List.mem_filter.1 hy).2
        simp_all [P])
    have hB := same ((e :: rest).filter (fun x => !P x)) (pairwise_filter _ _ hnd)
      (fun x hx => (List.mem_filter.1 hx).1) (by
        intro x hx y hy
        have hx' := (List.mem_filter.1 hx).2
        have hy' := (List.mem_filter.1 hy).2
        simp only [P, Bool.not_eq_true', decide_eq_false_iff_not] at hx' hy'
        rcases h1 e (by simp) x (List.mem_filter.1 hx).1 y (List.mem_filter.1 hy).1 with
          e1 | e1 | e1
        · exact absurd e1.symm hx'
        · exact absurd e1.symm hy'
        · exact e1)
    have := length_filter_split P (e :: rest)
    omega

/-- **(C)** Any duplicate-free list of pairs `(p, ν)` realised by arms from `s`
has length at most four. -/
theorem arm_pairs_le_four (h : Hyp S T Z D X) (degS : ∀ v, S v → AtMostTwo S v)
    (s : Vtx n) (l : List (Fin n × Fin n)) (hnd : l.Nodup)
    (harm : ∀ e ∈ l, Arm S T X s e.1 e.2) : l.length ≤ 4 := by
  apply pairs_le_four l hnd
  · intro x hx y hy z hz
    exact two_first_labels h (harm x hx) (harm y hy) (harm z hz)
  · intro x hx y hy z hz exy exz
    have ay := harm y hy
    have az := harm z hz
    rw [← exy] at ay
    rw [← exz] at az
    exact two_translations h degS (harm x hx) ay az


/-! ### Explicit finite configurations

Sets are given by lists of vertices.  `Cert` is a decidable finite certificate
that implies every field of `Hyp`; it is checked by `decide` on the concrete
lists, produced and independently brute-force checked by
research/search/snake-window/arm_controls.py. -/

instance instDecEqVtx {n : Nat} : DecidableEq (Vtx n) := fun f g =>
  decidable_of_iff (∀ i, f i = g i) ⟨fun h => funext h, fun h _ => h ▸ rfl⟩

instance {n : Nat} (P : Vtx n → Prop) [DecidablePred P] (v : Vtx n) :
    Decidable (AtMostTwo P v) := by
  unfold AtMostTwo; infer_instance

/-- The vertex with binary code `c` (bit `i` = coordinate `i`). -/
def mk {n : Nat} (c : Nat) : Vtx n := fun i => c.testBit i.val

/-- Sets from lists: `T = Y \ Z`. -/
def inL {n : Nat} (l : List Nat) (v : Vtx n) : Prop := v ∈ l.map mk
instance {n : Nat} (l : List Nat) : DecidablePred (inL (n := n) l) := fun v => by
  unfold inL; infer_instance

def Tof {n : Nat} (Sl Zl : List Nat) (v : Vtx n) : Prop := ¬ inL Sl v ∧ ¬ inL Zl v
instance {n : Nat} (Sl Zl : List Nat) : DecidablePred (Tof (n := n) Sl Zl) := fun v => by
  unfold Tof; infer_instance

def Cert (n : Nat) (Sl Xl Zl Dl : List Nat) : Prop :=
  let S := inL (n := n) Sl
  let X := inL (n := n) Xl
  let Z := inL (n := n) Zl
  let D := inL (n := n) Dl
  (∀ v ∈ Xl.map mk, S v ∧ ¬ D v ∧ AtMostTwo S v ∧
      (∃ a b : Fin n, a ≠ b ∧ S (flip v a) ∧ S (flip v b)) ∧
      (∀ a, S (flip v a) → ¬ D (flip v a)) ∧
      (∀ a, (Tof Sl Zl (flip v a) ∨ (D (flip v a) ∧ Z (flip v a))) →
        ∀ b, X (flip (flip v a) b) → ∀ c, (S (flip v c) ↔ S (flip (flip (flip v a) b) c)))) ∧
  (∀ z ∈ Zl.map mk, ¬ S z ∧ AtMostTwo Z z ∧
      ∀ b a : Fin n, Tof Sl Zl (flip z b) → S (flip (flip z b) a) → D (flip (flip z b) a) ∨ D z)

theorem hyp_of_cert {n : Nat} {Sl Xl Zl Dl : List Nat} (c : Cert n Sl Xl Zl Dl) :
    Hyp (inL Sl) (Tof Sl Zl) (inL Zl) (inL Dl) (inL (n := n) Xl) := by
  obtain ⟨cX, cZ⟩ := c
  refine ⟨fun v hv => (cX v hv).1, fun v hv => (cX v hv).2.2.2.1,
    fun v hv => (cX v hv).2.2.1, fun v hv => hv.1, ?_, ?_, fun v hv => (cX v hv).2.1,
    fun v a hv => (cX v hv).2.2.2.2.1 a, ?_, fun v hv => (cZ v hv).2.1⟩
  · intro v
    constructor
    · intro hz; exact ⟨(cZ v hz).1, fun ht => ht.2 hz⟩
    · intro ⟨hs, ht⟩
      exact Classical.byContradiction fun hz => ht ⟨hs, hz⟩
  · intro L a b hT hS hZ
    have key := (cZ (flip L b) hZ).2.2 b a
    have e : flip (flip L b) b = L := by flipeq
    rw [e] at key
    exact key hT hS
  · intro x a b c hK hXa hXb
    have key := (cX (flip x a) hXa).2.2.2.2.2 a
    have e : flip (flip x a) a = x := by flipeq
    rw [e] at key
    exact key hK b hXb c

/-- Control configuration in the 7-cube (pattern (5,5,5)): s = 0, p = e₀, q = e₁,
ν ∈ {e₂, e₃, e₄}, common last label b = e₅. -/
def ctlS : List Nat := [4, 5, 7, 8, 9, 11, 16, 17, 19, 33, 35, 39, 43, 51, 68, 72, 80]
def ctlX : List Nat := [4, 5, 7, 8, 9, 11, 16, 17, 19, 39, 43, 51]
def ctlZ : List Nat := [6, 10, 15, 18, 23, 27, 36, 37, 38, 40, 41, 42, 47, 48, 49, 50, 55, 59,
  70, 74, 82]
def ctlD : List Nat := [15, 23, 27, 33, 36, 38, 40, 42, 48, 50, 70, 74, 82]

theorem ctl_cert : Cert 7 ctlS ctlX ctlZ ctlD := by
  unfold Cert; decide +kernel

/-- **Control.** Without the degree bound on S (here it fails only at the
terminal vertex x₃ = e₀+e₁+e₅, code 35), conclusion (B) is false: all other
hypotheses hold and three arms from `s` with first label `p` have three
distinct directions. -/
theorem control_no_terminal_degree :
    ∃ (S T Z D X : Vtx 7 → Prop) (s : Vtx 7) (p ν1 ν2 ν3 : Fin 7),
      Hyp S T Z D X ∧ Arm S T X s p ν1 ∧ Arm S T X s p ν2 ∧ Arm S T X s p ν3 ∧
      ν1 ≠ ν2 ∧ ν1 ≠ ν3 ∧ ν2 ≠ ν3 ∧
      ¬ AtMostTwo S (mk 35) ∧ (∀ v, S v → v ≠ mk 35 → AtMostTwo S v) := by
  refine ⟨inL ctlS, Tof ctlS ctlZ, inL ctlZ, inL ctlD, inL ctlX, mk 0, 0, 2, 3, 4,
    hyp_of_cert ctl_cert, ?_, ?_, ?_, by decide, by decide, by decide, by decide +kernel, ?_⟩
  · exact ⟨mk 4, by decide, by decide +kernel, by decide, by decide, by decide,
      Or.inr (Or.inr ⟨1, 5, by decide +kernel⟩)⟩
  · exact ⟨mk 8, by decide, by decide +kernel, by decide, by decide, by decide,
      Or.inr (Or.inr ⟨1, 5, by decide +kernel⟩)⟩
  · exact ⟨mk 16, by decide, by decide +kernel, by decide, by decide, by decide,
      Or.inr (Or.inr ⟨1, 5, by decide +kernel⟩)⟩
  · have hall : ∀ v ∈ ctlS.map (mk (n := 7)), v ≠ mk 35 → AtMostTwo (inL ctlS) v := by
      decide +kernel
    exact fun v hv hne => hall v hv hne

/-- **Non-vacuity.** A configuration satisfying every hypothesis, including the
degree bound on all of S, with a length-three arm. -/
def insS : List Nat := [4, 5, 7, 33, 35, 39, 68]
def insX : List Nat := [4, 5, 7, 39]
def insZ : List Nat := [6, 36, 37, 38, 70]
def insD : List Nat := [33, 36, 38, 70]

theorem ins_cert : Cert 7 insS insX insZ insD := by
  unfold Cert; decide +kernel

theorem instance_nonvacuous :
    ∃ (S T Z D X : Vtx 7 → Prop) (s : Vtx 7) (p ν : Fin 7),
      Hyp S T Z D X ∧ (∀ v, S v → AtMostTwo S v) ∧ Arm S T X s p ν := by
  refine ⟨inL insS, Tof insS insZ, inL insZ, inL insD, inL insX, mk 0, 0, 2,
    hyp_of_cert ins_cert, ?_, ?_⟩
  · have hall : ∀ v ∈ insS.map (mk (n := 7)), AtMostTwo (inL insS) v := by decide +kernel
    exact fun v hv => hall v hv
  · exact ⟨mk 4, by decide, by decide +kernel, by decide, by decide, by decide,
      Or.inr (Or.inr ⟨1, 5, by decide +kernel⟩)⟩
end
end SnakeReturnArm
