import Init
import AutoMath.CyclicNestedLinear

/-!
# Cyclic nested matchings against monotone paths: every b ≠ 4

R_cyc(M^nest_{2k}, P^mon_b) is the least N such that every red/blue colouring of
the edges of K_N, with the points 0, …, N−1 in cyclic order, has a red cyclic
k-nest (`RedNest`) or a blue clockwise path on b points (`Blue`).
Conjecture 4.32 of Bašić–Damnjanović–Stevanović–Stošić (arXiv:2604.16188) gives
k(b−1)+1 for odd k. Kucheriya–Petr–Yan (arXiv:2611.08375, Prop. 3.9) proved the
lower bound (`CyclicNestedOdd.lower`).

This file proves the upper bound k(b−1)+1 for every k ≥ 1 and every b ≥ 5, and
2k+1 for b = 3. With the lower bound this gives the exact value for odd k ≥ 3 and
every b ≥ 3 except b = 4.

* b = 3 (`upper_three`). Two blue edges at one vertex form a blue clockwise path
  on 3 points. So the blue edges form a matching. The chords {x, y} with
  x + y ≡ 2c (mod 2k+1) form a cyclic k-nest for each c. The 2k+1 classes are
  disjoint, so if each one held a blue chord the blue matching would have
  2(2k+1) endpoints.
* b ≥ 5 (`upper_big`). Cut at 0 and label each point by the longest blue
  increasing path ending there (labels 1, …, b−1). A pair u < v with
  label u ≥ label v is red. Take four labels c1 < c2 < c3 < c4 and two cuts
  m ≤ m', so X = [0,m), Y = [m,m'), Z = [m',N). There are two cyclic nests:
  - c1-pairs inside X, then pairs from {c3,c4} in Y to {c1,c2,c3} in Z;
  - pairs from {c2,c3,c4} in X to {c1,c2} in Y, then c4-pairs inside Z.
  Walking the two cuts forward (`path`) balances both cross terms to within one.
  Then the four labels occur at most 4k times in total (`count4`). Averaging
  over the labels (`avg`) gives N ≤ k(b−1).
-/

namespace AutoMath.CyclicNestedOddAll

open AutoMath.CyclicNestedSixCore (Colour SymmetricOn Cyclic Increasing Steps Blue Graph label
  label_spec blue_of_label)
open AutoMath.CyclicNestedLinear (cnt cnt_succ cnt_split cnt_le cnt_mono cnt_congr cnt_and
  cnt_zero cnt_empty cnt_true Nest matching equal_nest Free RedNest free_of_no_red forced_red)

/-! ### b = 3 -/

/-- Reduce x < 2N modulo N. -/
def red (N x : Nat) : Nat := if x < N then x else x - N

theorem red_mod {N x : Nat} (h : x < 2*N) : x % N = red N x := by
  unfold red
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem red_cases (N x : Nat) : (red N x = x ∧ x < N) ∨ (red N x + N = x ∧ N ≤ x) := by
  unfold red
  split
  · exact .inl ⟨rfl, ‹_›⟩
  · exact .inr ⟨by omega, by omega⟩

theorem red_lt {N x : Nat} (h : x < 2*N) : red N x < N := by
  unfold red; split <;> omega

/-- Two blue edges at one vertex give a blue clockwise path on three points. -/
theorem blue_two {N : Nat} {R : Colour} (hR : SymmetricOn N R) (nb : ¬ Blue N 3 R) {v x y : Nat}
    (hv : v < N) (hx : x < N) (hy : y < N) (d1 : v ≠ x) (d2 : v ≠ y) (d3 : x ≠ y)
    (ex : R v x = false) (ey : R v y = false) : False := by
  have path : ∀ p q, p < N → q < N → p ≠ v → q ≠ v → p ≠ q → R v p = false →
      R v q = false → red N (v + (N - p)) < red N (q + (N - p)) → False := by
    intro p q hp hq e1 e2 e3 fp fq o
    apply nb
    refine ⟨fun i => if i.val = 0 then p else if i.val = 1 then v else q, N - p, ⟨?_, ?_⟩, ?_⟩
    · intro i; dsimp only; split
      · exact hp
      · split
        · exact hv
        · exact hq
    · intro ⟨i, hi⟩ ⟨j, hj⟩ hij
      change i < j at hij
      have rp : red N (p + (N - p)) = 0 := by unfold red; split <;> omega
      have rv : 0 < red N (v + (N - p)) := by unfold red; split <;> omega
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;>
        rcases (show j = 1 ∨ j = 2 by omega) with rfl|rfl <;> (try omega) <;>
        simp only [show (1:Nat) ≠ 0 by decide, show (2:Nat) ≠ 0 by decide,
          show (2:Nat) ≠ 1 by decide, ite_true, ite_false] <;>
        rw [red_mod (by omega), red_mod (by omega)] <;> omega
    · intro ⟨i, hi⟩ h
      change i + 1 < 3 at h
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
      · simp only [show (0:Nat) + 1 = 1 by rfl, show (1:Nat) ≠ 0 by decide, ite_true, ite_false]
        rw [hR p v hp hv]; exact fp
      · simp only [show (1:Nat) + 1 = 2 by rfl, show (1:Nat) ≠ 0 by decide,
          show (2:Nat) ≠ 0 by decide, show (2:Nat) ≠ 1 by decide, ite_true, ite_false]
        exact fq
  by_cases o : red N (v + (N - x)) < red N (y + (N - x))
  · exact path x y hx hy (Ne.symm d1) (Ne.symm d2) d3 ex ey o
  · apply path y x hy hx (Ne.symm d2) (Ne.symm d1) (Ne.symm d3) ey ex
    have := red_cases N (v + (N - x)); have := red_cases N (y + (N - x))
    have := red_cases N (v + (N - y)); have := red_cases N (x + (N - y))
    omega

/-- b = 3: every colouring of 2k+1 points has a red cyclic k-nest or a blue
clockwise path on 3 points. -/
theorem upper_three (k : Nat) (hk : 1 ≤ k) (R : Colour) (hR : SymmetricOn (2*k+1) R) :
    RedNest k (2*k+1) R ∨ Blue (2*k+1) 3 R := by
  by_cases nb : Blue (2*k+1) 3 R
  · exact .inr nb
  left
  apply Classical.byContradiction
  intro no
  have ex : ∀ c, ∃ i, c < 2*k+1 → i < k ∧
      R (red (2*k+1) (c+1+i)) (red (2*k+1) (c+2*k-i)) = false := by
    intro c
    by_cases hc : c < 2*k+1
    · apply Classical.byContradiction
      intro h
      have all : ∀ i, i < k → R (red (2*k+1) (c+1+i)) (red (2*k+1) (c+2*k-i)) = true := by
        intro i hi
        cases e : R (red (2*k+1) (c+1+i)) (red (2*k+1) (c+2*k-i))
        · exact absurd ⟨i, fun _ => ⟨hi, e⟩⟩ h
        · rfl
      apply no
      refine ⟨fun i => red (2*k+1) (c+1+i.val), 2*k+1 - (c+1),
        ⟨fun i => red_lt (by have := i.isLt; omega), fun i j hij => ?_⟩, fun i => ?_⟩
      · have := j.isLt
        change i.val < j.val at hij
        dsimp only
        have := red_cases (2*k+1) (c+1+i.val); have := red_cases (2*k+1) (c+1+j.val)
        rw [red_mod (by omega), red_mod (by omega)]
        have := red_cases (2*k+1) (red (2*k+1) (c+1+i.val) + (2*k+1 - (c+1)))
        have := red_cases (2*k+1) (red (2*k+1) (c+1+j.val) + (2*k+1 - (c+1)))
        omega
      · have hi := i.isLt
        have hrev : i.rev.val = 2*k-1-i.val := by rw [Fin.val_rev]; omega
        show R (red (2*k+1) (c+1+i.val)) (red (2*k+1) (c+1+i.rev.val)) = true
        rw [hrev]
        by_cases lo : i.val < k
        · have := all i.val lo
          rw [show c + 1 + (2*k-1-i.val) = c + 2*k - i.val by omega]
          exact this
        · have := all (2*k-1-i.val) (by omega)
          rw [show c + 1 + i.val = c + 2*k - (2*k-1-i.val) by omega,
            hR _ _ (red_lt (by omega)) (red_lt (by omega))]
          exact this
    · exact ⟨0, fun h => absurd h hc⟩
  let N := 2*k+1
  let I : Nat → Nat := fun c => Classical.choose (ex c)
  have hI : ∀ c, c < N → I c < k ∧ R (red N (c+1+I c)) (red N (c+2*k-I c)) = false :=
    fun c hc => Classical.choose_spec (ex c) hc
  let a : Nat → Nat := fun c => red N (c+1+I c)
  let b : Nat → Nat := fun c => red N (c+2*k-I c)
  have ab : ∀ c, c < N → a c < N ∧ b c < N ∧ a c ≠ b c ∧ R (a c) (b c) = false ∧
      R (b c) (a c) = false ∧ I c < k ∧
      ((a c = c+1+I c ∧ c+1+I c < N) ∨ (a c + N = c+1+I c ∧ N ≤ c+1+I c)) ∧
      ((b c = c+2*k-I c ∧ c+2*k-I c < N) ∨ (b c + N = c+2*k-I c ∧ N ≤ c+2*k-I c)) := by
    intro c hc
    obtain ⟨h5, hf⟩ := hI c hc
    have a1 : a c < N := red_lt (by omega)
    have b1 : b c < N := red_lt (by omega)
    have ca := red_cases N (c+1+I c)
    have cb := red_cases N (c+2*k-I c)
    refine ⟨a1, b1, ?_, hf, by rw [hR _ _ b1 a1]; exact hf, h5, ca, cb⟩
    show red N (c+1+I c) ≠ red N (c+2*k-I c)
    omega
  have injA : ∀ c c', c < N → c' < N → a c = a c' → c = c' := by
    intro c c' hc hc' e
    obtain ⟨a1, b1, n1, r1, s1, i1, ca1, cb1⟩ := ab c hc
    obtain ⟨a2, b2, n2, r2, s2, i2, ca2, cb2⟩ := ab c' hc'
    by_cases eb : b c = b c'
    · omega
    · exfalso
      exact blue_two hR nb a1 b1 b2 n1 (by rw [e]; exact n2) eb r1 (by rw [e]; exact r2)
  have injB : ∀ c c', c < N → c' < N → b c = b c' → c = c' := by
    intro c c' hc hc' e
    obtain ⟨a1, b1, n1, r1, s1, i1, ca1, cb1⟩ := ab c hc
    obtain ⟨a2, b2, n2, r2, s2, i2, ca2, cb2⟩ := ab c' hc'
    by_cases ea : a c = a c'
    · omega
    · exfalso
      exact blue_two hR nb b1 a1 a2 (Ne.symm n1) (by rw [e]; exact Ne.symm n2) ea s1
        (by rw [e]; exact s2)
  have disj : ∀ c c', c < N → c' < N → a c ≠ b c' := by
    intro c c' hc hc' e
    obtain ⟨a1, b1, n1, r1, s1, i1, ca1, cb1⟩ := ab c hc
    obtain ⟨a2, b2, n2, r2, s2, i2, ca2, cb2⟩ := ab c' hc'
    by_cases eb : b c = a c'
    · have : c = c' := by omega
      subst this
      exact n1 e
    · exact blue_two hR nb a1 b1 a2 n1 (by rw [e]; exact Ne.symm n2) eb r1
        (by rw [e]; exact s2)
  let l := (List.range N).map a ++ (List.range N).map b
  have nd : l.Nodup := by
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.Nodup, List.pairwise_map]
      exact List.Pairwise.imp_of_mem (fun hx hy hne e =>
        hne (injA _ _ (List.mem_range.1 hx) (List.mem_range.1 hy) e)) List.nodup_range
    · rw [List.Nodup, List.pairwise_map]
      exact List.Pairwise.imp_of_mem (fun hx hy hne e =>
        hne (injB _ _ (List.mem_range.1 hx) (List.mem_range.1 hy) e)) List.nodup_range
    · intro p hp q hq
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp
      obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hq
      exact disj c c' (List.mem_range.1 hc) (List.mem_range.1 hc')
  have sub : l ⊆ List.range N := by
    intro p hp
    rcases List.mem_append.1 hp with h|h
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
      exact List.mem_range.2 (ab c (List.mem_range.1 hc)).1
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
      exact List.mem_range.2 (ab c (List.mem_range.1 hc)).2.1
  have := nd.length_le_of_subset sub
  simp [l] at this
  omega

/-! ### Counting tools -/

theorem cnt_disj {P Q : Nat → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ i, P i → ¬ Q i) (lo hi : Nat) :
    cnt (fun i => P i ∨ Q i) lo hi = cnt P lo hi + cnt Q lo hi := by
  induction hi with
  | zero => rfl
  | succ n ih =>
    rw [cnt_succ, cnt_succ P, cnt_succ Q, ih]
    have := h n
    by_cases hl : lo ≤ n <;> by_cases hp : P n <;> by_cases hq : Q n <;>
      simp only [hl, hp, hq, and_true, and_false, or_true,
        or_false, ite_true, ite_false] <;> (try exact absurd hq (h n hp)) <;> omega

/-- One more point changes a count by at most one. -/
theorem cnt_step_hi (P : Nat → Prop) [DecidablePred P] (lo n : Nat) :
    cnt P lo n ≤ cnt P lo (n+1) ∧ cnt P lo (n+1) ≤ cnt P lo n + 1 := by
  rw [cnt_succ]; split <;> omega

theorem cnt_step_lo (P : Nat → Prop) [DecidablePred P] {lo hi : Nat} (h : lo < hi) :
    cnt P (lo+1) hi ≤ cnt P lo hi ∧ cnt P lo hi ≤ cnt P (lo+1) hi + 1 := by
  have := cnt_split P (lo := lo) (mid := lo+1) (hi := hi) (by omega) (by omega)
  have := cnt_le P lo (lo+1)
  omega

theorem cnt_mono_hi (P : Nat → Prop) [DecidablePred P] {lo a b : Nat} (h₁ : lo ≤ a) (h₂ : a ≤ b) :
    cnt P lo a ≤ cnt P lo b := by
  have := cnt_split P h₁ h₂; omega

/-! ### The two cuts -/

section path
variable (H M Mp Ll : Nat → Prop) [DecidablePred H] [DecidablePred M] [DecidablePred Mp]
  [DecidablePred Ll] (N : Nat)

/-- Advance the second cut until the count of H in [a, m') reaches the count of M
in [m', N). It then exceeds it by at most one. -/
theorem walk (a : Nat) : ∀ d m', N - m' = d → m' ≤ N → cnt H a m' ≤ cnt M m' N + 1 →
    ∃ m'', m' ≤ m'' ∧ m'' ≤ N ∧ cnt M m'' N ≤ cnt H a m'' ∧ cnt H a m'' ≤ cnt M m'' N + 1 := by
  intro d
  induction d with
  | zero =>
    intro m' hd hm h
    have : m' = N := by omega
    subst this
    exact ⟨m', Nat.le_refl _, Nat.le_refl _, by rw [cnt_empty M (Nat.le_refl _)]; omega, h⟩
  | succ d ih =>
    intro m' hd hm h
    by_cases g : cnt M m' N ≤ cnt H a m'
    · exact ⟨m', Nat.le_refl _, hm, g, h⟩
    · have s1 := (cnt_step_hi H a m').2
      have s2 := (cnt_step_lo M (show m' < N by omega)).2
      obtain ⟨m'', h₁, h₂, h₃⟩ := ih (m'+1) (by omega) (by omega) (by omega)
      exact ⟨m'', by omega, h₂, h₃⟩

/-- Two cuts m ≤ m' with Ll[m,m') ≤ Mp[0,m) ≤ Ll[m,m') + 1 and
M[m',N) ≤ H[m,m') ≤ M[m',N) + 1. -/
theorem path : ∃ m m', m ≤ m' ∧ m' ≤ N ∧
    cnt Ll m m' ≤ cnt Mp 0 m ∧ cnt Mp 0 m ≤ cnt Ll m m' + 1 ∧
    cnt M m' N ≤ cnt H m m' ∧ cnt H m m' ≤ cnt M m' N + 1 := by
  let Good := ∃ m m', m ≤ m' ∧ m' ≤ N ∧
    cnt Ll m m' ≤ cnt Mp 0 m ∧ cnt Mp 0 m ≤ cnt Ll m m' + 1 ∧
    cnt M m' N ≤ cnt H m m' ∧ cnt H m m' ≤ cnt M m' N + 1
  have inv : ∀ m, m ≤ N → Good ∨ ∃ m', m ≤ m' ∧ m' ≤ N ∧ cnt H m m' ≤ cnt M m' N + 1 ∧
      cnt Mp 0 m + 1 ≤ cnt Ll m m' := by
    intro m
    induction m with
    | zero =>
      intro _
      obtain ⟨m'', _, h₂, h₃, h₄⟩ := walk H M N 0 (N - 0) 0 rfl (Nat.zero_le _)
        (by rw [cnt_empty H (Nat.le_refl _)]; omega)
      have z : cnt Mp 0 0 = 0 := cnt_empty Mp (Nat.le_refl _)
      by_cases g : 1 ≤ cnt Ll 0 m''
      · exact .inr ⟨m'', Nat.zero_le _, h₂, h₄, by omega⟩
      · exact .inl ⟨0, m'', Nat.zero_le _, h₂, by omega, by omega, h₃, h₄⟩
    | succ m ih =>
      intro hm
      rcases ih (by omega) with g|⟨m', h₁, h₂, h₃, h₄⟩
      · exact .inl g
      have lt : m < m' := by
        by_cases e : m = m'
        · subst e; rw [cnt_empty Ll (Nat.le_refl _)] at h₄; omega
        · omega
      have sH := (cnt_step_lo H lt).1
      have sL := (cnt_step_lo Ll lt).2
      have sM := (cnt_step_hi Mp 0 m).2
      obtain ⟨m'', k₁, k₂, k₃, k₄⟩ := walk H M N (m+1) (N - m') m' rfl h₂ (by omega)
      have mono := cnt_mono_hi Ll (show m+1 ≤ m' by omega) k₁
      by_cases g : cnt Mp 0 (m+1) + 1 ≤ cnt Ll (m+1) m''
      · exact .inr ⟨m'', by omega, k₂, k₄, g⟩
      · exact .inl ⟨m+1, m'', by omega, k₂, by omega, by omega, k₃, k₄⟩
  rcases inv N (Nat.le_refl _) with g|⟨m', h₁, h₂, _, h₄⟩
  · exact g
  · have : m' = N := by omega
    subst this
    rw [cnt_empty Ll (Nat.le_refl _)] at h₄
    omega

end path

/-! ### Four labels occur at most 4k times -/

theorem count4 {w : Nat → Nat} {N k c₁ c₂ c₃ c₄ : Nat} (h₁ : c₁ < c₂) (h₂ : c₂ < c₃)
    (h₃ : c₃ < c₄) (hf : Free w N k) :
    cnt (fun i => w i = c₁) 0 N + cnt (fun i => w i = c₂) 0 N + cnt (fun i => w i = c₃) 0 N +
      cnt (fun i => w i = c₄) 0 N ≤ 4*k := by
  obtain ⟨m, m', hmm, hmN, l1, l2, l3, l4⟩ := path
    (fun i => w i = c₃ ∨ w i = c₄) (fun i => w i = c₁ ∨ (w i = c₂ ∨ w i = c₃))
    (fun i => w i = c₂ ∨ (w i = c₃ ∨ w i = c₄)) (fun i => w i = c₁ ∨ w i = c₂) N
  -- the two cyclic nests
  have A₁ : Nest w (cnt (fun i => w i = c₁) 0 m / 2) 0 m :=
    equal_nest w c₁ _ 0 m (by omega)
  have A₂ : Nest w (cnt (fun i => w i = c₁ ∨ (w i = c₂ ∨ w i = c₃)) m' N) m N :=
    matching w c₃ _ m m' m' N (Nat.le_refl _)
      (Nat.le_trans l3 (cnt_mono fun i _ _ h => by omega))
      (cnt_mono fun i _ _ h => by omega)
  have B₁ : Nest w (cnt (fun i => w i = c₁ ∨ w i = c₂) m m') 0 m' :=
    matching w c₂ _ 0 m m m' (Nat.le_refl _)
      (Nat.le_trans l1 (cnt_mono fun i _ _ h => by omega))
      (cnt_mono fun i _ _ h => by omega)
  have B₂ : Nest w (cnt (fun i => w i = c₄) m' N / 2) m' N :=
    equal_nest w c₄ _ m' N (by omega)
  have fA := hf m _ _ (by omega) A₁ A₂
  have fB := hf m' _ _ hmN B₁ B₂
  -- expand the unions into single labels
  have d₁ : ∀ lo hi, cnt (fun i => w i = c₃ ∨ w i = c₄) lo hi =
      cnt (fun i => w i = c₃) lo hi + cnt (fun i => w i = c₄) lo hi :=
    cnt_disj (fun i h e => by omega)
  have d₂ : ∀ lo hi, cnt (fun i => w i = c₂ ∨ (w i = c₃ ∨ w i = c₄)) lo hi =
      cnt (fun i => w i = c₂) lo hi + (cnt (fun i => w i = c₃) lo hi +
        cnt (fun i => w i = c₄) lo hi) := by
    intro lo hi; rw [cnt_disj (fun i h e => by omega), d₁]
  have d₃ : ∀ lo hi, cnt (fun i => w i = c₁ ∨ w i = c₂) lo hi =
      cnt (fun i => w i = c₁) lo hi + cnt (fun i => w i = c₂) lo hi :=
    cnt_disj (fun i h e => by omega)
  have d₄ : ∀ lo hi, cnt (fun i => w i = c₁ ∨ (w i = c₂ ∨ w i = c₃)) lo hi =
      cnt (fun i => w i = c₁) lo hi + (cnt (fun i => w i = c₂) lo hi +
        cnt (fun i => w i = c₃) lo hi) := by
    intro lo hi
    rw [cnt_disj (fun i h e => by omega), cnt_disj (P := fun i => w i = c₂) (fun i h e => by omega)]
  rw [d₁] at l3 l4
  rw [d₂] at l1 l2
  rw [d₃] at l1 l2 fB
  rw [d₄] at l3 l4 fA
  have s : ∀ c, cnt (fun i => w i = c) 0 N = cnt (fun i => w i = c) 0 m +
      cnt (fun i => w i = c) m m' + cnt (fun i => w i = c) m' N := by
    intro c
    rw [cnt_split _ (Nat.zero_le m) (Nat.le_trans hmm hmN), cnt_split _ hmm hmN]; omega
  rw [s c₁, s c₂, s c₃, s c₄]
  omega

/-! ### Averaging over the labels -/

theorem ite_pos_aux {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem ite_neg_aux {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

/-- g 0 + … + g (n−1). -/
def tot (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => tot g n + g n

theorem tot_update (g : Nat → Nat) (d v : Nat) :
    ∀ L, d < L → tot (fun c => if c = d then v else g c) L + g d = tot g L + v := by
  intro L
  induction L with
  | zero => intro h; omega
  | succ L ih =>
    intro h
    simp only [tot]
    by_cases e : L = d
    · subst e
      have : tot (fun c => if c = L then v else g c) L = tot g L := by
        clear ih h
        suffices ∀ n, n ≤ L → tot (fun c => if c = L then v else g c) n = tot g n from
          this L (Nat.le_refl _)
        intro n
        induction n with
        | zero => intro; rfl
        | succ n ihn =>
          intro hn
          simp only [tot]
          rw [ihn (by omega), ite_neg_aux (by omega)]
      rw [this, ite_pos_aux rfl]; omega
    · rw [ite_neg_aux e]
      have := ih (by omega)
      omega

/-- If any four distinct labels below L carry at most 4k, all of them carry at most kL. -/
theorem avg (k : Nat) : ∀ L, 4 ≤ L → ∀ g : Nat → Nat,
    (∀ a b c d, a < b → b < c → c < d → d < L → g a + g b + g c + g d ≤ 4*k) →
    tot g L ≤ k*L := by
  intro L hL
  induction L with
  | zero => omega
  | succ L ih =>
    intro g hg
    by_cases e : L = 3
    · subst e
      have := hg 0 1 2 3 (by omega) (by omega) (by omega) (by omega)
      simp only [tot]; omega
    have ih' := ih (by omega)
    by_cases small : g L ≤ k
    · have := ih' g (fun a b c d h₁ h₂ h₃ h₄ => hg a b c d h₁ h₂ h₃ (by omega))
      simp only [tot]
      rw [Nat.mul_succ]; omega
    · have : ∃ d, d < L ∧ g d ≤ k := by
        apply Classical.byContradiction
        intro hn
        have big : ∀ d, d < L → k + 1 ≤ g d := fun d hd =>
          Nat.lt_of_not_le fun h => hn ⟨d, hd, h⟩
        have := hg 0 1 2 L (by omega) (by omega) (by omega) (by omega)
        have := big 0 (by omega); have := big 1 (by omega); have := big 2 (by omega)
        omega
      obtain ⟨d, hd, gd⟩ := this
      let g' : Nat → Nat := fun c => if c = d then g L else g c
      have hg' : ∀ a b c e, a < b → b < c → c < e → e < L → g' a + g' b + g' c + g' e ≤ 4*k := by
        intro a b c e h₁ h₂ h₃ h₄
        simp only [g']
        by_cases ea : a = d
        · rw [ite_pos_aux ea, ite_neg_aux (by omega), ite_neg_aux (by omega), ite_neg_aux (by omega)]
          have := hg b c e L h₂ h₃ h₄ (by omega); omega
        by_cases eb : b = d
        · rw [ite_neg_aux ea, ite_pos_aux eb, ite_neg_aux (by omega), ite_neg_aux (by omega)]
          have := hg a c e L (by omega) h₃ h₄ (by omega); omega
        by_cases ec : c = d
        · rw [ite_neg_aux ea, ite_neg_aux eb, ite_pos_aux ec, ite_neg_aux (by omega)]
          have := hg a b e L h₁ (by omega) h₄ (by omega); omega
        by_cases ee : e = d
        · rw [ite_neg_aux ea, ite_neg_aux eb, ite_neg_aux ec, ite_pos_aux ee]
          have := hg a b c L h₁ h₂ (by omega) (by omega); omega
        · rw [ite_neg_aux ea, ite_neg_aux eb, ite_neg_aux ec, ite_neg_aux ee]
          exact hg a b c e h₁ h₂ h₃ (by omega)
      have t₁ : tot g' L ≤ k*L := ih' g' hg'
      have t₂ : tot g' L + g d = tot g L + g L := tot_update g d (g L) L hd
      simp only [tot]
      rw [Nat.mul_succ]; omega

/-- The labels 1, …, L of a word with no cyclic k-nest: N ≤ kL when L ≥ 4. -/
theorem word_bound {w : Nat → Nat} {N k L : Nat} (hL : 4 ≤ L)
    (hw : ∀ i, i < N → 1 ≤ w i ∧ w i ≤ L) (hf : Free w N k) : N ≤ k*L := by
  let g : Nat → Nat := fun c => cnt (fun i => w i = c+1) 0 N
  have sum : ∀ M, tot g M = cnt (fun i => 1 ≤ w i ∧ w i ≤ M) 0 N := by
    intro M
    induction M with
    | zero => exact (cnt_zero fun i _ _ h => by omega).symm
    | succ M ih =>
      show tot g M + cnt (fun i => w i = M+1) 0 N = _
      rw [ih, cnt_congr (P := fun i => 1 ≤ w i ∧ w i ≤ M+1)
        (Q := fun i => (1 ≤ w i ∧ w i ≤ M) ∨ w i = M+1)
        (fun i _ _ => by constructor <;> intro h <;> omega),
        cnt_disj (fun i h e => by omega)]
  have all : cnt (fun i => 1 ≤ w i ∧ w i ≤ L) 0 N = N := by
    rw [cnt_congr (Q := fun _ => True) (fun i _ hi => by have := hw i hi; simp; omega),
      cnt_true]; omega
  have := avg k L hL g (fun a b c d h₁ h₂ h₃ _ =>
    count4 (c₁ := a+1) (c₂ := b+1) (c₃ := c+1) (c₄ := d+1) (by omega) (by omega) (by omega) hf)
  rw [sum, all] at this
  exact this

/-! ### The colourings -/

/-- b ≥ 5: every colouring of k(b−1)+1 points has a red cyclic k-nest or a blue
clockwise path on b points. -/
theorem upper_big : ∀ k b, 5 ≤ b → ∀ R,
    SymmetricOn (k*(b-1)+1) R → RedNest k (k*(b-1)+1) R ∨ Blue (k*(b-1)+1) b R := by
  intro k b hb R hR
  by_cases hB : Blue (k*(b-1)+1) b R
  · exact .inr hB
  by_cases hr : RedNest k (k*(b-1)+1) R
  · exact .inl hr
  exfalso
  have hw : ∀ i, i < k*(b-1)+1 → 1 ≤ label R i ∧ label R i ≤ b - 1 := by
    intro i hi
    refine ⟨(label_spec R i).1, ?_⟩
    have : ¬ b ≤ label R i := fun h => hB (blue_of_label (by omega) hi h)
    omega
  have := word_bound (by omega) hw (free_of_no_red hR forced_red hr)
  omega

theorem redNest_iff (k N : Nat) (R : Colour) :
    RedNest k N R ↔ AutoMath.CyclicNestedOdd.RedNest k N R := Iff.rfl

/-- Conjecture 4.32 of Bašić–Damnjanović–Stevanović–Stošić for odd k ≥ 3 and every
b ≥ 3 with b ≠ 4: R_cyc(M^nest_{2k}, P^mon_b) = k(b−1)+1. The lower construction is
`CyclicNestedOdd.lower` (Kucheriya–Petr–Yan, Prop. 3.9). -/
theorem odd_solution : ∀ k b, k % 2 = 1 → 3 ≤ k → 3 ≤ b → b ≠ 4 →
    (∀ R, SymmetricOn (k*(b-1)+1) R → RedNest k (k*(b-1)+1) R ∨ Blue (k*(b-1)+1) b R) ∧
    (∃ R, Graph (k*(b-1)) R ∧ ¬ RedNest k (k*(b-1)) R ∧ ¬ Blue (k*(b-1)) b R) := by
  intro k b hk h3 hb h4
  refine ⟨?_, AutoMath.CyclicNestedOdd.lower k b hk (by omega)⟩
  intro R hR
  by_cases e : b = 3
  · subst e
    rw [show k*(3-1)+1 = 2*k+1 by rw [Nat.mul_comm]] at hR ⊢
    exact upper_three k (by omega) R hR
  · exact upper_big k b (by omega) R hR

end AutoMath.CyclicNestedOddAll
