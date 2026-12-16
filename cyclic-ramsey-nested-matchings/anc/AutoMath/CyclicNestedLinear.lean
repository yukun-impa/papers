import Init
import AutoMath.CyclicNestedSixCore
import AutoMath.CyclicNestedOdd

/-!
# Cyclic nested matchings against monotone paths: a linear error term

A red/blue colouring of the edges of K_N with the points 0, …, N−1 in cyclic
order. A red cyclic k-nest has 2k points in cyclic order, the i-th joined by a
red edge to the (2k−1−i)-th. A blue monotone path has b points in cyclic order,
joined by blue edges between consecutive points.

We prove that for even k ≥ 2 and b ≥ 2, every colouring on (k−1)(b−1)+4k−2
points has a red cyclic k-nest or a blue monotone path on b points.
Conjecture 4.32 of Bašić–Damnjanović–Stevanović–Stošić (arXiv:2604.16188)
gives the value (k−1)(b−1)+2. Kucheriya–Petr–Yan (arXiv:2611.08375,
Prop. 3.9) proved the matching lower bound.

Proof: cut at 0 and label each point by the longest blue increasing path that
ends there. Then u < v with label u ≥ label v forces a red edge uv. An
inclusion-minimal window W carrying a linear k/2-nest splits the word into
A, W, B. Each label occurs at most k−1 times in each part (k times for one
label of W). Thresholds delete at most 4(k−1) points and leave the three parts
with disjoint label sets.
-/

namespace AutoMath.CyclicNestedLinear

open AutoMath.CyclicNestedSixCore (Colour SymmetricOn Cyclic Increasing Blue label
  label_spec blue_of_label)

/-! ### Counting on intervals -/

/-- Number of positions i with lo ≤ i < hi and P i. -/
def cnt (P : Nat → Prop) [DecidablePred P] (lo : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => cnt P lo n + if lo ≤ n ∧ P n then 1 else 0

section
variable (P : Nat → Prop) [DecidablePred P]

theorem cnt_succ (lo n : Nat) :
    cnt P lo (n+1) = cnt P lo n + if lo ≤ n ∧ P n then 1 else 0 := rfl

theorem cnt_empty {lo hi : Nat} (h : hi ≤ lo) : cnt P lo hi = 0 := by
  induction hi with
  | zero => rfl
  | succ n ih => rw [cnt_succ, ih (by omega), ite_eq_right (by omega)]

theorem cnt_split {lo mid hi : Nat} (h₁ : lo ≤ mid) (h₂ : mid ≤ hi) :
    cnt P lo hi = cnt P lo mid + cnt P mid hi := by
  revert h₂
  induction hi with
  | zero =>
    intro h₂
    have : mid = 0 := by omega
    subst this; simp [cnt]
  | succ n ih =>
    intro h₂
    by_cases e : mid = n+1
    · subst e; rw [cnt_empty P (Nat.le_refl _)]; rfl
    · rw [cnt_succ, cnt_succ P mid, ih (by omega)]
      by_cases hl : mid ≤ n
      · have hl' : lo ≤ n := by omega
        by_cases hp : P n
        · rw [ite_eq_left ⟨hl', hp⟩, ite_eq_left ⟨hl, hp⟩]; omega
        · rw [ite_eq_right (fun h => hp h.2), ite_eq_right (fun h => hp h.2)]; omega
      · omega

theorem cnt_le (lo hi : Nat) : cnt P lo hi ≤ hi - lo := by
  induction hi with
  | zero => exact Nat.zero_le _
  | succ n ih => rw [cnt_succ]; split <;> omega

end

theorem cnt_mono {P Q : Nat → Prop} [DecidablePred P] [DecidablePred Q] {lo hi : Nat}
    (h : ∀ i, lo ≤ i → i < hi → P i → Q i) :
    cnt P lo hi ≤ cnt Q lo hi := by
  induction hi with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [cnt_succ, cnt_succ]
    have ih' := ih (fun i h₁ h₂ => h i h₁ (by omega))
    by_cases hp : lo ≤ n ∧ P n
    · rw [ite_eq_left hp, ite_eq_left ⟨hp.1, h n hp.1 (by omega) hp.2⟩]; omega
    · rw [ite_eq_right hp]; split <;> omega

theorem cnt_congr {P Q : Nat → Prop} [DecidablePred P] [DecidablePred Q] {lo hi : Nat}
    (h : ∀ i, lo ≤ i → i < hi → (P i ↔ Q i)) : cnt P lo hi = cnt Q lo hi :=
  Nat.le_antisymm (cnt_mono fun i a b e => (h i a b).mp e)
    (cnt_mono fun i a b e => (h i a b).mpr e)

theorem cnt_or (P Q : Nat → Prop) [DecidablePred P] [DecidablePred Q] (lo hi : Nat) :
    cnt (fun i => P i ∨ Q i) lo hi ≤ cnt P lo hi + cnt Q lo hi := by
  induction hi with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [cnt_succ, cnt_succ P, cnt_succ Q]
    by_cases hl : lo ≤ n <;> by_cases hp : P n <;> by_cases hq : Q n <;>
      simp only [hl, hp, hq, and_true, and_false, or_true,
        or_false, ite_true, ite_false] <;> omega

theorem cnt_and (P Q : Nat → Prop) [DecidablePred P] [DecidablePred Q] (lo hi : Nat) :
    cnt P lo hi = cnt (fun i => P i ∧ Q i) lo hi + cnt (fun i => P i ∧ ¬ Q i) lo hi := by
  induction hi with
  | zero => rfl
  | succ n ih =>
    rw [cnt_succ, cnt_succ (fun i => P i ∧ Q i), cnt_succ (fun i => P i ∧ ¬ Q i), ih]
    by_cases hl : lo ≤ n <;> by_cases hp : P n <;> by_cases hq : Q n <;>
      simp only [hl, hp, hq, and_true, and_false, not_true, not_false_eq_true,
        ite_true, ite_false] <;> omega

theorem cnt_true (lo hi : Nat) : cnt (fun _ => True) lo hi = hi - lo := by
  induction hi with
  | zero => simp [cnt]
  | succ n ih =>
    rw [cnt_succ, ih]
    by_cases hl : lo ≤ n
    · rw [ite_eq_left ⟨hl, trivial⟩]; omega
    · rw [ite_eq_right (fun h => hl h.1)]; omega

theorem cnt_zero {P : Nat → Prop} [DecidablePred P] {lo hi : Nat}
    (h : ∀ i, lo ≤ i → i < hi → ¬ P i) : cnt P lo hi = 0 := by
  induction hi with
  | zero => rfl
  | succ n ih =>
    rw [cnt_succ, ih (fun i a b => h i a (by omega)), ite_eq_right]
    intro hp; exact h n hp.1 (by omega) hp.2

theorem cnt_point (r lo hi : Nat) : cnt (fun i => i = r) lo hi ≤ 1 := by
  induction hi with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [cnt_succ]
    by_cases e : n = r
    · subst e
      rw [cnt_zero (fun i _ h₂ e => by omega)]
      split <;> omega
    · rw [ite_eq_right (fun h => e h.2)]; exact ih

/-- The first counted position. -/
theorem cnt_first {P : Nat → Prop} [DecidablePred P] {lo hi p : Nat}
    (h : p + 1 ≤ cnt P lo hi) :
    ∃ a, lo ≤ a ∧ a < hi ∧ P a ∧ p ≤ cnt P (a+1) hi := by
  suffices ∀ d lo, hi - lo = d → p + 1 ≤ cnt P lo hi →
      ∃ a, lo ≤ a ∧ a < hi ∧ P a ∧ p ≤ cnt P (a+1) hi from this _ lo rfl h
  intro d
  induction d with
  | zero => intro lo hd h; have := cnt_le P lo hi; omega
  | succ d ih =>
    intro lo hd h
    have sp := cnt_split P (lo := lo) (mid := lo+1) (hi := hi) (by omega) (by omega)
    have one : cnt P lo (lo+1) = if lo ≤ lo ∧ P lo then 1 else 0 := by
      rw [cnt_succ, cnt_empty P (Nat.le_refl lo)]; simp
    by_cases hp : P lo
    · exact ⟨lo, Nat.le_refl _, by omega, hp,
        by rw [ite_eq_left ⟨Nat.le_refl _, hp⟩] at one; omega⟩
    · rw [ite_eq_right (fun h => hp h.2)] at one
      obtain ⟨a, h₁, h₂, h₃, h₄⟩ := ih (lo+1) (by omega) (by omega)
      exact ⟨a, by omega, h₂, h₃, h₄⟩

/-- The last counted position. -/
theorem cnt_last {P : Nat → Prop} [DecidablePred P] {lo hi p : Nat}
    (h : p + 1 ≤ cnt P lo hi) :
    ∃ b, lo ≤ b ∧ b < hi ∧ P b ∧ p ≤ cnt P lo b := by
  induction hi with
  | zero => simp [cnt] at h
  | succ n ih =>
    rw [cnt_succ] at h
    by_cases hp : lo ≤ n ∧ P n
    · rw [ite_eq_left hp] at h
      exact ⟨n, hp.1, by omega, hp.2, by omega⟩
    · rw [ite_eq_right hp] at h
      obtain ⟨b, h₁, h₂, h₃, h₄⟩ := ih h
      exact ⟨b, h₁, by omega, h₃, h₄⟩

/-- A cut with exactly p counted positions before it. -/
theorem cnt_cut {P : Nat → Prop} [DecidablePred P] {lo hi p : Nat} (hlo : lo ≤ hi)
    (h : p ≤ cnt P lo hi) :
    ∃ m, lo ≤ m ∧ m ≤ hi ∧ cnt P lo m = p := by
  induction hi with
  | zero => exact ⟨0, hlo, Nat.le_refl _, by simp [cnt] at h ⊢; omega⟩
  | succ n ih =>
    by_cases e : lo = n+1
    · subst e; rw [cnt_empty P (Nat.le_refl _)] at h
      exact ⟨n+1, Nat.le_refl _, Nat.le_refl _, by rw [cnt_empty P (Nat.le_refl _)]; omega⟩
    by_cases hp : p ≤ cnt P lo n
    · obtain ⟨m, h₁, h₂, h₃⟩ := ih (by omega) hp
      exact ⟨m, h₁, by omega, h₃⟩
    · refine ⟨n+1, by omega, Nat.le_refl _, ?_⟩
      rw [cnt_succ] at h ⊢
      split at h <;> split <;> omega


/-! ### Linear nests of forced pairs in a word -/

/-- p nested forced pairs (a, b), a < b, w b ≤ w a, inside [lo, hi). -/
def Nest (w : Nat → Nat) : Nat → Nat → Nat → Prop
  | 0, _, _ => True
  | p+1, lo, hi => ∃ a b, lo ≤ a ∧ a < b ∧ b < hi ∧ w b ≤ w a ∧ Nest w p (a+1) b

theorem nest_widen {w : Nat → Nat} {p lo hi lo' hi' : Nat} (h : Nest w p lo hi)
    (h₁ : lo' ≤ lo) (h₂ : hi ≤ hi') : Nest w p lo' hi' := by
  cases p with
  | zero => trivial
  | succ p =>
    obtain ⟨a, b, ha, hab, hb, hw, hn⟩ := h
    exact ⟨a, b, by omega, hab, by omega, hw, hn⟩

theorem nest_down {w : Nat → Nat} {p lo hi : Nat} (h : Nest w (p+1) lo hi) :
    Nest w p lo hi := by
  induction p generalizing lo hi with
  | zero => trivial
  | succ p ih =>
    obtain ⟨a, b, ha, hab, hb, hw, hn⟩ := h
    exact ⟨a, b, ha, hab, hb, hw, ih hn⟩

theorem nest_le {w : Nat → Nat} {p q lo hi : Nat} (h : Nest w p lo hi) (hq : q ≤ p) :
    Nest w q lo hi := by
  induction p with
  | zero =>
    have : q = 0 := by omega
    subst this; trivial
  | succ p ih =>
    by_cases e : q = p+1
    · subst e; exact h
    · exact ih (nest_down h) (by omega)

/-- Matching: p points with label ≥ c, then p points with label ≤ c. -/
theorem matching (w : Nat → Nat) (c : Nat) :
    ∀ p lo₁ hi₁ lo₂ hi₂, hi₁ ≤ lo₂ →
      p ≤ cnt (fun i => c ≤ w i) lo₁ hi₁ →
      p ≤ cnt (fun i => w i ≤ c) lo₂ hi₂ → Nest w p lo₁ hi₂ := by
  intro p
  induction p with
  | zero => intros; trivial
  | succ p ih =>
    intro lo₁ hi₁ lo₂ hi₂ hs h₁ h₂
    obtain ⟨a, ha, ha', hpa, hca⟩ := cnt_first h₁
    obtain ⟨b, hb, hb', hpb, hcb⟩ := cnt_last h₂
    exact ⟨a, b, ha, by omega, hb', by omega, ih (a+1) hi₁ lo₂ b hs hca hcb⟩

/-- 2p equal labels give p nested forced pairs. -/
theorem equal_nest (w : Nat → Nat) (c p lo hi : Nat)
    (h : 2*p ≤ cnt (fun i => w i = c) lo hi) : Nest w p lo hi := by
  by_cases hlo : lo ≤ hi
  · obtain ⟨m, h₁, h₂, h₃⟩ := cnt_cut hlo (show p ≤ cnt (fun i => w i = c) lo hi by omega)
    have sp := cnt_split (fun i => w i = c) h₁ h₂
    apply matching w c p lo m m hi (Nat.le_refl _)
    · rw [← h₃]; exact cnt_mono fun i _ _ e => by omega
    · have : p ≤ cnt (fun i => w i = c) m hi := by omega
      exact Nat.le_trans this (cnt_mono fun i _ _ e => by omega)
  · rw [cnt_empty _ (by omega)] at h
    have : p = 0 := by omega
    subst this; trivial

theorem class_bound {w : Nat → Nat} {p lo hi : Nat} (h : ¬ Nest w p lo hi) (c : Nat) :
    cnt (fun i => w i = c) lo hi + 1 ≤ 2*p := by
  apply Nat.lt_of_not_le
  intro h'
  exact h (equal_nest w c p lo hi h')

/-- Words whose forced pairs contain no cyclic k-nest: a nest in a prefix and a nest
in the complementary suffix together have fewer than k pairs. -/
def Free (w : Nat → Nat) (N k : Nat) : Prop :=
  ∀ mid p q, mid ≤ N → Nest w p 0 mid → Nest w q mid N → p + q < k

theorem free_two {w : Nat → Nat} {N k : Nat} (hf : Free w N k) {p q lo mid mid' hi : Nat}
    (h₁ : Nest w p lo mid) (h₂ : Nest w q mid' hi) (hm : mid ≤ mid') (hm' : mid' ≤ hi)
    (hh : hi ≤ N) : p + q < k :=
  hf mid' p q (by omega)
    (nest_widen h₁ (Nat.zero_le _) hm) (nest_widen h₂ (Nat.le_refl _) hh)

theorem free_one {w : Nat → Nat} {N k : Nat} (hf : Free w N k) {p lo hi : Nat}
    (h : Nest w p lo hi) (hh : hi ≤ N) : p < k := by
  have := free_two hf h (show Nest w 0 hi hi from trivial) (Nat.le_refl _) (Nat.le_refl _) hh
  omega

/-! ### The inclusion-minimal window -/

theorem minimal (w : Nat → Nat) (p : Nat) :
    ∀ d lo hi, hi - lo = d → Nest w (p+1) lo hi →
      ∃ x y, lo ≤ x ∧ y < hi ∧ Nest w (p+1) x (y+1) ∧
        ¬ Nest w (p+1) (x+1) (y+1) ∧ ¬ Nest w (p+1) x y := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro lo hi hd h
    have pos : lo + 1 < hi := by obtain ⟨a, b, ha, hab, hb, _⟩ := h; omega
    by_cases h₁ : Nest w (p+1) (lo+1) hi
    · obtain ⟨x, y, hx, hy, r⟩ := ih (hi - (lo+1)) (by omega) (lo+1) hi rfl h₁
      exact ⟨x, y, by omega, hy, r⟩
    by_cases h₂ : Nest w (p+1) lo (hi-1)
    · obtain ⟨x, y, hx, hy, r⟩ := ih (hi - 1 - lo) (by omega) lo (hi-1) rfl h₂
      exact ⟨x, y, hx, by omega, r⟩
    refine ⟨lo, hi-1, Nat.le_refl _, by omega, ?_, ?_, ?_⟩
    · rw [show hi - 1 + 1 = hi by omega]; exact h
    · rw [show hi - 1 + 1 = hi by omega]; exact h₁
    · exact h₂

/-- Structure of a minimal window [x, y]. -/
theorem minimal_ends {w : Nat → Nat} {p x y : Nat} (h : Nest w (p+1) x (y+1))
    (h₁ : ¬ Nest w (p+1) (x+1) (y+1)) (h₂ : ¬ Nest w (p+1) x y) :
    x < y ∧ w y ≤ w x ∧
    (∀ r, x < r → r < y → w r ≤ w x → ¬ Nest w p (x+1) r) ∧
    (∀ r, x < r → r < y → w y ≤ w r → ¬ Nest w p (r+1) y) := by
  obtain ⟨a, b, ha, hab, hb, hw, hn⟩ := h
  have ea : a = x := by
    apply Classical.byContradiction; intro ne
    exact h₁ ⟨a, b, by omega, hab, hb, hw, hn⟩
  have eb : b = y := by
    apply Classical.byContradiction; intro ne
    exact h₂ ⟨a, b, ha, hab, by omega, hw, hn⟩
  subst ea eb
  refine ⟨hab, hw, ?_, ?_⟩
  · intro r hr hr' hwr hn'
    exact h₂ ⟨a, r, Nat.le_refl _, hr, hr', hwr, hn'⟩
  · intro r hr hr' hwr hn'
    exact h₁ ⟨r, b, hr, hr', Nat.lt_succ_self _, hwr, hn'⟩

/-- Interior class bound: at most 2p occurrences strictly inside the window when the
two halves carry no p-nest. -/
theorem interior_bound {w : Nat → Nat} {p x y : Nat}
    (hw : w y ≤ w x)
    (hl : ∀ r, x < r → r < y → w r ≤ w x → ¬ Nest w p (x+1) r)
    (hr : ∀ r, x < r → r < y → w y ≤ w r → ¬ Nest w p (r+1) y) (c : Nat) :
    cnt (fun i => w i = c) (x+1) y ≤ 2*p := by
  apply Nat.le_of_not_gt
  intro h
  by_cases hc : c ≤ w x
  · obtain ⟨r, h₁, h₂, h₃, h₄⟩ := cnt_last (p := 2*p) h
    exact hl r (by omega) h₂ (by omega) (equal_nest w c p _ _ h₄)
  · obtain ⟨r, h₁, h₂, h₃, h₄⟩ := cnt_first (p := 2*p) h
    exact hr r (by omega) h₂ (by omega) (equal_nest w c p _ _ h₄)

/-! ### Thresholds -/

theorem threshold {w : Nat → Nat} {k L lo₁ hi₁ lo₂ hi₂ : Nat}
    (hn : ¬ Nest w k lo₁ hi₂) (hs : hi₁ ≤ lo₂)
    (hX : ∀ i, lo₁ ≤ i → i < hi₁ → w i ≤ L) (hY : ∀ i, lo₂ ≤ i → i < hi₂ → 1 ≤ w i) :
    ∃ m, cnt (fun i => m < w i) lo₁ hi₁ + 1 ≤ k ∧
      cnt (fun i => w i ≤ m) lo₂ hi₂ + 1 ≤ k := by
  have hk : 1 ≤ k := by
    apply Nat.pos_of_ne_zero; intro e; subst e; exact hn trivial
  have claim : ∀ m, cnt (fun i => w i ≤ m) lo₂ hi₂ + 1 ≤ k ∨
      ∃ t, cnt (fun i => t < w i) lo₁ hi₁ + 1 ≤ k ∧
        cnt (fun i => w i ≤ t) lo₂ hi₂ + 1 ≤ k := by
    intro m
    induction m with
    | zero =>
      left
      rw [cnt_zero (fun i h₁ h₂ => by have := hY i h₁ h₂; omega)]
      omega
    | succ m ih =>
      rcases ih with ih|ih
      · by_cases hx : cnt (fun i => m < w i) lo₁ hi₁ + 1 ≤ k
        · exact .inr ⟨m, hx, ih⟩
        · left
          apply Nat.lt_of_not_le
          intro hy
          apply hn
          apply matching w (m+1) k lo₁ hi₁ lo₂ hi₂ hs
          · have : k ≤ cnt (fun i => m < w i) lo₁ hi₁ := by omega
            exact Nat.le_trans this (cnt_mono fun i _ _ e => by omega)
          · exact hy
      · exact .inr ih
  rcases claim L with h|h
  · refine ⟨L, ?_, h⟩
    rw [cnt_zero (fun i h₁ h₂ => by have := hX i h₁ h₂; omega)]
    omega
  · exact h

/-! ### Summing over labels -/

theorem capacity {w : Nat → Nat} {N L M e a : Nat} (P : Nat → Prop) [DecidablePred P]
    (hw : ∀ i, i < N → P i → 1 ≤ w i ∧ w i ≤ L)
    (hc : ∀ c, cnt (fun i => P i ∧ w i = c) 0 N ≤ M + if c = a then e else 0) :
    cnt P 0 N ≤ M * L + e := by
  have step : ∀ t, cnt (fun i => P i ∧ w i ≤ t) 0 N ≤
      M * t + if a ≤ t then e else 0 := by
    intro t
    induction t with
    | zero =>
      rw [cnt_zero (fun i _ h₂ hp => by have := hw i h₂ hp.1; omega)]
      exact Nat.zero_le _
    | succ t ih =>
      have sp := cnt_and (fun i => P i ∧ w i ≤ t + 1) (fun i => w i ≤ t) 0 N
      have e₁ : cnt (fun i => (P i ∧ w i ≤ t + 1) ∧ w i ≤ t) 0 N =
          cnt (fun i => P i ∧ w i ≤ t) 0 N :=
        cnt_congr fun i _ _ => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by omega⟩, h.2⟩⟩
      have e₂ : cnt (fun i => (P i ∧ w i ≤ t + 1) ∧ ¬ w i ≤ t) 0 N =
          cnt (fun i => P i ∧ w i = t + 1) 0 N :=
        cnt_congr fun i _ _ => ⟨fun h => ⟨h.1.1, by omega⟩,
          fun h => ⟨⟨h.1, by omega⟩, by omega⟩⟩
      have h₁ := hc (t+1)
      rw [Nat.mul_succ]
      by_cases h₂ : a ≤ t
      · rw [ite_eq_left h₂] at ih
        rw [ite_eq_left (by omega)]
        rw [ite_eq_right (show ¬ t + 1 = a by omega)] at h₁
        omega
      · rw [ite_eq_right h₂] at ih
        split at h₁ <;> split <;> omega
  have := step L
  have eq : cnt P 0 N = cnt (fun i => P i ∧ w i ≤ L) 0 N :=
    cnt_congr fun i _ h₂ => by
      constructor
      · intro hp; exact ⟨hp, (hw i h₂ hp).2⟩
      · intro hp; exact hp.1
  rw [eq]
  split at this <;> omega

/-- Delete what lies on the wrong side of the thresholds p ≤ q, and the
exceptional set Ex inside the window; then the three parts share no label. -/
theorem final {w : Nat → Nat} {N L : Nat} (hw : ∀ i, i < N → 1 ≤ w i ∧ w i ≤ L)
    {x y p q M e a D E : Nat} (Ex : Nat → Prop) [DecidablePred Ex]
    (hxy : x ≤ y) (hy : y < N) (hpq : p ≤ q)
    (hA : ∀ c, cnt (fun i => w i = c) 0 x ≤ M)
    (hB : ∀ c, cnt (fun i => w i = c) (y+1) N ≤ M)
    (hW : ∀ c, cnt (fun i => w i = c ∧ ¬ Ex i) x (y+1) ≤ M + if c = a then e else 0)
    (hE : cnt Ex x (y+1) ≤ E)
    (hD : cnt (fun i => p < w i) 0 x + cnt (fun i => ¬ (p < w i ∧ w i ≤ q)) x (y+1) +
      cnt (fun i => w i ≤ q) (y+1) N ≤ D) :
    N ≤ M * L + e + D + E := by
  let kept : Nat → Prop := fun i =>
    (i < x ∧ w i ≤ p) ∨ (x ≤ i ∧ i ≤ y ∧ p < w i ∧ w i ≤ q ∧ ¬ Ex i) ∨ (y < i ∧ q < w i)
  have total := cnt_and (fun _ => True) kept 0 N
  rw [cnt_true] at total
  have sx : (0:Nat) ≤ x := Nat.zero_le x
  have sN : x ≤ N := by omega
  have sy : x ≤ y + 1 := by omega
  have sN' : y + 1 ≤ N := by omega
  -- the deleted points
  have del : cnt (fun i => True ∧ ¬ kept i) 0 N ≤ D + E := by
    rw [cnt_split _ sx sN, cnt_split _ sy sN']
    have dA : cnt (fun i => True ∧ ¬ kept i) 0 x ≤ cnt (fun i => p < w i) 0 x :=
      cnt_mono fun i _ h₂ e => by simp only [kept] at e; omega
    have dB : cnt (fun i => True ∧ ¬ kept i) (y+1) N ≤ cnt (fun i => w i ≤ q) (y+1) N :=
      cnt_mono fun i h₁ _ e => by simp only [kept] at e; omega
    have dW : cnt (fun i => True ∧ ¬ kept i) x (y+1) ≤
        cnt (fun i => ¬ (p < w i ∧ w i ≤ q) ∨ Ex i) x (y+1) :=
      cnt_mono fun i h₁ h₂ e => by
        simp only [kept] at e
        by_cases hx : Ex i
        · exact .inr hx
        · exact .inl fun h' => e.2 (.inr (.inl ⟨h₁, by omega, h'.1, h'.2, hx⟩))
    have := cnt_or (fun i => ¬ (p < w i ∧ w i ≤ q)) Ex x (y+1)
    omega
  -- the kept points
  have keep : cnt (fun i => True ∧ kept i) 0 N ≤ M * L + e := by
    apply capacity (a := a) (fun i => True ∧ kept i) (fun i h _ => hw i h)
    intro c
    rw [cnt_split _ sx sN, cnt_split _ sy sN']
    have kA : cnt (fun i => (True ∧ kept i) ∧ w i = c) 0 x ≤ cnt (fun i => w i = c) 0 x :=
      cnt_mono fun i _ _ e => e.2
    have kB : cnt (fun i => (True ∧ kept i) ∧ w i = c) (y+1) N ≤
        cnt (fun i => w i = c) (y+1) N :=
      cnt_mono fun i _ _ e => e.2
    have kW : cnt (fun i => (True ∧ kept i) ∧ w i = c) x (y+1) ≤
        cnt (fun i => w i = c ∧ ¬ Ex i) x (y+1) :=
      cnt_mono fun i h₁ h₂ e => by
        simp only [kept] at e
        refine ⟨e.2, ?_⟩
        rcases e.1.2 with h|h|h
        · omega
        · exact h.2.2.2.2
        · omega
    by_cases c₁ : c ≤ p
    · have zW : cnt (fun i => (True ∧ kept i) ∧ w i = c) x (y+1) = 0 :=
        cnt_zero fun i _ _ h => by simp only [kept] at h; omega
      have zB : cnt (fun i => (True ∧ kept i) ∧ w i = c) (y+1) N = 0 :=
        cnt_zero fun i _ _ h => by simp only [kept] at h; omega
      have := hA c
      split <;> omega
    by_cases c₂ : c ≤ q
    · have zA : cnt (fun i => (True ∧ kept i) ∧ w i = c) 0 x = 0 :=
        cnt_zero fun i _ _ h => by simp only [kept] at h; omega
      have zB : cnt (fun i => (True ∧ kept i) ∧ w i = c) (y+1) N = 0 :=
        cnt_zero fun i _ _ h => by simp only [kept] at h; omega
      have := hW c
      omega
    · have zA : cnt (fun i => (True ∧ kept i) ∧ w i = c) 0 x = 0 :=
        cnt_zero fun i _ _ h => by simp only [kept] at h; omega
      have zW : cnt (fun i => (True ∧ kept i) ∧ w i = c) x (y+1) = 0 :=
        cnt_zero fun i _ _ h => by simp only [kept] at h; omega
      have := hB c
      split <;> omega
  omega


theorem cnt_one (P : Nat → Prop) [DecidablePred P] (n : Nat) :
    cnt P n (n+1) = if P n then 1 else 0 := by
  rw [cnt_succ, cnt_empty P (Nat.le_refl n)]
  by_cases h : P n
  · rw [ite_eq_left ⟨Nat.le_refl n, h⟩, ite_eq_left h]
  · rw [ite_eq_right (fun e => h e.2), ite_eq_right h]

/-- Count of a label in the minimal window, split into its two ends and interior. -/
theorem window_split (w : Nat → Nat) (c x y : Nat) (hxy : x < y) :
    cnt (fun i => w i = c) x (y+1) =
      (if w x = c then 1 else 0) + cnt (fun i => w i = c) (x+1) y +
        (if w y = c then 1 else 0) := by
  rw [cnt_split _ (show x ≤ x+1 by omega) (show x+1 ≤ y+1 by omega),
    cnt_split _ (show x+1 ≤ y by omega) (show y ≤ y+1 by omega),
    cnt_one (fun i => w i = c) x, cnt_one (fun i => w i = c) y]
  omega

/-! ### The theorem on words, even k -/

theorem word_even {w : Nat → Nat} {N k L : Nat} (hk2 : 2 ≤ k) (hev : k % 2 = 0)
    (hw : ∀ i, i < N → 1 ≤ w i ∧ w i ≤ L) (hf : Free w N k) :
    N ≤ (k-1)*L + 4*k - 3 := by
  obtain ⟨p, hk⟩ : ∃ p, k = 2*(p+1) := ⟨k/2 - 1, by omega⟩
  have hnk : ∀ lo hi, hi ≤ N → ¬ Nest w k lo hi := fun lo hi hh h => by
    have := free_one hf h hh; omega
  by_cases hn : Nest w (p+1) 0 N
  case neg =>
    have cap := capacity (w := w) (N := N) (L := L) (M := k-1) (e := 0) (a := 0)
      (fun _ => True) (fun i h _ => hw i h) (fun c => by
        have := class_bound hn c
        have eq : cnt (fun i => True ∧ w i = c) 0 N = cnt (fun i => w i = c) 0 N :=
          cnt_congr fun i _ _ => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
        rw [eq]; split <;> omega)
    rw [cnt_true] at cap
    omega
  obtain ⟨x, y, _, hy, hW, h₁, h₂⟩ := minimal w p (N - 0) 0 N rfl hn
  obtain ⟨hxy, hwxy, hl, hr⟩ := minimal_ends hW h₁ h₂
  -- class bounds
  have hA : ∀ c, cnt (fun i => w i = c) 0 x ≤ k - 1 := by
    have no : ¬ Nest w (p+1) 0 x := fun h => by
      have := free_two hf h hW (Nat.le_refl x) (by omega) (by omega); omega
    intro c; have := class_bound no c; omega
  have hB : ∀ c, cnt (fun i => w i = c) (y+1) N ≤ k - 1 := by
    have no : ¬ Nest w (p+1) (y+1) N := fun h => by
      have := free_two hf hW h (Nat.le_refl _) (by omega) (Nat.le_refl N); omega
    intro c; have := class_bound no c; omega
  have hWc : ∀ c, cnt (fun i => w i = c ∧ ¬ False) x (y+1) ≤
      (k - 1) + if c = w x then 1 else 0 := by
    intro c
    have eq : cnt (fun i => w i = c ∧ ¬ False) x (y+1) = cnt (fun i => w i = c) x (y+1) :=
      cnt_congr fun i _ _ => ⟨fun h => h.1, fun h => ⟨h, id⟩⟩
    rw [eq, window_split w c x y hxy]
    have := interior_bound hwxy hl hr c
    split <;> split <;> split <;> omega
  have hE : cnt (fun _ => False) x (y+1) ≤ 0 := by
    rw [cnt_zero (fun _ _ _ h => h)]; exact Nat.le_refl 0
  -- thresholds
  obtain ⟨m₁, a₁, b₁⟩ := threshold (L := L) (hnk 0 (y+1) (by omega)) (Nat.le_refl x)
    (fun i _ h => (hw i (by omega)).2) (fun i _ h => (hw i (by omega)).1)
  obtain ⟨m₂, a₂, b₂⟩ := threshold (L := L) (hnk x N (Nat.le_refl N)) (Nat.le_refl (y+1))
    (fun i _ h => (hw i (by omega)).2) (fun i _ h => (hw i (by omega)).1)
  have hor := cnt_or (fun i => w i ≤ m₁) (fun i => m₂ < w i) x (y+1)
  by_cases hm : m₁ ≤ m₂
  · have dW : cnt (fun i => ¬ (m₁ < w i ∧ w i ≤ m₂)) x (y+1) ≤
        cnt (fun i => w i ≤ m₁ ∨ m₂ < w i) x (y+1) :=
      cnt_mono fun i _ _ h => by omega
    have := final (p := m₁) (q := m₂) (M := k-1) (e := 1) (a := w x) (D := 4*(k-1)) (E := 0)
      hw (fun _ => False) (Nat.le_of_lt hxy) hy hm hA hB hWc hE (by omega)
    omega
  · obtain ⟨m₃, a₃, b₃⟩ := threshold (L := L) (hnk 0 N (Nat.le_refl N))
      (show x ≤ y + 1 by omega)
      (fun i _ h => (hw i (by omega)).2) (fun i _ h => (hw i (by omega)).1)
    have dW : cnt (fun i => ¬ (m₃ < w i ∧ w i ≤ m₃)) x (y+1) ≤
        cnt (fun i => w i ≤ m₁ ∨ m₂ < w i) x (y+1) :=
      cnt_mono fun i _ _ h => by omega
    have := final (p := m₃) (q := m₃) (M := k-1) (e := 1) (a := w x) (D := 4*(k-1)) (E := 0)
      hw (fun _ => False) (Nat.le_of_lt hxy) hy (Nat.le_refl _) hA hB hWc hE (by omega)
    omega


/-! ### From words back to colourings -/

/-- k red chords between 2k points in cyclic order, the i-th point joined to the
(2k−1−i)-th. -/
def RedNest (k N : Nat) (R : Colour) : Prop :=
  ∃ (f : Fin (2*k) → Nat) (r : Nat), Cyclic N f r ∧ ∀ i, R (f i) (f i.rev) = true

/-- Position after rotating the circle so that s comes first. -/
def rot (N s x : Nat) : Nat := (x + (N - s)) % N

theorem rot_hi {N s x : Nat} (h₁ : s ≤ x) (h₂ : x < N) : rot N s x = x - s := by
  unfold rot
  rw [show x + (N - s) = (x - s) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem rot_lo {N s x : Nat} (h₁ : x < s) (h₂ : s ≤ N) : rot N s x = x + (N - s) := by
  unfold rot
  rw [Nat.mod_eq_of_lt (by omega)]

/-- Linear nests of red chords in the rotated order, inside the window [lo, hi). -/
def RNest (R : Colour) (N s : Nat) : Nat → Nat → Nat → Prop
  | 0, _, _ => True
  | n+1, lo, hi => ∃ u v, u < N ∧ v < N ∧ lo ≤ rot N s u ∧ rot N s u < rot N s v ∧
      rot N s v < hi ∧ R u v = true ∧ RNest R N s n (rot N s u + 1) (rot N s v)

theorem rnest_widen {R : Colour} {N s n lo hi lo' hi' : Nat} (h : RNest R N s n lo hi)
    (h₁ : lo' ≤ lo) (h₂ : hi ≤ hi') : RNest R N s n lo' hi' := by
  cases n with
  | zero => trivial
  | succ n =>
    obtain ⟨u, v, hu, hv, a, b, c, d, e⟩ := h
    exact ⟨u, v, hu, hv, by omega, b, by omega, d, e⟩

theorem rnest_down {R : Colour} {N s n lo hi : Nat} (h : RNest R N s (n+1) lo hi) :
    RNest R N s n lo hi := by
  induction n generalizing lo hi with
  | zero => trivial
  | succ n ih =>
    obtain ⟨u, v, hu, hv, a, b, c, d, e⟩ := h
    exact ⟨u, v, hu, hv, a, b, c, d, ih e⟩

theorem rnest_le {R : Colour} {N s n m lo hi : Nat} (h : RNest R N s n lo hi) (hm : m ≤ n) :
    RNest R N s m lo hi := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst this; trivial
  | succ n ih =>
    by_cases e : m = n+1
    · subst e; exact h
    · exact ih (rnest_down h) (by omega)

/-- A rotated nest lists its 2n points in order. -/
theorem rnest_seq {R : Colour} {N s : Nat} :
    ∀ n lo hi, RNest R N s n lo hi → ∃ f : Nat → Nat,
      (∀ i, i < 2*n → f i < N ∧ lo ≤ rot N s (f i) ∧ rot N s (f i) < hi) ∧
      (∀ i j, i < j → j < 2*n → rot N s (f i) < rot N s (f j)) ∧
      (∀ i, i < n → R (f i) (f (2*n - 1 - i)) = true) := by
  intro n
  induction n with
  | zero => intros; exact ⟨fun _ => 0, fun i h => by omega, fun i j _ h => by omega,
      fun i h => by omega⟩
  | succ n ih =>
    intro lo hi h
    obtain ⟨u, v, hu, hv, a, b, c, d, e⟩ := h
    obtain ⟨g, hg₁, hg₂, hg₃⟩ := ih _ _ e
    let f : Nat → Nat := fun i => if i = 0 then u else if i ≤ 2*n then g (i-1) else v
    have f0 : f 0 = u := by simp [f]
    have fm : ∀ i, 1 ≤ i → i ≤ 2*n → f i = g (i-1) := fun i h₁ h₂ => by
      simp only [f]; rw [ite_eq_right (by omega), ite_eq_left h₂]
    have fl : f (2*n+1) = v := by
      simp only [f]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    refine ⟨f, ?_, ?_, ?_⟩
    · intro i hi
      by_cases i0 : i = 0
      · subst i0; rw [f0]; exact ⟨hu, a, by omega⟩
      by_cases il : i ≤ 2*n
      · rw [fm i (by omega) il]
        have := hg₁ (i-1) (by omega)
        exact ⟨this.1, by omega, by omega⟩
      · have : i = 2*n+1 := by omega
        subst this; rw [fl]; exact ⟨hv, by omega, c⟩
    · intro i j hij hj
      by_cases i0 : i = 0
      · subst i0; rw [f0]
        by_cases jl : j ≤ 2*n
        · rw [fm j (by omega) jl]; have := hg₁ (j-1) (by omega); omega
        · have : j = 2*n+1 := by omega
          subst this; rw [fl]; exact b
      by_cases jl : j ≤ 2*n
      · rw [fm i (by omega) (by omega), fm j (by omega) jl]
        exact hg₂ _ _ (by omega) (by omega)
      · have : j = 2*n+1 := by omega
        subst this; rw [fl, fm i (by omega) (by omega)]
        have := hg₁ (i-1) (by omega); omega
    · intro i hi
      by_cases i0 : i = 0
      · subst i0; rw [f0, show 2*(n+1) - 1 - 0 = 2*n+1 by omega, fl]; exact d
      · rw [fm i (by omega) (by omega), fm (2*(n+1) - 1 - i) (by omega) (by omega),
          show 2*(n+1) - 1 - i - 1 = 2*n - 1 - (i-1) by omega]
        exact hg₃ _ (by omega)

theorem red_of_rnest {R : Colour} {N s k lo hi : Nat} (hR : SymmetricOn N R)
    (h : RNest R N s k lo hi) : RedNest k N R := by
  obtain ⟨g, hg₁, hg₂, hg₃⟩ := rnest_seq k lo hi h
  refine ⟨fun i => g i.val, N - s, ⟨fun i => (hg₁ i.val i.isLt).1, ?_⟩, ?_⟩
  · intro i j hij
    exact hg₂ i.val j.val hij j.isLt
  · intro i
    simp only [Fin.val_rev]
    by_cases hi : i.val < k
    · have := hg₃ i.val hi
      rwa [show 2*k - (i.val + 1) = 2*k - 1 - i.val by omega]
    · have := hg₃ (2*k - 1 - i.val) (by omega)
      rw [show 2*k - 1 - (2*k - 1 - i.val) = i.val by omega] at this
      rw [show 2*k - (i.val + 1) = 2*k - 1 - i.val by omega,
        hR (g i.val) (g (2*k - 1 - i.val)) (hg₁ _ i.isLt).1 (hg₁ _ (by omega)).1]
      exact this

/-- Word nests whose pairs all straddle s. -/
def Around (w : Nat → Nat) (s : Nat) : Nat → Nat → Nat → Prop
  | 0, _, _ => True
  | p+1, lo, hi => ∃ a b, lo ≤ a ∧ a < s ∧ s ≤ b ∧ b < hi ∧ w b ≤ w a ∧ Around w s p (a+1) b

theorem around_of_nest {w : Nat → Nat} :
    ∀ p lo hi, lo ≤ hi → Nest w p lo hi → ∃ s, lo ≤ s ∧ s ≤ hi ∧ Around w s p lo hi := by
  intro p
  induction p with
  | zero => intro lo hi h _; exact ⟨lo, Nat.le_refl _, h, trivial⟩
  | succ p ih =>
    intro lo hi _ h
    obtain ⟨a, b, ha, hab, hb, hw, hn⟩ := h
    cases p with
    | zero => exact ⟨b, by omega, by omega, a, b, ha, hab, Nat.le_refl _, hb, hw, trivial⟩
    | succ p =>
      obtain ⟨s, hs₁, hs₂, hs⟩ := ih (a+1) b (by omega) hn
      exact ⟨s, by omega, by omega, a, b, ha, by omega, hs₂, hb, hw, hs⟩

section transfer
variable {R : Colour} {N : Nat} (hR : SymmetricOn N R) {w : Nat → Nat}
  (hred : ∀ u v, u < v → v < N → w v ≤ w u → R u v = true)
include hred

theorem rnest_of_nest {s : Nat} :
    ∀ q lo hi, s ≤ lo → hi ≤ N → Nest w q lo hi → RNest R N s q (lo - s) (hi - s) := by
  intro q
  induction q with
  | zero => intros; trivial
  | succ q ih =>
    intro lo hi hs hh h
    obtain ⟨a, b, ha, hab, hb, hw, hn⟩ := h
    have ra := rot_hi (N := N) (show s ≤ a by omega) (show a < N by omega)
    have rb := rot_hi (N := N) (show s ≤ b by omega) (show b < N by omega)
    refine ⟨a, b, by omega, by omega, by omega, by omega, by omega,
      hred a b hab (by omega) hw, ?_⟩
    have := ih (a+1) b (by omega) (by omega) hn
    rw [ra, rb]
    exact rnest_widen this (by omega) (Nat.le_refl _)

include hR in
theorem rnest_of_around {s : Nat} (hsN : s ≤ N) :
    ∀ p lo hi q, lo ≤ s → s ≤ hi → hi ≤ N → Around w s p lo hi →
      RNest R N s q (hi - s) (N - s + lo) → RNest R N s (p+q) 0 N := by
  intro p
  induction p with
  | zero =>
    intro lo hi q h₁ h₂ h₃ _ h
    rw [Nat.zero_add]
    exact rnest_widen h (Nat.zero_le _) (by omega)
  | succ p ih =>
    intro lo hi q h₁ h₂ h₃ ha h
    obtain ⟨a, b, ha', has, hsb, hb, hw, hn⟩ := ha
    have ra := rot_lo (N := N) has hsN
    have rb := rot_hi (N := N) hsb (show b < N by omega)
    have red : R b a = true := by
      rw [hR b a (by omega) (by omega)]; exact hred a b (by omega) (by omega) hw
    have step : RNest R N s (q+1) (b - s) (N - s + (a+1)) :=
      ⟨b, a, by omega, by omega, by omega, by omega, by omega, red, by
        rw [ra, rb]; exact rnest_widen h (by omega) (by omega)⟩
    rw [show p + 1 + q = p + (q+1) by omega]
    exact ih (a+1) b (q+1) (by omega) hsb (by omega) hn step

include hR in
theorem free_of_no_red {k : Nat} (hno : ¬ RedNest k N R) : Free w N k := by
  intro mid p q hm h₁ h₂
  apply Nat.lt_of_not_le
  intro hk
  obtain ⟨s, _, hs, ha⟩ := around_of_nest p 0 mid (Nat.zero_le _) h₁
  have hc := rnest_of_nest (R := R) hred q mid N hs (Nat.le_refl N) h₂
  have := rnest_of_around hR hred (by omega) p 0 mid q (by omega) hs hm ha
    (by rw [Nat.add_zero]; exact hc)
  exact hno (red_of_rnest hR (rnest_le this hk))

end transfer

theorem forced_red {R : Colour} {N : Nat} :
    ∀ u v, u < v → v < N → label R v ≤ label R u → R u v = true := by
  intro u v huv _ hl
  cases e : R u v with
  | true => rfl
  | false => have := (label_spec R v).2.1 u huv e; omega

/-! ### The upper bound for even k -/

theorem even_upper : ∀ k b, k % 2 = 0 → 2 ≤ k → 2 ≤ b → ∀ R,
    SymmetricOn ((k-1)*(b-1)+4*k-2) R →
    RedNest k ((k-1)*(b-1)+4*k-2) R ∨ Blue ((k-1)*(b-1)+4*k-2) b R := by
  intro k b hev hk hb R hR
  by_cases hB : Blue ((k-1)*(b-1)+4*k-2) b R
  · exact .inr hB
  by_cases hr : RedNest k ((k-1)*(b-1)+4*k-2) R
  · exact .inl hr
  exfalso
  have hw : ∀ i, i < (k-1)*(b-1)+4*k-2 → 1 ≤ label R i ∧ label R i ≤ b - 1 := by
    intro i hi
    refine ⟨(label_spec R i).1, ?_⟩
    have : ¬ b ≤ label R i := fun h => hB (blue_of_label (by omega) hi h)
    omega
  have := word_even hk hev hw (free_of_no_red hR forced_red hr)
  omega


/-! ### Odd k -/

theorem cnt_pos {P : Nat → Prop} [DecidablePred P] {lo hi i : Nat}
    (h₁ : lo ≤ i) (h₂ : i < hi) (hp : P i) : 1 ≤ cnt P lo hi := by
  rw [cnt_split P h₁ (show i ≤ hi by omega), cnt_split P (show i ≤ i + 1 by omega) (show i + 1 ≤ hi by omega),
    cnt_one P i, ite_eq_left hp]
  omega

/-- The last position with P, if there is one. -/
theorem last_pos {P : Nat → Prop} [DecidablePred P] (lo hi d : Nat) :
    ∃ r, ∀ i, lo ≤ i → i < hi → P i → i ≤ r ∧ lo ≤ r ∧ r < hi ∧ P r := by
  by_cases h : 1 ≤ cnt P lo hi
  · obtain ⟨r, h₁, h₂, h₃, _⟩ := cnt_last (p := 0) h
    -- take the largest one by descending induction on the gap
    suffices ∀ g r, hi - r = g → lo ≤ r → r < hi → P r →
        ∃ r', ∀ i, lo ≤ i → i < hi → P i → i ≤ r' ∧ lo ≤ r' ∧ r' < hi ∧ P r' from
      this _ r rfl h₁ h₂ h₃
    intro g
    induction g using Nat.strongRecOn with
    | ind g ih =>
      intro r hg hr₁ hr₂ hr₃
      by_cases more : 1 ≤ cnt P (r+1) hi
      · obtain ⟨r', a, b, c, _⟩ := cnt_last (p := 0) more
        exact ih (hi - r') (by omega) r' rfl (by omega) b c
      · refine ⟨r, fun i hi₁ hi₂ hp => ⟨?_, hr₁, hr₂, hr₃⟩⟩
        apply Nat.le_of_not_gt; intro gt
        exact more (cnt_pos (show r + 1 ≤ i by omega) hi₂ hp)
  · exact ⟨d, fun i h₁ h₂ hp => absurd (cnt_pos h₁ h₂ hp) h⟩

/-- The first position with P, if there is one. -/
theorem first_pos {P : Nat → Prop} [DecidablePred P] (lo hi d : Nat) :
    ∃ r, ∀ i, lo ≤ i → i < hi → P i → r ≤ i ∧ lo ≤ r ∧ r < hi ∧ P r := by
  by_cases h : 1 ≤ cnt P lo hi
  · suffices ∀ g r, r - lo = g → lo ≤ r → r < hi → P r →
        ∃ r', ∀ i, lo ≤ i → i < hi → P i → r' ≤ i ∧ lo ≤ r' ∧ r' < hi ∧ P r' by
      obtain ⟨r, h₁, h₂, h₃, _⟩ := cnt_last (p := 0) h
      exact this _ r rfl h₁ h₂ h₃
    intro g
    induction g using Nat.strongRecOn with
    | ind g ih =>
      intro r hg hr₁ hr₂ hr₃
      by_cases more : 1 ≤ cnt P lo r
      · obtain ⟨r', a, b, c, _⟩ := cnt_last (p := 0) more
        exact ih (r' - lo) (by omega) r' rfl a (by omega) c
      · refine ⟨r, fun i hi₁ hi₂ hp => ⟨?_, hr₁, hr₂, hr₃⟩⟩
        apply Nat.le_of_not_gt; intro gt
        exact more (cnt_pos hi₁ gt hp)
  · exact ⟨d, fun i h₁ h₂ hp => absurd (cnt_pos h₁ h₂ hp) h⟩

theorem word_odd {w : Nat → Nat} {N k L : Nat} (hk3 : 3 ≤ k) (hodd : k % 2 = 1)
    (hw : ∀ i, i < N → 1 ≤ w i ∧ w i ≤ L) (hf : Free w N k) :
    N ≤ k*L ∨ N ≤ (k-2)*L + 4*k := by
  obtain ⟨p, hk⟩ : ∃ p, k = 2*p+1 := ⟨k/2, by omega⟩
  have hnk : ∀ lo hi, hi ≤ N → ¬ Nest w k lo hi := fun lo hi hh h => by
    have := free_one hf h hh; omega
  by_cases hn : Nest w (p+1) 0 N
  case neg =>
    left
    have cap := capacity (w := w) (N := N) (L := L) (M := k) (e := 0) (a := 0)
      (fun _ => True) (fun i h _ => hw i h) (fun c => by
        have := class_bound hn c
        have eq : cnt (fun i => True ∧ w i = c) 0 N = cnt (fun i => w i = c) 0 N :=
          cnt_congr fun i _ _ => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
        rw [eq]; split <;> omega)
    rw [cnt_true] at cap
    omega
  right
  obtain ⟨x, y, _, hy, hW, h₁, h₂⟩ := minimal w p (N - 0) 0 N rfl hn
  obtain ⟨hxy, hwxy, hl, hr⟩ := minimal_ends hW h₁ h₂
  have hA : ∀ c, cnt (fun i => w i = c) 0 x ≤ k - 2 := by
    have no : ¬ Nest w p 0 x := fun h => by
      have := free_two hf h hW (Nat.le_refl x) (by omega) (by omega); omega
    intro c; have := class_bound no c; omega
  have hB : ∀ c, cnt (fun i => w i = c) (y+1) N ≤ k - 2 := by
    have no : ¬ Nest w p (y+1) N := fun h => by
      have := free_two hf hW h (Nat.le_refl _) (by omega) (Nat.le_refl N); omega
    intro c; have := class_bound no c; omega
  obtain ⟨r₁, hr₁⟩ := last_pos (P := fun i => w i ≤ w x) (x+1) y x
  obtain ⟨r₂, hr₂⟩ := first_pos (P := fun i => w y ≤ w i) (x+1) y y
  let Ex : Nat → Prop := fun i => i = x ∨ i = y ∨ i = r₁ ∨ i = r₂
  have hWc : ∀ c, cnt (fun i => w i = c ∧ ¬ Ex i) x (y+1) ≤
      (k - 2) + if c = 0 then 0 else 0 := by
    intro c
    rw [show (k - 2) + (if c = 0 then 0 else 0) = 2*p - 1 by split <;> omega]
    apply Nat.le_of_not_gt
    intro big
    obtain ⟨i, hi₁, hi₂, ⟨hic, hiE⟩, _⟩ := cnt_first (p := 0)
      (show 0 + 1 ≤ cnt (fun i => w i = c ∧ ¬ Ex i) x (y+1) by omega)
    have ix : x < i := by
      apply Nat.lt_of_le_of_ne hi₁; intro e; exact hiE (.inl e.symm)
    have iy : i < y := by
      apply Nat.lt_of_le_of_ne (by omega); intro e; exact hiE (.inr (.inl e))
    by_cases hc : c ≤ w x
    · obtain ⟨_, ra, rb, rc⟩ := hr₁ i (by omega) iy (by omega)
      have sp₁ := cnt_split (fun i => w i = c ∧ ¬ Ex i) (show x ≤ r₁ by omega)
        (show r₁ ≤ y + 1 by omega)
      have z : cnt (fun i => w i = c ∧ ¬ Ex i) r₁ (y+1) = 0 := cnt_zero fun j j₁ j₂ hj => by
        have := (hr₁ j (by omega) (by
          apply Nat.lt_of_le_of_ne (by omega); intro e; exact hj.2 (.inr (.inl e))) (by omega)).1
        exact hj.2 (.inr (.inr (.inl (by omega))))
      have sp₂ := cnt_split (fun i => w i = c ∧ ¬ Ex i) (show x ≤ x + 1 by omega)
        (show x + 1 ≤ r₁ by omega)
      have one : cnt (fun i => w i = c ∧ ¬ Ex i) x (x+1) = 0 := by
        rw [cnt_one, ite_eq_right]; intro h; exact h.2 (.inl rfl)
      have m : cnt (fun i => w i = c ∧ ¬ Ex i) (x+1) r₁ ≤ cnt (fun i => w i = c) (x+1) r₁ :=
        cnt_mono fun _ _ _ h => h.1
      exact hl r₁ (by omega) rb rc (equal_nest w c p _ _ (by omega))
    · obtain ⟨_, ra, rb, rc⟩ := hr₂ i (by omega) iy (by omega)
      have sp₁ := cnt_split (fun i => w i = c ∧ ¬ Ex i) (show x ≤ r₂ + 1 by omega)
        (show r₂ + 1 ≤ y + 1 by omega)
      have z : cnt (fun i => w i = c ∧ ¬ Ex i) x (r₂ + 1) = 0 := cnt_zero fun j j₁ j₂ hj => by
        have jx : x < j := by
          apply Nat.lt_of_le_of_ne j₁; intro e; exact hj.2 (.inl e.symm)
        have := (hr₂ j (by omega) (by omega) (by omega)).1
        exact hj.2 (.inr (.inr (.inr (by omega))))
      have sp₂ := cnt_split (fun i => w i = c ∧ ¬ Ex i) (show r₂ + 1 ≤ y by omega)
        (show y ≤ y + 1 by omega)
      have one : cnt (fun i => w i = c ∧ ¬ Ex i) y (y+1) = 0 := by
        rw [cnt_one, ite_eq_right]; intro h; exact h.2 (.inr (.inl rfl))
      have m : cnt (fun i => w i = c ∧ ¬ Ex i) (r₂+1) y ≤ cnt (fun i => w i = c) (r₂+1) y :=
        cnt_mono fun _ _ _ h => h.1
      exact hr r₂ (by omega) rb rc (equal_nest w c p _ _ (by omega))
  have hE : cnt Ex x (y+1) ≤ 4 := by
    show cnt (fun i => i = x ∨ i = y ∨ i = r₁ ∨ i = r₂) x (y+1) ≤ 4
    have a₁ := cnt_or (fun i => i = x) (fun i => i = y ∨ i = r₁ ∨ i = r₂) x (y+1)
    have a₂ := cnt_or (fun i => i = y) (fun i => i = r₁ ∨ i = r₂) x (y+1)
    have a₃ := cnt_or (fun i => i = r₁) (fun i => i = r₂) x (y+1)
    have := cnt_point x x (y+1)
    have := cnt_point y x (y+1)
    have := cnt_point r₁ x (y+1)
    have := cnt_point r₂ x (y+1)
    omega
  obtain ⟨m₁, a₁, b₁⟩ := threshold (L := L) (hnk 0 (y+1) (by omega)) (Nat.le_refl x)
    (fun i _ h => (hw i (by omega)).2) (fun i _ h => (hw i (by omega)).1)
  obtain ⟨m₂, a₂, b₂⟩ := threshold (L := L) (hnk x N (Nat.le_refl N)) (Nat.le_refl (y+1))
    (fun i _ h => (hw i (by omega)).2) (fun i _ h => (hw i (by omega)).1)
  have hor := cnt_or (fun i => w i ≤ m₁) (fun i => m₂ < w i) x (y+1)
  by_cases hm : m₁ ≤ m₂
  · have dW : cnt (fun i => ¬ (m₁ < w i ∧ w i ≤ m₂)) x (y+1) ≤
        cnt (fun i => w i ≤ m₁ ∨ m₂ < w i) x (y+1) :=
      cnt_mono fun i _ _ h => by omega
    have := final (p := m₁) (q := m₂) (M := k-2) (e := 0) (a := 0) (D := 4*(k-1)) (E := 4)
      hw Ex (Nat.le_of_lt hxy) hy hm hA hB hWc hE (by omega)
    omega
  · obtain ⟨m₃, a₃, b₃⟩ := threshold (L := L) (hnk 0 N (Nat.le_refl N))
      (show x ≤ y + 1 by omega)
      (fun i _ h => (hw i (by omega)).2) (fun i _ h => (hw i (by omega)).1)
    have dW : cnt (fun i => ¬ (m₃ < w i ∧ w i ≤ m₃)) x (y+1) ≤
        cnt (fun i => w i ≤ m₁ ∨ m₂ < w i) x (y+1) :=
      cnt_mono fun i _ _ h => by omega
    have := final (p := m₃) (q := m₃) (M := k-2) (e := 0) (a := 0) (D := 4*(k-1)) (E := 4)
      hw Ex (Nat.le_of_lt hxy) hy (Nat.le_refl _) hA hB hWc hE (by omega)
    omega

/-! ### The upper bound for odd k -/

theorem odd_upper : ∀ k b, k % 2 = 1 → 3 ≤ k → 2*k+1 ≤ b → ∀ R,
    SymmetricOn (k*(b-1)+1) R → RedNest k (k*(b-1)+1) R ∨ Blue (k*(b-1)+1) b R := by
  intro k b hodd hk hb R hR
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
  have split : k * (b-1) = (k-2) * (b-1) + 2 * (b-1) := by
    rw [← Nat.add_mul]; congr 1; omega
  rcases word_odd hk hodd hw (free_of_no_red hR forced_red hr) with h|h <;> omega


/-- The two modules use the same definition of a red cyclic nest. -/
theorem redNest_iff (k N : Nat) (R : Colour) :
    RedNest k N R ↔ AutoMath.CyclicNestedOdd.RedNest k N R := Iff.rfl

/-- Conjecture 4.32 of Bašić–Damnjanović–Stevanović–Stošić for odd k ≥ 3 and b ≥ 2k+1:
R_cyc(M^nest_{2k}, P^mon_b) = k(b−1)+1. The lower construction is
`CyclicNestedOdd.lower` (Kucheriya–Petr–Yan, Prop. 3.9). -/
theorem odd_solution : ∀ k b, k % 2 = 1 → 3 ≤ k → 2*k+1 ≤ b →
    (∀ R, SymmetricOn (k*(b-1)+1) R → RedNest k (k*(b-1)+1) R ∨ Blue (k*(b-1)+1) b R) ∧
    (∃ R, AutoMath.CyclicNestedSixCore.Graph (k*(b-1)) R ∧ ¬ RedNest k (k*(b-1)) R ∧
      ¬ Blue (k*(b-1)) b R) :=
  fun k b hk h3 hb => ⟨odd_upper k b hk h3 hb,
    AutoMath.CyclicNestedOdd.lower k b hk (by omega)⟩

end AutoMath.CyclicNestedLinear
