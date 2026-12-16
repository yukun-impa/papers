import Init
import AutoMath.CyclicNestedSixCore

/-!
Bašić–Damnjanović–Stevanović–Stošić, Conjecture 4.32 (arXiv:2604.16188), for every odd
k ≥ 3 and every b ≥ 3k²: R_cyc(M^nest_{2k}, P^mon_b) = k(b-1) + 1.

Upper bound. Cut the circle at 0 and label each vertex by the length of
the longest increasing blue path ending there (`label`, from `CyclicNestedSixCore`). With no
blue P_b the labels lie in 1..L, L = b-1, and every weak inversion is red. Write k = 2j+1.
A linear nest in one interval and a linear nest in a later disjoint interval combine into a
cyclic nest (`combine`). If the whole word has no j+1 nest, each letter occurs at most k
times and N ≤ kL. Otherwise take a minimal interval W = [x, y] with a (j+1)-nest
(`minimal`, `outer`). Each letter then occurs at most 2j-1 times before W, inside W
(apart from two exceptional positions: `interior`) and after W. Any two of these three
blocks share fewer than 2k letters (`shared_lt`). Summing over letters gives
N ≤ (k-2)(L + 3(2k-1)) + 4 (`word_bound`), which is below kL + 1 once b ≥ 3k² (`arith`).

Lower bound: Kucheriya–Petr–Yan (arXiv:2611.08375), Proposition 3.9: colour red the pairs at
circular distance at most k-1.
-/

namespace AutoMath.CyclicNestedOdd
open AutoMath.CyclicNestedSixCore

/-- A red cyclic nesting of k chords: 2k cyclically ordered points, entry i paired
with entry 2k-1-i. For k = 3 this is `CyclicNestedSixCore.Red`. -/
def RedNest (k N : Nat) (R : Colour) : Prop :=
  ∃ (f : Fin (2*k) → Nat) (r : Nat), Cyclic N f r ∧ ∀ i, R (f i) (f i.rev) = true

/-- For k = 3 this is the `Red` of `CyclicNestedSixCore`. -/
theorem redNest_three (N : Nat) (R : Colour) : RedNest 3 N R ↔ Red N R := Iff.rfl

/-! ### Chains -/

theorem ite_t {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem ite_f {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

theorem chain {g : Nat → Nat} {n : Nat} (h : ∀ i, i + 1 < n → g i < g (i+1)) :
    ∀ i j, i < j → j < n → g i < g j := by
  intro i j hij hj
  induction j with
  | zero => omega
  | succ j ih =>
    have := h j hj
    by_cases e : i = j
    · subst e; exact this
    · exact Nat.lt_trans (ih (by omega) (by omega)) this

theorem chain_add {g : Nat → Nat} {n : Nat} (h : ∀ i, i + 1 < n → g i < g (i+1)) :
    ∀ i d, i + d < n → g i + d ≤ g (i+d) := by
  intro i d hd
  induction d with
  | zero => simp
  | succ d ih =>
    have := h (i+d) (by omega)
    have := ih (by omega)
    rw [show i + (d+1) = i + d + 1 by omega]; omega

theorem chain_le {g : Nat → Nat} {n : Nat} (h : ∀ i, i + 1 < n → g i < g (i+1)) :
    ∀ i j, i ≤ j → j < n → g i ≤ g j := by
  intro i j hij hj
  by_cases e : i = j
  · subst e; exact Nat.le_refl _
  · exact Nat.le_of_lt (chain h i j (by omega) hj)

/-! ### Linear nests of weak inversions -/

/-- s nested weak inversions of the word w inside [lo, hi): positions F 0 < ... < F (2s-1),
with F i paired with F (2s-1-i) and the earlier letter at least the later one. -/
def Nest (w : Nat → Nat) (lo hi s : Nat) : Prop :=
  ∃ F : Nat → Nat, (∀ i, i < 2*s → lo ≤ F i ∧ F i < hi) ∧
    (∀ i, i + 1 < 2*s → F i < F (i+1)) ∧
    (∀ i, i < s → w (F (2*s-1-i)) ≤ w (F i))

theorem Nest.mono {w : Nat → Nat} {lo hi s lo' hi' : Nat} (h : Nest w lo hi s)
    (hl : lo' ≤ lo) (hh : hi ≤ hi') : Nest w lo' hi' s := by
  obtain ⟨F, b, inc, inv⟩ := h
  exact ⟨F, fun i hi => ⟨Nat.le_trans hl (b i hi).1, Nat.lt_of_lt_of_le (b i hi).2 hh⟩,
    inc, inv⟩

theorem Nest.zero (w : Nat → Nat) (lo hi : Nat) : Nest w lo hi 0 :=
  ⟨fun _ => lo, fun i h => by omega, fun i h => by omega, fun i h => by omega⟩

theorem Nest.lt {w : Nat → Nat} {lo hi s : Nat} (h : Nest w lo hi s) (hs : 0 < s) :
    lo < hi := by
  obtain ⟨F, b, -, -⟩ := h
  have := b 0 (by omega)
  omega

theorem Nest.drop {w : Nat → Nat} {lo hi s d : Nat} (h : Nest w lo hi (s+d)) :
    Nest w lo hi s := by
  obtain ⟨F, b, inc, inv⟩ := h
  refine ⟨fun i => F (i+d), fun i hi => b _ (by omega), fun i hi => ?_, fun i hi => ?_⟩
  · show F (i+d) < F (i+1+d)
    rw [show i+1+d = i+d+1 by omega]
    exact inc _ (by omega)
  · show w (F (2*s-1-i+d)) ≤ w (F (i+d))
    rw [show 2*s-1-i+d = 2*(s+d)-1-(i+d) by omega]
    exact inv _ (by omega)

theorem Nest.le {w : Nat → Nat} {lo hi s t : Nat} (h : Nest w lo hi s) (hts : t ≤ s) :
    Nest w lo hi t := by
  have e : s = t + (s - t) := by omega
  rw [e] at h
  exact h.drop

/-- Add an outer pair x < lo, hi ≤ y with w y ≤ w x. -/
theorem Nest.wrap {w : Nat → Nat} {lo hi s x y : Nat} (h : Nest w lo hi s)
    (hlh : lo ≤ hi) (hx : x < lo) (hy : hi ≤ y) (hw : w y ≤ w x) :
    Nest w x (y+1) (s+1) := by
  obtain ⟨F, b, inc, inv⟩ := h
  let G : Nat → Nat := fun i => if i = 0 then x else if i < 2*s+1 then F (i-1) else y
  have g0 : G 0 = x := by simp [G]
  have gm (i) (h₁ : 0 < i) (h₂ : i < 2*s+1) : G i = F (i-1) := by
    simp only [G]; rw [ite_f (by omega), ite_t h₂]
  have gl (i) (h₁ : 2*s+1 ≤ i) : G i = y := by
    simp only [G]; rw [ite_f (by omega), ite_f (by omega)]
  refine ⟨G, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · by_cases h0 : i = 0
    · subst h0; rw [g0]; omega
    by_cases h1 : i < 2*s+1
    · rw [gm i (by omega) h1]; have := b (i-1) (by omega); omega
    · rw [gl i (by omega)]; omega
  · by_cases h0 : i = 0
    · subst h0; rw [g0]
      by_cases hs : s = 0
      · rw [gl 1 (by omega)]; omega
      · rw [gm 1 (by omega) (by omega)]; have := b (1-1) (by omega); omega
    by_cases h1 : i + 1 < 2*s+1
    · rw [gm i (by omega) (by omega), gm (i+1) (by omega) h1]
      have := inc (i-1) (by omega)
      rwa [show i - 1 + 1 = i + 1 - 1 by omega] at this
    · rw [gm i (by omega) (by omega), gl (i+1) (by omega)]
      have := b (i-1) (by omega); omega
  · by_cases h0 : i = 0
    · subst h0; rw [g0, gl _ (by omega)]; exact hw
    · rw [gm i (by omega) (by omega), gm _ (by omega) (by omega)]
      have := inv (i-1) (by omega)
      rwa [show 2*s-1-(i-1) = 2*(s+1)-1-i-1 by omega] at this

/-- Two blocks: k positions with letters above θ, then k positions with letters at most θ. -/
theorem Nest.blocks {w : Nat → Nat} {lo₁ hi₁ lo₂ hi₂ k θ : Nat} (G H : Nat → Nat)
    (hG : ∀ i, i < k → lo₁ ≤ G i ∧ G i < hi₁ ∧ θ < w (G i))
    (iG : ∀ i, i + 1 < k → G i < G (i+1))
    (hH : ∀ i, i < k → lo₂ ≤ H i ∧ H i < hi₂ ∧ w (H i) ≤ θ)
    (iH : ∀ i, i + 1 < k → H i < H (i+1)) (h12 : hi₁ ≤ lo₂) (hl : lo₁ ≤ hi₁) :
    Nest w lo₁ hi₂ k := by
  let F : Nat → Nat := fun i => if i < k then G i else H (i-k)
  have f1 (i) (h : i < k) : F i = G i := by simp only [F]; rw [ite_t h]
  have f2 (i) (h : k ≤ i) : F i = H (i-k) := by simp only [F]; rw [ite_f (by omega)]
  refine ⟨F, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · by_cases h : i < k
    · rw [f1 i h]; have := hG i h; have := hH 0 (by omega); omega
    · rw [f2 i (by omega)]; have := hH (i-k) (by omega); omega
  · by_cases h : i + 1 < k
    · rw [f1 i (by omega), f1 _ h]; exact iG i h
    by_cases h' : i + 1 = k
    · rw [f1 i (by omega), f2 _ (by omega)]
      have := hG i (by omega); have := hH (i+1-k) (by omega); omega
    · rw [f2 i (by omega), f2 _ (by omega)]
      have := iH (i-k) (by omega)
      rwa [show i - k + 1 = i + 1 - k by omega] at this
  · rw [f1 i hi, f2 _ (by omega)]
    exact Nat.le_trans (hH _ (by omega)).2.2 (Nat.le_of_lt (hG i hi).2.2)

/-! ### Two linear nests in disjoint intervals give a cyclic nest -/

theorem rot {N c z : Nat} (hc : c ≤ N) (hz : z < N) :
    (z + (N - c)) % N = if c ≤ z then z - c else z + (N - c) := by
  split
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]

theorem combine {R : Colour} {w : Nat → Nat} {N lo₁ hi₁ lo₂ hi₂ s t : Nat}
    (hsym : SymmetricOn N R)
    (hred : ∀ u v, u < v → v < N → w v ≤ w u → R u v = true)
    (h₁ : Nest w lo₁ hi₁ s) (h₂ : Nest w lo₂ hi₂ t) (h12 : hi₁ ≤ lo₂) (h2N : hi₂ ≤ N)
    (h22 : lo₂ ≤ hi₂)
    (hpos : 0 < s + t) : RedNest (s+t) N R := by
  obtain ⟨G, gb, ginc, ginv⟩ := h₁
  obtain ⟨H, hb, hinc, hinv⟩ := h₂
  have gm := chain ginc
  have hm := chain hinc
  have gml := chain_le ginc
  have hml := chain_le hinc
  let f : Nat → Nat := fun i =>
    if i < s then G (s+i) else if i < s+2*t then H (i-s) else G (i-s-2*t)
  have f1 (i) (h : i < s) : f i = G (s+i) := by simp only [f]; rw [ite_t h]
  have f2 (i) (h : s ≤ i) (h' : i < s+2*t) : f i = H (i-s) := by
    simp only [f]; rw [ite_f (by omega), ite_t h']
  have f3 (i) (h : s+2*t ≤ i) : f i = G (i-s-2*t) := by
    simp only [f]; rw [ite_f (by omega), ite_f (by omega)]
  have bound (i) (h : i < 2*(s+t)) : f i < N := by
    by_cases a : i < s
    · rw [f1 i a]; have := gb (s+i) (by omega); omega
    by_cases a' : i < s+2*t
    · rw [f2 i (by omega) a']; have := hb (i-s) (by omega); omega
    · rw [f3 i (by omega)]; have := gb (i-s-2*t) (by omega); omega
  let c := f 0
  have hA (i) (h : i < s+2*t) : c ≤ f i := by
    by_cases hs : 0 < s
    · have c0 : c = G s := by simp only [c]; rw [f1 0 hs]; rfl
      rw [c0]
      by_cases a : i < s
      · rw [f1 i a]; exact gml s (s+i) (by omega) (by omega)
      · rw [f2 i (by omega) h]
        have := gb s (by omega); have := hb (i-s) (by omega); omega
    · have c0 : c = H 0 := by simp only [c]; rw [f2 0 (by omega) (by omega), Nat.zero_sub]
      rw [c0, f2 i (by omega) h]; exact hml 0 (i-s) (by omega) (by omega)
  have hB (i) (h : s+2*t ≤ i) (h' : i < 2*(s+t)) : f i < c := by
    have c0 : c = G s := by simp only [c]; rw [f1 0 (by omega)]; rfl
    rw [c0, f3 i h]; exact gm _ _ (by omega) (by omega)
  have hC (i) (h : i + 1 < 2*(s+t)) (hne : i + 1 ≠ s+2*t) : f i < f (i+1) := by
    by_cases a : i + 1 < s
    · rw [f1 i (by omega), f1 _ a, show s + (i+1) = s + i + 1 by omega]
      exact ginc _ (by omega)
    by_cases a' : i + 1 = s
    · rw [f1 i (by omega), f2 _ (by omega) (by omega)]
      have := gb (s+i) (by omega); have := hb (i+1-s) (by omega); omega
    by_cases a'' : i + 1 < s + 2*t
    · rw [f2 i (by omega) (by omega), f2 _ (by omega) a'',
        show i + 1 - s = i - s + 1 by omega]
      exact hinc _ (by omega)
    · rw [f3 i (by omega), f3 _ (by omega), show i + 1 - s - 2*t = i - s - 2*t + 1 by omega]
      exact ginc _ (by omega)
  have cN : c ≤ N := Nat.le_of_lt (bound 0 (by omega))
  have key (i) (h : i + 1 < 2*(s+t)) : (f i + (N - c)) % N < (f (i+1) + (N - c)) % N := by
    rw [rot cN (bound i (by omega)), rot cN (bound (i+1) h)]
    have := bound i (by omega)
    by_cases a : i + 1 < s + 2*t
    · have := hA i (by omega); have := hA (i+1) a; have := hC i h (by omega)
      rw [ite_t (by omega), ite_t (by omega)]; omega
    by_cases a' : i + 1 = s + 2*t
    · have := hA i (by omega); have := hB (i+1) (by omega) h
      rw [ite_t (by omega), ite_f (by omega)]; omega
    · have := hB i (by omega) (by omega); have := hB (i+1) (by omega) h
      have := hC i h (by omega)
      rw [ite_f (by omega), ite_f (by omega)]; omega
  have keys := chain (g := fun i => (f i + (N - c)) % N) key
  -- Each pair is a weak inversion, in one order or the other.
  have pair (i) (h : i < 2*(s+t)) :
      (f i < f (2*(s+t)-1-i) ∧ w (f (2*(s+t)-1-i)) ≤ w (f i)) ∨
      (f (2*(s+t)-1-i) < f i ∧ w (f i) ≤ w (f (2*(s+t)-1-i))) := by
    by_cases a : i < s
    · have e₁ : f i = G (2*s-1-(s-1-i)) := by rw [f1 i a]; congr 1; omega
      have e₂ : f (2*(s+t)-1-i) = G (s-1-i) := by rw [f3 _ (by omega)]; congr 1; omega
      rw [e₁, e₂]
      exact .inr ⟨gm _ _ (by omega) (by omega), ginv _ (by omega)⟩
    by_cases a' : i < s + t
    · have e₁ : f i = H (i-s) := f2 i (by omega) (by omega)
      have e₂ : f (2*(s+t)-1-i) = H (2*t-1-(i-s)) := by
        rw [f2 _ (by omega) (by omega)]; congr 1; omega
      rw [e₁, e₂]
      exact .inl ⟨hm _ _ (by omega) (by omega), hinv _ (by omega)⟩
    by_cases a'' : i < s + 2*t
    · have e₁ : f i = H (2*t-1-(s+2*t-1-i)) := by
        rw [f2 i (by omega) a'']; congr 1; omega
      have e₂ : f (2*(s+t)-1-i) = H (s+2*t-1-i) := by
        rw [f2 _ (by omega) (by omega)]; congr 1; omega
      rw [e₁, e₂]
      exact .inr ⟨hm _ _ (by omega) (by omega), hinv _ (by omega)⟩
    · have e₁ : f i = G (i-s-2*t) := f3 i (by omega)
      have e₂ : f (2*(s+t)-1-i) = G (2*s-1-(i-s-2*t)) := by
        rw [f1 _ (by omega)]; congr 1; omega
      rw [e₁, e₂]
      exact .inl ⟨gm _ _ (by omega) (by omega), ginv _ (by omega)⟩
  refine ⟨fun i => f i.val, N - c, ⟨fun i => bound _ i.isLt, ?_⟩, ?_⟩
  · intro i j hij
    exact keys i.val j.val hij j.isLt
  · intro i
    have hi := i.isLt
    simp only [Fin.val_rev]
    rw [show 2*(s+t) - (i.val + 1) = 2*(s+t)-1-i.val by omega]
    rcases pair i.val hi with ⟨lt, le⟩|⟨lt, le⟩
    · exact hred _ _ lt (bound _ (by omega)) le
    · rw [hsym _ _ (bound _ hi) (bound _ (by omega))]
      exact hred _ _ lt (bound _ hi) le

/-! ### Finite sums and counts -/

/-- The sum of f over [lo, hi). -/
def tot (f : Nat → Nat) (lo : Nat) : Nat → Nat
  | 0 => 0
  | h+1 => tot f lo h + if lo ≤ h then f h else 0

theorem tot_succ (f : Nat → Nat) (lo h : Nat) :
    tot f lo (h+1) = tot f lo h + if lo ≤ h then f h else 0 := rfl

theorem tot_low (f : Nat → Nat) {lo hi : Nat} (h : hi ≤ lo) : tot f lo hi = 0 := by
  induction hi with
  | zero => rfl
  | succ hi ih => rw [tot_succ, ih (by omega), ite_f (by omega)]

theorem tot_split (f : Nat → Nat) {lo m hi : Nat} (h₁ : lo ≤ m) (h₂ : m ≤ hi) :
    tot f lo hi = tot f lo m + tot f m hi := by
  induction hi with
  | zero => have : m = 0 := by omega
            subst this; rfl
  | succ hi ih =>
    by_cases e : m = hi + 1
    · subst e; rw [tot_low f (Nat.le_refl _)]; rfl
    · rw [tot_succ, tot_succ, ih (by omega), ite_t (by omega), ite_t (by omega), Nat.add_assoc]

theorem tot_le {f g : Nat → Nat} {lo hi : Nat} (h : ∀ i, lo ≤ i → i < hi → f i ≤ g i) :
    tot f lo hi ≤ tot g lo hi := by
  induction hi with
  | zero => exact Nat.le_refl _
  | succ hi ih =>
    rw [tot_succ, tot_succ]
    have := ih (fun i h₁ h₂ => h i h₁ (by omega))
    split
    · have := h hi (by assumption) (by omega); omega
    · omega

theorem tot_congr {f g : Nat → Nat} {lo hi : Nat} (h : ∀ i, lo ≤ i → i < hi → f i = g i) :
    tot f lo hi = tot g lo hi :=
  Nat.le_antisymm (tot_le fun i a b => Nat.le_of_eq (h i a b))
    (tot_le fun i a b => Nat.le_of_eq (h i a b).symm)

theorem tot_add (f g : Nat → Nat) (lo hi : Nat) :
    tot (fun i => f i + g i) lo hi = tot f lo hi + tot g lo hi := by
  induction hi with
  | zero => rfl
  | succ hi ih => rw [tot_succ, tot_succ, tot_succ, ih]; split <;> omega

theorem tot_mul (c : Nat) (f : Nat → Nat) (lo hi : Nat) :
    tot (fun i => c * f i) lo hi = c * tot f lo hi := by
  induction hi with
  | zero => simp [tot]
  | succ hi ih => rw [tot_succ, tot_succ, ih, Nat.mul_add]; split <;> simp

theorem tot_one (lo hi : Nat) : tot (fun _ => 1) lo hi = hi - lo := by
  induction hi with
  | zero => simp [tot]
  | succ hi ih => rw [tot_succ, ih]; split <;> omega

theorem tot_zero {f : Nat → Nat} {lo hi : Nat} (h : ∀ i, lo ≤ i → i < hi → f i = 0) :
    tot f lo hi = 0 := by
  induction hi with
  | zero => rfl
  | succ hi ih =>
    rw [tot_succ, ih (fun i a b => h i a (by omega))]
    split
    · rw [h hi (by assumption) (by omega)]
    · rfl

theorem tot_const_le {f : Nat → Nat} {lo hi c : Nat} (h : ∀ i, lo ≤ i → i < hi → f i ≤ c) :
    tot f lo hi ≤ c * (hi - lo) := by
  have := tot_le (g := fun _ => c * 1) (lo := lo) (hi := hi) (fun i a b => by simpa using h i a b)
  rwa [tot_mul, tot_one] at this

theorem tot_single (c lo hi : Nat) : tot (fun a => if c = a then 1 else 0) lo hi ≤ 1 := by
  induction hi with
  | zero => simp [tot]
  | succ hi ih =>
    rw [tot_succ]
    by_cases e : c = hi ∧ lo ≤ hi
    · rw [tot_zero (fun i _ h => ite_f (by omega)), ite_t e.2, ite_t e.1]; omega
    · split
      · rw [ite_f (by omega)]; omega
      · omega

theorem tot_point (f : Nat → Nat) (p : Nat) : tot f p (p+1) = f p := by
  rw [tot_succ, tot_low f (Nat.le_refl _), ite_t (Nat.le_refl _), Nat.zero_add]

/-- The number of positions in [lo, hi) carrying the letter a. -/
def cnt (w : Nat → Nat) (a lo hi : Nat) : Nat := tot (fun p => if w p = a then 1 else 0) lo hi

/-- Counting positions by letter: letters in [A, B). -/
theorem fubini (w : Nat → Nat) (lo hi A : Nat) : ∀ B,
    tot (fun a => cnt w a lo hi) A B = tot (fun p => if A ≤ w p ∧ w p < B then 1 else 0) lo hi
  | 0 => by rw [tot_zero (fun i _ _ => ite_f (by omega))]; rfl
  | B+1 => by
    rw [tot_succ, fubini w lo hi A B]
    have e : tot (fun p => if A ≤ w p ∧ w p < B+1 then 1 else 0) lo hi =
        tot (fun p => (if A ≤ w p ∧ w p < B then 1 else 0) +
          (if A ≤ B then (if w p = B then 1 else 0) else 0)) lo hi := by
      apply tot_congr
      intro i _ _
      split <;> (try split) <;> (try split) <;> (try split) <;> omega
    rw [e, tot_add]
    by_cases hAB : A ≤ B
    · rw [ite_t hAB]; simp only [hAB, ite_true]; rfl
    · rw [ite_f hAB]; simp only [hAB, ite_false]; rw [tot_zero (fun _ _ _ => rfl)]

/-- Extract s increasing positions satisfying P from a count. -/
theorem extract (P : Nat → Prop) [DecidablePred P] (lo : Nat) : ∀ hi s,
    s ≤ tot (fun p => if P p then 1 else 0) lo hi →
    ∃ G : Nat → Nat, (∀ i, i < s → lo ≤ G i ∧ G i < hi ∧ P (G i)) ∧
      (∀ i, i + 1 < s → G i < G (i+1))
  | 0, s, h => by
    have : s = 0 := by simp [tot] at h; omega
    subst this
    exact ⟨id, fun i h => by omega, fun i h => by omega⟩
  | hi+1, s, h => by
    rw [tot_succ] at h
    by_cases take : lo ≤ hi ∧ P hi ∧ 0 < s
    · obtain ⟨G, hG, iG⟩ := extract P lo hi (s-1) (by
        rw [ite_t take.1, ite_t take.2.1] at h; omega)
      refine ⟨fun i => if i < s - 1 then G i else hi, fun i h => ?_, fun i h => ?_⟩
      · dsimp only
        by_cases a : i < s - 1
        · rw [ite_t a]; have := hG i a; exact ⟨this.1, by omega, this.2.2⟩
        · rw [ite_f a]; exact ⟨take.1, by omega, take.2.1⟩
      · dsimp only
        by_cases a : i + 1 < s - 1
        · rw [ite_t (by omega), ite_t a]; exact iG i a
        · rw [ite_t (by omega), ite_f a]; exact (hG i (by omega)).2.1
    · obtain ⟨G, hG, iG⟩ := extract P lo hi s (by
        by_cases e : lo ≤ hi ∧ P hi
        · have : s = 0 := Classical.byContradiction fun hs => take ⟨e.1, e.2, by omega⟩
          omega
        · split at h
          · rw [ite_f (fun h' => e ⟨by assumption, h'⟩)] at h; omega
          · omega)
      exact ⟨G, fun i h => have := hG i h; ⟨this.1, by omega, this.2.2⟩, iG⟩

theorem last_pos (P : Nat → Prop) [DecidablePred P] (lo : Nat) : ∀ hi,
    (∃ r, lo ≤ r ∧ r < hi ∧ P r ∧ ∀ z, r < z → z < hi → ¬ P z) ∨
      (∀ z, lo ≤ z → z < hi → ¬ P z)
  | 0 => .inr fun z _ h => by omega
  | hi+1 => by
    by_cases h : lo ≤ hi ∧ P hi
    · exact .inl ⟨hi, h.1, by omega, h.2, fun z a b => by omega⟩
    rcases last_pos P lo hi with ⟨r, a, b, c, d⟩|e
    · exact .inl ⟨r, a, by omega, c, fun z h₁ h₂ => by
        by_cases hz : z = hi
        · subst hz; exact fun hp => h ⟨by omega, hp⟩
        · exact d z h₁ (by omega)⟩
    · exact .inr fun z h₁ h₂ => by
        by_cases hz : z = hi
        · subst hz; exact fun hp => h ⟨h₁, hp⟩
        · exact e z h₁ (by omega)

theorem first_pos (P : Nat → Prop) [DecidablePred P] (lo : Nat) : ∀ hi,
    (∃ r, lo ≤ r ∧ r < hi ∧ P r ∧ ∀ z, lo ≤ z → z < r → ¬ P z) ∨
      (∀ z, lo ≤ z → z < hi → ¬ P z)
  | 0 => .inr fun z _ h => by omega
  | hi+1 => by
    rcases first_pos P lo hi with ⟨r, a, b, c, d⟩|e
    · exact .inl ⟨r, a, by omega, c, d⟩
    by_cases h : lo ≤ hi ∧ P hi
    · exact .inl ⟨hi, h.1, by omega, h.2, e⟩
    · exact .inr fun z h₁ h₂ => by
        by_cases hz : z = hi
        · subst hz; exact fun hp => h ⟨h₁, hp⟩
        · exact e z h₁ (by omega)

/-- 2s equal letters in [lo, hi) give s nested weak inversions. -/
theorem Nest.equal {w : Nat → Nat} {a lo hi s : Nat} (h : 2*s ≤ cnt w a lo hi) :
    Nest w lo hi s := by
  obtain ⟨G, hG, iG⟩ := extract (fun p => w p = a) lo hi (2*s) h
  refine ⟨G, fun i h => ⟨(hG i h).1, (hG i h).2.1⟩, iG, fun i h => ?_⟩
  rw [(hG i (by omega)).2.2, (hG _ (by omega)).2.2]
  exact Nat.le_refl _

/-! ### The minimal interval -/

theorem minimal {w : Nat → Nat} {s : Nat} (hs : 0 < s) : ∀ d lo hi, hi - lo ≤ d →
    Nest w lo hi s →
    ∃ x y, lo ≤ x ∧ y < hi ∧ Nest w x (y+1) s ∧ ¬ Nest w (x+1) (y+1) s ∧ ¬ Nest w x y s
  | 0, lo, hi, hd, h => absurd (h.lt hs) (by omega)
  | d+1, lo, hi, hd, h => by
    have := h.lt hs
    by_cases a : Nest w (lo+1) hi s
    · obtain ⟨x, y, h1, h2, h3⟩ := minimal hs d (lo+1) hi (by omega) a
      exact ⟨x, y, by omega, h2, h3⟩
    by_cases b : Nest w lo (hi-1) s
    · obtain ⟨x, y, h1, h2, h3⟩ := minimal hs d lo (hi-1) (by omega) b
      exact ⟨x, y, h1, by omega, h3⟩
    refine ⟨lo, hi-1, Nat.le_refl _, by omega, ?_, ?_, b⟩
    · rwa [show hi - 1 + 1 = hi by omega]
    · rwa [show hi - 1 + 1 = hi by omega]

/-- In a minimal interval the ends form the outer pair. -/
theorem outer {w : Nat → Nat} {x y s : Nat} (hs : 0 < s) (h : Nest w x (y+1) s)
    (n₁ : ¬ Nest w (x+1) (y+1) s) (n₂ : ¬ Nest w x y s) : x < y ∧ w y ≤ w x := by
  obtain ⟨F, b, inc, inv⟩ := h
  have ml := chain_le inc
  have e0 : F 0 = x := by
    have := (b 0 (by omega)).1
    apply Classical.byContradiction; intro ne
    exact n₁ ⟨F, fun i hi => ⟨by have := ml 0 i (by omega) hi; omega, (b i hi).2⟩, inc, inv⟩
  have e1 : F (2*s-1) = y := by
    have := (b (2*s-1) (by omega)).2
    apply Classical.byContradiction; intro ne
    exact n₂ ⟨F, fun i hi =>
      ⟨(b i hi).1, by have := ml i (2*s-1) (by omega) (by omega); omega⟩, inc, inv⟩
  have hw := inv 0 hs
  rw [show 2*s-1-0 = 2*s-1 by omega, e1, e0] at hw
  have hl := chain inc 0 (2*s-1) (by omega) (by omega)
  rw [e1, e0] at hl
  exact ⟨hl, hw⟩

/-- Inside the minimal interval, each letter occurs at most 2j - 1 times, apart from
one exceptional position r (last letter ≤ w x) and one s (first letter > w x). -/
theorem interior {w : Nat → Nat} {x y j L : Nat} (_hxy : x < y) (hyx : w y ≤ w x)
    (n₁ : ¬ Nest w (x+1) (y+1) (j+1)) (n₂ : ¬ Nest w x y (j+1)) :
    ∃ er es : Nat → Nat, tot er 1 (L+1) ≤ 1 ∧ tot es 1 (L+1) ≤ 1 ∧
      ∀ a, cnt w a (x+1) y ≤ 2*j-1 + er a + es a := by
  have lowPart : ∃ er : Nat → Nat, tot er 1 (L+1) ≤ 1 ∧
      ∀ a, a ≤ w x → cnt w a (x+1) y ≤ 2*j-1 + er a := by
    rcases last_pos (fun z => w z ≤ w x) (x+1) y with ⟨r, h1, h2, h3, h4⟩|none
    · refine ⟨fun a => if w r = a then 1 else 0, tot_single _ _ _, fun a ha => ?_⟩
      have sp1 : cnt w a (x+1) y = cnt w a (x+1) r + cnt w a r y :=
        tot_split _ (by omega) (by omega)
      have sp2 : cnt w a r y = cnt w a r (r+1) + cnt w a (r+1) y :=
        tot_split _ (by omega) (by omega)
      have z : cnt w a (r+1) y = 0 :=
        tot_zero fun z a1 a2 => ite_f (fun e => h4 z (by omega) a2 (by omega))
      have m : cnt w a r (r+1) = if w r = a then 1 else 0 := tot_point _ r
      have small : cnt w a (x+1) r ≤ 2*j-1 := by
        apply Nat.le_of_not_lt; intro big
        apply n₂
        have := (Nest.equal (s := j) (show 2*j ≤ cnt w a (x+1) r by omega)).wrap
          (x := x) (y := r) (by omega) (by omega) (Nat.le_refl _) h3
        exact this.mono (Nat.le_refl _) (by omega)
      dsimp only
      omega
    · refine ⟨fun _ => 0, by rw [tot_zero (fun _ _ _ => rfl)]; omega, fun a ha => ?_⟩
      have : cnt w a (x+1) y = 0 :=
        tot_zero fun z a1 a2 => ite_f (fun e => none z a1 a2 (by omega))
      omega
  have highPart : ∃ es : Nat → Nat, tot es 1 (L+1) ≤ 1 ∧
      ∀ a, w x < a → cnt w a (x+1) y ≤ 2*j-1 + es a := by
    rcases first_pos (fun z => w x < w z) (x+1) y with ⟨r, h1, h2, h3, h4⟩|none
    · refine ⟨fun a => if w r = a then 1 else 0, tot_single _ _ _, fun a ha => ?_⟩
      have sp1 : cnt w a (x+1) y = cnt w a (x+1) r + cnt w a r y :=
        tot_split _ (by omega) (by omega)
      have sp2 : cnt w a r y = cnt w a r (r+1) + cnt w a (r+1) y :=
        tot_split _ (by omega) (by omega)
      have z : cnt w a (x+1) r = 0 :=
        tot_zero fun z a1 a2 => ite_f (fun e => h4 z a1 a2 (by omega))
      have m : cnt w a r (r+1) = if w r = a then 1 else 0 := tot_point _ r
      have small : cnt w a (r+1) y ≤ 2*j-1 := by
        apply Nat.le_of_not_lt; intro big
        apply n₁
        have := (Nest.equal (s := j) (show 2*j ≤ cnt w a (r+1) y by omega)).wrap
          (x := r) (y := y) (by omega) (by omega) (Nat.le_refl _) (by omega)
        exact this.mono (by omega) (Nat.le_refl _)
      dsimp only
      omega
    · refine ⟨fun _ => 0, by rw [tot_zero (fun _ _ _ => rfl)]; omega, fun a ha => ?_⟩
      have : cnt w a (x+1) y = 0 :=
        tot_zero fun z a1 a2 => ite_f (fun e => none z a1 a2 (by omega))
      omega
  obtain ⟨er, her, lo⟩ := lowPart
  obtain ⟨es, hes, hi⟩ := highPart
  refine ⟨er, es, her, hes, fun a => ?_⟩
  by_cases ha : a ≤ w x
  · have := lo a ha; omega
  · have := hi a (by omega); omega

/-! ### Shared letters between two blocks -/

def shared (w : Nat → Nat) (lo₁ hi₁ lo₂ hi₂ a : Nat) : Nat :=
  if 0 < cnt w a lo₁ hi₁ ∧ 0 < cnt w a lo₂ hi₂ then 1 else 0

theorem ivt (g : Nat → Nat) (k : Nat) (h0 : g 0 = 0) (hs : ∀ n, g (n+1) ≤ g n + 1) :
    ∀ L, k ≤ g L → ∃ θ, θ ≤ L ∧ g θ = k
  | 0, h => ⟨0, Nat.le_refl _, by omega⟩
  | L+1, h => by
    by_cases hk : k ≤ g L
    · obtain ⟨θ, a, b⟩ := ivt g k h0 hs L hk
      exact ⟨θ, by omega, b⟩
    · exact ⟨L+1, Nat.le_refl _, by have := hs L; omega⟩

/-- If two blocks share 2k letters, the upper k of them in the first block and the lower
k in the second form k nested weak inversions. -/
theorem shared_lt {w : Nat → Nat} {L k lo₁ hi₁ lo₂ hi₂ : Nat}
    (h12 : hi₁ ≤ lo₂) (hl : lo₁ ≤ hi₁) (no : ¬ Nest w lo₁ hi₂ k) :
    tot (shared w lo₁ hi₁ lo₂ hi₂) 1 (L+1) < 2*k := by
  apply Nat.lt_of_not_le
  intro hm
  obtain ⟨θ, hθ, gθ⟩ := ivt (fun θ => tot (shared w lo₁ hi₁ lo₂ hi₂) 1 (θ+1)) k
    (tot_low _ (Nat.le_refl _)) (fun n => by
      show tot (shared w lo₁ hi₁ lo₂ hi₂) 1 (n+1+1) ≤ tot (shared w lo₁ hi₁ lo₂ hi₂) 1 (n+1) + 1
      rw [tot_succ]; unfold shared; split <;> (try split) <;> omega)
    L (by show k ≤ tot (shared w lo₁ hi₁ lo₂ hi₂) 1 (L+1); omega)
  have gθ' : tot (shared w lo₁ hi₁ lo₂ hi₂) 1 (θ+1) = k := gθ
  have low : k ≤ tot (fun p => if 1 ≤ w p ∧ w p < θ+1 then 1 else 0) lo₂ hi₂ := by
    rw [← fubini]
    refine Nat.le_trans (Nat.le_of_eq gθ'.symm) (tot_le fun a _ _ => ?_)
    unfold shared; split <;> omega
  have high : k ≤ tot (fun p => if θ+1 ≤ w p ∧ w p < L+1 then 1 else 0) lo₁ hi₁ := by
    rw [← fubini]
    have sp : tot (shared w lo₁ hi₁ lo₂ hi₂) 1 (L+1) = tot (shared w lo₁ hi₁ lo₂ hi₂) 1 (θ+1) +
        tot (shared w lo₁ hi₁ lo₂ hi₂) (θ+1) (L+1) :=
      tot_split _ (by omega) (by omega)
    have le : tot (shared w lo₁ hi₁ lo₂ hi₂) (θ+1) (L+1) ≤
        tot (fun a => cnt w a lo₁ hi₁) (θ+1) (L+1) :=
      tot_le fun a _ _ => by unfold shared; split <;> omega
    omega
  obtain ⟨G, hG, iG⟩ := extract _ lo₁ hi₁ k high
  obtain ⟨H, hH, iH⟩ := extract _ lo₂ hi₂ k low
  exact no (Nest.blocks (θ := θ) G H
    (fun i h => ⟨(hG i h).1, (hG i h).2.1, by have := (hG i h).2.2; omega⟩) iG
    (fun i h => ⟨(hH i h).1, (hH i h).2.1, by have := (hH i h).2.2; omega⟩) iH h12 hl)

/-! ### The word theorem -/

theorem letter_arith (K cA cI cB ex ey e : Nat) (hA : cA ≤ K) (hB : cB ≤ K)
    (hI : cI ≤ K + e) :
    cA + ex + cI + ey + cB ≤ K*1 + K*(if 0 < cA ∧ 0 < cI then 1 else 0) +
      K*(if 0 < cI ∧ 0 < cB then 1 else 0) + K*(if 0 < cA ∧ 0 < cB then 1 else 0) +
      (ex + ey + e) := by
  split <;> split <;> split <;> simp only [Nat.mul_one, Nat.mul_zero] <;> omega

/-- A word of length N on letters 1..L whose weak inversions are red, with no red cyclic
(2j+1)-nest, is short. -/
theorem word_bound {R : Colour} {w : Nat → Nat} {N L j : Nat} (hj : 1 ≤ j)
    (hsym : SymmetricOn N R) (hred : ∀ u v, u < v → v < N → w v ≤ w u → R u v = true)
    (hw : ∀ v, v < N → 1 ≤ w v ∧ w v ≤ L) (no : ¬ RedNest (2*j+1) N R) :
    N ≤ (2*j+1) * L ∨ ∃ m₁ m₂ m₃, m₁ < 2*(2*j+1) ∧ m₂ < 2*(2*j+1) ∧ m₃ < 2*(2*j+1) ∧
      N ≤ (2*j-1)*L + (2*j-1)*m₁ + (2*j-1)*m₂ + (2*j-1)*m₃ + 4 := by
  have noPair (lo₁ hi₁ lo₂ hi₂ s t) (h₁ : Nest w lo₁ hi₁ s) (h₂ : Nest w lo₂ hi₂ t)
      (h12 : hi₁ ≤ lo₂) (h2N : hi₂ ≤ N) (h22 : lo₂ ≤ hi₂) (hst : s + t = 2*j+1) : False :=
    no (hst ▸ combine hsym hred h₁ h₂ h12 h2N h22 (by omega))
  have noWhole (lo hi) (hh : hi ≤ N) (h : Nest w lo hi (2*j+1)) : False :=
    noPair lo hi N N (2*j+1) 0 h (Nest.zero _ _ _) hh (Nat.le_refl _) (Nat.le_refl _) rfl
  have total : N = tot (fun a => cnt w a 0 N) 1 (L+1) := by
    rw [fubini, tot_congr (g := fun _ => 1) (fun p _ h => ite_t (by have := hw p h; omega)),
      tot_one]
    omega
  by_cases c1 : Nest w 0 N (j+1)
  · right
    obtain ⟨x, y, -, hy, nest, n₁, n₂⟩ := minimal (by omega) N 0 N (by omega) c1
    obtain ⟨hxy, hyx⟩ := outer (by omega) nest n₁ n₂
    have cA (a) : cnt w a 0 x ≤ 2*j-1 := by
      apply Nat.le_of_not_lt; intro big
      exact noPair 0 x x (y+1) j (j+1) (Nest.equal (show 2*j ≤ cnt w a 0 x by omega)) nest
        (Nat.le_refl _) (by omega) (by omega) (by omega)
    have cB (a) : cnt w a (y+1) N ≤ 2*j-1 := by
      apply Nat.le_of_not_lt; intro big
      exact noPair x (y+1) (y+1) N (j+1) j nest (Nest.equal (show 2*j ≤ cnt w a (y+1) N by omega))
        (Nat.le_refl _) (Nat.le_refl _) (by omega) (by omega)
    obtain ⟨er, es, her, hes, cI⟩ := interior (L := L) hxy hyx n₁ n₂
    have m₁ := shared_lt (L := L) (show x ≤ x+1 by omega) (Nat.zero_le x)
      (fun h => noWhole 0 y (by omega) h)
    have m₂ := shared_lt (L := L) (show y ≤ y+1 by omega) (show x+1 ≤ y by omega)
      (fun h => noWhole (x+1) N (Nat.le_refl _) h)
    have m₃ := shared_lt (L := L) (show x ≤ y+1 by omega) (Nat.zero_le x)
      (fun h => noWhole 0 N (Nat.le_refl _) h)
    refine ⟨_, _, _, m₁, m₂, m₃, ?_⟩
    let ex := fun a => if w x = a then 1 else 0
    let ey := fun a => if w y = a then 1 else 0
    have per (a) : cnt w a 0 N ≤ (2*j-1)*1 + (2*j-1)*shared w 0 x (x+1) y a +
        (2*j-1)*shared w (x+1) y (y+1) N a + (2*j-1)*shared w 0 x (y+1) N a +
        (ex a + ey a + (er a + es a)) := by
      have s1 : cnt w a 0 N = cnt w a 0 x + cnt w a x N := tot_split _ (by omega) (by omega)
      have s2 : cnt w a x N = cnt w a x (x+1) + cnt w a (x+1) N :=
        tot_split _ (by omega) (by omega)
      have s3 : cnt w a (x+1) N = cnt w a (x+1) y + cnt w a y N :=
        tot_split _ (by omega) (by omega)
      have s4 : cnt w a y N = cnt w a y (y+1) + cnt w a (y+1) N :=
        tot_split _ (by omega) (by omega)
      have px : cnt w a x (x+1) = ex a := tot_point _ x
      have py : cnt w a y (y+1) = ey a := tot_point _ y
      have := letter_arith (2*j-1) (cnt w a 0 x) (cnt w a (x+1) y) (cnt w a (y+1) N)
        (ex a) (ey a) (er a + es a) (cA a) (cB a) (by have := cI a; omega)
      unfold shared
      omega
    have sum := tot_le (lo := 1) (hi := L+1) (fun a _ _ => per a)
    rw [← total] at sum
    simp only [tot_add, tot_mul, tot_one, Nat.add_sub_cancel] at sum
    have := tot_single (w x) 1 (L+1)
    have := tot_single (w y) 1 (L+1)
    simp only [ex, ey] at sum
    omega
  · left
    rw [total]
    have := tot_const_le (f := fun a => cnt w a 0 N) (lo := 1) (hi := L+1) (c := 2*j+1)
      (fun a _ _ => by
        apply Nat.le_of_not_lt; intro big
        exact c1 (Nest.equal (show 2*(j+1) ≤ cnt w a 0 N by omega)))
    rwa [show L + 1 - 1 = L by omega] at this

/-! ### Arithmetic certificate for the final count -/

/-- Here t = k - 2. From (t+2)L + 1 ≤ tL + 3t(2t+3) + 4 we get 2L ≤ 6t² + 9t + 3,
while 3(t+2)² ≤ L + 1 gives 2L ≥ 6t² + 24t + 22. -/
theorem arith (t L m₁ m₂ m₃ : Nat) (hL : 3*(t+2)*(t+2) ≤ L + 1)
    (h₁ : m₁ < 2*(t+2)) (h₂ : m₂ < 2*(t+2)) (h₃ : m₃ < 2*(t+2))
    (h : (t+2)*L + 1 ≤ t*L + t*m₁ + t*m₂ + t*m₃ + 4) : False := by
  have b₁ := Nat.mul_le_mul_left t (show m₁ ≤ 2*t+3 by omega)
  have b₂ := Nat.mul_le_mul_left t (show m₂ ≤ 2*t+3 by omega)
  have b₃ := Nat.mul_le_mul_left t (show m₃ ≤ 2*t+3 by omega)
  have e₁ : (t+2)*L = t*L + 2*L := Nat.add_mul _ _ _
  have e₂ : t*(2*t+3) = 2*(t*t) + t*3 := by rw [Nat.mul_add, Nat.mul_left_comm]
  have e₃ : 3*(t+2)*(t+2) = 3*(t*t + 2*t + (t*2 + 2*2)) := by
    rw [Nat.mul_assoc, Nat.mul_add, Nat.add_mul, Nat.add_mul]
  rw [e₁] at h
  rw [e₂] at b₁ b₂ b₃
  rw [e₃] at hL
  omega

/-! ### The upper bound -/

theorem weak_inv {R : Colour} (u v : Nat) (huv : u < v) (h : label R v ≤ label R u) :
    R u v = true := by
  cases e : R u v with
  | true => rfl
  | false => have := (label_spec R v).2.1 u huv e; omega

theorem upper (k b : Nat) (hk : k % 2 = 1) (h3 : 3 ≤ k) (hb : 3*k*k ≤ b) (R : Colour)
    (hR : SymmetricOn (k*(b-1)+1) R) : RedNest k (k*(b-1)+1) R ∨ Blue (k*(b-1)+1) b R := by
  by_cases hB : Blue (k*(b-1)+1) b R
  · exact .inr hB
  by_cases hN : RedNest k (k*(b-1)+1) R
  · exact .inl hN
  exfalso
  have b1 : 1 ≤ b := Nat.le_trans (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) hb
  obtain ⟨j, rfl⟩ : ∃ j, k = 2*j+1 := ⟨k/2, by omega⟩
  have hw (v) (hv : v < (2*j+1)*(b-1)+1) : 1 ≤ label R v ∧ label R v ≤ b-1 := by
    refine ⟨(label_spec R v).1, ?_⟩
    have : ¬ b ≤ label R v := fun h => hB (blue_of_label (by omega) hv h)
    omega
  rcases word_bound (w := label R) (L := b-1) (by omega) hR
      (fun u v huv _ h => weak_inv u v huv h) hw hN with h|⟨m₁, m₂, m₃, h₁, h₂, h₃, h⟩
  · omega
  · have e : 2*j+1 = 2*j-1+2 := by omega
    rw [e] at h₁ h₂ h₃ h hb
    exact arith (2*j-1) (b-1) m₁ m₂ m₃ (by rw [Nat.sub_add_cancel b1]; exact hb)
      h₁ h₂ h₃ (by omega)

/-! ### Lower bound by circular distance (Kucheriya–Petr–Yan, Prop. 3.9) -/

/-- Both arcs between the two points have length at least k. -/
abbrev farK (k N x y : Nat) : Prop :=
  (x + k ≤ y ∧ y + k ≤ x + N) ∨ (y + k ≤ x ∧ x + k ≤ y + N)

def nearK (k N : Nat) : Colour := fun x y =>
  decide (x ≠ y ∧ ¬ farK k N x y)

theorem nearK_iff (k N x y : Nat) : nearK k N x y = true ↔ x ≠ y ∧ ¬ farK k N x y :=
  decide_eq_true_iff

theorem nearK_graph (k N : Nat) : Graph N (nearK k N) := by
  constructor
  · intro x _
    simp [nearK]
  · intro x y _ _
    apply Bool.eq_iff_iff.mpr
    rw [nearK_iff, nearK_iff]
    unfold farK
    omega

theorem farK_rotate {k N x y : Nat} (hx : x < N) (hy : y < N) (r : Nat) :
    farK k N ((x+r) % N) ((y+r) % N) ↔ farK k N x y := by
  have hN : 0 < N := by omega
  have h₁ := wrap hx r
  have h₂ := wrap hy r
  have h₃ := Nat.mod_lt (x+r) hN
  have h₄ := Nat.mod_lt (y+r) hN
  unfold farK
  omega

/-- The middle chord f j, f (3j+1) of a (2j+1)-nest has 2j other points on each open arc. -/
theorem no_red (j N : Nat) : ¬ RedNest (2*j+1) N (nearK (2*j+1) N) := by
  rintro ⟨f, r, h, edges⟩
  have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) (h.1 ⟨0, by omega⟩)
  let key : Nat → Nat := fun n => if hn : n < 2*(2*j+1) then (f ⟨n, hn⟩ + r) % N else 0
  have kv (n) (hn : n < 2*(2*j+1)) : key n = (f ⟨n, hn⟩ + r) % N := by
    simp only [key]; rw [dite_eq_left hn]
  have kinc (n) (hn : n + 1 < 2*(2*j+1)) : key n < key (n+1) := by
    rw [kv n (by omega), kv (n+1) hn]
    exact h.2 ⟨n, by omega⟩ ⟨n+1, hn⟩ (show n < n+1 by omega)
  have ca := chain_add kinc
  let a : Fin (2*(2*j+1)) := ⟨j, by omega⟩
  have ra : a.rev = ⟨3*j+1, by omega⟩ := Fin.ext (by simp [Fin.val_rev, a]; omega)
  have he : nearK _ N (f a) (f a.rev) = true := edges a
  apply ((nearK_iff _ _ _ _).mp he).2
  apply (farK_rotate (h.1 a) (h.1 a.rev) r).mp
  have ka : key j = (f a + r) % N := kv j (by omega)
  have kb : key (3*j+1) = (f a.rev + r) % N := by rw [ra]; exact kv _ _
  have c1 := ca j (2*j+1) (by omega)
  have c2 := ca (3*j+1) j (by omega)
  have c3 := ca 0 j (by omega)
  have c4 : key (3*j+1+j) < N := by rw [kv _ (by omega)]; exact Nat.mod_lt _ hN
  rw [show j + (2*j+1) = 3*j+1 by omega] at c1
  rw [Nat.zero_add] at c3
  left
  omega

theorem progress {k N b : Nat} {g : Fin b → Nat} {r : Nat} (h : Cyclic N g r)
    (st : Steps (nearK k N) g) (i : Nat) (hi : i < b) :
    k*i ≤ (g ⟨i, hi⟩ + r) % N := by
  induction i with
  | zero => simp
  | succ i ih =>
    let u : Fin b := ⟨i, by omega⟩
    let v : Fin b := ⟨i+1, hi⟩
    have e : nearK k N (g u) (g v) = false := st u hi
    have ne : g u ≠ g v := distinct h u v (by simp [u, v])
    have hf : farK k N (g u) (g v) := by
      apply Classical.byContradiction
      intro notFar
      have : nearK k N (g u) (g v) = true := (nearK_iff _ _ _ _).mpr ⟨ne, notFar⟩
      rw [e] at this
      contradiction
    have hr := (farK_rotate (h.1 u) (h.1 v) r).mpr hf
    have hlt := h.2 u v (show i < i+1 by omega)
    have hl : k*i ≤ (g u + r) % N := ih u.isLt
    change k*(i+1) ≤ (g v + r) % N
    rw [Nat.mul_succ]
    unfold farK at hr
    dsimp only at hlt
    omega

theorem no_blue (k b : Nat) (hk : 1 ≤ k) (hb : 2 ≤ b) :
    ¬ Blue (k*(b-1)) b (nearK k (k*(b-1))) := by
  rintro ⟨g, r, h, st⟩
  have last := progress h st (b-1) (by omega)
  have bound := Nat.mod_lt (g ⟨b-1, by omega⟩ + r)
    (show 0 < k*(b-1) from Nat.mul_pos (by omega) (by omega))
  omega

theorem lower (k b : Nat) (hk : k % 2 = 1) (hb : 2 ≤ b) :
    ∃ R, Graph (k*(b-1)) R ∧ ¬ RedNest k (k*(b-1)) R ∧ ¬ Blue (k*(b-1)) b R := by
  obtain ⟨j, rfl⟩ : ∃ j, k = 2*j+1 := ⟨k/2, by omega⟩
  exact ⟨nearK _ _, nearK_graph _ _, no_red j _, no_blue _ b (by omega) hb⟩

/-- Conjecture 4.32 of Bašić–Damnjanović–Stevanović–Stošić for odd k ≥ 3 and b ≥ 3k²:
R_cyc(M^nest_{2k}, P^mon_b) = k(b-1) + 1. -/
theorem solution : ∀ k b, k % 2 = 1 → 3 ≤ k → 3*k*k ≤ b →
    (∀ R, SymmetricOn (k*(b-1)+1) R → RedNest k (k*(b-1)+1) R ∨ Blue (k*(b-1)+1) b R) ∧
    (∃ R, Graph (k*(b-1)) R ∧ ¬ RedNest k (k*(b-1)) R ∧ ¬ Blue (k*(b-1)) b R) := by
  intro k b hk h3 hb
  have : 27 ≤ 3*k*k := Nat.mul_le_mul (show 9 ≤ 3*k by omega) h3
  exact ⟨upper k b hk h3 hb, lower k b hk (by omega)⟩

end AutoMath.CyclicNestedOdd
