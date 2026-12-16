import Init

/-!
Bašić–Damnjanović–Stevanović–Stošić, Conjecture 4.32 for a = 6.
Use a single cut for the upper bound. The positions of any two large enough
label classes already force a red cyclic nesting. The kernel checks the 57 small
words below by reduction. The lower construction is that of
Kucheriya–Petr–Yan, Proposition 3.9.
-/

namespace AutoMath.CyclicNestedSixCore

abbrev Colour := Nat → Nat → Bool

def SymmetricOn (N : Nat) (R : Colour) : Prop :=
  ∀ x y, x < N → y < N → R x y = R y x

def Graph (N : Nat) (R : Colour) : Prop :=
  (∀ x, x < N → R x x = false) ∧ SymmetricOn N R

def Increasing {k : Nat} (f : Fin k → Nat) : Prop :=
  ∀ i j, i < j → f i < f j

def Cyclic {k : Nat} (N : Nat) (f : Fin k → Nat) (r : Nat) : Prop :=
  (∀ i, f i < N) ∧ Increasing (fun i => (f i + r) % N)

def Red (N : Nat) (R : Colour) : Prop :=
  ∃ (f : Fin 6 → Nat) (r : Nat), Cyclic N f r ∧ ∀ i, R (f i) (f i.rev) = true

def Steps {k : Nat} (R : Colour) (g : Fin k → Nat) : Prop :=
  ∀ (i : Fin k) (h : i.val + 1 < k), R (g i) (g ⟨i.val + 1, h⟩) = false

def Blue (N b : Nat) (R : Colour) : Prop :=
  ∃ (g : Fin b → Nat) (r : Nat), Cyclic N g r ∧ Steps R g

/-! ### The finite lemma on words -/

/-- Shuffles of length n with p true letters. -/
def shuffles : Nat → Nat → List (List Bool)
  | 0, p => if p = 0 then [[]] else []
  | n+1, 0 => (shuffles n 0).map (false :: ·)
  | n+1, p+1 => (shuffles n p).map (true :: ·) ++ (shuffles n (p+1)).map (false :: ·)

def words (p q : Nat) := shuffles (p+q) p

/-- Linearise at p by lifting the initial segment by one circumference. -/
def rank (n p i : Nat) := if i < p then n + i else i

/-- Start at p and omit the point at offset s (s = 6 omits nothing). -/
def pos (n p s : Nat) (i : Fin 6) :=
  (p + i.val + (if i.val < s then 0 else 1)) % n

def test (w : List Bool) (p s : Nat) : Bool :=
  let t := pos w.length p s
  decide (∀ i : Fin 6, w[t i]? = w[t i.rev]?) &&
  decide (∀ i : Fin 6, t i < w.length) &&
  decide (∀ i j : Fin 6, i < j → rank w.length p (t i) < rank w.length p (t j))

def good (w : List Bool) : Bool :=
  (List.range w.length).any fun p => (List.range 7).any (test w p)

set_option maxHeartbeats 4000000 in
theorem table : (words 6 0 ++ words 5 2 ++ words 4 3).all good = true := by
  decide +kernel

theorem first_true {w : List Bool} {p q : Nat} (h : w ∈ words p q) :
    true :: w ∈ words (p+1) q := by
  unfold words at *
  rw [Nat.succ_add, shuffles]
  exact List.mem_append_left _ (List.mem_map.mpr ⟨w, h, rfl⟩)

theorem first_false {w : List Bool} {p q : Nat} (h : w ∈ words p q) :
    false :: w ∈ words p (q+1) := by
  unfold words at *
  cases p with
  | zero => rw [Nat.add_succ, shuffles]; exact List.mem_map.mpr ⟨w, h, rfl⟩
  | succ p =>
    rw [Nat.add_succ, shuffles]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨w, h, rfl⟩)

/-- Select the requested multiplicities without reordering the points. -/
theorem select_word (c : Nat → Nat) {a d : Nat} (hne : a ≠ d)
    (xs : List Nat) (p q : Nat)
    (ha : p ≤ (xs.map c).count a) (hd : q ≤ (xs.map c).count d) :
    ∃ ys : List Nat, ys.Sublist xs ∧ (∀ v ∈ ys, c v = a ∨ c v = d) ∧
      ys.map (fun v => c v == a) ∈ words p q := by
  induction xs generalizing p q with
  | nil =>
    simp at ha hd
    subst p q
    exact ⟨[], .slnil, by simp, by simp [words, shuffles]⟩
  | cons x xs ih =>
    simp only [List.map_cons, List.count_cons, beq_iff_eq] at ha hd
    by_cases takeA : c x = a ∧ 0 < p
    · obtain ⟨hx, hp⟩ := takeA
      cases p with
      | zero => omega
      | succ p =>
        obtain ⟨ys, hs, hc, hw⟩ := ih p q (by split at ha <;> omega) (by split at hd <;> omega)
        refine ⟨x :: ys, hs.cons_cons _, ?_, ?_⟩
        · simp only [List.forall_mem_cons]
          exact ⟨Or.inl hx, hc⟩
        · simpa [hx] using first_true hw
    by_cases takeD : c x = d ∧ 0 < q
    · obtain ⟨hx, hq⟩ := takeD
      cases q with
      | zero => omega
      | succ q =>
        obtain ⟨ys, hs, hc, hw⟩ := ih p q (by split at ha <;> omega) (by split at hd <;> omega)
        refine ⟨x :: ys, hs.cons_cons _, ?_, ?_⟩
        · simp only [List.forall_mem_cons]
          exact ⟨Or.inr hx, hc⟩
        · simpa [hx, beq_eq_false_iff_ne.mpr (Ne.symm hne)] using first_false hw
    obtain ⟨ys, hs, hc, hw⟩ := ih p q (by split at ha <;> omega) (by split at hd <;> omega)
    exact ⟨ys, hs.cons _, hc, hw⟩

/-- Shifting p to zero is equivalent to lifting the initial segment. -/
theorem rotate_eq {n x p : Nat} (hx : x < n) (hp : p < n) :
    (x + (n - p)) % n = rank n p x - p := by
  unfold rank
  split
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem lift_order {n N p i j : Nat} (x : Nat → Nat)
    (bound : ∀ u, u < n → x u < N)
    (inc : ∀ u v, u < n → v < n → u < v → x u < x v)
    (hp : p < n) (hi : i < n) (hj : j < n)
    (h : rank n p i < rank n p j) :
    (x i + (N - x p)) % N < (x j + (N - x p)) % N := by
  rw [rotate_eq (bound i hi) (bound p hp), rotate_eq (bound j hj) (bound p hp)]
  have hi' := bound i hi
  have hj' := bound j hj
  have hp' := bound p hp
  have h₁ := inc i j hi hj
  have h₂ := inc i p hi hp
  have h₃ := inc j p hj hp
  have h₄ := inc p i hp hi
  have h₅ := inc p j hp hj
  have h₆ : i = p → x i = x p := congrArg x
  have h₇ : j = p → x j = x p := congrArg x
  unfold rank at h ⊢
  split at h <;> split at h <;> split <;> split <;> omega

theorem rev_ne (i : Fin 6) : i ≠ i.rev := by
  revert i
  decide +kernel

theorem distinct {k N r : Nat} {f : Fin k → Nat} (h : Cyclic N f r)
    (i j : Fin k) (hij : i ≠ j) : f i ≠ f j := by
  intro e
  rcases Nat.lt_or_gt_of_ne (show i.val ≠ j.val from fun he => hij (Fin.ext he)) with hlt|hlt
  · have h' := h.2 i j hlt
    simp only [e] at h'
    exact Nat.lt_irrefl _ h'
  · have h' := h.2 j i hlt
    simp only [e] at h'
    exact Nat.lt_irrefl _ h'

/-- Interpret a successful word test on any increasing list of actual points. -/
theorem lift_word {R : Colour} {N : Nat} (xs : List Nat)
    (hs : xs.Sublist (List.range N)) (letter : Nat → Bool)
    (clique : ∀ u ∈ xs, ∀ v ∈ xs, u ≠ v → letter u = letter v → R u v = true)
    (hg : good (xs.map letter) = true) : Red N R := by
  simp only [good, List.length_map, List.any_eq_true, List.mem_range, test, Bool.and_eq_true,
    decide_eq_true_eq] at hg
  obtain ⟨p, hp, s, _, ⟨⟨he, ht⟩, ho⟩⟩ := hg
  let x (i : Nat) := xs[i]?.getD 0
  have hget (i) (hi : i < xs.length) : x i = xs[i] := by
    simp [x, List.getElem?_eq_getElem hi]
  have mem (i) (hi : i < xs.length) : x i ∈ xs := by
    rw [hget i hi]
    exact List.getElem_mem hi
  have bound (i) (hi : i < xs.length) : x i < N :=
    List.mem_range.mp (hs.subset (mem i hi))
  have inc (i j) (hi : i < xs.length) (hj : j < xs.length) (hij : i < j) : x i < x j := by
    rw [hget i hi, hget j hj]
    exact List.pairwise_iff_getElem.mp (List.pairwise_lt_range.sublist hs) i j hi hj hij
  let t := pos xs.length p s
  let f (i : Fin 6) := x (t i)
  have cy : Cyclic N f (N - x p) :=
    ⟨fun i => bound _ (ht i),
     fun i j hij => lift_order x bound inc hp (ht i) (ht j) (ho i j hij)⟩
  refine ⟨f, _, cy, fun i => clique _ (mem _ (ht i)) _ (mem _ (ht i.rev))
    (distinct cy _ _ (rev_ne i)) ?_⟩
  have eq := he i
  simp only [List.getElem?_map, List.getElem?_eq_getElem (ht i),
    List.getElem?_eq_getElem (ht i.rev), Option.map_some, Option.some.injEq] at eq
  unfold f t
  rw [hget _ (ht i), hget _ (ht i.rev)]
  exact eq

def Classes (N : Nat) (R : Colour) (c : Nat → Nat) : Prop :=
  ∀ u v, u < N → v < N → u ≠ v → c u = c v → R u v = true

theorem force {R : Colour} {N : Nat} {c : Nat → Nat}
    (hc : Classes N R c) {a d p q : Nat} (hne : a ≠ d)
    (ha : p ≤ ((List.range N).map c).count a)
    (hd : q ≤ ((List.range N).map c).count d)
    (cases : (p = 6 ∧ q = 0) ∨ (p = 5 ∧ q = 2) ∨ (p = 4 ∧ q = 3)) : Red N R := by
  obtain ⟨xs, hs, hm, hw⟩ := select_word c hne (List.range N) p q ha hd
  apply lift_word xs hs (fun v => c v == a)
  · intro u hu v hv huv he
    apply hc u v (List.mem_range.mp (hs.subset hu)) (List.mem_range.mp (hs.subset hv)) huv
    have eq : c u = a ↔ c v = a := by
      exact (beq_iff_eq (a := c u) (b := a)).symm.trans (by rw [he, beq_iff_eq])
    have hu' := hm u hu
    have hv' := hm v hv
    omega
  · apply List.all_eq_true.mp table
    simp only [List.mem_append]
    rcases cases with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
    · exact .inl (.inl hw)
    · exact .inl (.inr hw)
    · exact .inr hw

/-! ### Capacity of the classes -/

/-- Number of entries in classes 1 through k. -/
def mass (xs : List Nat) : Nat → Nat
  | 0 => 0
  | k+1 => mass xs k + xs.count (k+1)

theorem mass_cons (x : Nat) (xs : List Nat) (k : Nat) :
    mass (x :: xs) k = mass xs k + if 0 < x ∧ x ≤ k then 1 else 0 := by
  induction k with
  | zero => simp [mass] <;> omega
  | succ k ih =>
    simp only [mass, ih, List.count_cons, beq_iff_eq]
    split <;> split <;> split <;> omega

theorem mass_eq (xs : List Nat) (k : Nat) (h : ∀ x ∈ xs, 0 < x ∧ x ≤ k) :
    mass xs k = xs.length := by
  induction xs with
  | nil => induction k <;> simp_all [mass]
  | cons x xs ih =>
    rw [mass_cons, ite_eq_left (h x (by simp)), ih (fun v hv => h v (by simp [hv]))]
    rfl

/-- Every class has capacity m, with one possible exception of capacity m + e. -/
theorem capacity (xs : List Nat) (k a m e : Nat)
    (h : ∀ x ∈ xs, 0 < x ∧ x ≤ k)
    (ha : xs.count a ≤ m + e) (hd : ∀ d, a ≠ d → xs.count d ≤ m) :
    xs.length ≤ m * k + e := by
  rw [← mass_eq xs k h]
  suffices ∀ t, mass xs t ≤ m * t + (if a ≤ t then e else 0) by
    have := this k
    split at this <;> omega
  intro t
  induction t with
  | zero => simp [mass]
  | succ t ih =>
    rw [mass, Nat.mul_succ]
    by_cases he : a = t+1
    · subst a
      rw [ite_eq_right (by omega)] at ih
      rw [ite_eq_left (by omega)]
      omega
    · have := hd _ he
      split at ih <;> split <;> omega

theorem pigeonhole {N k : Nat} (hk : 2 ≤ k) (hn : N = 3*k+1)
    {R : Colour} {c : Nat → Nat} (hc : Classes N R c)
    (hl : ∀ v, v < N → 0 < c v ∧ c v ≤ k) : Red N R := by
  let xs := (List.range N).map c
  have len : xs.length = N := by simp [xs]
  have bounds (x) (hx : x ∈ xs) : 0 < x ∧ x ≤ k := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    exact hl v (List.mem_range.mp hv)
  apply Classical.byContradiction
  intro no
  have small (a) : xs.count a ≤ 5 := by
    apply Nat.le_of_not_gt
    intro h
    exact no (force hc (Nat.ne_of_lt (Nat.lt_succ_self a)) (show 6 ≤ xs.count a from h)
      (Nat.zero_le _) (.inl ⟨rfl, rfl⟩))
  by_cases big : ∃ a, 5 ≤ xs.count a
  · obtain ⟨a, ha⟩ := big
    have cap := capacity xs k a 1 4 bounds (small a) (by
      intro d hne
      apply Nat.le_of_not_gt
      intro hd
      exact no (force hc hne ha (show 2 ≤ xs.count d from hd) (.inr (.inl ⟨rfl, rfl⟩))))
    omega
  have mid (a) : xs.count a ≤ 4 := by
    have : ¬ 5 ≤ xs.count a := fun h => big ⟨a, h⟩
    omega
  by_cases four : ∃ a, 4 ≤ xs.count a
  · obtain ⟨a, ha⟩ := four
    have cap := capacity xs k a 2 2 bounds (mid a) (by
      intro d hne
      apply Nat.le_of_not_gt
      intro hd
      exact no (force hc hne ha (show 3 ≤ xs.count d from hd) (.inr (.inr ⟨rfl, rfl⟩))))
    omega
  have low (a) : xs.count a ≤ 3 := by
    have : ¬ 4 ≤ xs.count a := fun h => four ⟨a, h⟩
    omega
  have cap := capacity xs k 0 3 0 bounds (low 0) (fun d _ => low d)
  omega

/-! ### Longest increasing blue paths at the fixed cut -/

/-- The sentinel 0 permits the one-vertex path even at vertex 0. -/
def options (R : Colour) (v : Nat) (prev : ∀ u, u < v → Nat) :=
  0 :: (List.range v).attach.map fun u =>
    if R u.val v then 0 else prev u.val (List.mem_range.mp u.property)

/-- Strong recursion on the last vertex. -/
def label (R : Colour) (v : Nat) : Nat :=
  ((options R v (fun u _ => label R u)).max?).getD 0 + 1
termination_by v

theorem label_spec (R : Colour) (v : Nat) :
    0 < label R v ∧
    (∀ u, u < v → R u v = false → label R u < label R v) ∧
    (label R v = 1 ∨ ∃ u, u < v ∧ R u v = false ∧ label R v = label R u + 1) := by
  let xs := options R v (fun u _ => label R u)
  have someMax : ∃ m, xs.max? = some m := by
    cases h : xs.max? with
    | none => have := List.max?_eq_none_iff.mp h; simp [xs, options] at this
    | some m => exact ⟨m, rfl⟩
  obtain ⟨m, hm⟩ := someMax
  have eq : label R v = m + 1 := by
    rw [label]
    change xs.max?.getD 0 + 1 = _
    rw [hm]
    rfl
  obtain ⟨mem, ge⟩ := List.max?_eq_some_iff.mp hm
  rw [eq]
  refine ⟨Nat.succ_pos _, ?_, ?_⟩
  · intro u huv hblue
    apply Nat.lt_succ_of_le
    apply ge
    exact List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨⟨u, List.mem_range.mpr huv⟩, List.mem_attach _ _, by simp [hblue]⟩)
  · rcases List.mem_cons.mp mem with hz|ht
    · exact .inl (by omega)
    obtain ⟨u, _, he⟩ := List.mem_map.mp ht
    cases h : R u.val v with
    | true => simp [h] at he; exact .inl (by omega)
    | false =>
      simp [h] at he
      exact .inr ⟨u.val, List.mem_range.mp u.property, h, by omega⟩

theorem labels_are_cliques {N : Nat} {R : Colour} (h : SymmetricOn N R) :
    Classes N R (label R) := by
  intro u v hu hv hne he
  cases e : R u v with
  | true => rfl
  | false =>
    rcases Nat.lt_or_gt_of_ne hne with hlt|hlt
    · have := (label_spec R v).2.1 u hlt e
      omega
    · rw [h u v hu hv] at e
      have := (label_spec R u).2.1 v hlt e
      omega

theorem to_last {k : Nat} {g : Fin (k+1) → Nat} (inc : Increasing g)
    (i : Fin (k+1)) : g i ≤ g (Fin.last k) := by
  by_cases h : i.val < k
  · exact Nat.le_of_lt (inc i (Fin.last k) h)
  · have eq : i = Fin.last k := Fin.ext (show i.val = k by omega)
    rw [eq]
    exact Nat.le_refl _

def appendPoint {k : Nat} (g : Fin (k+1) → Nat) (v : Nat) (i : Fin (k+2)) :=
  if h : i.val < k+1 then g ⟨i.val, h⟩ else v

theorem extend {R : Colour} {k v : Nat} {g : Fin (k+1) → Nat}
    (inc : Increasing g) (st : Steps R g) (lt : g (Fin.last k) < v)
    (edge : R (g (Fin.last k)) v = false) :
    Increasing (appendPoint g v) ∧ Steps R (appendPoint g v) ∧
    appendPoint g v (Fin.last (k+1)) = v := by
  refine ⟨?_, ?_, by simp [appendPoint, Fin.last]⟩
  · intro i j hij
    have hi : i.val < k+1 := by omega
    unfold appendPoint
    rw [dite_eq_left hi]
    split
    · exact inc _ _ hij
    · exact Nat.lt_of_le_of_lt (to_last inc _) lt
  · intro i hi
    have h : i.val < k+1 := by omega
    unfold appendPoint
    rw [dite_eq_left h]
    split
    · exact st ⟨i.val, h⟩ (by assumption)
    · rename_i hn
      change ¬ i.val + 1 < k+1 at hn
      have he : (⟨i.val, h⟩ : Fin (k+1)) = Fin.last k := Fin.ext (show i.val = k by omega)
      rw [he]
      exact edge

/-- Every positive length up to the label is attained, with the specified endpoint. -/
theorem extract (R : Colour) (k v : Nat) (h : k+1 ≤ label R v) :
    ∃ g : Fin (k+1) → Nat, Increasing g ∧ Steps R g ∧ g (Fin.last k) = v := by
  induction k generalizing v with
  | zero =>
    exact ⟨fun _ => v, fun i j hij => by omega, fun i hi => by omega, rfl⟩
  | succ k ih =>
    rcases (label_spec R v).2.2 with h₁|⟨u, huv, edge, eq⟩
    · omega
    obtain ⟨g, inc, st, last⟩ := ih u (by omega)
    rw [← last] at huv edge
    exact ⟨appendPoint g v, extend inc st huv edge⟩

theorem blue_of_label {R : Colour} {b v N : Nat} (hb : 0 < b)
    (hv : v < N) (h : b ≤ label R v) : Blue N b R := by
  cases b with
  | zero => omega
  | succ k =>
    obtain ⟨g, inc, st, last⟩ := extract R k v h
    have bound (i) : g i < N := Nat.lt_of_le_of_lt (to_last inc i) (last ▸ hv)
    refine ⟨g, 0, ⟨bound, ?_⟩, st⟩
    intro i j hij
    simp only [Nat.add_zero, Nat.mod_eq_of_lt (bound _)]
    exact inc i j hij

/-- The upper bound only uses symmetry. Diagonal values are immaterial. -/
theorem upper (b : Nat) (hb : 3 ≤ b) (R : Colour) (hR : SymmetricOn (3*b-2) R) :
    Red (3*b-2) R ∨ Blue (3*b-2) b R := by
  by_cases h : Blue (3*b-2) b R
  · exact Or.inr h
  left
  apply pigeonhole (k := b-1) (by omega) (by omega) (labels_are_cliques hR)
  intro v hv
  refine ⟨(label_spec R v).1, ?_⟩
  have low : ¬ b ≤ label R v := fun he => h (blue_of_label (by omega) hv he)
  omega

/-! ### Lower bound by circular distance -/

/-- Both arcs between the two points have length at least three. -/
abbrev far (N x y : Nat) : Prop :=
  (x + 3 ≤ y ∧ y + 3 ≤ x + N) ∨ (y + 3 ≤ x ∧ x + 3 ≤ y + N)

def near (N : Nat) : Colour := fun x y =>
  decide (x ≠ y ∧ ¬ far N x y)

theorem near_iff (N x y : Nat) : near N x y = true ↔ x ≠ y ∧ ¬ far N x y :=
  decide_eq_true_iff

theorem near_graph (N : Nat) : Graph N (near N) := by
  constructor
  · intro x _
    simp [near]
  · intro x y _ _
    apply Bool.eq_iff_iff.mpr
    rw [near_iff, near_iff]
    unfold far
    omega

theorem wrap {N x : Nat} (hx : x < N) (r : Nat) :
    (x+r) % N = x + r % N ∨ (x+r) % N + N = x + r % N := by
  have hr := Nat.mod_lt r (show 0 < N by omega)
  rw [← Nat.add_mod_mod]
  by_cases h : x + r % N < N
  · exact Or.inl (Nat.mod_eq_of_lt h)
  · right
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem far_rotate {N x y : Nat} (hx : x < N) (hy : y < N) (r : Nat) :
    far N ((x+r) % N) ((y+r) % N) ↔ far N x y := by
  have hN : 0 < N := by omega
  have h₁ := wrap hx r
  have h₂ := wrap hy r
  have h₃ := Nat.mod_lt (x+r) hN
  have h₄ := Nat.mod_lt (y+r) hN
  unfold far
  omega

/-- The middle chord has two other points on each open arc. -/
theorem no_red (N : Nat) : ¬ Red N (near N) := by
  rintro ⟨f, r, h, edges⟩
  have he : near N (f 1) (f 4) = true := edges 1
  apply ((near_iff _ _ _).mp he).2
  apply (far_rotate (h.1 1) (h.1 4) r).mp
  left
  have h₀ := h.2 0 1 (by decide)
  have h₁ := h.2 1 2 (by decide)
  have h₂ := h.2 2 3 (by decide)
  have h₃ := h.2 3 4 (by decide)
  have h₄ := h.2 4 5 (by decide)
  have h₅ := Nat.mod_lt (f 5+r) (show 0 < N from Nat.lt_of_le_of_lt (Nat.zero_le _) (h.1 5))
  dsimp only at h₀ h₁ h₂ h₃ h₄
  omega

theorem progress {N b : Nat} {g : Fin b → Nat} {r : Nat} (h : Cyclic N g r)
    (st : Steps (near N) g) (i : Nat) (hi : i < b) :
    3*i ≤ (g ⟨i, hi⟩ + r) % N := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    let u : Fin b := ⟨i, by omega⟩
    let v : Fin b := ⟨i+1, hi⟩
    have e : near N (g u) (g v) = false := st u hi
    have ne : g u ≠ g v := distinct h u v (by simp [u, v])
    have hf : far N (g u) (g v) := by
      apply Classical.byContradiction
      intro notFar
      have : near N (g u) (g v) = true := (near_iff _ _ _).mpr ⟨ne, notFar⟩
      rw [e] at this
      contradiction
    have hr := (far_rotate (h.1 u) (h.1 v) r).mpr hf
    have hlt := h.2 u v (show i < i+1 by omega)
    have hl : 3*i ≤ (g u + r) % N := ih u.isLt
    change 3*(i+1) ≤ (g v + r) % N
    unfold far at hr
    dsimp only at hlt
    omega

theorem no_blue (b : Nat) (hb : 3 ≤ b) : ¬ Blue (3*b-3) b (near (3*b-3)) := by
  rintro ⟨g, r, h, st⟩
  have last := progress h st (b-1) (by omega)
  have bound := Nat.mod_lt (g ⟨b-1, by omega⟩ + r) (show 0 < 3*b-3 by omega)
  omega

theorem lower (b : Nat) (hb : 3 ≤ b) :
    ∃ R, Graph (3*b-3) R ∧ ¬ Red (3*b-3) R ∧ ¬ Blue (3*b-3) b R :=
  ⟨near _, near_graph _, no_red _, no_blue b hb⟩

/-- Both Ramsey bounds, with an irreflexive lower witness. -/
theorem solution : ∀ b : Nat, 3 ≤ b →
    (∀ R, SymmetricOn (3*b-2) R → Red (3*b-2) R ∨ Blue (3*b-2) b R) ∧
    (∃ R, Graph (3*b-3) R ∧ ¬ Red (3*b-3) R ∧ ¬ Blue (3*b-3) b R) :=
  fun b hb => ⟨upper b hb, lower b hb⟩

end AutoMath.CyclicNestedSixCore
