import AutoMath.CyclicNestedEvenExact

/-!
Bašić et al., Conjecture 4.32, even k. Fixed blocks of sizes h,d,…,d,h
after each deletion locate a red half-nest much more precisely than a
length bound alone. Slide the deleted vertex through a fixed half-nest.
At the first switch from meeting its left copy to meeting its right copy,
the two consecutive choices must still intersect.
-/

namespace AutoMath.CyclicNestedEvenSmall

open CyclicNestedSixCore
open CyclicNestedOdd (RedNest chain tot tot_one tot_add tot_congr weak_inv)

variable {N h d m s t l r : Nat} {R : Colour}

/-! ### Lifted arcs

Positions are absolute natural numbers, reduced modulo N only when
reading colours. The rotation and splice follow CyclicNestedEvenSharp.
-/

/-- The rotation sending s to 0 identifies the whole lifted interval
[s,s+N) with its offsets. In particular it preserves strict order there. -/
private theorem unroll {s x N : Nat} (hs : s ≤ x) (hx : x < s+N) :
    (x % N + (N - s % N)) % N = x - s := by
  have h := Nat.mod_lt s (show 0 < N by omega)
  have e : x = (x - s) + s := by omega
  have z : (s + (N - s % N)) % N = 0 := by
    rw [← Nat.mod_add_mod s, Nat.add_sub_of_le (Nat.le_of_lt h), Nat.mod_self]
  conv => lhs; rw [Nat.mod_add_mod, e, Nat.add_assoc, ← Nat.add_mod_mod (x-s), z, Nat.add_zero]
  exact Nat.mod_eq_of_lt (by omega)

private def redAt (N : Nat) (R : Colour) (s i j : Nat) : Prop :=
  R ((s+i) % N) ((s+j) % N) = true

/-- Positions of a linear nest, with the relation required left to right. -/
private def LinearRed (N : Nat) (R : Colour) (s h l r : Nat) : Prop :=
  ∃ f : Nat → Nat, (∀ i, i < 2*h → l ≤ f i ∧ f i < r) ∧
    (∀ i j, i < j → j < 2*h → f i < f j) ∧
    ∀ i, i < h → redAt N R s (f i) (f (2*h-(i+1)))

variable {k : Nat}

private theorem redSymm (hN : 0 < N) (sym : SymmetricOn N R) {i j : Nat}
    (edge : redAt N R s i j) : redAt N R s j i := by
  unfold redAt at *
  rw [sym _ _ (Nat.mod_lt _ hN) (Nat.mod_lt _ hN)]
  exact edge

private theorem fromLinear {a : Nat} (hN : 0 < N) (sym : SymmetricOn N R)
    (nest : LinearRed N R s k a (a+N)) : RedNest k N R := by
  obtain ⟨f, b, inc, edges⟩ := nest
  let g (i : Fin (2*k)) := (s+f i.val) % N
  have rot (i : Fin (2*k)) : (g i + (N - (s+a) % N)) % N = (s+f i.val) - (s+a) := by
    have := b _ i.isLt
    exact unroll (by omega) (by omega)
  refine ⟨g, N - (s+a) % N, ⟨fun _ => Nat.mod_lt _ hN, ?_⟩, ?_⟩
  · intro i j hij
    dsimp only
    rw [rot, rot]
    have := b _ i.isLt
    have := inc _ _ hij j.isLt
    omega
  · intro i
    change redAt N R s (f i.val) (f i.rev.val)
    rw [Fin.val_rev]
    by_cases hi : i.val < k
    · exact edges _ hi
    apply redSymm hN sym
    have he := edges (2*k-(i.val+1)) (by omega)
    rwa [show 2*k-(2*k-(i.val+1)+1) = i.val by omega] at he

/-- Fact 0. Start at the second half of f, traverse g, then the first half
of f lifted by one turn. Only the f-edges have their directions reversed. -/
private theorem combineRed {a b c z : Nat} (hN : 0 < N) (hp : 0 < h)
    (sym : SymmetricOn N R) (ab : b ≤ c) (cz : z ≤ a+N)
    (first : LinearRed N R s h a b) (second : LinearRed N R s h c z) :
    RedNest (2*h) N R := by
  obtain ⟨f, bf, mf, ef⟩ := first
  obtain ⟨g, bg, mg, eg⟩ := second
  have mid := bf h (by omega)
  have other := bg h (by omega)
  let q (i : Nat) :=
    if i < h then f (i+h) else if i < 3*h then g (i-h) else f (i-3*h)+N
  apply fromLinear (s := s) (a := f h) hN sym
  refine ⟨q, ?_, ?_, ?_⟩
  · intro i hi
    unfold q
    split
    · have := bf (i+h) (by omega)
      by_cases zero : i = 0
      · subst i; rw [Nat.zero_add]; omega
      have lt := mf h (i+h) (by omega) (by omega)
      omega
    split
    · have := bg (i-h) (by omega)
      omega
    · have := bf (i-3*h) (by omega)
      have := mf (i-3*h) h (by omega) (by omega)
      omega
  · intro i j hij hj
    unfold q
    split
    · have := bf (i+h) (by omega)
      split
      · exact mf _ _ (by omega) (by omega)
      split
      · have := bg (j-h) (by omega)
        omega
      · have := bf (j-3*h) (by omega)
        omega
    split
    · have := bg (i-h) (by omega)
      split
      · omega
      split
      · exact mg _ _ (by omega) (by omega)
      · have := bf (j-3*h) (by omega)
        omega
    · split
      · omega
      split
      · omega
      exact Nat.add_lt_add_right (mf _ _ (by omega) (by omega)) _
  · intro i hi
    by_cases small : i < h
    · have edge := redSymm hN sym (ef (h-(i+1)) (by omega))
      rw [show 2*h-(h-(i+1)+1) = i+h by omega] at edge
      unfold q redAt
      rw [ite_eq_left small, ite_eq_right (by omega), ite_eq_right (by omega),
        show 2*(2*h)-(i+1)-3*h = h-(i+1) by omega, ← Nat.add_assoc, Nat.add_mod_right]
      exact edge
    · unfold q
      rw [ite_eq_right small, ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        show 2*(2*h)-(i+1)-h = 2*h-(i-h+1) by omega]
      exact eg _ (by omega)

private def Arc (N h : Nat) (R : Colour) (s l : Nat) :=
  LinearRed N R 0 h s (s+l)

private def Intersect (N : Nat) (A : Nat → Nat → Prop) :=
  ∀ ⦃s l t r⦄, A s l → A t r → s+l ≤ t → t+r ≤ s+N → False

private theorem meet (hp : 0 < h) (hn : 0 < N) (sym : SymmetricOn N R)
    (nr : ¬ RedNest (2*h) N R) : Intersect N (Arc N h R) :=
  fun _ _ _ _ a b sep fit => nr (combineRed hn hp sym sep fit a b)

private theorem shift (a : Arc N h R s l) : Arc N h R (s+N) l := by
  obtain ⟨f, b, inc, e⟩ := a
  refine ⟨fun i => f i + N, ?_, ?_, ?_⟩
  · intro i hi
    have := b i hi
    dsimp only
    omega
  · intro i j ij hj
    exact Nat.add_lt_add_right (inc i j ij hj) _
  · intro i hi
    simpa only [redAt, Nat.zero_add, Nat.add_mod_right] using
      (show redAt N R 0 (f i) (f (2*h-(i+1))) from e i hi)

/-! ### Fixed blocks after a deletion -/

private def cut (N : Nat) (R : Colour) (s i j : Nat) :=
  R ((s+i) % N) ((s+j) % N)

private theorem labelBound {L v : Nat} (hv : v < N)
    (noBlue : ¬ Blue N (L+1) R) : label (cut N R s) v ≤ L := by
  apply Nat.le_of_not_lt
  intro large
  obtain ⟨g, inc, steps, last⟩ := extract (cut N R s) L v large
  let f (i : Fin (L+1)) := (s+g i) % N
  have rot (i : Fin (L+1)) : (f i + (N - s % N)) % N = g i := by
    have := to_last inc i
    unfold f
    rw [unroll (by omega) (by omega)]
    omega
  apply noBlue
  refine ⟨f, N - s % N, ⟨fun _ => Nat.mod_lt _ (by omega), ?_⟩, steps⟩
  intro i j hij
  dsimp only
  rw [rot, rot]
  exact inc i j hij

private def Many (h a b : Nat) (P : Nat → Prop) [DecidablePred P] : Prop :=
  h ≤ tot (fun i => if P i then 1 else 0) a b

private theorem allMany {a b : Nat} {P : Nat → Prop} [DecidablePred P]
    (room : a+h ≤ b) (yes : ∀ i, a ≤ i → i < b → P i) : Many h a b P := by
  unfold Many
  rw [tot_congr (g := fun _ => 1) (fun i hi hj => ite_eq_left (yes i hi hj)), tot_one]
  omega

private theorem majority {a b c : Nat} {w : Nat → Nat} (room : a+2*h ≤ b+1) :
    Many h a b (fun i => w i ≤ c) ∨ Many h a b (fun i => c+1 ≤ w i) := by
  have sum := tot_add (fun i => if w i ≤ c then 1 else 0)
    (fun i => if c+1 ≤ w i then 1 else 0) a b
  rw [tot_congr (g := fun _ => 1) (by intro i _ _; split <;> split <;> omega),
    tot_one] at sum
  unfold Many
  dsimp only
  omega

/-- Reverse pairing in a red rectangle. The support bounds allow
the resulting interval to be tighter than the two counting windows. -/
private theorem rect {a b c z u v : Nat} {P Q : Nat → Prop} [DecidablePred P] [DecidablePred Q]
    (sep : b ≤ c) (hi : Many h a b P) (lo : Many h c z Q)
    (left : ∀ i, a ≤ i → i < b → P i → u ≤ i)
    (right : ∀ j, c ≤ j → j < z → Q j → j < v)
    (cross : ∀ i j, a ≤ i → i < b → c ≤ j → j < z → P i → Q j → cut N R s i j = true) :
    Arc N h R (s+u) (v-u) := by
  obtain ⟨f, bf, mf⟩ := CyclicNestedOdd.extract _ _ _ _ hi
  obtain ⟨g, bg, mg⟩ := CyclicNestedOdd.extract _ _ _ _ lo
  let q (i : Nat) := if i < h then s+f i else s+g (i-h)
  refine ⟨q, ?_, ?_, ?_⟩
  · intro i hi'
    have lower (j) (hj : j < h) := left _ (bf j hj).1 (bf j hj).2.1 (bf j hj).2.2
    have upper (j) (hj : j < h) := right _ (bg j hj).1 (bg j hj).2.1 (bg j hj).2.2
    unfold q
    split
    · have := bf i (by omega)
      have := lower i (by omega)
      have := bg 0 (by omega)
      have := upper 0 (by omega)
      omega
    · have := bg (i-h) (by omega)
      have := upper (i-h) (by omega)
      have := bf 0 (by omega)
      have := lower 0 (by omega)
      omega
  · intro i j ij hj
    unfold q
    split
    · split
      · exact Nat.add_lt_add_left (chain mf _ _ ij (by omega)) _
      · have := bf i (by omega)
        have := bg (j-h) (by omega)
        omega
    · rw [ite_eq_right (by omega)]
      exact Nat.add_lt_add_left (chain mg _ _ (by omega) (by omega)) _
  · intro i hi'
    simp only [redAt, Nat.zero_add, q, ite_eq_left hi',
      ite_eq_right (show ¬ 2*h-(i+1) < h by omega)]
    have hf := bf i hi'
    have hg := bg (2*h-(i+1)-h) (by omega)
    exact cross _ _ hf.1 hf.2.1 hg.1 hg.2.1 hf.2.2 hg.2.2

/-- Pair h high labels in one block with h low labels in the next.
All edges between the two selections are red. -/
private theorem pair {a b c z : Nat} (_ab : a ≤ b) (_bz : b ≤ z)
    (hi : Many h a b (fun i => c ≤ label (cut N R s) i))
    (lo : Many h b z (fun i => label (cut N R s) i ≤ c)) :
    Arc N h R (s+a) (z-a) := by
  apply rect (Nat.le_refl _) hi lo (fun _ u _ _ => u) (fun _ _ v _ => v)
  intro i j _ ib bj _ hf hg
  exact weak_inv (R := cut N R s) _ _ (by omega) (Nat.le_trans hg hf)

private def High (N h : Nat) (R : Colour) (s a b c : Nat) :=
  Many h a b (fun i => c ≤ label (cut N R s) i)

private theorem start : High N h R s 0 h 1 :=
  allMany (by omega) (fun i _ _ => (label_spec _ i).1)

private theorem step {a b c : Nat} (ab : a ≤ b) (hd : d+1 = 2*h)
    (prev : High N h R s a b c) :
    Arc N h R (s+a) (b+d-a) ∨ High N h R s b (b+d) (c+1) := by
  rcases majority (h := h) (a := b) (b := b+d) (c := c)
    (w := label (cut N R s)) (by omega) with low|high
  · exact .inl (pair ab (by omega) prev low)
  · exact .inr high

private theorem finish {a b L : Nat} (ab : a ≤ b) (room : b+h ≤ N)
    (prev : High N h R s a b L) (nb : ¬ Blue N (L+1) R) :
    Arc N h R (s+a) (b+h-a) :=
  pair ab (by omega) prev (allMany (by omega) (fun _ _ hi => labelBound (by omega) nb))

private def Five (A : Nat → Nat → Prop) (h d p : Nat) :=
  A p (h+d) ∨ A (p+h) (2*d) ∨ A (p+h+d) (2*d) ∨ A (p+h+2*d) (h+d)

private def Six (A : Nat → Nat → Prop) (h d p : Nat) :=
  A p (h+d) ∨ A (p+h) (2*d) ∨ A (p+h+d) (2*d) ∨ A (p+h+2*d) (2*d) ∨
    A (p+h+3*d) (h+d)

private theorem grid5 (hd : d+1 = 2*h) (size : N = 4*d+2)
    (nb : ¬ Blue N 5 R) (p : Nat) : Five (Arc N h R) h d p := by
  rcases step (Nat.zero_le h) hd (start (s := p) (R := R) (N := N)) with a|u
  · exact .inl (by simpa using a)
  rcases step (by omega) hd u with a|v
  · exact .inr (.inl (by rwa [show h+d+d-h = 2*d by omega] at a))
  rcases step (by omega) hd v with a|w
  · exact .inr (.inr (.inl (by
      rwa [show h+d+d+d-(h+d) = 2*d by omega, ← Nat.add_assoc] at a)))
  have a := finish (by omega) (by omega) w nb
  rw [show h+d+d+d+h-(h+d+d) = h+d by omega, show p+(h+d+d) = p+h+2*d by omega] at a
  exact .inr (.inr (.inr a))

private theorem grid6 (hd : d+1 = 2*h) (size : N = 5*d+2)
    (nb : ¬ Blue N 6 R) (p : Nat) : Six (Arc N h R) h d p := by
  rcases step (Nat.zero_le h) hd (start (s := p) (R := R) (N := N)) with a|u
  · exact .inl (by simpa using a)
  rcases step (by omega) hd u with a|v
  · exact .inr (.inl (by rwa [show h+d+d-h = 2*d by omega] at a))
  rcases step (by omega) hd v with a|w
  · exact .inr (.inr (.inl (by
      rwa [show h+d+d+d-(h+d) = 2*d by omega, ← Nat.add_assoc] at a)))
  rcases step (by omega) hd w with a|z
  · exact .inr (.inr (.inr (.inl (by
      rwa [show h+d+d+d+d-(h+d+d) = 2*d by omega,
        show p+(h+d+d) = p+h+2*d by omega] at a))))
  have a := finish (by omega) (by omega) z nb
  rw [show h+d+d+d+d+h-(h+d+d+d) = h+d by omega, show p+(h+d+d+d) = p+h+3*d by omega] at a
  exact .inr (.inr (.inr (.inr a)))

/-! ### Moving the cut

The first point of the order is p. Its predecessor is omitted. Start
with an arc [s,s+m) and move p from s+1 to s+m. Initially the chosen
arc can meet only the copy at s. Finally it can meet only the copy at
s+N. At a switch the two choices must overlap within the same turn.
-/

variable {A : Nat → Nat → Prop}

private theorem switch (meetA : Intersect N A) (fixed : A s m) (pos : 0 < m)
    (P : Nat → Nat → Nat → Prop)
    (choose : ∀ p, ∃ x l, A x l ∧ P p x l)
    (inside : ∀ ⦃p x l⦄, P p x l → p ≤ x ∧ x+l < p+N) :
    ∃ p x l y r, A x l ∧ A y r ∧ P p x l ∧ P (p+1) y r ∧
      x < s+m ∧ s+N < y+r ∧ y < x+l := by
  let left (p : Nat) := ∃ x l, A x l ∧ P p x l ∧ x < s+m
  have initial : left (s+1) := by
    obtain ⟨x, l, a, slot⟩ := choose (s+1)
    have := inside slot
    exact ⟨x, l, a, slot, Nat.lt_of_not_ge fun le => meetA fixed a le (by omega)⟩
  apply Classical.byContradiction
  intro no
  have advance (p) (u : left p) : left (p+1) := by
    obtain ⟨x, l, a, slot, close⟩ := u
    obtain ⟨y, r, b, next⟩ := choose (p+1)
    have := inside slot
    have := inside next
    by_cases le : y < s+m
    · exact ⟨y, r, b, next, le⟩
    have late : s+N < y+r := Nat.lt_of_not_ge fun fit => meetA fixed b (by omega) fit
    have overlap : y < x+l := Nat.lt_of_not_ge fun sep => meetA a b sep (by omega)
    exact False.elim (no ⟨p, x, l, y, r, a, b, slot, next, close, late, overlap⟩)
  have all (i : Nat) : left (s+1+i) := by
    induction i with
    | zero => exact initial
    | succ i ih => exact advance _ ih
  obtain ⟨x, l, _, slot, _⟩ := all (m-1)
  have := inside slot
  omega

private def Slot6 (h d p x l : Nat) :=
  (x = p ∧ l = h+d) ∨
  ((x = p+h ∨ x = p+h+d ∨ x = p+h+2*d) ∧ l = 2*d) ∨
  (x = p+h+3*d ∧ l = h+d)

/-- Two consecutive overlapping choices occupy at most 3d+1 points.
Even the longest fixed arc leaves 3d+2 points outside it. -/
private theorem impossible6 (hd : d+1 = 2*h) (size : N = 5*d+2)
    (meetA : Intersect N A) (grid : ∀ p, Six A h d p) : False := by
  have choose (p) : ∃ x l, A x l ∧ Slot6 h d p x l := by
    rcases grid p with a|a|a|a|a
    · exact ⟨_, _, a, .inl ⟨rfl,rfl⟩⟩
    · exact ⟨_, _, a, .inr (.inl ⟨.inl rfl,rfl⟩)⟩
    · exact ⟨_, _, a, .inr (.inl ⟨.inr (.inl rfl),rfl⟩)⟩
    · exact ⟨_, _, a, .inr (.inl ⟨.inr (.inr rfl),rfl⟩)⟩
    · exact ⟨_, _, a, .inr (.inr ⟨rfl,rfl⟩)⟩
  have inside : ∀ ⦃p x l⦄, Slot6 h d p x l → p ≤ x ∧ x+l < p+N := by
    intro p x l hs
    unfold Slot6 at hs
    omega
  obtain ⟨s, m, fixed, slot⟩ := choose 0
  have len : 0 < m ∧ m ≤ 2*d := by unfold Slot6 at slot; omega
  obtain ⟨p, x, l, y, r, _, _, a, b, _, _, _⟩ :=
    switch meetA fixed len.1 _ choose inside
  unfold Slot6 at a b
  omega

/-! ### Four transitions (b = 5) -/

/-- Without a short choice some long arc starts at x. The long arc
at x+2d is forbidden, forcing both its neighbours, which are disjoint. -/
private theorem shortExists (hd : d+1 = 2*h) (size : N = 4*d+2)
    (meetA : Intersect N A) (grid : ∀ p, Five A h d p) :
    ∃ s, A s (h+d) := by
  apply Classical.byContradiction
  intro no
  have either (p) : A (p+h) (2*d) ∨ A (p+h+d) (2*d) := by
    rcases grid p with a|a|a|a
    · exact False.elim (no ⟨_, a⟩)
    · exact .inl a
    · exact .inr a
    · exact False.elim (no ⟨_, a⟩)
  have one : ∃ x, A x (2*d) := (either 0).elim (fun a => ⟨_, a⟩) (fun a => ⟨_, a⟩)
  obtain ⟨x, a⟩ := one
  rcases either (x+d-h) with b|b
  · rcases either (x+2*d-h) with c|c
    · exact meetA a c (by omega) (by omega)
    · exact meetA b c (by omega) (by omega)
  · exact meetA a b (by omega) (by omega)

/-- Two short starts at clockwise separation ≥ d but < h+d are
impossible. Deleting the later start forces the start one point farther,
until the two short arcs are disjoint. -/
private theorem shortGap (hd : d+1 = 2*h) (size : N = 4*d+2)
    (meetA : Intersect N A) (grid : ∀ p, Five A h d p)
    (a : A s (h+d)) (b : A t (h+d)) (lo : s+d ≤ t) (hi : t < s+(h+d)) : False := by
  have grow (i) (fit : t+i ≤ s+(h+d)) : A (t+i) (h+d) := by
    induction i with
    | zero => exact b
    | succ i ih =>
      have last := ih (by omega)
      rcases grid (t+i+1) with c|c|c|c
      · exact c
      · exact False.elim (meetA a c (by omega) (by omega))
      · exact False.elim (meetA last c (by omega) (by omega))
      · exact False.elim (meetA last c (by omega) (by omega))
  exact meetA a (grow (s+(h+d)-t) (by omega)) (by omega) (by omega)

private def Slot5 (h d p x l : Nat) :=
  (x = p ∧ l = h+d) ∨ ((x = p+h ∨ x = p+h+d) ∧ l = 2*d) ∨
  (x = p+h+2*d ∧ l = h+d)

/-- The switch across a short fixed arc must use the two interior
slots. A cut opposite this pair forces a forbidden short separation. -/
private theorem impossible5 (hd : d+1 = 2*h) (size : N = 4*d+2)
    (meetA : Intersect N A) (period : ∀ ⦃s l⦄, A s l → A (s+N) l)
    (grid : ∀ p, Five A h d p) : False := by
  obtain ⟨s, fixed⟩ := shortExists hd size meetA grid
  have choose (p) : ∃ x l, A x l ∧ Slot5 h d p x l := by
    rcases grid p with a|a|a|a
    · exact ⟨_, _, a, .inl ⟨rfl,rfl⟩⟩
    · exact ⟨_, _, a, .inr (.inl ⟨.inl rfl,rfl⟩)⟩
    · exact ⟨_, _, a, .inr (.inl ⟨.inr rfl,rfl⟩)⟩
    · exact ⟨_, _, a, .inr (.inr ⟨rfl,rfl⟩)⟩
  have inside : ∀ ⦃p x l⦄, Slot5 h d p x l → p ≤ x ∧ x+l < p+N := by
    intro p x l hs
    unfold Slot5 at hs
    omega
  obtain ⟨p, x, l, y, r, a, b, first, second, early, late, overlap⟩ :=
    switch meetA fixed (by omega) _ choose inside
  have loc : l = 2*d ∧ r = 2*d ∧ y = x+d+1 ∧ s+d+2 ≤ x := by
    unfold Slot5 at first second
    omega
  rcases grid (x+(h+d)) with c|c|c|c
  · exact shortGap hd size meetA grid c (period fixed) (by omega) (by omega)
  · exact meetA a c (by omega) (by omega)
  · exact meetA b c (by omega) (by omega)
  · exact shortGap hd size meetA grid (period fixed) c (by omega) (by omega)

/-! ### The two sides of the threshold -/

theorem upper (k b : Nat) (hk : 4 ≤ k) (even : k % 2 = 0) (hb : 5 ≤ b ∧ b ≤ 6)
    (R : Colour) (sym : SymmetricOn ((k-1)*(b-1)+2) R) :
    RedNest k ((k-1)*(b-1)+2) R ∨ Blue ((k-1)*(b-1)+2) b R := by
  by_cases red : RedNest k ((k-1)*(b-1)+2) R
  · exact .inl red
  apply Or.inr
  apply Classical.byContradiction
  intro nb
  have hd : k-1+1 = 2*(k/2) := by omega
  have nr : ¬ RedNest (2*(k/2)) ((k-1)*(b-1)+2) R := by rwa [show 2*(k/2) = k by omega]
  have mu := meet (by omega) (by omega) sym nr
  rcases (show b = 5 ∨ b = 6 by omega) with rfl|rfl
  · exact impossible5 hd (by simp [Nat.mul_comm]) mu (fun _ _ a => shift a)
      (grid5 hd (by simp [Nat.mul_comm]) nb)
  · exact impossible6 hd (by simp [Nat.mul_comm]) mu (grid6 hd (by simp [Nat.mul_comm]) nb)

/-- Forcing at the claimed order and a loopless avoiding colouring one point below. -/
theorem solution (k b : Nat) (hk : 4 ≤ k) (even : k % 2 = 0) (hb : 5 ≤ b ∧ b ≤ 6) :
    (∀ R, SymmetricOn ((k-1)*(b-1)+2) R →
      RedNest k ((k-1)*(b-1)+2) R ∨ Blue ((k-1)*(b-1)+2) b R) ∧
    (∃ R, Graph ((k-1)*(b-1)+1) R ∧ ¬ RedNest k ((k-1)*(b-1)+1) R ∧
      ¬ Blue ((k-1)*(b-1)+1) b R) :=
  ⟨upper k b hk even hb, CyclicNestedEvenExact.lower k b hk even (by omega)⟩

end AutoMath.CyclicNestedEvenSmall
