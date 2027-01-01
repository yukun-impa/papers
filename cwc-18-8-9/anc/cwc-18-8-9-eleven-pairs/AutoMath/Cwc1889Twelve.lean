import AutoMath.Cwc1889Extras
import Mathlib.Data.Fintype.BigOperators
import Mathlib.InformationTheory.Hamming

/-! A weighted bound for binary codes containing twelve disjoint pairs in
section 10. Only the selected pairs have prescribed prefixes and tails.
The two distinguished coordinates can be anywhere in the word. -/

namespace AutoMath.Cwc1889Twelve

open Finset Matrix Cwc1889Opposite Cwc1889Completion

set_option autoImplicit false

abbrev Word := Fin 18 → Bool

/-- The images of `inl true` and `inl false`, in that order, are the
distinguished positions. The right summand orders the other positions. -/
abbrev Positions := (Bool ⊕ Fin 16) ≃ Fin 18

/-- Every ordered pair of distinct positions admits such a splitting. -/
theorem positions_for (i j : Fin 18) (ne : i ≠ j) :
    ∃ p : Positions, p (.inl true) = i ∧ p (.inl false) = j := by
  let e : Positions := Fintype.equivOfCardEq (by simp)
  let f := e.trans (Equiv.swap (e (.inl true)) i)
  have first : f (.inl true) = i := Equiv.swap_apply_left _ _
  have other : i ≠ f (.inl false) := by
    rw [← first]
    exact f.injective.ne (by decide)
  refine ⟨f.trans (Equiv.swap (f (.inl false)) j), ?_, Equiv.swap_apply_left _ _⟩
  rw [Equiv.trans_apply, first, Equiv.swap_apply_of_ne_of_ne other ne]

def headBits (p : Positions) (x : Word) : Bool × Bool :=
  (x (p (.inl true)), x (p (.inl false)))

def tailBits (p : Positions) (x : Word) (j : Fin 16) : Bool := x (p (.inr j))

structure IsCode (C : Finset Word) : Prop where
  weight : ∀ x ∈ C, hammingDist x (fun _ => false) = 9
  dist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 8 ≤ hammingDist x y

abbrev Selection := Fin 12 × Bool → Word

/-- No maximality assumption. The two words of each pair have opposite
bits at every position other than the two distinguished ones. -/
structure Twelve (p : Positions) (C : Finset Word) (P : Selection) : Prop where
  mem : ∀ a, P a ∈ C
  distinct : Function.Injective P
  section10 : ∀ a, headBits p (P a) = (true, false)
  complement : ∀ i j, tailBits p (P (i, false)) j = !tailBits p (P (i, true)) j

def selected (P : Selection) : Finset Word := univ.image P

def opposite (p : Positions) (C : Finset Word) : Finset Word :=
  C.filter fun x => headBits p x = (false, true)

/-- Includes all further 10 words, even members of additional pairs. -/
def extras (p : Positions) (C : Finset Word) (P : Selection) : Finset Word :=
  (C \ selected P) \ opposite p C

def changes (a b : Bool × Bool) : ℕ :=
  (if a.1 ≠ b.1 then 1 else 0) + (if a.2 ≠ b.2 then 1 else 0)

private theorem changes_le_two : ∀ a b, changes a b ≤ 2 := by decide

private theorem changes_self (a) : changes a a = 0 := by simp [changes]

private theorem changes_le_one :
    ∀ a, a ≠ (false, true) → changes (true, false) a ≤ 1 := by decide

theorem dist_split (p : Positions) (x y : Word) :
    hammingDist x y = changes (headBits p x) (headBits p y) +
      hammingDist (tailBits p x) (tailBits p y) := by
  have h := p.sum_comp (fun i => if x i ≠ y i then (1 : ℕ) else 0)
  rw [Fintype.sum_sum_type, Fintype.sum_bool] at h
  simpa only [sum_boole, Nat.cast_id, hammingDist, changes, headBits, tailBits] using! h.symm

variable {p : Positions} {C : Finset Word} {P : Selection}

/-- Equal tails leave at most two disagreements. -/
theorem tailBits_injOn (p : Positions) (hc : IsCode C) : Set.InjOn (tailBits p) C := by
  intro x hx y hy e
  by_contra ne
  have d := hc.dist x hx y hy ne
  rw [dist_split p, e, hammingDist_self, add_zero] at d
  exact (show 2 < 8 by decide).not_ge (d.trans (changes_le_two _ _))

def sign (b : Bool) : ℤ := if b then 1 else -1

def tail (p : Positions) (x : Word) : Tail := fun j => sign (tailBits p x j)

theorem tail_signs (p : Positions) (x : Word) : Signs (tail p x) := by
  intro j
  simp only [tail, sign]
  split <;> simp

theorem tail_injOn (p : Positions) (hc : IsCode C) : Set.InjOn (tail p) C := by
  intro x hx y hy e
  apply tailBits_injOn p hc hx hy
  funext j
  have inj : ∀ a b, sign a = sign b → a = b := by decide
  exact inj _ _ (congrFun e j)

/-- In sign coordinates each mismatch changes a +1 contribution to −1. -/
theorem tail_dot (p : Positions) (x y : Word) :
    tail p x ⬝ᵥ tail p y = 16 - 2 * (hammingDist (tailBits p x) (tailBits p y) : ℤ) := by
  have point : ∀ a b, sign a * sign b = 1 - 2 * (if a ≠ b then 1 else 0) := by decide
  simp only [dotProduct, tail, point, sum_sub_distrib, ← mul_sum, sum_boole, hammingDist]
  simp

/-- Weight nine makes the full sign sum zero. -/
theorem tail_sum (p : Positions) (hc : IsCode C) {x : Word} (hx : x ∈ C) :
    ∑ j, tail p x j = 2 - 2 * (changes (headBits p x) (false, false) : ℤ) := by
  let z : Word := fun _ => false
  have d : hammingDist x z = 9 := hc.weight x hx
  rw [dist_split p, show headBits p z = (false, false) from rfl] at d
  have h := tail_dot p x z
  rw [show tail p z = -1 by funext j; rfl, dotProduct_neg, dotProduct_one] at h
  omega

private theorem balanced (hc : IsCode C) {x : Word} (hx : x ∈ C)
    (h : headBits p x = (true, false) ∨ headBits p x = (false, true)) :
    ∑ j, tail p x j = 0 := by
  rw [tail_sum p hc hx]
  rcases h with h | h <;> rw [h] <;> decide

/-- The prefix distance is the entire allowance for positive tail dots. -/
theorem dot_le (p : Positions) (hc : IsCode C) {x y : Word}
    (hx : x ∈ C) (hy : y ∈ C) (ne : x ≠ y) :
    tail p x ⬝ᵥ tail p y ≤ 2 * (changes (headBits p x) (headBits p y) : ℤ) := by
  have d := hc.dist x hx y hy ne
  rw [dist_split p] at d
  rw [tail_dot]
  omega

private theorem dot_le_four (p : Positions) (hc : IsCode C) {x y : Word}
    (hx : x ∈ C) (hy : y ∈ C) (ne : x ≠ y) : tail p x ⬝ᵥ tail p y ≤ 4 := by
  have := dot_le p hc hx hy ne
  have := changes_le_two (headBits p x) (headBits p y)
  omega

theorem Twelve.neg (hp : Twelve p C P) (i : Fin 12) :
    tail p (P (i, false)) = -tail p (P (i, true)) := by
  funext j
  simp only [tail, Pi.neg_apply, hp.complement]
  cases tailBits p (P (i, true)) j <;> decide

/-- Both orientations are codewords. The common prefix cost bounds
both the dot and its negative against every word outside this pair. -/
theorem abs_dot_le (hc : IsCode C) (hp : Twelve p C P)
    (i : Fin 12) {x : Word} (hx : x ∈ C) (hne : ∀ b, P (i, b) ≠ x) :
    |tail p (P (i, true)) ⬝ᵥ tail p x| ≤ 2 * (changes (true, false) (headBits p x) : ℤ) := by
  have pos := dot_le p hc (hp.mem (i, true)) hx (hne true)
  have neg := dot_le p hc (hp.mem (i, false)) hx (hne false)
  rw [hp.section10] at pos
  rw [hp.section10, hp.neg, neg_dotProduct] at neg
  rw [abs_le]
  omega

def rows (p : Positions) (P : Selection) : Rows :=
  Matrix.of (Fin.cons (α := fun _ => Tail) 1 (fun i => tail p (P (i, true))))

theorem row_zero (p : Positions) (P : Selection) : rows p P 0 = 1 := rfl

theorem row_succ (p : Positions) (P : Selection) (i : Fin 12) :
    rows p P i.succ = tail p (P (i, true)) := by
  exact Fin.cons_succ (α := fun _ => Tail) 1 (fun k => tail p (P (k, true))) i

theorem row_signs (p : Positions) (P : Selection) (r : Fin 13) : Signs (rows p P r) := by
  cases r using Fin.cases with
  | zero => exact fun _ => Or.inl rfl
  | succ i => rw [row_succ]; exact tail_signs _ _

theorem gram (hc : IsCode C) (hp : Twelve p C P) :
    rows p P * (rows p P)ᵀ = (16 : ℤ) • (1 : Matrix (Fin 13) (Fin 13) ℤ) := by
  have bal (i : Fin 12) : ∑ j, tail p (P (i, true)) j = 0 :=
    balanced hc (hp.mem _) (Or.inl (hp.section10 _))
  ext r s
  rw [Matrix.smul_apply]
  change rows p P r ⬝ᵥ rows p P s = _
  by_cases eq : r = s
  · subst s
    rw [(row_signs p P r).self_dot, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  rw [Matrix.one_apply_ne eq, smul_zero]
  cases r using Fin.cases <;> cases s using Fin.cases
  · exact (eq rfl).elim
  · rw [row_zero, row_succ, one_dotProduct, bal]
  · rw [row_succ, row_zero, dotProduct_one, bal]
  · rename_i i j
    have h := abs_dot_le hc hp i (hp.mem (j, true)) (by
      intro b e
      exact eq (congrArg Fin.succ (congrArg Prod.fst (hp.distinct e))))
    rw [hp.section10, changes_self, Nat.cast_zero, mul_zero, abs_nonpos_iff] at h
    rwa [row_succ, row_succ]

theorem Twelve.subset (hp : Twelve p C P) : selected P ⊆ C := by
  intro x hx
  obtain ⟨a, _, rfl⟩ := mem_image.mp hx
  exact hp.mem a

theorem Twelve.opposite_subset (hp : Twelve p C P) : opposite p C ⊆ C \ selected P := by
  intro x hx
  obtain ⟨hx, h⟩ := mem_filter.mp hx
  refine mem_sdiff.mpr ⟨hx, fun hs => ?_⟩
  obtain ⟨a, _, rfl⟩ := mem_image.mp hs
  rw [hp.section10] at h
  contradiction

theorem card_split (hp : Twelve p C P) :
    C.card = 24 + (opposite p C).card + (extras p C P).card := by
  have size : (selected P).card = 24 := by
    rw [selected, card_image_of_injective _ hp.distinct, card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have := card_sdiff_add_card_eq_card hp.subset
  have := card_sdiff_add_card_eq_card hp.opposite_subset
  unfold extras
  omega

private theorem bound_outside (hc : IsCode C) (hp : Twelve p C P)
    {x : Word} (hx : x ∈ C \ selected P) (i : Fin 12) :
    |rows p P i.succ ⬝ᵥ tail p x| ≤ 2 * (changes (true, false) (headBits p x) : ℤ) := by
  obtain ⟨hx, out⟩ := mem_sdiff.mp hx
  rw [row_succ]
  apply abs_dot_le hc hp i hx
  intro b eq
  exact out (mem_image.mpr ⟨(i, b), mem_univ _, eq⟩)

theorem opposite_bound (hc : IsCode C) (hp : Twelve p C P)
    {x : Word} (hx : x ∈ opposite p C) (r : Fin 13) (ne : r ≠ 0) :
    |rows p P r ⬝ᵥ tail p x| ≤ 4 := by
  cases r using Fin.cases with
  | zero => exact (ne rfl).elim
  | succ i =>
    have := bound_outside hc hp (hp.opposite_subset hx) i
    have := changes_le_two (true, false) (headBits p x)
    omega

/-- The constant row uses weight nine. On the other rows an extra
differs from 10 in at most one of the two distinguished positions. -/
theorem extra_bound (hc : IsCode C) (hp : Twelve p C P)
    {x : Word} (hx : x ∈ extras p C P) (r : Fin 13) :
    |rows p P r ⬝ᵥ tail p x| ≤ 2 := by
  obtain ⟨ho, hnot⟩ := mem_sdiff.mp hx
  have hxC := (mem_sdiff.mp ho).1
  cases r using Fin.cases with
  | zero =>
    rw [row_zero, one_dotProduct, tail_sum p hc hxC, abs_le]
    have := changes_le_two (headBits p x) (false, false)
    omega
  | succ i =>
    have := bound_outside hc hp ho i
    have := changes_le_one (headBits p x) (fun e => hnot (mem_filter.mpr ⟨hxC, e⟩))
    omega

/-- Apply the sign theorem to images of the two sections. Injectivity
preserves the number of words even when prefixes vary among extras. -/
theorem weighted_sections (hc : IsCode C) (hp : Twelve p C P) :
    (opposite p C).card + 4 * (extras p C P).card ≤ 24 := by
  have subB : opposite p C ⊆ C := filter_subset _ _
  have subE : extras p C P ⊆ C := fun _ h => (mem_sdiff.mp (mem_sdiff.mp h).1).1
  have image_card (S : Finset Word) (h : S ⊆ C) : (S.image (tail p)).card = S.card :=
    card_image_iff.mpr fun _ hx _ hy => tail_injOn p hc (h hx) (h hy)
  rw [← image_card _ subB, ← image_card _ subE]
  refine Cwc1889Extras.weighted_le_24_of_rows (rows p P) (row_signs p P)
    (row_zero p P) (gram hc hp) _ ?_ ?_ ?_ ?_ _ ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨x, _, rfl⟩ := mem_image.mp hz
    exact tail_signs p x
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact balanced hc (subB hx) (Or.inr (mem_filter.mp hx).2)
  · intro z hz w hw ne
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hw
    have d := dot_le p hc (subB hx) (subB hy) (fun e => ne (congrArg (tail p) e))
    rwa [(mem_filter.mp hx).2, (mem_filter.mp hy).2, changes_self, Nat.cast_zero, mul_zero] at d
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact opposite_bound hc hp hx
  · intro z hz
    obtain ⟨x, _, rfl⟩ := mem_image.mp hz
    exact tail_signs p x
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact extra_bound hc hp hx
  · intro z hz w hw ne
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hw
    exact dot_le_four p hc (subE hx) (subE hy) (fun e => ne (congrArg (tail p) e))
  · intro z hz w hw
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hw
    exact dot_le_four p hc (subE hx) (subB hy) (fun e => (mem_sdiff.mp hx).2 (e.symm ▸ hy))

/-- For any ordered pair of coordinates and any choice of twelve disjoint
10 pairs with complementary tails, every extra costs three words in total.
At size 48 the chosen words and 24 opposite words exhaust the code. -/
theorem twelve_pairs (p : Positions) (C : Finset Word) (P : Selection)
    (hc : IsCode C) (hp : Twelve p C P) :
    C.card + 3 * (extras p C P).card ≤ 48 ∧
    (C.card = 48 ↔ extras p C P = ∅ ∧ (opposite p C).card = 24 ∧
      C = selected P ∪ opposite p C) := by
  have count := card_split hp
  have bound := weighted_sections hc hp
  refine ⟨by omega, ?_, ?_⟩
  · intro eq
    have empty : extras p C P = ∅ := card_eq_zero.mp (by omega)
    refine ⟨empty, by omega, ?_⟩
    have rest := sdiff_union_of_subset hp.opposite_subset
    rw [← extras, empty, empty_union] at rest
    rw [rest, union_comm, sdiff_union_of_subset hp.subset]
  · rintro ⟨empty, size, _⟩
    rw [empty, card_empty, size] at count
    omega

end AutoMath.Cwc1889Twelve
