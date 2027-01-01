import AutoMath.Cwc1889Twelve
import AutoMath.Cwc1889ElevenExtras

/-! Eleven disjoint complementary pairs in the 10 section of a binary code.
The selection need not be maximal. In particular a further pair contributes
two words to the extras. -/

namespace AutoMath.Cwc1889ElevenBinary

open Finset Matrix Cwc1889Opposite Cwc1889Eleven
open Cwc1889Twelve (Word Positions IsCode headBits tailBits tail changes opposite
  tail_signs tail_injOn tail_sum dot_le)
open private balanced changes_le_one changes_le_two dot_le_four from AutoMath.Cwc1889Twelve

set_option autoImplicit false

abbrev Selection := Fin 11 × Bool → Word

/-- The Boolean index names the two orientations of each of eleven pairs. -/
structure Eleven (p : Positions) (C : Finset Word) (P : Selection) : Prop where
  mem : ∀ a, P a ∈ C
  distinct : Function.Injective P
  section10 : ∀ a, headBits p (P a) = (true, false)
  complement : ∀ i j, tailBits p (P (i, false)) j = !tailBits p (P (i, true)) j

def selected (P : Selection) : Finset Word := univ.image P

def extras (p : Positions) (C : Finset Word) (P : Selection) : Finset Word :=
  (C \ selected P) \ opposite p C

def B (p : Positions) (C : Finset Word) : Finset Tail := (opposite p C).image (tail p)

def A (p : Positions) (C : Finset Word) (P : Selection) : Finset Tail :=
  (extras p C P).image (tail p)

variable {p : Positions} {C : Finset Word} {P : Selection}

theorem Eleven.opposite_subset (hp : Eleven p C P) : opposite p C ⊆ C \ selected P := by
  intro x hx
  obtain ⟨hx, h⟩ := mem_filter.mp hx
  refine mem_sdiff.mpr ⟨hx, fun hs => ?_⟩
  obtain ⟨a, _, rfl⟩ := mem_image.mp hs
  rw [hp.section10] at h
  contradiction

private theorem extra_mem {x : Word} (hx : x ∈ extras p C P) : x ∈ C :=
  (mem_sdiff.mp (mem_sdiff.mp hx).1).1

theorem card_A (hc : IsCode C) :
    (A p C P).card = (extras p C P).card :=
  card_image_iff.mpr fun _ hx _ hy => tail_injOn p hc (extra_mem hx) (extra_mem hy)

/-- Count the two projected families, using injectivity even across prefixes. -/
theorem card_split (hc : IsCode C) (hp : Eleven p C P) :
    C.card = 22 + (B p C).card + (A p C P).card := by
  have sub : selected P ⊆ C := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    exact hp.mem a
  have size : (selected P).card = 22 := by
    rw [selected, card_image_of_injective _ hp.distinct, card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have card_B : (B p C).card = (opposite p C).card :=
    card_image_iff.mpr fun _ hx _ hy =>
      tail_injOn p hc (mem_filter.mp hx).1 (mem_filter.mp hy).1
  rw [card_B, card_A hc, extras]
  have := card_sdiff_add_card_eq_card sub
  have := card_sdiff_add_card_eq_card hp.opposite_subset
  omega

/-- Row zero is constant. Use one representative from each pair in order. -/
def F (p : Positions) (P : Selection) : Rows :=
  Matrix.of (Fin.cons (α := fun _ => Tail) 1 (fun i => tail p (P (i, true))))

theorem row_zero (p : Positions) (P : Selection) : F p P 0 = 1 := rfl

theorem row_succ (p : Positions) (P : Selection) (i : Fin 11) :
    F p P i.succ = tail p (P (i, true)) :=
  Fin.cons_succ (α := fun _ => Tail) 1 (fun k => tail p (P (k, true))) i

theorem row_signs (p : Positions) (P : Selection) (r : Fin 12) : Signs (F p P r) := by
  cases r using Fin.cases with
  | zero => exact fun _ => Or.inl rfl
  | succ i => rw [row_succ]; exact tail_signs _ _

/-- Test both orientations against any word outside this particular pair. -/
theorem row_bound (hc : IsCode C) (hp : Eleven p C P)
    (i : Fin 11) {x : Word} (hx : x ∈ C) (ne : ∀ b, P (i, b) ≠ x) :
    |F p P i.succ ⬝ᵥ tail p x| ≤ 2 * (changes (true, false) (headBits p x) : ℤ) := by
  have flip : tail p (P (i, false)) = -tail p (P (i, true)) := by
    funext j
    simp only [tail, Pi.neg_apply, hp.complement]
    cases tailBits p (P (i, true)) j <;> decide
  have pos := dot_le p hc (hp.mem (i, true)) hx (ne true)
  have neg := dot_le p hc (hp.mem (i, false)) hx (ne false)
  rw [hp.section10] at pos
  rw [hp.section10, flip, neg_dotProduct] at neg
  rw [row_succ, abs_le]
  omega

theorem gram (hc : IsCode C) (hp : Eleven p C P) :
    F p P * (F p P)ᵀ = (16 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ) := by
  have bal (i : Fin 11) : ∑ j, F p P i.succ j = 0 := by
    rw [row_succ]
    exact balanced hc (hp.mem _) (Or.inl (hp.section10 _))
  ext r s
  rw [Matrix.smul_apply]
  change F p P r ⬝ᵥ F p P s = _
  by_cases eq : r = s
  · subst s
    rw [(row_signs p P r).self_dot, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  rw [Matrix.one_apply_ne eq, smul_zero]
  cases r using Fin.cases <;> cases s using Fin.cases
  · exact (eq rfl).elim
  · rw [row_zero, one_dotProduct, bal]
  · rw [row_zero, dotProduct_one, bal]
  · rename_i i j
    have h := row_bound hc hp i (hp.mem (j, true)) (by
      intro b e
      exact eq (congrArg Fin.succ (congrArg Prod.fst (hp.distinct e))))
    rw [hp.section10, show changes (true, false) (true, false) = 0 by decide,
      Nat.cast_zero, mul_zero, abs_nonpos_iff] at h
    rwa [row_succ p P j]

private theorem outside_bound (hc : IsCode C) (hp : Eleven p C P)
    {x : Word} (hx : x ∈ C \ selected P) (i : Fin 11) :
    |F p P i.succ ⬝ᵥ tail p x| ≤ 2 * (changes (true, false) (headBits p x) : ℤ) :=
  row_bound hc hp i (mem_sdiff.mp hx).1 fun b e =>
    (mem_sdiff.mp hx).2 (mem_image.mpr ⟨(i, b), mem_univ _, e⟩)

theorem extra_bound (hc : IsCode C) (hp : Eleven p C P)
    {x : Word} (hx : x ∈ extras p C P) (r : Fin 12) :
    |F p P r ⬝ᵥ tail p x| ≤ 2 := by
  cases r using Fin.cases with
  | zero =>
    rw [row_zero, one_dotProduct, tail_sum p hc (extra_mem hx), abs_le]
    have := changes_le_two (headBits p x) (false, false)
    omega
  | succ i =>
    obtain ⟨ho, out⟩ := mem_sdiff.mp hx
    have := outside_bound hc hp ho i
    have := changes_le_one (headBits p x) (fun h => out (mem_filter.mpr ⟨extra_mem hx, h⟩))
    omega

/-- An unbalanced tail forces prefix 00 or 11, just one change from 01. -/
theorem cross (hc : IsCode C) {x y : Word} (hx : x ∈ extras p C P)
    (hy : y ∈ opposite p C) :
    tail p x ⬝ᵥ tail p y ≤ if (∑ j, tail p x j) = 0 then 4 else 2 := by
  have ne : x ≠ y := fun e => (mem_sdiff.mp hx).2 (e.symm ▸ hy)
  obtain ⟨hyC, bits⟩ := mem_filter.mp hy
  split
  · exact dot_le_four p hc (extra_mem hx) hyC ne
  next unbal =>
    rw [tail_sum p hc (extra_mem hx)] at unbal
    have heads : ∀ a, 2 - 2 * (changes a (false, false) : ℤ) ≠ 0 →
        a = (false, false) ∨ a = (true, true) := by decide
    have d := dot_le p hc (extra_mem hx) hyC ne
    rw [bits] at d
    apply d.trans
    rcases heads _ unbal with h | h <;> rw [h] <;> decide

theorem section_bounds (hc : IsCode C) (hp : Eleven p C P) :
    (B p C).card ≤ 24 ∧ (B p C).card + (A p C P).card ≤ 26 := by
  have signs (S : Finset Word) : ∀ z ∈ S.image (tail p), Signs z := by
    intro z hz
    obtain ⟨x, _, rfl⟩ := mem_image.mp hz
    exact tail_signs p x
  have bal : ∀ z ∈ B p C, ∑ j, z j = 0 := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact balanced hc (mem_filter.mp hx).1 (Or.inr (mem_filter.mp hx).2)
  have pair : ∀ z ∈ B p C, ∀ w ∈ B p C, z ≠ w → z ⬝ᵥ w ≤ 0 := by
    intro z hz w hw ne
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hw
    have d := dot_le p hc (mem_filter.mp hx).1 (mem_filter.mp hy).1
      (fun e => ne (congrArg (tail p) e))
    apply d.trans
    rw [(mem_filter.mp hx).2, (mem_filter.mp hy).2]
    decide
  have small : ∀ z ∈ B p C, ∀ r : Fin 12, r ≠ 0 → |F p P r ⬝ᵥ z| ≤ 4 := by
    intro z hz r ne
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    cases r using Fin.cases with
    | zero => exact (ne rfl).elim
    | succ i =>
      apply (outside_bound hc hp (hp.opposite_subset hx) i).trans
      rw [(mem_filter.mp hx).2]
      decide
  refine ⟨Cwc1889ElevenParity.opposite_le_24 (F p P) (row_signs p P) (row_zero p P)
    (gram hc hp) (B p C) (signs _) bal pair small, ?_⟩
  refine Cwc1889ElevenExtras.total_le_26_of_rows (F p P) (row_signs p P) (row_zero p P)
    (gram hc hp) (B p C) (signs _) bal pair small (A p C P) (signs _) ?_ ?_ ?_
  · intro u hu
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    exact extra_bound hc hp hx
  · intro u hu v hv ne
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
    exact dot_le_four p hc (extra_mem hx) (extra_mem hy) (fun e => ne (congrArg (tail p) e))
  · intro u hu z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    exact cross hc hx hy

/-- For arbitrary ordered positions and any eleven selected pairs, there are
at most 48 words. At equality at least two unselected words lie outside 01. -/
theorem eleven_pairs (p : Positions) (C : Finset Word) (P : Selection)
    (hc : IsCode C) (hp : Eleven p C P) :
    C.card ≤ 48 ∧ (C.card = 48 → 2 ≤ (extras p C P).card) := by
  have count := card_split hc hp
  obtain ⟨opp, total⟩ := section_bounds hc hp
  rw [← card_A hc]
  omega

end AutoMath.Cwc1889ElevenBinary
