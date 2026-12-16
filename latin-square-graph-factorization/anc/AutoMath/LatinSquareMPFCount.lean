import Init
import AutoMath.QuadrangleMPF

/-! # Counting helpers for Latin square graph factorizations (Init only)

Extends the finite sums `fsum` and counts `cnt` of `AutoMath.QuadrangleMPF` with
rectangular sum exchange, fibre counting, counting along a bijection and small bounds.
-/

namespace AutoMath.LatinSquareMPF
open AutoMath.QuadrangleMPF

/-- A classical Boolean for a proposition. -/
noncomputable def bool (p : Prop) : Bool := @decide p (Classical.propDecidable p)

theorem bool_iff {p : Prop} : bool p = true ↔ p := by
  unfold bool; exact @decide_eq_true_iff p (Classical.propDecidable p)

theorem bool_of {p : Prop} (h : p) : bool p = true := bool_iff.2 h

theorem bool_false {p : Prop} (h : ¬ p) : bool p = false := by
  cases hb : bool p
  · rfl
  · exact absurd (bool_iff.1 hb) h

/-- Exchange of a rectangular double sum. -/
theorem fsum_comm2 {N M : Nat} (F : Fin N → Fin M → Nat) :
    fsum (fun i => fsum (F i)) = fsum (fun j => fsum (fun i => F i j)) := by
  let E : Nat → Nat → Nat := fun i j =>
    if h : i < N then (if h' : j < M then F ⟨i, h⟩ ⟨j, h'⟩ else 0) else 0
  have l : fsum (fun i => fsum (F i)) = sumN (fun i => sumN (E i) M) N := by
    unfold fsum
    refine sumN_congr N (fun i hi => ?_)
    rw [ext_lt _ hi]
    refine sumN_congr M (fun j hj => ?_)
    simp [E, ext, hi, hj]
  have r : fsum (fun j => fsum (fun i => F i j)) = sumN (fun j => sumN (fun i => E i j) N) M := by
    unfold fsum
    refine sumN_congr M (fun j hj => ?_)
    rw [ext_lt _ hj]
    refine sumN_congr N (fun i hi => ?_)
    simp [E, ext, hi, hj]
  rw [l, r, sumN_comm]

theorem fsum_congr {N : Nat} {f g : Fin N → Nat} (h : ∀ i, f i = g i) : fsum f = fsum g :=
  congrArg fsum (funext h)

theorem cnt_true (N : Nat) : cnt (fun _ : Fin N => true) = N := by
  unfold cnt; rw [fsum_const]; exact Nat.mul_one N

/-- Splitting a count along the values of a map. -/
theorem cnt_fiber {N M : Nat} (q : Fin N → Fin M) (p : Fin N → Bool) :
    cnt p = fsum (fun v : Fin M => cnt (fun y => p y && decide (q y = v))) := by
  unfold cnt
  rw [fsum_comm2 (fun v y => ind (p y && decide (q y = v)))]
  refine fsum_congr (fun y => ?_)
  rw [← fsum_single (fun _ => ind (p y)) (q y)]
  refine fsum_congr (fun v => ?_)
  by_cases h : v = q y
  · subst h; simp
  · have : q y ≠ v := fun e => h e.symm
    simp [h, this]

/-- Counting is invariant under a bijection. -/
theorem cnt_bij {N : Nat} (σ : Fin N → Fin N) (inj : ∀ x y, σ x = σ y → x = y)
    (surj : ∀ y, ∃ x, σ x = y) (p : Fin N → Bool) : cnt p = cnt (fun w => p (σ w)) := by
  rw [cnt_fiber σ (fun w => p (σ w))]
  unfold cnt
  refine fsum_congr (fun v => ?_)
  obtain ⟨x, hx⟩ := surj v
  have : fsum (fun y => ind (p (σ y) && decide (σ y = v))) = ind (p v) := by
    rw [← fsum_single (fun _ => ind (p v)) x]
    refine fsum_congr (fun y => ?_)
    by_cases h : y = x
    · subst h; simp [hx]
    · have : σ y ≠ v := fun e => h (inj _ _ (by rw [e, hx]))
      simp [h, this]
  exact this.symm

theorem cnt_le_one {N : Nat} {p : Fin N → Bool} (h : ∀ i j, p i = true → p j = true → i = j) :
    cnt p ≤ 1 := by
  by_cases hz : cnt p = 0
  · omega
  obtain ⟨i, hi⟩ := exists_of_cnt_pos (p := p) (by omega)
  have := cnt_unique hi (fun j hj => h j i hj hi)
  omega

theorem cnt_or_le {N : Nat} (p q : Fin N → Bool) :
    cnt (fun i => p i || q i) ≤ cnt p + cnt q := by
  unfold cnt; rw [← fsum_add]
  exact fsum_le (fun i => by
    show ind (p i || q i) ≤ ind (p i) + ind (q i)
    cases p i <;> cases q i <;> decide)

theorem cnt_or_eq {N : Nat} (p q : Fin N → Bool) (h : ∀ i, p i = true → q i = false) :
    cnt (fun i => p i || q i) = cnt p + cnt q := by
  unfold cnt; rw [← fsum_add]
  refine fsum_congr (fun i => ?_)
  show ind (p i || q i) = ind (p i) + ind (q i)
  cases hp : p i
  · cases q i <;> rfl
  · rw [h i hp]; rfl

theorem cnt_compl {N : Nat} (p : Fin N → Bool) : cnt p + cnt (fun i => !p i) = N := by
  have := cnt_split (fun _ : Fin N => true) p
  rw [cnt_true] at this
  have e1 : cnt (fun i => true && p i) = cnt p := cnt_congr (fun i => by simp)
  have e2 : cnt (fun i => true && !p i) = cnt (fun i => !p i) := cnt_congr (fun i => by simp)
  rw [e1, e2] at this
  omega

/-- Removing one point lowers a count by at most one. -/
theorem cnt_remove {N : Nat} (p : Fin N → Bool) (c : Fin N) :
    cnt p ≤ cnt (fun i => p i && !decide (i = c)) + 1 := by
  rw [cnt_split p (fun i => decide (i = c))]
  have : cnt (fun i => p i && decide (i = c)) ≤ 1 :=
    cnt_le_one (fun i j hi hj => by simp at hi hj; rw [hi.2, hj.2])
  omega

theorem cnt_remove_mem {N : Nat} {p : Fin N → Bool} {c : Fin N} (hc : p c = true) :
    cnt p = cnt (fun i => p i && !decide (i = c)) + 1 := by
  rw [cnt_split p (fun i => decide (i = c))]
  have : cnt (fun i => p i && decide (i = c)) = 1 :=
    cnt_unique (c := c) (by simp [hc]) (fun i hi => by simp at hi; exact hi.2)
  omega

theorem cnt_le_two {N : Nat} {p q r : Fin N → Bool}
    (hq : ∀ i j, q i = true → q j = true → i = j) (hr : ∀ i j, r i = true → r j = true → i = j)
    (h : ∀ i, p i = true → q i = true ∨ r i = true) : cnt p ≤ 2 := by
  have h1 : cnt p ≤ cnt (fun i => q i || r i) :=
    cnt_le (fun i hi => by rcases h i hi with e | e <;> simp [e])
  have := cnt_or_le q r
  have := cnt_le_one hq
  have := cnt_le_one hr
  omega

theorem flip_lt {N : Nat} (f : Fin N → Fin N) (inv : ∀ x, f (f x) = x) (fp : ∀ x, f x ≠ x)
    (x : Fin N) : decide (f x < f (f x)) = !decide (x < f x) := by
  rw [inv]
  have hne : (f x).val ≠ x.val := fun e => fp x (Fin.ext e)
  by_cases h1 : x.val < (f x).val
  · have h2 : ¬ (f x).val < x.val := by omega
    simp [Fin.lt_def, h1, h2]
  · have h2 : (f x).val < x.val := by omega
    simp [Fin.lt_def, h1, h2]

/-- A fixed-point-free involution splits `Fin N` into two halves exchanged by it. -/
theorem half_count {N : Nat} (f : Fin N → Fin N) (inv : ∀ x, f (f x) = x) (fp : ∀ x, f x ≠ x) :
    2 * cnt (fun x => decide (x < f x)) = N := by
  have h1 := cnt_compl (fun x => decide (x < f x))
  have h2 : cnt (fun x => decide (x < f x)) = cnt (fun x => !decide (x < f x)) := by
    rw [cnt_invol f inv]
    exact cnt_congr (fun x => flip_lt f inv fp x)
  omega

end AutoMath.LatinSquareMPF
