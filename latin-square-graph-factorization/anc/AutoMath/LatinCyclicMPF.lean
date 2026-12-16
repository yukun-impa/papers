import Init
import AutoMath.LatinSquareMPF

/-! # Cyclic Latin squares and matrix product factorization

For every positive order the cyclic table admits no autotopism by three
fixed-point-free involutions. The criterion in `LatinSquareMPF` therefore
excludes all matrix product factorizations of its graph in the criterion's range.
`latin_mpf_separation` pairs this graph with a factorable Latin square graph
of the same parameters at every order divisible by four from eight onwards.
-/

namespace AutoMath.LatinCyclicMPF
open AutoMath.QuadrangleMPF AutoMath.LatinSquareMPF
open Lean.Grind.Fin (add_assoc add_comm neg_add_cancel)

variable {m : Nat}

/-- Addition modulo `m`, using the ordinary addition of residues in `Fin m`. -/
def cyclicTable (m : Nat) (r c : Fin m) : Fin m := r + c

theorem cyclicTable_val (r c : Fin m) : (cyclicTable m r c).val = (r.val + c.val) % m :=
  Fin.val_add r c

private theorem cancel {x y t : Fin m} (h : x + t = y + t) : x = y := by
  letI : NeZero m := ⟨Nat.ne_of_gt t.pos⟩
  have h' := congrArg (fun z => -t + z) h
  simpa only [add_comm x t, add_comm y t, ← add_assoc, neg_add_cancel, Fin.zero_add] using h'

theorem cyclic_isLatin (m : Nat) : IsLatin (cyclicTable m) := by
  have solve : ∀ t s : Fin m, ∃ x, x + t = s := by
    intro t s
    letI : NeZero m := ⟨Nat.ne_of_gt t.pos⟩
    exact ⟨s + -t, by rw [add_assoc, neg_add_cancel, Fin.add_zero]⟩
  unfold IsLatin cyclicTable
  refine ⟨fun r s => ?_, fun r c c' h => ?_, solve, fun _ _ _ h => cancel h⟩
  · obtain ⟨c, hc⟩ := solve r s
    exact ⟨c, (add_comm r c).trans hc⟩
  · rw [add_comm r c, add_comm r c'] at h
    exact cancel h

/-! Write `D(x) = x + e(0) - e(x)`. We use equations with addition alone.
`Shift e t` says `e(x+t) + t = e(x)`, equivalently `D(x+t) = D(x) + 2t`.
`Hit e t` means that `D` takes the value `t`. -/

private def Shift (e : Fin m → Fin m) (t : Fin m) : Prop :=
  ∀ x, e (x + t) + t = e x

section Descent
variable [NeZero m] (e : Fin m → Fin m)

private def Hit (t : Fin m) : Prop := ∃ x, e x + t = x + e 0

private theorem hit_zero : Hit e 0 := ⟨0, by rw [Fin.add_zero, Fin.zero_add]⟩

omit [NeZero m] in
private theorem shift_diff {u v w : Fin m} (hu : Shift e u) (hv : Shift e v)
    (hw : w + v = u) : Shift e w := by
  intro x
  calc
    e (x + w) + w = e (x + w + v) + v + w := by rw [hv]
    _ = e (x + u) + u := by rw [add_assoc x, hw, add_assoc, add_comm v w, hw]
    _ = e x := hu x

private theorem move_hit {u v w : Fin m} (hv : Shift e v) (hw : w + v = u)
    (hit : Hit e w) : Hit e (u + v) := by
  obtain ⟨x, hx⟩ := hit
  refine ⟨x + v, ?_⟩
  rw [add_comm u v, ← add_assoc, hv, ← hw, ← add_assoc, hx, add_assoc,
    add_comm (e 0) v, ← add_assoc]

/-- Subtractive Euclidean descent on the natural representatives. -/
private theorem hit_of_shifts (u v : Fin m) (hu : Shift e u) (hv : Shift e v) :
    Hit e u ∨ Hit e v ∨ Hit e (u + v) := by
  generalize hn : u.val + v.val = n
  induction n using Nat.strongRecOn generalizing u v with
  | ind n ih =>
    have ordered : ∀ a b : Fin m, a.val + b.val = n → b.val ≤ a.val →
        Shift e a → Shift e b → Hit e a ∨ Hit e b ∨ Hit e (a + b) := by
      intro a b hab hle ha hb
      by_cases hz : b.val = 0
      · have : b = 0 := Fin.ext (by simpa using hz)
        exact Or.inr (Or.inl (this.symm ▸ hit_zero e))
      let w : Fin m := ⟨a.val - b.val, by omega⟩
      have hw : w + b = a := by
        apply Fin.ext
        show (a.val - b.val + b.val) % m = a.val
        rw [Nat.sub_add_cancel hle, Nat.mod_eq_of_lt a.isLt]
      have hlt : w.val + b.val < n := by
        simp only [w]
        omega
      rcases ih _ hlt w b (shift_diff e ha hb hw) hb rfl with h | h | h
      · exact Or.inr (Or.inr (move_hit e hb hw h))
      · exact Or.inr (Or.inl h)
      · exact Or.inl (hw ▸ h)
    by_cases hle : v.val ≤ u.val
    · exact ordered u v hn hle hu hv
    · rw [add_comm u v]
      rcases ordered v u (by omega) (by omega) hv hu with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)

end Descent

/-- The cyclic obstruction itself needs neither divisibility by four nor a lower
bound on the positive order. Only the row and column involution laws are used. -/
theorem cyclic_fixed_point (hm : 0 < m) {f g e : Fin m → Fin m}
    (hf : ∀ x, f (f x) = x) (hg : ∀ x, g (g x) = x)
    (aut : ∀ r c, f r + g c = e (r + c)) :
    (∃ x, f x = x) ∨ (∃ x, g x = x) ∨ (∃ x, e x = x) := by
  letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let a := f 0
  let b := g 0
  have ef (x) : e x = f x + b := by rw [show b = g 0 from rfl, aut, Fin.add_zero]
  have eg (x) : e x = a + g x := by rw [show a = f 0 from rfl, aut, Fin.zero_add]
  have e0 : e 0 = a + b := ef 0
  have ha : Shift e a := by
    intro x
    rw [add_comm x a, ← aut, show f a = 0 from hf 0, Fin.zero_add, add_comm, eg x]
  have hb : Shift e b := by
    intro x
    rw [← aut, show g b = 0 from hg 0, Fin.add_zero, ef x]
  rcases hit_of_shifts e a b ha hb with ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx⟩
  · rw [ef x, add_assoc, add_comm b a, ← e0] at hx
    exact Or.inl ⟨x, cancel hx⟩
  · rw [eg x, add_comm a (g x), add_assoc, ← e0] at hx
    exact Or.inr (Or.inl ⟨x, cancel hx⟩)
  · rw [← e0] at hx
    exact Or.inr (Or.inr ⟨x, cancel hx⟩)

theorem cyclic_no_mpf (hm : 14 ≤ m ∨ m = 8 ∨ m = 10 ∨ m = 12) :
    ¬ HasMPF (latinGraph (cyclicTable m)) := by
  intro h
  obtain ⟨f, g, e, hf, hg, he, aut⟩ := (latin_mpf_iff (cyclic_isLatin m) hm).mp h
  rcases cyclic_fixed_point (m := m) (f := f) (g := g) (e := e) (by omega) hf.1 hg.1 aut with
    ⟨x, h⟩ | ⟨x, h⟩ | ⟨x, h⟩
  · exact hf.2 x h
  · exact hg.2 x h
  · exact he.2 x h

/-! ### Exact counts for both graphs

Let A be the adjacency matrix. Incidence in the three lines through each
point counts its neighbours once and itself three times, giving B = A + 3I.
Two lines from different classes meet once, so B² = mB + 6J. We implement
these identities with the finite Boolean counts of `QuadrangleMPF`.
-/

section Counts
variable {N : Nat} (S : Net3 N m)

private def line (i : Fin 3) (x z : Fin N) := decide (S.P i z = S.P i x)

private theorem incidence (x z : Fin N) (p : Bool) :
    ind (line S 0 x z && p) + ind (line S 1 x z && p) + ind (line S 2 x z && p) =
    ind (S.adj x z && p) + (if z = x then 3 * ind p else 0) := by
  by_cases h : z = x
  · subst z
    cases p <;> simp [line, S.simple.irrefl]
  have unique (i j : Fin 3) (d : i ≠ j) (hi : S.P i z = S.P i x) :
      S.P j z ≠ S.P j x := fun hj => h (S.inj i j z x d hi hj)
  by_cases h0 : S.P 0 z = S.P 0 x
  · simp [line, h, h0, unique 0 1 (by decide) h0, unique 0 2 (by decide) h0,
      S.adj_of 0 (Ne.symm h) h0.symm]
  by_cases h1 : S.P 1 z = S.P 1 x
  · simp [line, h, h0, h1, unique 1 2 (by decide) h1, S.adj_of 1 (Ne.symm h) h1.symm]
  simp [line, h, h0, h1, Net3.adj, Ne.symm h, Ne.symm h0, Ne.symm h1]
  simp only [eq_comm]

private def onLine (i : Fin 3) (x : Fin N) (p : Fin N → Bool) : Nat :=
  cnt (fun z => line S i x z && p z)

/-- Count points satisfying `p` on the three lines through `x`, with multiplicity. -/
private theorem through (x : Fin N) (p : Fin N → Bool) :
    onLine S 0 x p + onLine S 1 x p + onLine S 2 x p =
    cnt (fun z => S.adj x z && p z) + 3 * ind (p x) := by
  unfold onLine cnt
  rw [← fsum_single (fun z => 3 * ind (p z)) x, ← fsum_add, ← fsum_add, ← fsum_add]
  exact fsum_congr (fun z => incidence S x z (p z))

private theorem intersection (i k : Fin 3) (y x : Fin N) :
    onLine S i y (line S k x) = if i = k then m * ind (line S k x y) else 1 := by
  by_cases h : i = k
  · subst i
    rw [ite_eq_left rfl]
    by_cases hy : S.P k y = S.P k x
    · simpa [onLine, line, hy] using S.line_cnt k (S.P k x)
    · simp only [onLine, line, decide_eq_false hy, ind_false, Nat.mul_zero]
      apply cnt_zero
      intro z
      by_cases hz : S.P k z = S.P k y
      · simp [hz, hy]
      · simp [hz]
  rw [ite_eq_right h]
  obtain ⟨z, hi, hk⟩ := S.surj i k (S.P i y) (S.P k x) h
  unfold onLine line
  refine cnt_unique (c := z) (by simp [hi, hk]) (fun w hw => ?_)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
  exact S.inj i k w z h (hw.1.trans hi.symm) (hw.2.trans hk.symm)

/-- The three lines through `y` meet a given line twice in the other classes
and contribute another `m` incidences exactly when `y` lies on that line. -/
private theorem neighbours_on_line (k : Fin 3) (x y : Fin N) :
    onLine S k x (S.adj y) + 3 * ind (line S k x y) = 2 + m * ind (line S k x y) := by
  have swap : onLine S k x (S.adj y) = cnt (fun z => S.adj y z && line S k x z) :=
    cnt_congr (fun z => Bool.and_comm _ _)
  rw [swap, ← through, intersection, intersection, intersection]
  rcases fin3 k with rfl | rfl | rfl <;> simp <;> omega

private theorem common (x y : Fin N) (h : x ≠ y) :
    cnt (fun z => S.adj x z && S.adj y z) = if S.adj x y then m else 6 := by
  have hxy := incidence S x y true
  simp only [Bool.and_true, ite_eq_right h.symm, Nat.add_zero] at hxy
  have total := through S x (S.adj y)
  rw [S.simple.symm y x] at total
  have mult := congrArg (fun t => m * t) hxy
  simp only [Nat.mul_add] at mult
  have h0 := neighbours_on_line S 0 x y
  have h1 := neighbours_on_line S 1 x y
  have h2 := neighbours_on_line S 2 x y
  cases ha : S.adj x y <;>
    simp only [ha, ind_false, ind_true, Nat.mul_one, Nat.mul_zero, Bool.false_eq_true,
      ite_false, ite_true] at hxy total mult ⊢ <;> omega

end Counts

/-- Strongly regular parameters on `v` vertices, excluding empty and complete graphs. -/
structure HasParameters {v : Nat} (G : Fin v → Fin v → Bool) (k lam mu : Nat) : Prop where
  simple : Simple G
  nontrivial : 0 < k ∧ k < v - 1
  degree : ∀ x, cnt (G x) = k
  adjacent : ∀ x y, G x y = true → cnt (fun z => G x z && G y z) = lam
  nonadjacent : ∀ x y, x ≠ y → G x y = false → cnt (fun z => G x z && G y z) = mu

theorem latin_parameters (hm : 3 ≤ m) {L : Fin m → Fin m → Fin m} (hL : IsLatin L) :
    HasParameters (latinGraph L) (3 * (m - 1)) m 6 := by
  let S := latinNet L hL
  rw [latinGraph_eq L hL]
  refine ⟨S.simple, ?_, S.deg, fun x y h => ?_, fun x y ne h => ?_⟩
  · have := Nat.mul_le_mul_right m hm
    omega
  · rw [common S x y (S.adj_iff.mp h).1, h, ite_eq_left rfl]
  · rw [common S x y ne, h, ite_eq_right (by decide)]

/-- For every multiple of four at least eight, two Latin squares of the same
order have graphs with the same strongly regular parameters but opposite MPF
answers. The nonfactorable square is explicitly the cyclic addition table. -/
theorem latin_mpf_separation (m : Nat) (hm : 8 ≤ m) (h4 : m % 4 = 0) :
    ∃ L : Fin m → Fin m → Fin m,
      IsLatin L ∧ IsLatin (cyclicTable m) ∧
      HasParameters (latinGraph L) (3 * (m - 1)) m 6 ∧
      HasParameters (latinGraph (cyclicTable m)) (3 * (m - 1)) m 6 ∧
      HasMPF (latinGraph L) ∧ ¬ HasMPF (latinGraph (cyclicTable m)) := by
  obtain ⟨L, hL, hM⟩ := latin_mpf_exists m (by omega) h4
  exact ⟨L, hL, cyclic_isLatin m, latin_parameters (by omega) hL,
    latin_parameters (by omega) (cyclic_isLatin m), hM, cyclic_no_mpf (by omega)⟩

/-- The parameter question in Bose et al., Open Problem 4, has a negative
answer even if one only asks for a test above an arbitrary vertex threshold. -/
theorem no_parameter_characterization (threshold : Nat) :
    ¬ ∃ P : Nat → Nat → Nat → Nat → Prop,
      ∀ (v k lam mu : Nat) (G : Fin v → Fin v → Bool), threshold ≤ v →
        HasParameters G k lam mu → (HasMPF G ↔ P v k lam mu) := by
  rintro ⟨P, test⟩
  let n := 4 * threshold + 8
  have hn : 8 ≤ n := by omega
  have large : threshold ≤ n * n := by
    have := Nat.mul_le_mul_right n hn
    omega
  obtain ⟨L, _, _, pos, neg, yes, no⟩ := latin_mpf_separation n hn (by omega)
  exact no ((test _ _ _ _ _ large neg).mpr ((test _ _ _ _ _ large pos).mp yes))

end AutoMath.LatinCyclicMPF
