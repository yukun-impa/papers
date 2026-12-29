import AutoMath.Schur46UTwoSites
import AutoMath.Schur46UFixedCaps

/-!
# Finite boards for (4,6,u) via two summand values

The fixed systems are refuted by reading a model as a cover. The remaining
upper-bound premise is the affine system alone. The lower bound treats
arbitrary lists with repetitions. All positions in a finite board are
read as positive integers, starting with index zero for 1.
-/

namespace AutoMath.Schur46U.TwoFinite
open TwoSites

variable {M n : Nat}

/-! ### From covers to fixed refutations -/

private def colours (v : Assignment (fixed M)) : FixedCaps.Sites :=
  fun i c => atom v (3 * (i - 1) + c)

private theorem listed {i : Nat} (lo : 1 ≤ i) (hi : i ≤ FixedCaps.bound M) :
    (fixed M).listed (i - 1) = true := by
  change i ≤ board M at hi
  simp only [Template.listed, fixed, Site.bounded, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]
  omega

private theorem positive {v : Nat → Prop} {i c : Nat} :
    lit v (P i c) ↔ v (3 * i + c) := by
  rw [lit, ite_eq_left (show P i c % 2 = 0 by unfold P; omega),
    show P i c / 2 = 3 * i + c by unfold P; omega]

private theorem negative {v : Nat → Prop} {i c : Nat} :
    lit v (N i c) ↔ ¬ v (3 * i + c) := by
  rw [lit, ite_eq_right (show N i c % 2 ≠ 0 by unfold N; omega),
    show N i c / 2 = 3 * i + c by unfold N; omega]

private theorem cover_of_model {v : Assignment (fixed M)} (model : Model (fixed M) v) :
    FixedCaps.Cover M (colours v) := by
  intro i lo hi
  obtain ⟨L, mem, sat⟩ := model (.one (i - 1)) (listed lo hi)
  simp only [Input.lits, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact ⟨0, by decide, positive.mp sat⟩
  · exact ⟨1, by decide, positive.mp sat⟩
  · exact ⟨2, by decide, positive.mp sat⟩

/-- The arity definitions have different defaults outside the three colours. -/
theorem arity_eq {c : Nat} (hc : c < 3) : arity M c = FixedCaps.arity M c := by
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl <;> rfl

private theorem valid_of_triple {C : FixedCaps.Sites} {c a b r : Nat}
    (tr : FixedCaps.Triple M C c a b r) :
    (Input.two (a-1) (b-1) r (FixedCaps.target M c a b r - 1) c).valid (fixed M) = true := by
  obtain ⟨hc, pa, ab, bn, pr, rh, pt, tn, _⟩ := tr
  have ha := listed pa (Nat.le_trans ab bn)
  have hb := listed (Nat.le_trans pa ab) bn
  have ht := listed pt tn
  simp only [Input.valid, ha, hb, ht, Bool.true_and, Bool.and_eq_true]
  constructor
  · simp [fixed, Nat.ble_eq, Nat.sub_le_sub_right ab 1]
  · unfold FixedCaps.target at pt ⊢
    simp [fixed, sumOK, slope, arity_eq hc, hc, show 0 < r from pr, rh,
      Nat.sub_add_cancel pa, Nat.sub_add_cancel (Nat.le_trans pa ab), Nat.sub_add_cancel pt]

/-- A model covers every site, possibly several times. All three original
negative literals are false on its triple, so every survivor of eraseDups
is false too. In particular a = b needs no separate assumption. -/
theorem unsat_of_uncapped (h : FixedCaps.Uncapped M) : Unsat (fixed M) := by
  intro v model
  obtain ⟨c, a, b, r, tr⟩ := h (colours v) (cover_of_model model)
  obtain ⟨L, mem, sat⟩ := model _ (valid_of_triple tr)
  obtain ⟨_, _, _, _, _, _, _, _, ca, cb, ct⟩ := tr
  simp [Input.lits] at mem
  rcases mem with rfl | rfl | rfl
  · exact negative.mp sat ca
  · exact negative.mp sat cb
  · exact negative.mp sat ct

theorem unsat5 : Unsat (fixed 5) := unsat_of_uncapped FixedCaps.uncapped5
theorem unsat6 : Unsat (fixed 6) := unsat_of_uncapped FixedCaps.uncapped6

/-! ### Finite boards -/

/-- The unrestricted list predicate of Schur46ULine. Index i means i.val + 1. -/
def BoardSum (f : Fin n → Fin 3) (c : Fin 3) (k : Nat) : Prop :=
  ∃ (t : Fin n) (xs : List (Fin n)), f t = c ∧ xs.length = k ∧
    (xs.map (fun i => i.val + 1)).sum = t.val + 1 ∧ ∀ i ∈ xs, f i = c

def Solution (M : Nat) (f : Fin n → Fin 3) : Prop :=
  BoardSum f 0 3 ∨ BoardSum f 1 5 ∨ BoardSum f 2 M

/-- Even on a longer board the target lies in the initial segment of length
17M+16. Both blocks are nonempty and their values can be equal. -/
def TwoSum (M : Nat) (f : Fin n → Fin 3) : Prop :=
  ∃ (c : Fin 3) (t a b : Fin n) (r : Nat) (xs : List (Fin n)),
    t.val + 1 ≤ board M ∧ f t = c ∧ 0 < r ∧ r < arity M c.val ∧
    xs = List.replicate (arity M c.val - r) a ++ List.replicate r b ∧
    xs.length = arity M c.val ∧ (xs.map (fun i => i.val + 1)).sum = t.val + 1 ∧
    ∀ i ∈ xs, f i = c ∧ (i = a ∨ i = b)

theorem TwoSum.solution {f : Fin n → Fin 3} (h : TwoSum M f) : Solution M f := by
  obtain ⟨c, t, _, _, _, xs, _, ct, _, _, _, len, total, mono⟩ := h
  have s : BoardSum f c (arity M c.val) :=
    ⟨t, xs, ct, len, total, fun i hi => (mono i hi).1⟩
  have cases3 : ∀ d : Fin 3, d = 0 ∨ d = 1 ∨ d = 2 := by decide
  rcases cases3 c with rfl | rfl | rfl
  · exact Or.inl s
  · exact Or.inr (Or.inl s)
  · exact Or.inr (Or.inr s)

/-- Generalize the transport in finite_upper_of_three to larger boards and
to a single upper bound, so the fixed boards need no affine hypothesis. -/
theorem two_of_upper (upper : ∀ f, HasTwo M f) (le : board M ≤ n)
    (f : Fin n → Fin 3) : TwoSum M f := by
  have hn : 0 < n := by unfold board at le; omega
  let idx (x : Nat) : Fin n := ⟨(x - 1) % n, Nat.mod_lt _ hn⟩
  have back (x : Nat) (pos : 0 < x) (hx : x ≤ board M) : (idx x).val + 1 = x := by
    dsimp only [idx]
    rw [Nat.mod_eq_of_lt (show x - 1 < n by omega), Nat.sub_add_cancel pos]
  obtain ⟨c, t, xs, pt, ht, ct, len, total, mono, a, b, r, pr, rh, blocks, supp⟩ :=
    upper (fun x => f (idx x))
  have inv : (xs.map idx).map (fun i => i.val + 1) = xs := by
    rw [List.map_map]
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id xs)
    exact fun x hx => back x (mono x hx).1 (mono x hx).2.1
  refine ⟨c, idx t, idx a, idx b, r, xs.map idx, ?_, ct, pr, rh, ?_, ?_, ?_, ?_⟩
  · rwa [back t pt ht]
  · rw [blocks, List.map_append, List.map_replicate, List.map_replicate]
  · rw [List.length_map, len]
  · rw [inv, total, back t pt ht]
  · intro i hi
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
    exact ⟨(mono x hx).2.2, (supp x hx).imp (congrArg idx) (congrArg idx)⟩

/-! ### Lower colouring of Schur46U for arbitrary lists -/

def lowerColor (M i : Nat) : Fin 3 :=
  if i ≤ 2 then 0 else if i ≤ 14 then 1 else if i ≤ 16 then 0
  else if i < 17 * M then 2 else if i ≤ 17 * M + 1 then 0
  else if i ≤ 17 * M + 13 then 1 else 0

private theorem red {i : Nat} (h : lowerColor M i = 0) :
    i ≤ 2 ∨ (15 ≤ i ∧ i ≤ 16) ∨ (17*M ≤ i ∧ i ≤ 17*M+1) ∨ 17*M+14 ≤ i := by
  unfold lowerColor at h
  repeat' split at h
  all_goals first | exact absurd h (by decide) | omega

private theorem blue {i : Nat} (h : lowerColor M i = 1) :
    3 ≤ i ∧ (i ≤ 14 ∨ (17*M+2 ≤ i ∧ i ≤ 17*M+13)) := by
  unfold lowerColor at h
  repeat' split at h
  all_goals first | exact absurd h (by decide) | omega

private theorem green {i : Nat} (h : lowerColor M i = 2) : 17 ≤ i ∧ i < 17*M := by
  unfold lowerColor at h
  repeat' split at h
  all_goals first | exact absurd h (by decide) | omega

/-- A high blue term costs at least 17M−1 more than the minimum. -/
private theorem blue_sum (xs : List (Fin n))
    (mono : ∀ i ∈ xs, lowerColor M (i.val + 1) = 1) :
    let s := (xs.map (fun i => i.val + 1)).sum
    3 * xs.length ≤ s ∧ (s ≤ 14 * xs.length ∨ 17*M + 3 * xs.length ≤ s + 1) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head := blue (mono x (by simp))
    have tail := ih (fun i hi => mono i (List.mem_cons_of_mem _ hi))
    simp only [List.length_cons, List.map_cons, List.sum_cons] at tail ⊢
    omega

private theorem green_sum (xs : List (Fin n))
    (mono : ∀ i ∈ xs, lowerColor M (i.val + 1) = 2) :
    17 * xs.length ≤ (xs.map (fun i => i.val + 1)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head := (green (mono x (by simp))).1
    have tail := ih (fun i hi => mono i (List.mem_cons_of_mem _ hi))
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- Restrict the same colouring to any shorter board, including the empty one. -/
theorem lower_bound (hM : 5 ≤ M) (small : n < board M) :
    ¬ Solution M (fun i : Fin n => lowerColor M (i.val + 1)) := by
  unfold board at small
  rintro (⟨t, xs, ct, len, total, mono⟩ | ⟨t, xs, ct, len, total, mono⟩ |
    ⟨t, xs, ct, len, total, mono⟩)
  · obtain ⟨x, y, z, rfl⟩ : ∃ x y z, xs = [x,y,z] :=
      match xs, len with | [x,y,z], _ => ⟨x,y,z,rfl⟩
    have hx := red (mono x (by simp))
    have hy := red (mono y (by simp))
    have hz := red (mono z (by simp))
    have ht := red ct
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at total
    omega
  · have ht := blue ct
    have bounds := blue_sum xs mono
    dsimp only at bounds
    rw [len, total] at bounds
    omega
  · have ht := green ct
    have bound := green_sum xs mono
    rw [len, total] at bound
    omega

/-! ### Assembly -/

theorem finite_iff_of_upper (hM : 5 ≤ M) (upper : ∀ f, HasTwo M f) (n : Nat) :
    (∀ f : Fin n → Fin 3, Solution M f) ↔ board M ≤ n := by
  constructor
  · intro force
    exact Nat.le_of_not_lt fun small => lower_bound hM small (force _)
  · exact fun le f => (two_of_upper upper le f).solution

/-- The two smallest arities need no hypothesis about the affine system. -/
theorem upper_fixed (h : M = 5 ∨ M = 6) : ∀ f, HasTwo M f := by
  rcases h with rfl | rfl
  · exact upper_of_unsat unsat5 0
  · exact upper_of_unsat unsat6 0

theorem finite_fixed (h : M = 5 ∨ M = 6) (n : Nat) :
    (∀ f : Fin n → Fin 3, Solution M f) ↔ 17*M + 16 ≤ n :=
  finite_iff_of_upper (by omega) (upper_fixed h) n

/-- At or above the threshold one may always take two nonempty constant
blocks of summands, using at most two distinct values. -/
theorem two_of_affine (tail : Unsat affine) (u n : Nat) (hu : 6 ≤ u)
    (le : 17*u - 1 ≤ n) (f : Fin n → Fin 3) : TwoSum (u-1) f :=
  two_of_upper (upper_of_three unsat5 unsat6 tail (u-1) (by omega))
    (by unfold board; omega) f

/-- Exact criterion for the unrestricted repeated-summand problem on Fin n.
The only finite refutation assumed here is the affine one. -/
theorem finite_iff_of_affine (tail : Unsat affine) (u n : Nat) (hu : 6 ≤ u) :
    (∀ f : Fin n → Fin 3, BoardSum f 0 3 ∨ BoardSum f 1 5 ∨ BoardSum f 2 (u-1)) ↔
      17*u - 1 ≤ n := by
  rw [← show board (u-1) = 17*u - 1 by unfold board; omega]
  exact finite_iff_of_upper (by omega) (upper_of_three unsat5 unsat6 tail (u-1) (by omega)) n

end AutoMath.Schur46U.TwoFinite
