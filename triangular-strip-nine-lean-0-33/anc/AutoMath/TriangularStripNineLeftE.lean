import AutoMath.TriangularStripNineLeftCol
import AutoMath.TriangularStripNineChargeProd

/-!
# Width-9 decoder: the left end factors (`LeftESpec`)

Instantiates `charge_bound` at the left end.  Edge `k` of an accepted walk
charges cell `(0,j)`:

* `j = k-1` if the `15` test fires (`Aq`: `(0,k-1)` missing and `(0,k)`, `(1,k)` vacant),
* otherwise `j = k` if `(0,k)` and `(2,k)` are occupied (`B0`),
* `j = k-1` if the pending test `f` is resolved by `(2,k)` (`Bf`),
* `j = k-2` if the pending test `h` is resolved by `(1,k)` (`Bh`).

`redB_left8`, `uncovB_left8` show that the charged value is Lean's `factor`, that
each cell is charged at most once, and that every cell of rows `< n-1` with
factor `≠ 17` is charged.  Hence `leftE_spec : LeftESpec` and
`left_spec : LeftSpec`.  Init only.  See research/notes/f0e65164b56e.md.
-/

namespace AutoMath.TriangularStripNine

open AutoMath.TriangularStripChain
open AutoMath.TriangularCompletionFibre
open AutoMath.TriangularStripShift

def bb (w : List Nat) (x k : Nat) : Bool := (w.getD k 0).testBit x
def pb (w : List Nat) (k x : Nat) : Bool := (stAt startSt w k).r.testBit x
def mB (w : List Nat) (k : Nat) : Bool := (stAt startSt w k).m.testBit 0
def fB (w : List Nat) (k : Nat) : Bool := (stAt startSt w k).f.testBit 0
def hB (w : List Nat) (k : Nat) : Bool := (stAt startSt w k).h.testBit 0
def Aq (w : List Nat) (k : Nat) : Bool := mB w k && !bb w 0 k && !bb w 1 k
def B0 (w : List Nat) (k : Nat) : Bool := bb w 0 k && bb w 2 k
def Bf (w : List Nat) (k : Nat) : Bool := fB w k && bb w 2 k
def Bh (w : List Nat) (k : Nat) : Bool := hB w k && bb w 1 k

def chL (w : List Nat) (k j : Nat) : Bool :=
  decide (k < w.length) &&
    ((Aq w k && decide (j + 1 = k)) || (!Aq w k && B0 w k && decide (j = k)) ||
      (!Aq w k && Bf w k && decide (j + 1 = k)) || (!Aq w k && Bh w k && decide (j + 2 = k)))

def EL (w : List Nat) (k : Nat) : Nat :=
  if k < w.length then
    endFac (stAt startSt w k).m (stAt startSt w k).f (stAt startSt w k).h (w.getD k 0) 1
  else 17

def FL (w : List Nat) (j : Nat) : Nat := factor 8 w.length 0 (decode w) (0, j)

/-! ### Products -/

theorem prodR_succ_left (g : Nat → Nat) : ∀ n, prodR g (n + 1) = g 0 * prodR (fun k => g (k + 1)) n
  | 0 => by simp [prodR]
  | n + 1 => by
    show prodR g (n + 1) * g (n + 1) = g 0 * (prodR (fun k => g (k + 1)) n * g (n + 1))
    rw [prodR_succ_left g n, Nat.mul_assoc]

theorem prodOver_range (f : Nat → Nat) : ∀ n, prodOver f (List.range n) = prodR f n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, prodOver_append, prodOver_range f n]
    simp [prodOver, prodR]

theorem eprodL_eq : ∀ (q : St) (w : List Nat), eprodL q w =
    prodR (fun k => if k < w.length then
      endFac (stAt q w k).m (stAt q w k).f (stAt q w k).h (w.getD k 0) 1 else 17) w.length
  | _, [] => rfl
  | q, s :: w => by
    show endFac q.m q.f q.h s 1 * eprodL (q.next s) w = _
    rw [eprodL_eq (q.next s) w, List.length_cons, prodR_succ_left]
    rw [if_pos (Nat.zero_lt_succ _)]
    congr 1
    apply prodR_congr
    intro j hj
    rw [if_pos hj, if_pos (by omega)]
    rfl

theorem leftW_eq (n : Nat) (S : Cell → Bool) :
    leftW 8 n 0 S = prodR (fun j => factor 8 n 0 S (0, j)) n := by
  unfold leftW colCells
  rw [prodOver_map, prodOver_range]

/-! ### Bits along a walk -/

section
variable {w : List Nat} (hw : Run startSt w)
include hw

theorem dq (x k : Nat) : decode w (x, k) = bb w x k := decode_eq hw x k

theorem bb_idx {x k : Nat} (h : bb w x k = true) : k < w.length := (idx_of_bit hw h).1

omit hw in
theorem pb_zero (x : Nat) : pb w 0 x = false := by
  unfold pb; rw [stAt_zero]; exact Nat.zero_testBit x

omit hw in
theorem pb_succ {i : Nat} (hi : i < w.length) (x : Nat) : pb w (i + 1) x = bb w x i := by
  unfold pb bb; rw [P_succ hi]

omit hw in
theorem mfh_zero : mB w 0 = false ∧ fB w 0 = false ∧ hB w 0 = false := state0_b0

theorem mB_succ {i : Nat} (hi : i < w.length) :
    mB w (i + 1) = !(pb w i 0 || bb w 0 i || bb w 1 i) := m0_succ hw hi

theorem fB_succ {i : Nat} (hi : i < w.length) :
    fB w (i + 1) = (bb w 0 i && (pb w i 1 || pb w i 2) && !bb w 2 i) := f0_succ hw hi

theorem hB_succ {i : Nat} (hi : i < w.length) : hB w (i + 1) = (fB w i && !bb w 2 i) :=
  h0_succ hw hi

theorem nsame {x k : Nat} (h1 : bb w x k = true) (h2 : bb w (x + 1) k = true) : False :=
  no_same hw h1 h2

theorem nvert {k : Nat} (h1 : bb w 0 k = true) (h2 : bb w 0 (k + 1) = true) : False := by
  apply (decode_valid hw).indep (0, k) (0, k + 1)
  · rw [dq hw]; exact h1
  · rw [dq hw]; exact h2
  · exact (adj_cell _ _ _ _).mpr (by omega)

theorem fB_spec {k : Nat} (hk : k < w.length) (h : fB w k = true) :
    ∃ i, k = i + 2 ∧ bb w 0 (i + 1) = true ∧ (bb w 1 i = true ∨ bb w 2 i = true) ∧
      bb w 2 (i + 1) = false := by
  cases k with
  | zero => rw [(mfh_zero (w := w)).2.1] at h; cases h
  | succ j =>
    rw [fB_succ hw (by omega)] at h
    cases j with
    | zero => simp [pb_zero] at h
    | succ i =>
      rw [pb_succ (by omega), pb_succ (by omega)] at h
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
      exact ⟨i, rfl, h.1.1, h.1.2, h.2⟩

theorem hB_spec {k : Nat} (hk : k < w.length) (h : hB w k = true) :
    ∃ i, k = i + 3 ∧ bb w 0 (i + 1) = true ∧ (bb w 1 i = true ∨ bb w 2 i = true) ∧
      bb w 2 (i + 1) = false ∧ bb w 2 (i + 2) = false := by
  cases k with
  | zero => rw [(mfh_zero (w := w)).2.2] at h; cases h
  | succ j =>
    rw [hB_succ hw (by omega)] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨i, rfl, a, b, c⟩ := fB_spec hw (by omega) h.1
    exact ⟨i, rfl, a, b, c, h.2⟩

theorem mB_spec {k : Nat} (hk : k < w.length) (h : mB w k = true) :
    ∃ i, k = i + 1 ∧ bb w 0 i = false ∧ bb w 1 i = false ∧
      (∀ i', i = i' + 1 → bb w 0 i' = false) := by
  cases k with
  | zero => rw [(mfh_zero (w := w)).1] at h; cases h
  | succ j =>
    rw [mB_succ hw (by omega)] at h
    simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at h
    refine ⟨j, rfl, h.1.2, h.2, fun i' hi' => ?_⟩
    subst hi'
    rw [pb_succ (by omega)] at h
    exact h.1.1

theorem chL_cases {k j : Nat} (h : chL w k j = true) : k < w.length ∧
    ((Aq w k = true ∧ j + 1 = k) ∨ (Aq w k = false ∧ B0 w k = true ∧ j = k) ∨
      (Aq w k = false ∧ Bf w k = true ∧ j + 1 = k) ∨
      (Aq w k = false ∧ Bh w k = true ∧ j + 2 = k)) := by
  unfold chL at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', or_assoc,
    and_assoc] at h
  exact h

/-- Cell facts behind a charge. -/
theorem chL_facts {k j : Nat} (h : chL w k j = true) : k < w.length ∧
    ((k = j ∧ bb w 0 j = true ∧ bb w 2 j = true) ∨ (k = j + 1 ∧ bb w 0 j = false) ∨
      (k = j + 1 ∧ bb w 0 j = true ∧ bb w 2 j = false ∧ bb w 2 (j + 1) = true) ∨
      (k = j + 2 ∧ bb w 0 j = true ∧ bb w 2 j = false ∧ bb w 2 (j + 1) = false)) := by
  obtain ⟨hk, hc⟩ := chL_cases hw h
  refine ⟨hk, ?_⟩
  rcases hc with ⟨hA, hj⟩ | ⟨_, hB, hj⟩ | ⟨_, hB, hj⟩ | ⟨_, hB, hj⟩
  · unfold Aq at hA
    simp only [Bool.and_eq_true] at hA
    obtain ⟨i, rfl, h0, _, _⟩ := mB_spec hw hk hA.1.1
    have : j = i := by omega
    subst this
    exact Or.inr (Or.inl ⟨rfl, h0⟩)
  · unfold B0 at hB
    simp only [Bool.and_eq_true] at hB
    subst hj
    exact Or.inl ⟨rfl, hB.1, hB.2⟩
  · unfold Bf at hB
    simp only [Bool.and_eq_true] at hB
    obtain ⟨i, rfl, a, _, c⟩ := fB_spec hw hk hB.1
    have : j = i + 1 := by omega
    subst this
    exact Or.inr (Or.inr (Or.inl ⟨rfl, a, c, hB.2⟩))
  · unfold Bh at hB
    simp only [Bool.and_eq_true] at hB
    obtain ⟨i, rfl, a, _, c, d⟩ := hB_spec hw hk hB.1
    have : j = i + 1 := by omega
    subst this
    exact Or.inr (Or.inr (Or.inr ⟨rfl, a, c, d⟩))

theorem FL_cases (j : Nat) : FL w j = 15 ∨ FL w j = 8 ∨ FL w j = 17 := by
  unfold FL factor
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

theorem FL_eight {j : Nat} (hj : j < w.length) (hs : bb w 0 j = true)
    (h1 : bb w 2 j = true ∨ (0 < j ∧ (bb w 1 (j - 1) = true ∨ bb w 2 (j - 1) = true)))
    (h2 : w.length ≤ j + 1 ∨ bb w 2 j = true ∨ bb w 2 (j + 1) = true ∨ bb w 1 (j + 2) = true) :
    FL w j = 8 := by
  have hS : decode w (0, j) = true := by rw [dq hw]; exact hs
  have hred : redB 8 w.length 0 (decode w) (0, j) = true := by
    rw [redB_left8 (decode_valid hw) hj hS]
    simp only [dq hw]
    exact ⟨h1, h2⟩
  have hu : uncovB 8 w.length 0 (decode w) (0, j) = false := by
    unfold uncovB; rw [hS]; rfl
  unfold FL factor
  rw [hu, hS, hred]
  rfl

theorem FL_fifteen {j : Nat} (h0 : bb w 0 j = false) (h1 : bb w 0 (j + 1) = false)
    (h2 : 0 < j → bb w 0 (j - 1) = false) (h3 : bb w 1 j = false) (h4 : bb w 1 (j + 1) = false) :
    FL w j = 15 := by
  have hu : uncovB 8 w.length 0 (decode w) (0, j) = true := by
    rw [uncovB_left8 (decode_valid hw)]
    simp only [dq hw]
    exact ⟨h0, h1, h2, h3, h4⟩
  unfold FL factor
  rw [if_pos hu]

theorem EL_walk {k : Nat} (hk : k < w.length) :
    EL w k = if Aq w k = true then 15 else
      if (B0 w k || Bf w k || Bh w k) = true then 8 else 17 := by
  unfold EL
  rw [if_pos hk, endFac_left_walk hw hk]
  rfl

end

end AutoMath.TriangularStripNine
