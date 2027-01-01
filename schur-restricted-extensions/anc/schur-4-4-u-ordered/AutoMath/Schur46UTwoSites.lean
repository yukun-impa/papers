import Init

/-!
A conditional upper bound for (4,6,M+1) with at most two summand values.
The only premises of `upper_of_three` are finite refutations. Each input
can be checked in isolation, so a replay can keep just the used inputs.
No least-green assumptions, auxiliary sums or at-most-one clauses are used.
-/

namespace AutoMath.Schur46U.TwoSites

def board (M : Nat) : Nat := 17 * M + 16

def arity (M c : Nat) : Nat := if c = 2 then M else if c = 1 then 5 else 3

/-- As in Schur46U, a colouring is read only at positive board positions.
Both blocks are nonempty, but their values may coincide. -/
def HasTwo (M : Nat) (f : Nat → Fin 3) : Prop :=
  ∃ (c : Fin 3) (t : Nat) (xs : List Nat),
    0 < t ∧ t ≤ board M ∧ f t = c ∧
    xs.length = arity M c.val ∧ xs.sum = t ∧
    (∀ x ∈ xs, 0 < x ∧ x ≤ board M ∧ f x = c) ∧
    ∃ a b r : Nat, 0 < r ∧ r < arity M c.val ∧
      xs = List.replicate (arity M c.val - r) a ++ List.replicate r b ∧
      ∀ x ∈ xs, x = a ∨ x = b

/-! ### Sites and coefficient checks -/

structure Site where
  p : Nat
  q : Nat
  deriving DecidableEq

def Site.eval (a : Site) (X : Nat) : Nat := a.p + a.q * X

def Site.bounded (a : Site) (m s : Nat) : Bool :=
  Nat.blt 0 a.p && Nat.ble a.p (board m) && Nat.ble a.q (17 * s)

theorem Site.on_board {a : Site} {m s : Nat} (ok : a.bounded m s = true) (X : Nat) :
    0 < a.eval X ∧ a.eval X ≤ board (m + s * X) := by
  simp only [bounded, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, board] at ok
  have hq := Nat.mul_le_mul_right X ok.2
  unfold eval board
  rw [Nat.mul_add, ← Nat.mul_assoc]
  omega

/-- Only the green arity varies with X. -/
def slope (s c : Nat) : Nat := if c = 2 then s else 0

/-- Compare both coefficients of (h-r)a + rb with t. In green, the
extra sX copies of a must have a constant value. -/
def sumOK (m s c r : Nat) (a b t : Site) : Bool :=
  let h := arity m c
  Nat.blt c 3 && Nat.blt 0 r && Nat.blt r h &&
    (if c = 2 then Nat.beq a.q 0 else true) &&
    Nat.beq ((h - r) * a.p + r * b.p) t.p &&
    Nat.beq ((h - r) * a.q + r * b.q + slope s c * a.p) t.q

theorem sumOK_eval {m s c r : Nat} {a b t : Site} (ok : sumOK m s c r a b t = true)
    (X : Nat) :
    c < 3 ∧ 0 < r ∧ r < arity (m + s * X) c ∧
    (arity (m + s * X) c - r) * a.eval X + r * b.eval X = t.eval X := by
  simp only [sumOK, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at ok
  obtain ⟨⟨⟨⟨⟨hc, pos⟩, lt⟩, const⟩, hp⟩, hq⟩ := ok
  have ar : arity (m + s * X) c = arity m c + slope s c * X := by
    by_cases green : c = 2 <;> simp [arity, slope, green]
  have extra : slope s c * X * a.eval X = slope s c * a.p * X := by
    by_cases green : c = 2
    · have zero : a.q = 0 := by simpa [green] using const
      rw [Site.eval, zero, Nat.zero_mul, Nat.add_zero, Nat.mul_right_comm]
    · simp [slope, green]
  refine ⟨hc, pos, by omega, ?_⟩
  rw [show arity (m + s * X) c - r = arity m c - r + slope s c * X by omega,
    Nat.add_mul, extra]
  simp only [Site.eval, ← hp, ← hq, Nat.mul_add, Nat.add_mul, ← Nat.mul_assoc]
  omega

/-! ### The three finite systems

Site numbers are zero-based. For q = 1,2 the affine rows start at p = 1
and end at 27,34 respectively. Rows 3 through 16 have all 41 offsets.
Row 17 stops at p = 135, after 37 offsets. -/

structure Template where
  m : Nat
  s : Nat
  size : Nat
  site : Nat → Site

def fixed (m : Nat) : Template :=
  ⟨m, 0, board m, fun i => ⟨i + 1, 0⟩⟩

/-- Constants 1..50 followed by kM+d in (k,d) order, 1 ≤ k ≤ 17,
-20 ≤ d ≤ 20, retaining 1 ≤ 7k+d ≤ 135. -/
def affineSite (i : Nat) : Site :=
  bif Nat.blt i 50 then ⟨i + 1, 0⟩
  else bif Nat.blt i 77 then ⟨i - 49, 1⟩
  else bif Nat.blt i 111 then ⟨i - 76, 2⟩
  else
    let k := 3 + (i - 111) / 41
    ⟨7 * k - 20 + (i - 111) % 41, k⟩

def affine : Template := ⟨7, 1, 722, affineSite⟩

/-- Check the constant-time decoder against the filtered rows in order.
The loop index j represents the signed offset j-20. Truncating a
nonpositive intercept to zero is harmless because the filter drops it. -/
theorem affine_order :
    (List.range affine.size).map affine.site =
      (List.range' 1 50).map (fun p => Site.mk p 0) ++
      (List.range' 1 17).flatMap (fun k =>
        (List.range 41).filterMap fun j =>
          let p := 7 * k + j - 20
          if 1 ≤ p ∧ p ≤ 135 then some (Site.mk p k) else none) := by
  decide +kernel

def Template.listed (g : Template) (i : Nat) : Bool :=
  Nat.blt i g.size && (g.site i).bounded g.m g.s

inductive Input
  | one (i : Nat)
  | two (a b r t c : Nat)

/-- Short colours and fixed green use a ≤ b in list order. Affine
green allows any b, with a from the first 17 constants. On a fixed
board the target bound and a ≤ b already imply m*a ≤ board m. -/
def Input.valid (g : Template) : Input → Bool
  | .one i => g.listed i
  | .two a b r t c =>
    g.listed a && g.listed b && g.listed t &&
    (bif Nat.beq c 2 && Nat.blt 0 g.s then Nat.blt a 17 else Nat.ble a b) &&
    sumOK g.m g.s c r (g.site a) (g.site b) (g.site t)

/-- Literal numbers use the Schur46U.Affine convention. Even is
positive, odd is negative, and the variable number is 3*i+c. -/
def P (i c : Nat) : Nat := 2 * (3 * i + c)
def N (i c : Nat) : Nat := 2 * (3 * i + c) + 1

def Input.lits : Input → List Nat
  | .one i => [P i 0, P i 1, P i 2]
  | .two a b _ t c => [N a c, N b c, N t c].eraseDups

def lit (v : Nat → Prop) (L : Nat) : Prop :=
  if L % 2 = 0 then v (L / 2) else ¬ v (L / 2)

/-- A bit for each site-colour pair, with no exactly-one requirement. -/
abbrev Assignment (g : Template) := Fin (3 * g.size) → Bool

def atom {g : Template} (v : Assignment g) (x : Nat) : Prop :=
  if hx : x < 3 * g.size then v ⟨x,hx⟩ = true else False

def Model (g : Template) (v : Assignment g) : Prop :=
  ∀ e : Input, e.valid g = true → ∃ L ∈ e.lits, lit (atom v) L

def Unsat (g : Template) : Prop := ∀ v : Assignment g, Model g v → False

/-! ### From a colouring to the finite variables -/

def pullback (g : Template) (X : Nat) (f : Nat → Fin 3) : Assignment g :=
  fun x => decide ((f ((g.site (x.val / 3)).eval X)).val = x.val % 3)

theorem pullback_bit {g : Template} {i c : Nat} (hi : g.listed i = true) (hc : c < 3)
    (X : Nat) (f : Nat → Fin 3) :
    atom (pullback g X f) (3 * i + c) ↔ (f ((g.site i).eval X)).val = c := by
  have size : i < g.size := Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp hi).1
  have bound : 3 * i + c < 3 * g.size := by omega
  simp [atom, bound, pullback, show (3 * i + c) / 3 = i by omega,
    show (3 * i + c) % 3 = c by omega]

theorem pullback_collision {g : Template} {i j c X : Nat}
    (hi : g.listed i = true) (hj : g.listed j = true) (hc : c < 3)
    (eq : (g.site i).eval X = (g.site j).eval X) (f : Nat → Fin 3) :
    atom (pullback g X f) (3 * i + c) ↔ atom (pullback g X f) (3 * j + c) := by
  rw [pullback_bit hi hc, pullback_bit hj hc, eq]

private theorem pos_lit {g : Template} {i c : Nat} (hi : g.listed i = true) (hc : c < 3)
    (X : Nat) (f : Nat → Fin 3) :
    lit (atom (pullback g X f)) (P i c) ↔ (f ((g.site i).eval X)).val = c := by
  rw [lit, ite_eq_left (show P i c % 2 = 0 by unfold P; omega),
    show P i c / 2 = 3 * i + c by unfold P; omega, pullback_bit hi hc]

private theorem neg_lit {g : Template} {i c : Nat} (hi : g.listed i = true) (hc : c < 3)
    (X : Nat) (f : Nat → Fin 3) :
    lit (atom (pullback g X f)) (N i c) ↔ (f ((g.site i).eval X)).val ≠ c := by
  rw [lit, ite_eq_right (show N i c % 2 ≠ 0 by unfold N; omega),
    show N i c / 2 = 3 * i + c by unfold N; omega, pullback_bit hi hc]

/-- Build the list before forgetting multiplicities. Even if a and b
denote the same integer, its occurrences in both blocks contribute. -/
theorem solution_of_sum {g : Template} {a b t r c X : Nat} {f : Nat → Fin 3}
    (ha : g.listed a = true) (hb : g.listed b = true) (ht : g.listed t = true)
    (sum : sumOK g.m g.s c r (g.site a) (g.site b) (g.site t) = true)
    (ca : (f ((g.site a).eval X)).val = c) (cb : (f ((g.site b).eval X)).val = c)
    (ct : (f ((g.site t).eval X)).val = c) : HasTwo (g.m + g.s * X) f := by
  obtain ⟨hc, pos, lt, total⟩ := sumOK_eval sum X
  have bounds : ∀ i, g.listed i = true →
      0 < (g.site i).eval X ∧ (g.site i).eval X ≤ board (g.m + g.s * X) :=
    fun _ h => Site.on_board (Bool.and_eq_true_iff.mp h).2 X
  let u := (g.site a).eval X
  let v := (g.site b).eval X
  let xs := List.replicate (arity (g.m + g.s * X) c - r) u ++ List.replicate r v
  have support : ∀ x ∈ xs, x = u ∨ x = v := by
    intro x hx
    simp only [xs, List.mem_append, List.mem_replicate] at hx
    exact hx.imp And.right And.right
  refine ⟨⟨c,hc⟩, (g.site t).eval X, xs, (bounds t ht).1, (bounds t ht).2, Fin.ext ct,
    ?_, ?_, ?_, u, v, r, pos, lt, rfl, support⟩
  · simp only [xs, List.length_append, List.length_replicate, Nat.sub_add_cancel (Nat.le_of_lt lt)]
  · simpa only [xs, List.sum_append_nat, List.sum_replicate_nat] using total
  · intro x hx
    rcases support x hx with rfl | rfl
    · exact ⟨(bounds a ha).1, (bounds a ha).2, Fin.ext ca⟩
    · exact ⟨(bounds b hb).1, (bounds b hb).2, Fin.ext cb⟩

/-- Every avoiding colouring satisfies every checked input. No
injectivity or ordering of the evaluated sites is needed. -/
theorem pullback_model {g : Template} {X : Nat} {f : Nat → Fin 3}
    (avoid : ¬ HasTwo (g.m + g.s * X) f) : Model g (pullback g X f) := by
  intro e ok
  cases e with
  | one i =>
    let c := f ((g.site i).eval X)
    refine ⟨P i c.val, ?_, (pos_lit ok c.isLt X f).mpr rfl⟩
    have colors : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 := by omega
    rcases colors with h | h | h <;> simp [Input.lits, h]
  | two a b r t c =>
    simp only [Input.valid, Bool.and_eq_true] at ok
    obtain ⟨⟨⟨⟨ha, hb⟩, ht⟩, _⟩, sum⟩ := ok
    have hc := (sumOK_eval sum X).1
    apply Classical.byContradiction
    intro no
    have mono : ∀ i, g.listed i = true → N i c ∈ (Input.two a b r t c).lits →
        (f ((g.site i).eval X)).val = c := by
      intro i hi mem
      exact Classical.byContradiction fun bad => no ⟨_, mem, (neg_lit hi hc X f).mpr bad⟩
    apply avoid
    exact solution_of_sum ha hb ht sum (mono a ha (by simp [Input.lits]))
      (mono b hb (by simp [Input.lits])) (mono t ht (by simp [Input.lits]))

/-- One finite refutation works for every natural X. -/
theorem upper_of_unsat {g : Template} (refute : Unsat g) (X : Nat) (f : Nat → Fin 3) :
    HasTwo (g.m + g.s * X) f :=
  Classical.byContradiction fun avoid => refute (pullback g X f) (pullback_model avoid)

/-- The three premises concern 101, 118 and 722 sites respectively.
The third refutation is independent of X, including at X = 0. -/
theorem upper_of_three (five : Unsat (fixed 5)) (six : Unsat (fixed 6))
    (tail : Unsat affine) (M : Nat) (hM : 5 ≤ M) (f : Nat → Fin 3) : HasTwo M f := by
  by_cases h5 : M = 5
  · subst M
    exact upper_of_unsat five 0 f
  by_cases h6 : M = 6
  · subst M
    exact upper_of_unsat six 0 f
  have eq : affine.m + affine.s * (M - 7) = M := by simp [affine]; omega
  exact eq ▸ upper_of_unsat tail (M - 7) f

/-- The same implication on the actual finite domain. Index i means
the positive integer i+1. Mapping the entire list keeps both blocks. -/
theorem finite_upper_of_three (five : Unsat (fixed 5)) (six : Unsat (fixed 6))
    (tail : Unsat affine) (M : Nat) (hM : 5 ≤ M) (f : Fin (board M) → Fin 3) :
    ∃ (c : Fin 3) (t a b : Fin (board M)) (r : Nat) (xs : List (Fin (board M))),
      f t = c ∧ 0 < r ∧ r < arity M c.val ∧
      xs = List.replicate (arity M c.val - r) a ++ List.replicate r b ∧
      xs.length = arity M c.val ∧ (xs.map (fun i => i.val + 1)).sum = t.val + 1 ∧
      ∀ x ∈ xs, f x = c ∧ (x = a ∨ x = b) := by
  let idx : Nat → Fin (board M) := fun n =>
    ⟨(n - 1) % board M, Nat.mod_lt _ (by unfold board; omega)⟩
  have val (n : Nat) (pos : 0 < n) (le : n ≤ board M) : (idx n).val + 1 = n := by
    dsimp only [idx]
    rw [Nat.mod_eq_of_lt (show n - 1 < board M by omega)]
    omega
  obtain ⟨c, t, xs, ht, le, ct, len, total, mono, a, b, r, pos, lt, blocks, supp⟩ :=
    upper_of_three five six tail M hM (fun n => f (idx n))
  refine ⟨c, idx t, idx a, idx b, r, xs.map idx, ct, pos, lt, ?_, ?_, ?_, ?_⟩
  · rw [blocks, List.map_append, List.map_replicate, List.map_replicate]
  · rw [List.length_map, len]
  · have back : (xs.map idx).map (fun i => i.val + 1) = xs := by
      rw [List.map_map]
      refine (List.map_congr_left (g := id) ?_).trans (List.map_id xs)
      exact fun x hx => val x (mono x hx).1 (mono x hx).2.1
    rw [back, total, val t ht le]
  · intro i hi
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
    exact ⟨(mono x hx).2.2, (supp x hx).imp (congrArg idx) (congrArg idx)⟩

/-! ### Input controls -/

-- Equal sites have two literal occurrences after deduplication, while r
-- still has to be strictly between zero and the initial arity.
example :
    (Input.two 0 0 1 2 0).valid (fixed 5) = true ∧
    (Input.two 0 0 4 4 1).valid (fixed 6) = true ∧
    (Input.two 0 0 6 56 2).valid affine = true ∧
    (Input.two 0 0 6 56 2).lits = [N 0 2, N 56 2] ∧
    (Input.two 0 0 0 56 2).valid affine = false ∧
    (Input.two 0 0 7 56 2).valid affine = false := by decide +kernel

-- At X=0, sites 0 and 50 both represent 1. The green target is 7+2X,
-- not 7+X, even though the two targets also agree at the boundary.
example :
    affine.site 0 ≠ affine.site 50 ∧
    (affine.site 0).eval 0 = (affine.site 50).eval 0 ∧
    (Input.two 0 50 1 83 2).valid affine = true ∧
    (Input.two 0 50 1 83 2).lits = [N 0 2, N 50 2, N 83 2] ∧
    (Input.two 0 50 1 56 2).valid affine = false ∧
    (Input.two 0 50 1 84 2).valid affine = false := by decide +kernel

example (f : Nat → Fin 3) :
    atom (pullback affine 0 f) 2 ↔ atom (pullback affine 0 f) 152 :=
  pullback_collision (g := affine) (i := 0) (j := 50) (c := 2) (X := 0)
    (by decide) (by decide) (by decide) (by decide) f

-- The endpoint 17M+16 is legal. Slope 18 leaves the board at X=1.
-- A moving first green site would introduce a quadratic term.
example :
    (Input.two 16 32 1 100 2).valid (fixed 5) = true ∧
    (Input.two 16 32 1 117 2).valid (fixed 6) = true ∧
    (Input.two 16 32 1 721 2).valid affine = true ∧
    (Input.one 722).valid affine = false ∧
    (Input.one 0).valid ⟨7, 1, 1, fun _ => ⟨135, 18⟩⟩ = false ∧
    sumOK 7 1 2 1 ⟨1, 1⟩ ⟨1, 0⟩ ⟨7, 7⟩ = false := by decide +kernel

end AutoMath.Schur46U.TwoSites
