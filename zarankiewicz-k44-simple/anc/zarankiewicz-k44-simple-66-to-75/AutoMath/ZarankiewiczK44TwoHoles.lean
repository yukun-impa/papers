import Init

/-!
# Width 68, two prescribed empty quartets

A variable `x t` is true when the triple with eight-point mask `t` is
omitted. Only the 56 masks in `triples` occur in the constraints. The
pair bounds are hypotheses. There is no permutation reduction here.
-/

namespace AutoMath.ZarankiewiczK44Eight.TwoHoles

def layer (k : Nat) : List Nat :=
  (List.range 256).filter fun v => (List.range 8).countP v.testBit == k

def triples := layer 3
def faces (u : Nat) := triples.filter fun t => t &&& u == t
def cofaces (p : Nat) := triples.filter fun t => t &&& p == p

/-- Exactly n omissions, with holes 15 and q and the pair bounds of
the two-hole branch. Values of x outside the triple layer are immaterial. -/
def Fits (q n : Nat) (x : Nat → Bool) : Prop :=
  (∀ t ∈ faces 15, x t = true) ∧
  (∀ t ∈ faces q, x t = true) ∧
  (∀ u ∈ layer 4, u ≠ 15 → u ≠ q →
    1 ≤ (faces u).countP x ∧ (faces u).countP x ≤ 3) ∧
  (∀ p ∈ layer 2, 2 ≤ (cofaces p).countP x ∧ (cofaces p).countP x ≤ 3) ∧
  triples.countP x = n

theorem dimensions :
    (layer 2).length = 28 ∧ triples.length = 56 ∧ triples.Nodup ∧ (layer 4).length = 70 ∧
    (layer 2).all (fun p => (cofaces p).length == 6) = true ∧
    (layer 4).all (fun u => (faces u).length == 4) = true ∧
    [15, 240, 113, 51, 23].all (layer 4).contains = true := by decide +kernel

/-! ## Bounds named by the generating pair or quartet

The zero key denotes the whole layer. A bad key gives an empty row
whose bounds cannot be violated. -/

private structure Row where
  vars : List Nat
  lo : Nat
  hi : Nat

private def row (q v : Nat) : Row :=
  if v = 0 then ⟨triples, 22, 22⟩
  else if v ∈ layer 2 then ⟨cofaces v, 2, 3⟩
  else if v ∈ layer 4 ∧ v ≠ 15 ∧ v ≠ q then ⟨faces v, 1, 3⟩
  else ⟨[], 0, 0⟩

private theorem row_bounds {q : Nat} {x : Nat → Bool} (h : Fits q 22 x) (v : Nat) :
    (row q v).lo ≤ (row q v).vars.countP x ∧ (row q v).vars.countP x ≤ (row q v).hi := by
  obtain ⟨_, _, quads, pairs, total⟩ := h
  unfold row
  split
  · exact ⟨Nat.le_of_eq total.symm, Nat.le_of_eq total⟩
  split
  · next hp => exact pairs v hp
  split
  · next hu => exact quads v hu.1 hu.2.1 hu.2.2
  · exact ⟨Nat.le_refl 0, Nat.le_refl 0⟩

-- A lower bound L on omissions permits at most |row|−L retained triples.
private def cap (r : Row) (b : Bool) := if b then r.hi else r.vars.length - r.lo

private theorem capacity {q : Nat} {x : Nat → Bool} (h : Fits q 22 x) (v : Nat) (b : Bool) :
    ((row q v).vars.filter fun i => x i == b).length ≤ cap (row q v) b := by
  obtain ⟨lo, hi⟩ := row_bounds h v
  have eq := List.length_eq_countP_add_countP x (l := (row q v).vars)
  cases b <;> simp [cap, ← List.countP_eq_length_filter] at * <;> omega

/-! ## Counting forced bits

Inside the replay, bit t of a natural number stands for variable t.
Thus the mask of a row is computed directly from its list of triples.
For soundness we only need that each successful counting step removes
*at least* one bit and introduces none. -/

private def mask : List Nat → Nat
  | [] => 0
  | t :: ts => 2^t ||| mask ts

private theorem bit_mask {i : Nat} {ts : List Nat} :
    (mask ts).testBit i = true ↔ i ∈ ts := by
  induction ts with
  | nil => simp [mask]
  | cons t ts ih => rw [mask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq, ih, List.mem_cons, eq_comm (a := t)]

private def enough : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, m => m != 0 && enough k (m &&& (m - 1))

private theorem enough_le {k m : Nat} {ts : List Nat}
    (hm : ∀ i, m.testBit i = true → i ∈ ts) (he : enough k m = true) :
    k ≤ ts.length := by
  induction k generalizing m ts with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    simp only [enough, Bool.and_eq_true, bne_iff_ne] at he
    have lt : m &&& (m - 1) < m := Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
    obtain ⟨j, hj⟩ := Nat.exists_testBit_ne_of_ne (Nat.ne_of_lt lt)
    rw [Nat.testBit_and] at hj
    have bit : m.testBit j = true := by
      cases h : m.testBit j <;> simp_all
    have hl : (ts.filter (m &&& (m - 1)).testBit).length < ts.length := by
      apply List.length_filter_lt_length_iff_exists.mpr
      exact ⟨j, hm j bit, by rw [Nat.testBit_and]; exact fun h => hj (h.trans bit.symm)⟩
    apply Nat.lt_of_le_of_lt _ hl
    apply ih _ he.2
    intro i h
    refine List.mem_filter.mpr ⟨hm i ?_, h⟩
    rw [Nat.testBit_and, Bool.and_eq_true] at h
    exact h.1

private def Fixed (x : Nat → Bool) (b : Bool) (m : Nat) : Prop :=
  ∀ i, m.testBit i = true → x i = b

private theorem unite {x : Nat → Bool} {b : Bool} {m n : Nat}
    (hm : Fixed x b m) (hn : Fixed x b n) : Fixed x b (m ||| n) := by
  intro i hi
  rw [Nat.testBit_or, Bool.or_eq_true] at hi
  exact hi.elim (hm i) (hn i)

private theorem hits {x : Nat → Bool} {b : Bool} {m : Nat} {r : Row}
    (hm : Fixed x b m) {k : Nat} (he : enough k (mask r.vars &&& m) = true) :
    k ≤ ((r.vars.filter fun i => x i == b).filter m.testBit).length := by
  apply enough_le _ he
  intro i hi
  rw [Nat.testBit_and, Bool.and_eq_true, bit_mask] at hi
  exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hi.1, beq_iff_eq.mpr (hm _ hi.2)⟩, hi.2⟩

private theorem conflict {q v m : Nat} {x : Nat → Bool} {b : Bool}
    (h : Fits q 22 x) (hm : Fixed x b m)
    (he : enough (cap (row q v) b + 1) (mask (row q v).vars &&& m) = true) : False := by
  have bound := Nat.le_trans (hits hm he) (List.length_filter_le ..)
  exact Nat.not_succ_le_self _ (Nat.le_trans bound (capacity h v b))

private def rest (r : Row) (m : Nat) := mask r.vars ^^^ (mask r.vars &&& m)

/-- Once b reaches capacity, every other entry in the row is forced to !b. -/
private theorem propagate {q v m : Nat} {x : Nat → Bool} {b : Bool}
    (h : Fits q 22 x) (hm : Fixed x b m)
    (he : enough (cap (row q v) b) (mask (row q v).vars &&& m) = true) :
    Fixed x (!b) (rest (row q v) m) := by
  intro i hi
  have inside : i ∈ (row q v).vars ∧ m.testBit i = false := by
    rw [rest, Nat.testBit_xor, Nat.testBit_and] at hi
    simpa [bit_mask] using hi
  have ne : x i ≠ b := by
    intro eq
    have lt : (((row q v).vars.filter fun j => x j == b).filter m.testBit).length <
        ((row q v).vars.filter fun j => x j == b).length := by
      apply List.length_filter_lt_length_iff_exists.mpr
      exact ⟨i, List.mem_filter.mpr ⟨inside.1, beq_iff_eq.mpr eq⟩, by simp [inside.2]⟩
    exact Nat.not_lt_of_ge (capacity h v b) (Nat.lt_of_le_of_lt (hits hm he) lt)
  revert ne
  cases b <;> cases x i <;> decide

/-! ## Certificate and replay

Each step names the side (true for upper, false for lower) and key of
one row. The generator supplies neither row contents nor counts. A
split names a triple mask, with the true subtree first. -/

inductive Tree where
  | close (b : Bool) (v : Nat)
  | force (b : Bool) (v : Nat) (next : Tree)
  | fork (t : Nat) (yes no : Tree)

def replay (q : Nat) : Tree → Nat → Nat → Bool
  | .close b v, y, n =>
    enough (cap (row q v) b + 1) (mask (row q v).vars &&& (if b then y else n))
  | .force b v next, y, n =>
    let r := row q v
    let m := if b then y else n
    enough (cap r b) (mask r.vars &&& m) &&
      if b then replay q next y (n ||| rest r y)
      else replay q next (y ||| rest r n) n
  | .fork t yes no, y, n =>
    replay q yes (y ||| 2^t) n && replay q no y (n ||| 2^t)

private theorem single {x : Nat → Bool} {t : Nat} {b : Bool}
    (ht : x t = b) : Fixed x b (2^t) := by
  intro i hi
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at hi
  exact hi ▸ ht

private theorem sound {q : Nat} {x : Nat → Bool} (h : Fits q 22 x)
    (tree : Tree) {y n : Nat} (hy : Fixed x true y) (hn : Fixed x false n)
    (hr : replay q tree y n = true) : False := by
  induction tree generalizing y n with
  | close b v =>
    rw [replay] at hr
    cases b
    · exact conflict h hn hr
    · exact conflict h hy hr
  | force b v next ih =>
    rw [replay, Bool.and_eq_true] at hr
    cases b
    · exact ih (unite hy (propagate h hn hr.1)) hn hr.2
    · exact ih hy (unite hn (propagate h hy hr.1)) hr.2
  | fork t yes no ihy ihn =>
    rw [replay, Bool.and_eq_true] at hr
    cases ht : x t
    · exact ihn hy (unite hn (single ht)) hr.2
    · exact ihy (unite hy (single ht)) hn hr.1

def check (q : Nat) (tree : Tree) : Bool :=
  replay q tree (mask (faces 15) ||| mask (faces q)) 0

/-- Every accepted tree rules out all assignments meeting the input bounds. -/
theorem exclude {q : Nat} {tree : Tree} (hc : check q tree = true) :
    ¬ ∃ x, Fits q 22 x := by
  rintro ⟨x, h⟩
  refine sound h tree (unite ?_ ?_) ?_ hc
  · exact fun i hi => h.1 i (bit_mask.mp hi)
  · exact fun i hi => h.2.1 i (bit_mask.mp hi)
  · intro i hi
    simp at hi

/-- The journal's control uses consecutive bits in increasing triple
order. It satisfies every local condition with two more omissions. -/
theorem relaxed_control :
    Fits 113 24 (fun t => (16125492638353743 : Nat).testBit (triples.idxOf t)) := by
  unfold Fits
  decide +kernel

-- At q = 51, pair 3 already has four omitted cofaces. Reject a reversed
-- bound, a hole used as an ordinary row, premature propagation from
-- either total bound and a fork with just one valid child.
example :
    check 51 (.close false 3) = false ∧
    check 51 (.close true 15) = false ∧
    check 51 (.force true 0 (.close true 3)) = false ∧
    check 51 (.force false 0 (.close true 3)) = false ∧
    check 51 (.fork 21 (.close true 3) (.close true 0)) = false := by
  decide +kernel

-- Regenerate with research/search/zarankiewicz-k44/search/two_holes.py --write.
set_option Elab.async false
set_option maxHeartbeats 4000000

-- BEGIN generated trees

private def tree240_0 : Tree :=
  .force true 3 (.fork 97 (.force true 96 (.fork 38 (.force true 6 (.fork 42 (.force true 10
    (.force false 66 (.force true 80 (.force true 192 (.force true 46 (.force false 108 (.force
    true 210 (.force true 12 (.force false 68 (.force false 72 (.force false 130 (.force true
    160 (.close true 77))))))))))))) (.force false 106 (.force true 10 (.fork 50 (.force true 48
    (.fork 21 (.force true 5 (.fork 25 (.force true 9 (.force true 17 (.force false 33 (.force
    false 40 (.force false 65 (.close true 160)))))) (.force false 57 (.force true 9 (.fork 28
    (.force true 12 (.force false 36 (.force false 40 (.force false 68 (.force true 80 (.close
    true 160)))))) (.force false 24 (.force true 80 (.force true 144 (.force false 60 (.close
    false 86)))))))))) (.force false 53 (.force true 5 (.fork 25 (.force true 9 (.force false 40
    (.force true 160 (.close false 163)))) (.force false 57 (.force true 9 (.force true 33
    (.force false 129 (.force true 144 (.force true 192 (.force true 45 (.force false 60 (.force
    false 108 (.close false 150))))))))))))))) (.force false 34 (.force true 160 (.force false
    58 (.force true 48 (.fork 21 (.force true 5 (.force false 33 (.force false 36 (.close false
    165)))) (.force false 53 (.force true 5 (.fork 41 (.force true 9 (.force false 129 (.force
    true 144 (.force true 192 (.force true 45 (.force false 108 (.close false 150))))))) (.force
    false 40 (.force false 169 (.force true 9 (.force true 12 (.force false 20 (.force false 68
    (.force true 80 (.force true 144 (.force true 192 (.close false 89)))))))))))))))))))))))
    (.force false 102 (.force true 6 (.fork 50 (.force true 48 (.fork 21 (.force true 5 (.force
    false 36 (.force true 160 (.close false 163)))) (.force false 53 (.force true 5 (.fork 25
    (.force true 9 (.force true 27 (.fork 28 (.force true 12 (.force false 36 (.force false 40
    (.close true 160)))) (.force false 20 (.force true 80 (.force true 144 (.force false 60
    (.force false 90 (.force false 154 (.force true 212 (.close true 10))))))))))) (.force false
    57 (.force true 9 (.force true 33 (.force false 129 (.force true 144 (.force true 192
    (.force true 45 (.force false 60 (.force false 108 (.close false 150))))))))))))))) (.force
    false 34 (.force true 160 (.force false 54 (.force true 10 (.force true 48 (.fork 25 (.force
    true 9 (.force false 33 (.force false 40 (.close false 169)))) (.force false 57 (.force true
    9 (.fork 37 (.force true 5 (.force false 129 (.force true 144 (.force true 192 (.force true
    45 (.force false 108 (.close false 150))))))) (.force false 36 (.force false 165 (.force
    true 5 (.force true 12 (.force false 24 (.force false 72 (.force true 80 (.force true 144
    (.force true 192 (.close false 85)))))))))))))))))))))))) (.force false 99 (.force true 96
    (.fork 37 (.force true 5 (.fork 41 (.force true 9 (.force false 65 (.force true 80 (.force
    true 192 (.force true 45 (.force false 108 (.force true 209 (.force true 12 (.force false 68
    (.force false 72 (.force false 129 (.force true 160 (.close true 78))))))))))))) (.force
    false 105 (.force true 9 (.fork 49 (.force true 48 (.fork 22 (.force true 6 (.fork 26
    (.force true 10 (.force true 18 (.force false 34 (.force false 40 (.force false 66 (.close
    true 160)))))) (.force false 58 (.force true 10 (.fork 28 (.force true 12 (.force false 36
    (.force false 40 (.force false 68 (.force true 80 (.close true 160)))))) (.force false 24
    (.force true 80 (.force true 144 (.force false 60 (.close false 85)))))))))) (.force false
    54 (.force true 6 (.fork 26 (.force true 10 (.force false 40 (.force true 160 (.close false
    163)))) (.force false 58 (.force true 10 (.force true 34 (.force false 130 (.force true 144
    (.force true 192 (.force true 46 (.force false 60 (.force false 108 (.close false
    149))))))))))))))) (.force false 33 (.force true 160 (.force false 57 (.force true 48 (.fork
    22 (.force true 6 (.force false 34 (.force false 36 (.close false 166)))) (.force false 54
    (.force true 6 (.fork 42 (.force true 10 (.force false 130 (.force true 144 (.force true 192
    (.force true 46 (.force false 108 (.close false 149))))))) (.force false 40 (.force false
    170 (.force true 10 (.force true 12 (.force false 20 (.force false 68 (.force true 80
    (.force true 144 (.force true 192 (.close false 90))))))))))))))))))))))) (.force false 101
    (.force true 5 (.fork 49 (.force true 48 (.fork 22 (.force true 6 (.force false 36 (.force
    true 160 (.close false 163)))) (.force false 54 (.force true 6 (.fork 26 (.force true 10
    (.force true 27 (.fork 28 (.force true 12 (.force false 36 (.force false 40 (.close true
    160)))) (.force false 20 (.force true 80 (.force true 144 (.force false 60 (.force false 89
    (.force false 153 (.force true 212 (.close true 9))))))))))) (.force false 58 (.force true
    10 (.force true 34 (.force false 130 (.force true 144 (.force true 192 (.force true 46
    (.force false 60 (.force false 108 (.close false 149))))))))))))))) (.force false 33 (.force
    true 160 (.force false 53 (.force true 9 (.force true 48 (.fork 26 (.force true 10 (.force
    false 34 (.force false 40 (.close false 170)))) (.force false 58 (.force true 10 (.fork 38
    (.force true 6 (.force false 130 (.force true 144 (.force true 192 (.force true 46 (.force
    false 108 (.close false 149))))))) (.force false 36 (.force false 166 (.force true 6 (.force
    true 12 (.force false 24 (.force false 72 (.force true 80 (.force true 144 (.force true 192
    (.close false 86))))))))))))))))))))))))))

private def tree240_1 : Tree :=
  .force true 3 (.fork 81 (.force true 80 (.fork 22 (.force true 6 (.fork 26 (.force true 10
    (.force false 66 (.force true 96 (.force true 192 (.force true 30 (.force false 92 (.force
    true 226 (.force true 12 (.force false 68 (.force false 72 (.force false 130 (.force true
    144 (.close true 77))))))))))))) (.force false 90 (.force true 10 (.fork 50 (.force true 48
    (.fork 21 (.force true 5 (.fork 25 (.force true 9 (.force true 17 (.force false 129 (.force
    true 160 (.force true 192 (.force true 29 (.force false 60 (.force false 92 (.force false
    147 (.close false 166)))))))))) (.force false 24 (.force true 144 (.force false 57 (.close
    false 147)))))) (.force false 53 (.force true 5 (.fork 25 (.force true 9 (.fork 28 (.force
    true 12 (.force false 40 (.force false 68 (.close true 96)))) (.force false 20 (.force false
    24 (.close true 144))))) (.force false 17 (.force false 24 (.close true 144)))))))) (.force
    false 18 (.force true 144 (.force false 58 (.force true 48 (.fork 21 (.force true 5 (.fork
    25 (.force true 9 (.force false 129 (.force true 160 (.force true 192 (.force true 29
    (.force false 92 (.force false 156 (.close false 166)))))))) (.force false 24 (.force false
    153 (.force true 9 (.force true 12 (.force false 36 (.force false 68 (.force true 96 (.force
    true 160 (.force true 192 (.close false 105)))))))))))) (.force false 17 (.force false 20
    (.force false 53 (.force false 149 (.close true 5))))))))))))))) (.force false 86 (.force
    true 6 (.fork 50 (.force true 48 (.fork 21 (.force true 5 (.fork 25 (.force true 9 (.force
    true 17 (.force false 129 (.force true 160 (.force true 192 (.force true 29 (.force false 60
    (.force false 92 (.force false 147 (.close false 166)))))))))) (.force false 57 (.force true
    9 (.force true 43 (.fork 28 (.force true 12 (.force false 36 (.force true 96 (.force true
    160 (.force false 106 (.force false 170 (.force true 228 (.close true 10)))))))) (.force
    false 20 (.force false 24 (.close true 144))))))))) (.force false 20 (.force true 144
    (.force false 53 (.close false 147)))))) (.force false 18 (.force true 144 (.force false 54
    (.force true 10 (.force true 48 (.fork 21 (.force true 5 (.fork 25 (.force true 9 (.force
    false 129 (.force true 160 (.force true 192 (.force true 29 (.force false 92 (.force false
    156 (.close false 166)))))))) (.force false 24 (.force false 57 (.force false 153 (.close
    true 9)))))) (.force false 17 (.force false 20 (.force false 149 (.force true 5 (.force true
    9 (.force true 12 (.force false 40 (.force false 72 (.force true 96 (.force true 160 (.force
    true 192 (.close false 101))))))))))))))))))))))) (.force false 83 (.force true 80 (.fork 21
    (.force true 5 (.fork 25 (.force true 9 (.force false 65 (.force true 96 (.force true 192
    (.force true 29 (.force false 92 (.force true 225 (.force true 12 (.force false 68 (.force
    false 72 (.force false 129 (.force true 144 (.close true 78))))))))))))) (.force false 89
    (.force true 9 (.fork 49 (.force true 48 (.fork 22 (.force true 6 (.fork 26 (.force true 10
    (.force true 18 (.force false 130 (.force true 160 (.force true 192 (.force true 30 (.force
    false 60 (.force false 92 (.force false 147 (.close false 165)))))))))) (.force false 24
    (.force true 144 (.force false 58 (.close false 147)))))) (.force false 54 (.force true 6
    (.fork 26 (.force true 10 (.fork 28 (.force true 12 (.force false 40 (.force false 68
    (.close true 96)))) (.force false 20 (.force false 24 (.close true 144))))) (.force false 18
    (.force false 24 (.close true 144)))))))) (.force false 17 (.force true 144 (.force false 57
    (.force true 48 (.fork 22 (.force true 6 (.fork 26 (.force true 10 (.force false 130 (.force
    true 160 (.force true 192 (.force true 30 (.force false 92 (.force false 156 (.close false
    165)))))))) (.force false 24 (.force false 154 (.force true 10 (.force true 12 (.force false
    36 (.force false 68 (.force true 96 (.force true 160 (.force true 192 (.close false
    106)))))))))))) (.force false 18 (.force false 20 (.force false 54 (.force false 150 (.close
    true 6))))))))))))))) (.force false 85 (.force true 5 (.fork 49 (.force true 48 (.fork 22
    (.force true 6 (.fork 26 (.force true 10 (.force true 18 (.force false 130 (.force true 160
    (.force true 192 (.force true 30 (.force false 60 (.force false 92 (.force false 147 (.close
    false 165)))))))))) (.force false 58 (.force true 10 (.force true 43 (.fork 28 (.force true
    12 (.force false 36 (.force true 96 (.force true 160 (.force false 105 (.force false 169
    (.force true 228 (.close true 9)))))))) (.force false 20 (.force false 24 (.close true
    144))))))))) (.force false 20 (.force true 144 (.force false 54 (.close false 147))))))
    (.force false 17 (.force true 144 (.force false 53 (.force true 9 (.force true 48 (.fork 22
    (.force true 6 (.fork 26 (.force true 10 (.force false 130 (.force true 160 (.force true 192
    (.force true 30 (.force false 92 (.force false 156 (.close false 165)))))))) (.force false
    24 (.force false 58 (.force false 154 (.close true 10)))))) (.force false 18 (.force false
    20 (.force false 150 (.force true 6 (.force true 10 (.force true 12 (.force false 40 (.force
    false 72 (.force true 96 (.force true 160 (.force true 192 (.close false
    102)))))))))))))))))))))))))

private def tree240_2 : Tree :=
  .fork 49 (.force true 48 (.fork 22 (.force true 6 (.fork 26 (.force true 10 (.force false 34
    (.force true 96 (.force true 160 (.force true 30 (.force false 60 (.force true 226 (.force
    true 12 (.force false 36 (.force false 40 (.close true 45))))))))))) (.force false 58
    (.force true 10 (.fork 28 (.force true 12 (.fork 82 (.force true 80 (.fork 21 (.force true 5
    (.force true 20 (.force false 36 (.force false 68 (.force true 96 (.force true 160 (.force
    true 192 (.force true 29 (.force false 89 (.force false 99 (.force false 163 (.close false
    202)))))))))))) (.force false 85 (.force true 5 (.force false 36 (.force true 96 (.force
    true 160 (.force false 99 (.force false 163 (.force true 228 (.close true 3)))))))))))
    (.force false 18 (.force true 144 (.force false 90 (.force true 80 (.force false 83 (.force
    true 3 (.fork 21 (.force true 5 (.force false 36 (.force false 68 (.force true 96 (.force
    true 160 (.force true 192 (.force true 29 (.force false 153 (.close false 163)))))))))
    (.force false 17 (.force false 85 (.force false 149 (.close true 5))))))))))))) (.force
    false 60 (.force true 12 (.fork 82 (.force true 80 (.close false 92)) (.force false 18
    (.force true 144 (.force false 90 (.close false 156)))))))))))) (.force false 54 (.force
    true 6 (.fork 26 (.force true 10 (.fork 28 (.force true 12 (.fork 82 (.force true 80 (.fork
    21 (.force true 5 (.force false 68 (.force true 96 (.force true 192 (.force true 29 (.force
    false 89 (.force false 99 (.close false 106)))))))) (.force false 20 (.force true 144
    (.force false 85 (.force false 147 (.force true 3 (.force true 5 (.force false 17 (.force
    true 9 (.force false 40 (.force false 72 (.force true 96 (.force true 160 (.force true 192
    (.close false 99)))))))))))))))) (.force false 18 (.force true 144 (.force false 86 (.force
    true 80 (.force false 83 (.force true 3 (.fork 21 (.force true 5 (.force false 132 (.force
    true 160 (.force true 192 (.force true 29 (.force false 89 (.force false 153 (.close false
    163)))))))) (.force false 17 (.force false 149 (.force true 5 (.force true 9 (.force false
    40 (.force false 72 (.force true 96 (.force true 160 (.force true 192 (.close false
    101))))))))))))))))))) (.force false 60 (.force true 12 (.fork 82 (.force true 80 (.close
    false 92)) (.force false 18 (.force true 144 (.force false 86 (.close false 156)))))))))
    (.force false 18 (.force true 80 (.force true 144 (.force false 58 (.force true 210 (.force
    true 10 (.force false 20 (.force false 24 (.close true 29)))))))))))))) (.force false 51
    (.force true 48 (.fork 21 (.force true 5 (.fork 25 (.force true 9 (.force false 33 (.force
    true 96 (.force true 160 (.force true 29 (.force false 60 (.force true 225 (.force true 12
    (.force false 36 (.force false 40 (.close true 46))))))))))) (.force false 57 (.force true 9
    (.fork 28 (.force true 12 (.fork 81 (.force true 80 (.fork 22 (.force true 6 (.force true 20
    (.force false 36 (.force false 68 (.force true 96 (.force true 160 (.force true 192 (.force
    true 30 (.force false 90 (.force false 99 (.force false 163 (.close false 201))))))))))))
    (.force false 86 (.force true 6 (.force false 36 (.force true 96 (.force true 160 (.force
    false 99 (.force false 163 (.force true 228 (.close true 3))))))))))) (.force false 17
    (.force true 144 (.force false 89 (.force true 80 (.force false 83 (.force true 3 (.fork 22
    (.force true 6 (.force false 36 (.force false 68 (.force true 96 (.force true 160 (.force
    true 192 (.force true 30 (.force false 154 (.close false 163))))))))) (.force false 18
    (.force false 86 (.force false 150 (.close true 6))))))))))))) (.force false 60 (.force true
    12 (.fork 81 (.force true 80 (.close false 92)) (.force false 17 (.force true 144 (.force
    false 89 (.close false 156)))))))))))) (.force false 53 (.force true 5 (.fork 25 (.force
    true 9 (.fork 28 (.force true 12 (.fork 81 (.force true 80 (.fork 22 (.force true 6 (.force
    false 68 (.force true 96 (.force true 192 (.force true 30 (.force false 90 (.force false 99
    (.close false 105)))))))) (.force false 20 (.force true 144 (.force false 86 (.force false
    147 (.force true 3 (.force true 6 (.force false 18 (.force true 10 (.force false 40 (.force
    false 72 (.force true 96 (.force true 160 (.force true 192 (.close false 99))))))))))))))))
    (.force false 17 (.force true 144 (.force false 85 (.force true 80 (.force false 83 (.force
    true 3 (.fork 22 (.force true 6 (.force false 132 (.force true 160 (.force true 192 (.force
    true 30 (.force false 90 (.force false 154 (.close false 163)))))))) (.force false 18
    (.force false 150 (.force true 6 (.force true 10 (.force false 40 (.force false 72 (.force
    true 96 (.force true 160 (.force true 192 (.close false 102))))))))))))))))))) (.force false
    60 (.force true 12 (.fork 81 (.force true 80 (.close false 92)) (.force false 17 (.force
    true 144 (.force false 85 (.close false 156))))))))) (.force false 17 (.force true 80
    (.force true 144 (.force false 57 (.force true 209 (.force true 9 (.force false 20 (.force
    false 24 (.close true 30)))))))))))))))

private def tree240 : Tree :=
  (.fork 19 tree240_0 (.fork 35 tree240_1 tree240_2))

private def tree113_0 : Tree :=
  .force false 24 (.fork 35 (.force true 3 (.force true 33 (.force false 36 (.fork 137 (.force
    true 9 (.force false 72 (.force true 136 (.force false 160 (.fork 193 (.force true 65
    (.force false 68 (.force true 192 (.close true 0)))) (.force false 195 (.force true 0
    (.close false 68)))))))) (.force false 169 (.fork 162 (.fork 193 (.force true 65 (.force
    false 68 (.force false 72 (.force true 192 (.close true 0))))) (.force false 129 (.force
    true 144 (.force false 195 (.close true 0))))) (.force false 130 (.fork 69 (.force true 5
    (.force true 65 (.force false 72 (.close false 129)))) (.force false 68 (.fork 73 (.force
    true 65 (.force false 129 (.force true 132 (.close true 0)))) (.force false 72 (.force true
    192 (.force true 0 (.close false 129)))))))))))))) (.force false 34 (.fork 37 (.force true 5
    (.force true 33 (.force false 68 (.fork 145 (.force true 144 (.force false 180 (.fork 137
    (.force true 9 (.force false 72 (.force true 136 (.close true 0)))) (.force false 169
    (.force true 0 (.close false 72)))))) (.force false 149 (.fork 137 (.force true 9 (.force
    false 72 (.force true 136 (.force false 160 (.close true 0))))) (.force false 129 (.force
    true 130 (.force false 169 (.close true 0)))))))))) (.force false 36 (.fork 69 (.force true
    5 (.force true 65 (.force false 72 (.fork 145 (.force true 144 (.force false 132 (.force
    true 0 (.close false 129)))) (.force false 149 (.fork 131 (.force true 130 (.force false 192
    (.close true 0))) (.force false 129 (.force true 136 (.force false 195 (.close true
    0)))))))))) (.force false 68 (.fork 73 (.force true 9 (.force true 65 (.fork 161 (.force
    true 160 (.force false 232 (.force true 0 (.close false 129)))) (.force false 169 (.fork 131
    (.force true 130 (.force false 192 (.close true 0))) (.force false 129 (.force true 132
    (.force false 195 (.close true 0))))))))) (.force false 72 (.fork 21 (.force true 5 (.force
    true 17 (.force true 20 (.fork 41 (.force true 9 (.force true 33 (.force true 40 (.force
    false 129 (.force true 130 (.close true 0)))))) (.fork 137 (.force true 136 (.force true 0
    (.close false 129))) (.fork 161 (.force true 160 (.force true 0 (.close false 129))) (.force
    false 129 (.force true 130 (.force false 169 (.close true 0)))))))))) (.fork 133 (.force
    true 132 (.fork 41 (.force true 9 (.force true 33 (.force true 40 (.force true 0 (.close
    false 129))))) (.fork 137 (.force true 136 (.force true 0 (.close false 195))) (.fork 161
    (.force true 160 (.force true 0 (.close false 195))) (.force false 169 (.force true 0
    (.close false 129))))))) (.fork 145 (.force true 144 (.fork 41 (.force true 9 (.force true
    33 (.force true 40 (.force true 0 (.close false 129))))) (.fork 137 (.force true 136 (.force
    true 0 (.close false 195))) (.fork 161 (.force true 160 (.force true 0 (.close false 195)))
    (.force false 169 (.force true 0 (.close false 129))))))) (.force false 149 (.fork 41
    (.force true 9 (.force true 33 (.force true 40 (.force false 129 (.force true 130 (.close
    true 0)))))) (.fork 137 (.force true 136 (.force true 0 (.close false 129))) (.fork 161
    (.force true 160 (.force true 0 (.close false 129))) (.force false 129 (.force true 130
    (.force false 169 (.close true 0)))))))))))))))))))

private def tree113_1 : Tree :=
  .force true 80 (.fork 26 (.force true 10 (.force false 72 (.force true 9 (.force true 65
    (.force false 66 (.force false 68 (.fork 56 (.force true 48 (.fork 145 (.force true 17
    (.fork 148 (.fork 35 (.force true 3 (.force true 33 (.force false 36 (.force false 129
    (.close true 132))))) (.force false 34 (.fork 37 (.force true 5 (.force true 33 (.force
    false 129 (.force true 130 (.force false 169 (.close true 0)))))) (.force false 36 (.force
    true 132 (.force true 0 (.close false 129))))))) (.force false 156 (.force false 180 (.fork
    35 (.force true 3 (.force true 33 (.force false 129 (.force false 169 (.close true 0)))))
    (.force false 34 (.force true 0 (.close false 129)))))))) (.force false 153 (.fork 146
    (.force true 18 (.fork 35 (.force true 3 (.force true 33 (.force false 36 (.close false
    129)))) (.force false 34 (.force true 130 (.force false 129 (.close true 0)))))) (.force
    false 144 (.force false 178 (.force true 20 (.fork 19 (.force true 3 (.force false 129
    (.force true 132 (.close true 0)))) (.force false 147 (.force true 0 (.close false
    36))))))))))) (.force false 24 (.force false 40 (.fork 162 (.fork 37 (.force true 5 (.force
    true 33 (.force false 129 (.force true 130 (.close true 0))))) (.fork 52 (.force true 20
    (.force true 48 (.fork 133 (.force true 0 (.close false 129)) (.force false 132 (.force true
    160 (.force false 149 (.close true 0))))))) (.force false 36 (.force true 160 (.fork 131
    (.force true 3 (.force true 130 (.force true 0 (.close false 129)))) (.force false 129
    (.force true 132 (.close true 0)))))))) (.force false 166 (.fork 35 (.force true 3 (.force
    true 33 (.force false 129 (.force false 130 (.force true 132 (.force true 144 (.close true
    0))))))) (.force false 34 (.force true 48 (.force true 18 (.force false 130 (.force true 0
    (.close false 129)))))))))))))))))) (.force false 90 (.force true 10 (.fork 50 (.force true
    48 (.force false 24 (.force true 9 (.force true 17 (.force false 40 (.force false 72 (.fork
    131 (.force true 3 (.fork 133 (.force true 5 (.force false 36 (.force false 68 (.force true
    132 (.force false 144 (.close true 0)))))) (.force false 149 (.fork 37 (.force true 5
    (.force true 33 (.force false 68 (.force false 129 (.force true 192 (.force false 210
    (.close true 0))))))) (.force false 36 (.fork 161 (.force true 160 (.force true 0 (.close
    false 68))) (.force false 129 (.force true 0 (.close false 68))))))))) (.force false 147
    (.fork 133 (.force true 5 (.force false 36 (.force false 68 (.force true 132 (.force true 0
    (.close false 129)))))) (.force false 129 (.force false 149 (.force true 0 (.close false
    36))))))))))))) (.force false 58 (.force true 48 (.fork 19 (.force true 3 (.force true 17
    (.force false 24 (.force false 34 (.fork 133 (.force true 5 (.force false 36 (.force false
    68 (.force true 132 (.force false 144 (.fork 193 (.force true 65 (.force false 72 (.force
    true 192 (.close true 0)))) (.force false 195 (.force true 0 (.close false 72)))))))))
    (.force false 149 (.fork 37 (.force true 5 (.force true 33 (.force false 68 (.force false
    129 (.force true 0 (.close false 72)))))) (.force false 36 (.fork 146 (.fork 193 (.force
    true 65 (.force false 68 (.force false 72 (.force true 192 (.close true 0))))) (.force false
    129 (.force true 160 (.force false 195 (.force false 232 (.close true 0)))))) (.force false
    130 (.fork 69 (.force true 65 (.force false 72 (.force false 129 (.force true 136 (.close
    true 0))))) (.force false 68 (.fork 73 (.force true 9 (.force true 65 (.close false 129)))
    (.force false 72 (.force true 192 (.force true 0 (.close false 129))))))))))))))))) (.force
    false 18 (.fork 25 (.force true 9 (.force true 17 (.force false 72 (.fork 133 (.force true 5
    (.force false 36 (.force false 68 (.force true 132 (.force false 144 (.fork 35 (.force true
    3 (.force true 33 (.force false 129 (.force true 192 (.force false 169 (.close true 0))))))
    (.force false 34 (.force true 0 (.close false 129))))))))) (.force false 149 (.fork 35
    (.force true 3 (.force true 33 (.force false 36 (.close false 129)))) (.force false 34
    (.fork 37 (.force true 5 (.force true 33 (.force false 68 (.force false 129 (.force true 130
    (.force false 169 (.close true 0))))))) (.force false 36 (.fork 152 (.fork 161 (.force true
    160 (.force true 0 (.close false 68))) (.force false 129 (.force true 130 (.force false 169
    (.force false 198 (.close true 0)))))) (.force false 136 (.force true 160 (.force false 129
    (.force true 130 (.force false 198 (.close true 0)))))))))))))))) tree113_0)))))))))

private def tree113_2 : Tree :=
  .force false 20 (.force false 36 (.fork 74 (.force true 10 (.fork 50 (.force true 48 (.fork 25
    (.force true 9 (.force true 17 (.force false 40 (.force false 129 (.force true 160 (.force
    false 201 (.close true 0))))))) (.force false 24 (.fork 41 (.force true 9 (.force true 33
    (.force false 129 (.force true 144 (.force false 201 (.force false 210 (.close true 0)))))))
    (.force false 40 (.fork 131 (.force true 3 (.fork 146 (.force true 144 (.force true 0
    (.close false 129))) (.force false 210 (.force true 0 (.close false 129))))) (.force false
    195 (.fork 146 (.force true 18 (.force true 144 (.force true 0 (.close false 129)))) (.force
    false 130 (.force true 160 (.force true 0 (.close false 129)))))))))))) (.force false 58
    (.force true 48 (.fork 19 (.force true 3 (.force true 17 (.force false 34 (.force false 129
    (.force true 160 (.force false 195 (.force false 232 (.close true 0)))))))) (.force false 18
    (.fork 35 (.force true 3 (.force true 33 (.force false 129 (.force true 144 (.force false
    195 (.close true 0)))))) (.force false 34 (.fork 131 (.force true 130 (.force false 192
    (.force true 0 (.close false 129)))) (.force false 195 (.fork 137 (.force true 9 (.force
    true 0 (.close false 129))) (.force false 129 (.force true 144 (.force true 160 (.force
    false 201 (.close true 0)))))))))))))))) (.force false 66 (.force false 72 (.fork 26 (.force
    true 10 (.fork 162 (.fork 41 (.force true 9 (.force true 33 (.force false 129 (.force true
    130 (.close true 0))))) (.fork 56 (.force true 24 (.force true 48 (.fork 137 (.force true 0
    (.close false 129)) (.force false 136 (.force true 160 (.force false 153 (.close true
    0))))))) (.force false 40 (.force true 160 (.fork 131 (.force true 3 (.force true 130
    (.force true 0 (.close false 129)))) (.force false 129 (.force true 136 (.close true
    0)))))))) (.force false 170 (.fork 35 (.force true 3 (.force true 33 (.force false 129
    (.force false 130 (.force true 136 (.force true 144 (.close true 0))))))) (.force false 34
    (.force true 48 (.force true 18 (.force false 130 (.force true 0 (.close false 129))))))))))
    (.fork 42 (.force true 10 (.fork 146 (.fork 25 (.force true 9 (.force true 17 (.force false
    129 (.force true 130 (.close true 0))))) (.fork 56 (.force true 40 (.force true 48 (.fork
    137 (.force true 0 (.close false 129)) (.force false 136 (.force true 144 (.force false 169
    (.close true 0))))))) (.force false 24 (.force true 144 (.fork 131 (.force true 3 (.force
    true 130 (.force true 0 (.close false 129)))) (.force false 129 (.force true 136 (.close
    true 0)))))))) (.force false 154 (.fork 19 (.force true 3 (.force true 17 (.force false 129
    (.force false 130 (.force true 136 (.force true 160 (.close true 0))))))) (.force false 18
    (.force true 34 (.force true 48 (.force false 130 (.force true 0 (.close false 129))))))))))
    (.fork 50 (.force true 48 (.fork 25 (.force true 9 (.force true 17 (.force false 40 (.force
    false 129 (.force true 160 (.close true 0)))))) (.force false 24 (.fork 41 (.force true 9
    (.force true 33 (.force false 129 (.force true 144 (.close true 0))))) (.force false 40
    (.force true 136 (.fork 131 (.force true 3 (.force true 0 (.close false 129))) (.force false
    129 (.force true 144 (.force true 160 (.close true 0))))))))))) (.force false 58 (.force
    true 48 (.fork 19 (.force true 3 (.force true 17 (.force false 34 (.force false 129 (.force
    true 160 (.close true 0)))))) (.force false 18 (.fork 35 (.force true 3 (.force true 33
    (.force false 129 (.force true 144 (.close true 0))))) (.force false 34 (.force true 130
    (.fork 137 (.force true 9 (.force true 0 (.close false 129))) (.force false 129 (.force true
    144 (.force true 160 (.close true 0)))))))))))))))))))

private def tree113_3 : Tree :=
  .force false 24 (.fork 37 (.force true 5 (.force true 33 (.force false 40 (.force false 68
    (.fork 145 (.force true 144 (.force false 132 (.fork 131 (.force true 3 (.force false 66
    (.force true 130 (.close true 0)))) (.force false 163 (.force true 0 (.close false 66))))))
    (.force false 149 (.fork 131 (.force true 3 (.force false 66 (.force true 130 (.force false
    160 (.close true 0))))) (.force false 129 (.force true 136 (.force false 163 (.force false
    202 (.close true 0)))))))))))) (.force false 36 (.fork 41 (.force true 9 (.force true 33
    (.fork 131 (.force true 3 (.force false 66 (.force true 130 (.force false 160 (.fork 69
    (.force true 5 (.force true 65 (.force false 129 (.force true 144 (.force false 201 (.force
    false 212 (.close true 0))))))) (.force false 68 (.force true 0 (.close false 129))))))))
    (.force false 163 (.fork 67 (.force true 65 (.force false 68 (.force false 129 (.force true
    132 (.force false 201 (.close true 0)))))) (.force false 66 (.fork 69 (.force true 5 (.force
    true 65 (.close false 129))) (.force false 68 (.fork 168 (.force true 0 (.close false 129))
    (.force false 136 (.force true 192 (.force true 0 (.close false 129))))))))))))) (.force
    false 40 (.fork 67 (.force true 3 (.force true 65 (.force false 68 (.fork 161 (.force true
    160 (.force false 130 (.force true 0 (.close false 129)))) (.force false 163 (.fork 137
    (.force true 136 (.force false 192 (.close true 0))) (.force false 129 (.force true 132
    (.force false 201 (.close true 0)))))))))) (.force false 66 (.fork 69 (.force true 5 (.force
    true 65 (.fork 145 (.force true 144 (.force false 212 (.force true 0 (.close false 129))))
    (.force false 149 (.fork 137 (.force true 136 (.force false 192 (.close true 0))) (.force
    false 129 (.force true 130 (.force false 201 (.close true 0))))))))) (.force false 68 (.fork
    21 (.force true 5 (.force true 17 (.force true 20 (.fork 35 (.force true 3 (.force true 33
    (.force true 34 (.force false 129 (.force true 136 (.close true 0)))))) (.fork 131 (.force
    true 130 (.force true 0 (.close false 129))) (.fork 161 (.force true 160 (.force true 0
    (.close false 129))) (.force false 129 (.force true 136 (.force false 163 (.close true
    0)))))))))) (.fork 133 (.force true 132 (.fork 35 (.force true 3 (.force true 33 (.force
    true 34 (.force true 0 (.close false 129))))) (.fork 131 (.force true 130 (.force true 0
    (.close false 201))) (.fork 161 (.force true 160 (.force true 0 (.close false 201))) (.force
    false 163 (.force true 0 (.close false 129))))))) (.fork 145 (.force true 144 (.fork 35
    (.force true 3 (.force true 33 (.force true 34 (.force true 0 (.close false 129))))) (.fork
    131 (.force true 130 (.force true 0 (.close false 201))) (.fork 161 (.force true 160 (.force
    true 0 (.close false 201))) (.force false 163 (.force true 0 (.close false 129)))))))
    (.force false 149 (.fork 35 (.force true 3 (.force true 33 (.force true 34 (.force false 129
    (.force true 136 (.close true 0)))))) (.fork 131 (.force true 130 (.force true 0 (.close
    false 129))) (.fork 161 (.force true 160 (.force true 0 (.close false 129))) (.force false
    129 (.force true 136 (.force false 163 (.close true 0)))))))))))))))))))

private def tree113_4 : Tree :=
  .force true 48 (.fork 26 (.force true 10 (.force false 40 (.force true 9 (.force true 33
    (.force false 34 (.force false 36 (.fork 88 (.force true 80 (.fork 145 (.force true 17
    (.fork 148 (.fork 67 (.force true 3 (.force true 65 (.force false 68 (.force false 129
    (.close true 132))))) (.force false 66 (.fork 69 (.force true 5 (.force true 65 (.force
    false 129 (.force true 130 (.force false 201 (.close true 0)))))) (.force false 68 (.force
    true 132 (.force true 0 (.close false 129))))))) (.force false 156 (.force false 212 (.fork
    67 (.force true 3 (.force true 65 (.force false 129 (.force false 201 (.close true 0)))))
    (.force false 66 (.force true 0 (.close false 129)))))))) (.force false 153 (.fork 146
    (.force true 18 (.fork 67 (.force true 3 (.force true 65 (.force false 68 (.close false
    129)))) (.force false 66 (.force true 130 (.force false 129 (.close true 0)))))) (.force
    false 144 (.force false 210 (.force true 20 (.fork 19 (.force true 3 (.force false 129
    (.force true 132 (.close true 0)))) (.force false 147 (.force true 0 (.close false
    68))))))))))) (.force false 24 (.force false 72 (.fork 194 (.fork 69 (.force true 5 (.force
    true 65 (.force false 129 (.force true 130 (.close true 0))))) (.fork 84 (.force true 20
    (.force true 80 (.fork 133 (.force true 0 (.close false 129)) (.force false 132 (.force true
    192 (.force false 149 (.close true 0))))))) (.force false 68 (.force true 192 (.fork 131
    (.force true 3 (.force true 130 (.force true 0 (.close false 129)))) (.force false 129
    (.force true 132 (.close true 0)))))))) (.force false 198 (.fork 67 (.force true 3 (.force
    true 65 (.force false 129 (.force false 130 (.force true 132 (.force true 144 (.close true
    0))))))) (.force false 66 (.force true 80 (.force true 18 (.force false 130 (.force true 0
    (.close false 129)))))))))))))))))) (.force false 58 (.force true 10 (.fork 82 (.force true
    80 (.force false 24 (.force true 9 (.force true 17 (.force false 40 (.force false 72 (.fork
    131 (.force true 3 (.fork 133 (.force true 5 (.force false 36 (.force false 68 (.force true
    132 (.force false 144 (.close true 0)))))) (.force false 149 (.fork 146 (.fork 37 (.force
    true 5 (.force true 33 (.force false 68 (.force false 129 (.force true 192 (.close true
    0)))))) (.force false 36 (.force true 0 (.close false 68)))) (.force false 178 (.fork 37
    (.force true 5 (.force true 33 (.force false 68 (.force false 129 (.force true 192 (.close
    true 0)))))) (.force false 36 (.force true 160 (.force true 0 (.close false 68))))))))))
    (.force false 147 (.fork 133 (.force true 5 (.force false 36 (.force false 68 (.force true
    132 (.force true 0 (.close false 129)))))) (.force false 129 (.force false 149 (.force true
    0 (.close false 36))))))))))))) (.force false 90 (.force true 80 (.fork 19 (.force true 3
    (.force true 17 (.force false 24 (.force false 66 (.fork 133 (.force true 5 (.force false 36
    (.force false 68 (.force true 132 (.force false 144 (.fork 161 (.force true 33 (.force false
    40 (.force true 160 (.close true 0)))) (.force false 163 (.force true 0 (.close false
    40))))))))) (.force false 149 (.fork 146 (.fork 161 (.force true 33 (.force false 36 (.force
    false 40 (.force true 160 (.force true 0 (.close false 68)))))) (.force false 129 (.force
    false 163 (.force true 0 (.close false 36))))) (.force false 130 (.fork 37 (.force true 5
    (.force true 33 (.force false 40 (.force false 68 (.force false 129 (.force true 136 (.close
    true 0))))))) (.force false 36 (.fork 41 (.force true 9 (.force true 33 (.close false 129)))
    (.force false 40 (.force true 160 (.force false 129 (.force true 136 (.close true
    0)))))))))))))))) (.force false 18 (.fork 25 (.force true 9 (.force true 17 (.force false 40
    (.fork 133 (.force true 5 (.force false 36 (.force false 68 (.force true 132 (.force false
    144 (.fork 67 (.force true 3 (.force true 65 (.force false 129 (.force true 160 (.force
    false 201 (.close true 0)))))) (.force false 66 (.force true 0 (.close false 129)))))))))
    (.force false 149 (.fork 37 (.force true 5 (.force true 33 (.force false 68 (.force false
    129 (.force true 0 (.close false 66)))))) (.force false 36 (.fork 67 (.force true 3 (.force
    true 65 (.force false 68 (.close false 129)))) (.force false 66 (.fork 69 (.force true 65
    (.force false 129 (.force true 130 (.force false 201 (.close true 0))))) (.force false 68
    (.fork 152 (.force true 0 (.close false 129)) (.force false 136 (.force true 192 (.force
    true 0 (.close false 129)))))))))))))))) tree113_3)))))))))

private def tree113_5 : Tree :=
  .force false 20 (.force false 68 (.fork 42 (.force true 10 (.fork 82 (.force true 80 (.fork 25
    (.force true 9 (.force true 17 (.force false 72 (.force false 129 (.force true 192 (.force
    false 169 (.close true 0))))))) (.force false 24 (.fork 131 (.force true 3 (.fork 146
    (.force true 144 (.fork 137 (.force true 9 (.force false 72 (.force true 136 (.force false
    160 (.close true 0))))) (.force false 129 (.force false 169 (.close true 0))))) (.force
    false 178 (.fork 137 (.force true 9 (.force false 72 (.force true 136 (.close true 0))))
    (.force false 169 (.force true 0 (.close false 72))))))) (.force false 163 (.fork 137
    (.force true 9 (.force false 72 (.force true 136 (.force true 0 (.close false 129)))))
    (.force false 129 (.force true 144 (.force false 169 (.close true 0)))))))))) (.force false
    90 (.force true 80 (.fork 19 (.force true 3 (.force true 17 (.force false 66 (.force false
    129 (.force true 192 (.force false 163 (.force false 232 (.close true 0)))))))) (.force
    false 18 (.fork 131 (.force true 3 (.force false 66 (.force true 130 (.force false 160
    (.force true 0 (.close false 129)))))) (.force false 163 (.fork 137 (.force true 9 (.fork
    145 (.force true 144 (.force true 0 (.close false 66))) (.force false 129 (.force true 0
    (.close false 66))))) (.force false 129 (.force true 144 (.force false 169 (.close true
    0))))))))))))) (.force false 34 (.force false 40 (.fork 26 (.force true 10 (.fork 194 (.fork
    73 (.force true 9 (.force true 65 (.force false 129 (.force true 130 (.close true 0)))))
    (.fork 88 (.force true 24 (.force true 80 (.fork 137 (.force true 0 (.close false 129))
    (.force false 136 (.force true 192 (.force false 153 (.close true 0))))))) (.force false 72
    (.force true 192 (.fork 131 (.force true 3 (.force true 130 (.force true 0 (.close false
    129)))) (.force false 129 (.force true 136 (.close true 0)))))))) (.force false 202 (.fork
    67 (.force true 3 (.force true 65 (.force false 129 (.force false 130 (.force true 136
    (.force true 144 (.close true 0))))))) (.force false 66 (.force true 80 (.force true 18
    (.force false 130 (.force true 0 (.close false 129)))))))))) (.fork 74 (.force true 10
    (.fork 146 (.fork 25 (.force true 9 (.force true 17 (.force false 129 (.force true 130
    (.close true 0))))) (.fork 88 (.force true 72 (.force true 80 (.fork 137 (.force true 0
    (.close false 129)) (.force false 136 (.force true 144 (.force false 201 (.close true
    0))))))) (.force false 24 (.force true 144 (.fork 131 (.force true 3 (.force true 130
    (.force true 0 (.close false 129)))) (.force false 129 (.force true 136 (.close true
    0)))))))) (.force false 154 (.fork 19 (.force true 3 (.force true 17 (.force false 129
    (.force false 130 (.force true 136 (.force true 192 (.close true 0))))))) (.force false 18
    (.force true 66 (.force true 80 (.force false 130 (.force true 0 (.close false 129))))))))))
    (.fork 82 (.force true 80 (.fork 25 (.force true 9 (.force true 17 (.force false 72 (.force
    false 129 (.force true 192 (.close true 0)))))) (.force false 24 (.fork 73 (.force true 9
    (.force true 65 (.force false 129 (.force true 144 (.close true 0))))) (.force false 72
    (.force true 136 (.fork 131 (.force true 3 (.force true 0 (.close false 129))) (.force false
    129 (.force true 144 (.force true 192 (.close true 0))))))))))) (.force false 90 (.force
    true 80 (.fork 19 (.force true 3 (.force true 17 (.force false 66 (.force false 129 (.force
    true 192 (.close true 0)))))) (.force false 18 (.fork 67 (.force true 3 (.force true 65
    (.force false 129 (.force true 144 (.close true 0))))) (.force false 66 (.force true 130
    (.fork 137 (.force true 9 (.force true 0 (.close false 129))) (.force false 129 (.force true
    144 (.force true 192 (.close true 0)))))))))))))))))))

private def tree113_6 : Tree :=
  .force true 96 (.fork 44 (.force true 12 (.fork 84 tree113_1 (.force false 68 (.force false 92
    (.force true 5 (.force true 65 (.force true 80 (.fork 52 (.force true 48 (.fork 26 (.force
    true 10 (.force false 66 (.force false 72 (.fork 145 (.force true 17 (.fork 148 (.fork 35
    (.force true 3 (.force true 33 (.force false 40 (.force false 129 (.force true 136 (.force
    false 165 (.close true 0))))))) (.force false 34 (.fork 161 (.force true 33 (.force false 40
    (.force true 160 (.close true 0)))) (.force false 165 (.force true 0 (.close false 40))))))
    (.force false 132 (.force false 156 (.fork 35 (.force true 3 (.force true 33 (.force false
    40 (.force false 129 (.close true 136))))) (.force false 34 (.force true 0 (.close false
    40)))))))) (.force false 149 (.fork 146 (.force true 18 (.fork 35 (.force true 3 (.force
    true 33 (.force false 40 (.close false 129)))) (.force false 34 (.force true 130 (.force
    false 129 (.close true 0)))))) (.force false 144 (.force false 178 (.force true 24 (.fork 19
    (.force true 3 (.force false 129 (.force true 136 (.close true 0)))) (.force false 147
    (.force true 0 (.close false 40))))))))))))) (.force false 58 (.force true 10 (.force false
    66 (.force false 72 (.fork 19 (.force true 3 (.force true 17 (.force false 24 (.force false
    129 (.force true 136 (.force false 149 (.close true 0))))))) (.force false 18 (.fork 145
    (.force true 17 (.force false 24 (.force true 144 (.force false 132 (.force true 0 (.close
    false 129)))))) (.force false 149 (.fork 25 (.force true 9 (.force false 129 (.force true
    130 (.force false 166 (.close true 0))))) (.force false 24 (.fork 161 (.force true 33
    (.force true 0 (.close false 129))) (.force false 129 (.force true 130 (.force true 136
    (.close false 160))))))))))))))))) tree113_2)))))))) (.force false 108 (.force true 12
    (.fork 52 tree113_4 (.force false 36 (.force false 60 (.force true 5 (.force true 33 (.force
    true 48 (.fork 84 (.force true 80 (.fork 26 (.force true 10 (.force false 34 (.force false
    40 (.fork 145 (.force true 17 (.fork 148 (.fork 67 (.force true 3 (.force true 65 (.force
    false 72 (.force false 129 (.force true 136 (.force false 197 (.close true 0))))))) (.force
    false 66 (.fork 193 (.force true 65 (.force false 72 (.force true 192 (.close true 0))))
    (.force false 197 (.force true 0 (.close false 72)))))) (.force false 132 (.force false 156
    (.fork 67 (.force true 3 (.force true 65 (.force false 72 (.force false 129 (.close true
    136))))) (.force false 66 (.force true 0 (.close false 72)))))))) (.force false 149 (.fork
    146 (.force true 18 (.fork 67 (.force true 3 (.force true 65 (.force false 72 (.close false
    129)))) (.force false 66 (.force true 130 (.force false 129 (.close true 0)))))) (.force
    false 144 (.force false 210 (.force true 24 (.fork 19 (.force true 3 (.force false 129
    (.force true 136 (.close true 0)))) (.force false 147 (.force true 0 (.close false
    72))))))))))))) (.force false 90 (.force true 10 (.force false 34 (.force false 40 (.fork 19
    (.force true 3 (.force true 17 (.force false 24 (.force false 129 (.force true 136 (.force
    false 149 (.close true 0))))))) (.force false 18 (.fork 145 (.force true 17 (.force false 24
    (.force true 144 (.force false 132 (.force true 0 (.close false 129)))))) (.force false 149
    (.fork 25 (.force true 9 (.force false 129 (.force true 130 (.force false 198 (.close true
    0))))) (.force false 24 (.fork 193 (.force true 65 (.force true 0 (.close false 129)))
    (.force false 129 (.force true 130 (.force true 136 (.close false 192)))))))))))))))))
    tree113_5))))))))))

private def tree113_7 : Tree :=
  .force false 24 (.fork 35 (.force true 3 (.force true 33 (.force false 36 (.force false 66
    (.fork 145 (.force true 144 (.force false 178 (.fork 137 (.force true 9 (.force false 72
    (.force true 136 (.close true 0)))) (.force false 169 (.force true 0 (.close false 72))))))
    (.force false 147 (.fork 137 (.force true 9 (.force false 72 (.force true 136 (.force false
    160 (.close true 0))))) (.force false 129 (.force true 132 (.force false 169 (.close true
    0))))))))))) (.force false 34 (.fork 37 (.force true 5 (.force true 33 (.fork 137 (.force
    true 9 (.force false 72 (.force true 136 (.force false 160 (.fork 67 (.force true 3 (.force
    true 65 (.force false 129 (.force true 144 (.force false 197 (.close true 0)))))) (.force
    false 66 (.force true 0 (.close false 129)))))))) (.force false 169 (.fork 67 (.force true 3
    (.force true 65 (.force false 72 (.close false 129)))) (.force false 66 (.fork 164 (.fork
    193 (.force true 65 (.force false 72 (.force true 192 (.close true 0)))) (.force false 129
    (.force true 130 (.force false 197 (.close true 0))))) (.force false 132 (.fork 73 (.force
    true 65 (.force false 129 (.force true 130 (.close true 0)))) (.force false 72 (.force true
    192 (.force true 0 (.close false 129))))))))))))) (.force false 36 (.fork 67 (.force true 3
    (.force true 65 (.force false 72 (.fork 145 (.force true 144 (.force false 130 (.force true
    0 (.close false 129)))) (.force false 147 (.fork 133 (.force true 132 (.force false 192
    (.close true 0))) (.force false 129 (.force true 136 (.force false 197 (.close true
    0)))))))))) (.force false 66 (.fork 73 (.force true 9 (.force true 65 (.fork 161 (.force
    true 160 (.force false 232 (.force true 0 (.close false 129)))) (.force false 169 (.fork 133
    (.force true 132 (.force false 192 (.close true 0))) (.force false 129 (.force true 130
    (.force false 197 (.close true 0))))))))) (.force false 72 (.fork 19 (.force true 3 (.force
    true 17 (.force true 18 (.fork 41 (.force true 9 (.force true 33 (.force true 40 (.force
    false 129 (.force true 132 (.close true 0)))))) (.fork 137 (.force true 136 (.force true 0
    (.close false 129))) (.fork 161 (.force true 160 (.force true 0 (.close false 129))) (.force
    false 129 (.force true 132 (.force false 169 (.close true 0)))))))))) (.fork 131 (.force
    true 130 (.fork 41 (.force true 9 (.force true 33 (.force true 40 (.force true 0 (.close
    false 129))))) (.fork 137 (.force true 136 (.force true 0 (.close false 197))) (.fork 161
    (.force true 160 (.force true 0 (.close false 197))) (.force false 169 (.force true 0
    (.close false 129))))))) (.fork 145 (.force true 144 (.fork 41 (.force true 9 (.force true
    33 (.force true 40 (.force true 0 (.close false 129))))) (.fork 137 (.force true 136 (.force
    true 0 (.close false 197))) (.fork 161 (.force true 160 (.force true 0 (.close false 197)))
    (.force false 169 (.force true 0 (.close false 129))))))) (.force false 147 (.fork 41
    (.force true 9 (.force true 33 (.force true 40 (.force false 129 (.force true 132 (.close
    true 0)))))) (.fork 137 (.force true 136 (.force true 0 (.close false 129))) (.fork 161
    (.force true 160 (.force true 0 (.close false 129))) (.force false 129 (.force true 132
    (.force false 169 (.close true 0)))))))))))))))))))

private def tree113_8 : Tree :=
  .force true 80 (.fork 28 (.force true 12 (.force false 72 (.force true 9 (.force true 65
    (.force false 66 (.force false 68 (.fork 56 (.force true 48 (.fork 145 (.force true 17
    (.fork 146 (.fork 35 (.force true 3 (.force true 33 (.force false 36 (.force false 129
    (.force true 132 (.force false 169 (.close true 0))))))) (.force false 34 (.force true 130
    (.fork 133 (.force true 5 (.force false 36 (.force true 132 (.close true 0)))) (.force false
    129 (.force true 0 (.close false 36))))))) (.force false 154 (.force false 178 (.fork 37
    (.force true 5 (.force true 33 (.force false 129 (.force false 169 (.close true 0)))))
    (.force false 36 (.force true 0 (.close false 129)))))))) (.force false 153 (.fork 146
    (.force true 18 (.fork 35 (.force true 3 (.force true 33 (.force false 36 (.close false
    129)))) (.force false 34 (.force true 130 (.force false 129 (.close true 0)))))) (.force
    false 144 (.force false 178 (.force true 20 (.fork 19 (.force true 3 (.force false 129
    (.force true 132 (.force false 172 (.close true 0))))) (.force false 147 (.force true 0
    (.close false 36))))))))))) (.force false 24 (.force false 40 (.fork 162 (.fork 37 (.force
    true 5 (.force true 33 (.force false 129 (.force true 130 (.close true 0))))) (.fork 52
    (.force true 20 (.force true 48 (.fork 133 (.force true 0 (.close false 129)) (.force false
    132 (.force true 160 (.force false 149 (.close true 0))))))) (.force false 36 (.force true
    160 (.fork 131 (.force true 3 (.force true 130 (.force true 0 (.close false 129)))) (.force
    false 129 (.force true 132 (.close true 0)))))))) (.force false 166 (.fork 35 (.force true 3
    (.force true 33 (.force false 129 (.force false 130 (.force true 132 (.force true 144
    (.close true 0))))))) (.force false 34 (.force true 48 (.force true 18 (.force false 130
    (.force true 0 (.close false 129)))))))))))))))))) (.force false 92 (.force true 12 (.fork
    52 (.force true 48 (.force false 24 (.force true 9 (.force true 17 (.force false 40 (.force
    false 72 (.fork 131 (.force true 3 (.force false 34 (.force false 66 (.force true 130
    (.force false 144 (.force true 0 (.close false 129))))))) (.force false 147 (.fork 133
    (.force true 5 (.fork 35 (.force true 3 (.force true 33 (.force false 66 (.force false 129
    (.force true 192 (.force false 212 (.close true 0))))))) (.force false 34 (.fork 161 (.force
    true 160 (.force true 0 (.close false 66))) (.force false 129 (.force true 0 (.close false
    66))))))) (.force false 129 (.force false 149 (.force true 0 (.close false 34)))))))))))))
    (.force false 60 (.force true 48 (.fork 21 (.force true 5 (.force true 17 (.force false 24
    (.force false 36 (.fork 131 (.force true 3 (.force false 34 (.force false 66 (.force true
    130 (.force false 144 (.fork 193 (.force true 65 (.force false 72 (.force true 192 (.close
    true 0)))) (.force false 197 (.force true 0 (.close false 72))))))))) (.force false 147
    (.fork 35 (.force true 3 (.force true 33 (.force false 66 (.force false 129 (.force true 0
    (.close false 72)))))) (.force false 34 (.fork 67 (.force true 65 (.force false 72 (.force
    false 129 (.force true 136 (.force false 197 (.close true 0)))))) (.force false 66 (.fork
    148 (.fork 193 (.force true 65 (.force false 72 (.force true 192 (.close true 0)))) (.force
    false 129 (.force true 160 (.force false 197 (.force false 232 (.close true 0)))))) (.force
    false 132 (.fork 73 (.force true 9 (.force true 65 (.close false 129))) (.force false 72
    (.force true 192 (.force true 0 (.close false 129))))))))))))))))) (.force false 20 (.fork
    25 (.force true 9 (.force true 17 (.force false 72 (.fork 131 (.force true 3 (.force false
    34 (.force false 66 (.force true 130 (.force false 144 (.fork 37 (.force true 5 (.force true
    33 (.force false 129 (.force true 192 (.force false 169 (.close true 0)))))) (.force false
    36 (.force true 0 (.close false 129))))))))) (.force false 147 (.fork 35 (.force true 3
    (.force true 33 (.force false 36 (.force false 66 (.force false 129 (.force true 132 (.force
    false 169 (.close true 0)))))))) (.force false 34 (.fork 37 (.force true 5 (.force true 33
    (.close false 129))) (.force false 36 (.fork 152 (.fork 161 (.force true 160 (.force true 0
    (.close false 66))) (.force false 129 (.force true 132 (.force false 169 (.force false 198
    (.close true 0)))))) (.force false 136 (.force true 160 (.force false 129 (.force true 132
    (.force false 198 (.close true 0)))))))))))))))) tree113_7)))))))))

private def tree113_9 : Tree :=
  .force false 18 (.force false 34 (.fork 76 (.force true 12 (.fork 52 (.force true 48 (.fork 25
    (.force true 9 (.force true 17 (.force false 40 (.force false 129 (.force true 160 (.force
    false 201 (.close true 0))))))) (.force false 24 (.fork 41 (.force true 9 (.force true 33
    (.force false 129 (.force true 144 (.force false 201 (.force false 212 (.close true 0)))))))
    (.force false 40 (.fork 133 (.force true 5 (.fork 148 (.force true 144 (.force true 0
    (.close false 129))) (.force false 212 (.force true 0 (.close false 129))))) (.force false
    197 (.fork 148 (.force true 20 (.force true 144 (.force true 0 (.close false 129)))) (.force
    false 132 (.force true 160 (.force true 0 (.close false 129)))))))))))) (.force false 60
    (.force true 48 (.fork 21 (.force true 5 (.force true 17 (.force false 36 (.force false 129
    (.force true 160 (.force false 197 (.force false 232 (.close true 0)))))))) (.force false 20
    (.fork 37 (.force true 5 (.force true 33 (.force false 129 (.force true 144 (.force false
    197 (.close true 0)))))) (.force false 36 (.fork 133 (.force true 132 (.force false 192
    (.force true 0 (.close false 129)))) (.force false 197 (.fork 137 (.force true 9 (.force
    true 0 (.close false 129))) (.force false 129 (.force true 144 (.force true 160 (.force
    false 201 (.close true 0)))))))))))))))) (.force false 68 (.force false 72 (.fork 28 (.force
    true 12 (.fork 164 (.fork 41 (.force true 9 (.force true 33 (.force false 129 (.force true
    132 (.close true 0))))) (.fork 56 (.force true 24 (.force true 48 (.fork 137 (.force true 0
    (.close false 129)) (.force false 136 (.force true 160 (.force false 153 (.close true
    0))))))) (.force false 40 (.force true 160 (.fork 133 (.force true 5 (.force true 132
    (.force true 0 (.close false 129)))) (.force false 129 (.force true 136 (.close true
    0)))))))) (.force false 172 (.fork 37 (.force true 5 (.force true 33 (.force false 129
    (.force false 132 (.force true 136 (.force true 144 (.close true 0))))))) (.force false 36
    (.force true 48 (.force true 20 (.force false 132 (.force true 0 (.close false 129))))))))))
    (.fork 44 (.force true 12 (.fork 148 (.fork 25 (.force true 9 (.force true 17 (.force false
    129 (.force true 132 (.close true 0))))) (.fork 56 (.force true 40 (.force true 48 (.fork
    137 (.force true 0 (.close false 129)) (.force false 136 (.force true 144 (.force false 169
    (.close true 0))))))) (.force false 24 (.force true 144 (.fork 133 (.force true 5 (.force
    true 132 (.force true 0 (.close false 129)))) (.force false 129 (.force true 136 (.close
    true 0)))))))) (.force false 156 (.fork 21 (.force true 5 (.force true 17 (.force false 129
    (.force false 132 (.force true 136 (.force true 160 (.close true 0))))))) (.force false 20
    (.force true 36 (.force true 48 (.force false 132 (.force true 0 (.close false 129))))))))))
    (.fork 52 (.force true 48 (.fork 25 (.force true 9 (.force true 17 (.force false 40 (.force
    false 129 (.force true 160 (.close true 0)))))) (.force false 24 (.fork 41 (.force true 9
    (.force true 33 (.force false 129 (.force true 144 (.close true 0))))) (.force false 40
    (.force true 136 (.fork 133 (.force true 5 (.force true 0 (.close false 129))) (.force false
    129 (.force true 144 (.force true 160 (.close true 0))))))))))) (.force false 60 (.force
    true 48 (.fork 21 (.force true 5 (.force true 17 (.force false 36 (.force false 129 (.force
    true 160 (.close true 0)))))) (.force false 20 (.fork 37 (.force true 5 (.force true 33
    (.force false 129 (.force true 144 (.close true 0))))) (.force false 36 (.force true 132
    (.fork 137 (.force true 9 (.force true 0 (.close false 129))) (.force false 129 (.force true
    144 (.force true 160 (.close true 0)))))))))))))))))))

private def tree113_10 : Tree :=
  .force false 24 (.fork 35 (.force true 3 (.force true 33 (.force false 40 (.force false 66
    (.fork 145 (.force true 144 (.force false 130 (.fork 133 (.force true 5 (.force false 68
    (.force true 132 (.close true 0)))) (.force false 165 (.force true 0 (.close false 68))))))
    (.force false 147 (.fork 133 (.force true 5 (.force false 68 (.force true 132 (.force false
    160 (.close true 0))))) (.force false 129 (.force true 136 (.force false 165 (.force false
    204 (.close true 0)))))))))))) (.force false 34 (.fork 41 (.force true 9 (.force true 33
    (.fork 133 (.force true 5 (.force false 68 (.force true 132 (.force false 160 (.fork 67
    (.force true 3 (.force true 65 (.force false 129 (.force true 144 (.force false 201 (.force
    false 210 (.close true 0))))))) (.force false 66 (.force true 0 (.close false 129))))))))
    (.force false 165 (.fork 67 (.force true 3 (.force true 65 (.force false 68 (.close false
    129)))) (.force false 66 (.fork 69 (.force true 65 (.force false 129 (.force true 130
    (.force false 201 (.close true 0))))) (.force false 68 (.fork 168 (.force true 0 (.close
    false 129)) (.force false 136 (.force true 192 (.force true 0 (.close false 129)))))))))))))
    (.force false 40 (.fork 67 (.force true 3 (.force true 65 (.force false 68 (.fork 145
    (.force true 144 (.force false 210 (.force true 0 (.close false 129)))) (.force false 147
    (.fork 137 (.force true 136 (.force false 192 (.close true 0))) (.force false 129 (.force
    true 132 (.force false 201 (.close true 0)))))))))) (.force false 66 (.fork 69 (.force true
    5 (.force true 65 (.fork 161 (.force true 160 (.force false 132 (.force true 0 (.close false
    129)))) (.force false 165 (.fork 137 (.force true 136 (.force false 192 (.close true 0)))
    (.force false 129 (.force true 130 (.force false 201 (.close true 0))))))))) (.force false
    68 (.fork 19 (.force true 3 (.force true 17 (.force true 18 (.fork 37 (.force true 5 (.force
    true 33 (.force true 36 (.force false 129 (.force true 136 (.close true 0)))))) (.fork 133
    (.force true 132 (.force true 0 (.close false 129))) (.fork 161 (.force true 160 (.force
    true 0 (.close false 129))) (.force false 129 (.force true 136 (.force false 165 (.close
    true 0)))))))))) (.fork 131 (.force true 130 (.fork 37 (.force true 5 (.force true 33
    (.force true 36 (.force true 0 (.close false 129))))) (.fork 133 (.force true 132 (.force
    true 0 (.close false 201))) (.fork 161 (.force true 160 (.force true 0 (.close false 201)))
    (.force false 165 (.force true 0 (.close false 129))))))) (.fork 145 (.force true 144 (.fork
    37 (.force true 5 (.force true 33 (.force true 36 (.force true 0 (.close false 129)))))
    (.fork 133 (.force true 132 (.force true 0 (.close false 201))) (.fork 161 (.force true 160
    (.force true 0 (.close false 201))) (.force false 165 (.force true 0 (.close false
    129))))))) (.force false 147 (.fork 37 (.force true 5 (.force true 33 (.force true 36
    (.force false 129 (.force true 136 (.close true 0)))))) (.fork 133 (.force true 132 (.force
    true 0 (.close false 129))) (.fork 161 (.force true 160 (.force true 0 (.close false 129)))
    (.force false 129 (.force true 136 (.force false 165 (.close true 0)))))))))))))))))))

private def tree113_11 : Tree :=
  .force true 48 (.fork 28 (.force true 12 (.force false 40 (.force true 9 (.force true 33
    (.force false 34 (.force false 36 (.fork 88 (.force true 80 (.fork 145 (.force true 17
    (.fork 146 (.fork 67 (.force true 3 (.force true 65 (.force false 68 (.force false 129
    (.force true 132 (.force false 201 (.close true 0))))))) (.force false 66 (.force true 130
    (.fork 133 (.force true 5 (.force false 68 (.force true 132 (.close true 0)))) (.force false
    129 (.force true 0 (.close false 68))))))) (.force false 154 (.force false 210 (.fork 69
    (.force true 5 (.force true 65 (.force false 129 (.force false 201 (.close true 0)))))
    (.force false 68 (.force true 0 (.close false 129)))))))) (.force false 153 (.fork 146
    (.force true 18 (.fork 67 (.force true 3 (.force true 65 (.force false 68 (.close false
    129)))) (.force false 66 (.force true 130 (.force false 129 (.close true 0)))))) (.force
    false 144 (.force false 210 (.force true 20 (.fork 19 (.force true 3 (.force false 129
    (.force true 132 (.force false 204 (.close true 0))))) (.force false 147 (.force true 0
    (.close false 68))))))))))) (.force false 24 (.force false 72 (.fork 194 (.fork 69 (.force
    true 5 (.force true 65 (.force false 129 (.force true 130 (.close true 0))))) (.fork 84
    (.force true 20 (.force true 80 (.fork 133 (.force true 0 (.close false 129)) (.force false
    132 (.force true 192 (.force false 149 (.close true 0))))))) (.force false 68 (.force true
    192 (.fork 131 (.force true 3 (.force true 130 (.force true 0 (.close false 129)))) (.force
    false 129 (.force true 132 (.close true 0)))))))) (.force false 198 (.fork 67 (.force true 3
    (.force true 65 (.force false 129 (.force false 130 (.force true 132 (.force true 144
    (.close true 0))))))) (.force false 66 (.force true 80 (.force true 18 (.force false 130
    (.force true 0 (.close false 129)))))))))))))))))) (.force false 60 (.force true 12 (.fork
    84 (.force true 80 (.force false 24 (.force true 9 (.force true 17 (.force false 40 (.force
    false 72 (.fork 131 (.force true 3 (.force false 34 (.force false 66 (.force true 130
    (.force false 144 (.force true 0 (.close false 129))))))) (.force false 147 (.fork 133
    (.force true 5 (.fork 35 (.force true 3 (.force true 33 (.force false 66 (.force false 129
    (.force true 192 (.close true 0)))))) (.force false 34 (.fork 148 (.force true 0 (.close
    false 66)) (.force false 180 (.force true 0 (.close false 66))))))) (.force false 129
    (.force false 149 (.force true 0 (.close false 34))))))))))))) (.force false 92 (.force true
    80 (.fork 21 (.force true 5 (.force true 17 (.force false 24 (.force false 68 (.fork 131
    (.force true 3 (.force false 34 (.force false 66 (.force true 130 (.force false 144 (.fork
    161 (.force true 33 (.force false 40 (.force true 160 (.close true 0)))) (.force false 165
    (.force true 0 (.close false 40))))))))) (.force false 147 (.fork 35 (.force true 3 (.force
    true 33 (.force false 40 (.force false 66 (.force false 129 (.force true 136 (.force false
    165 (.close true 0)))))))) (.force false 34 (.fork 148 (.fork 161 (.force true 33 (.force
    false 40 (.force true 160 (.force true 0 (.close false 66))))) (.force false 129 (.force
    false 165 (.close true 0)))) (.force false 132 (.fork 41 (.force true 9 (.force true 33
    (.close false 129))) (.force false 40 (.force true 160 (.force false 129 (.force true 136
    (.close true 0)))))))))))))))) (.force false 20 (.fork 25 (.force true 9 (.force true 17
    (.force false 40 (.fork 131 (.force true 3 (.force false 34 (.force false 66 (.force true
    130 (.force false 144 (.fork 69 (.force true 5 (.force true 65 (.force false 129 (.force
    true 160 (.force false 201 (.close true 0)))))) (.force false 68 (.force true 0 (.close
    false 129))))))))) (.force false 147 (.fork 35 (.force true 3 (.force true 33 (.force false
    66 (.force false 129 (.force true 0 (.close false 68)))))) (.force false 34 (.fork 67
    (.force true 65 (.force false 68 (.force false 129 (.force true 132 (.force false 201
    (.close true 0)))))) (.force false 66 (.fork 69 (.force true 5 (.force true 65 (.close false
    129))) (.force false 68 (.fork 152 (.force true 0 (.close false 129)) (.force false 136
    (.force true 192 (.force true 0 (.close false 129)))))))))))))))) tree113_10)))))))))

private def tree113_12 : Tree :=
  .force false 18 (.force false 66 (.fork 44 (.force true 12 (.fork 84 (.force true 80 (.fork 25
    (.force true 9 (.force true 17 (.force false 72 (.force false 129 (.force true 192 (.force
    false 169 (.close true 0))))))) (.force false 24 (.fork 133 (.force true 5 (.fork 148
    (.force true 144 (.fork 137 (.force true 9 (.force false 72 (.force true 136 (.force false
    160 (.close true 0))))) (.force false 129 (.force false 169 (.close true 0))))) (.force
    false 180 (.fork 137 (.force true 9 (.force false 72 (.force true 136 (.close true 0))))
    (.force false 169 (.force true 0 (.close false 72))))))) (.force false 165 (.fork 137
    (.force true 9 (.force false 72 (.force true 136 (.force true 0 (.close false 129)))))
    (.force false 129 (.force true 144 (.force false 169 (.close true 0)))))))))) (.force false
    92 (.force true 80 (.fork 21 (.force true 5 (.force true 17 (.force false 68 (.force false
    129 (.force true 192 (.force false 165 (.force false 232 (.close true 0)))))))) (.force
    false 20 (.fork 133 (.force true 5 (.force false 68 (.force true 132 (.force false 160
    (.force true 0 (.close false 129)))))) (.force false 165 (.fork 137 (.force true 9 (.fork
    145 (.force true 144 (.force true 0 (.close false 68))) (.force false 129 (.force true 0
    (.close false 68))))) (.force false 129 (.force true 144 (.force false 169 (.close true
    0))))))))))))) (.force false 36 (.force false 40 (.fork 28 (.force true 12 (.fork 196 (.fork
    73 (.force true 9 (.force true 65 (.force false 129 (.force true 132 (.close true 0)))))
    (.fork 88 (.force true 24 (.force true 80 (.fork 137 (.force true 0 (.close false 129))
    (.force false 136 (.force true 192 (.force false 153 (.close true 0))))))) (.force false 72
    (.force true 192 (.fork 133 (.force true 5 (.force true 132 (.force true 0 (.close false
    129)))) (.force false 129 (.force true 136 (.close true 0)))))))) (.force false 204 (.fork
    69 (.force true 5 (.force true 65 (.force false 129 (.force false 132 (.force true 136
    (.force true 144 (.close true 0))))))) (.force false 68 (.force true 80 (.force true 20
    (.force false 132 (.force true 0 (.close false 129)))))))))) (.fork 76 (.force true 12
    (.fork 148 (.fork 25 (.force true 9 (.force true 17 (.force false 129 (.force true 132
    (.close true 0))))) (.fork 88 (.force true 72 (.force true 80 (.fork 137 (.force true 0
    (.close false 129)) (.force false 136 (.force true 144 (.force false 201 (.close true
    0))))))) (.force false 24 (.force true 144 (.fork 133 (.force true 5 (.force true 132
    (.force true 0 (.close false 129)))) (.force false 129 (.force true 136 (.close true
    0)))))))) (.force false 156 (.fork 21 (.force true 5 (.force true 17 (.force false 129
    (.force false 132 (.force true 136 (.force true 192 (.close true 0))))))) (.force false 20
    (.force true 68 (.force true 80 (.force false 132 (.force true 0 (.close false 129))))))))))
    (.fork 84 (.force true 80 (.fork 25 (.force true 9 (.force true 17 (.force false 72 (.force
    false 129 (.force true 192 (.close true 0)))))) (.force false 24 (.fork 73 (.force true 9
    (.force true 65 (.force false 129 (.force true 144 (.close true 0))))) (.force false 72
    (.force true 136 (.fork 133 (.force true 5 (.force true 0 (.close false 129))) (.force false
    129 (.force true 144 (.force true 192 (.close true 0))))))))))) (.force false 92 (.force
    true 80 (.fork 21 (.force true 5 (.force true 17 (.force false 68 (.force false 129 (.force
    true 192 (.close true 0)))))) (.force false 20 (.fork 69 (.force true 5 (.force true 65
    (.force false 129 (.force true 144 (.close true 0))))) (.force false 68 (.force true 132
    (.fork 137 (.force true 9 (.force true 0 (.close false 129))) (.force false 129 (.force true
    144 (.force true 192 (.close true 0)))))))))))))))))))

private def tree113_13 : Tree :=
  .force false 102 (.force true 96 (.fork 42 (.force true 10 (.fork 82 tree113_8 (.force false
    66 (.force false 90 (.force true 3 (.force true 65 (.force true 80 (.fork 50 (.force true 48
    (.fork 28 (.force true 12 (.force false 68 (.force false 72 (.fork 145 (.force true 17
    (.fork 146 (.fork 161 (.force true 33 (.force false 36 (.force false 40 (.force true 160
    (.close true 0))))) (.force false 163 (.fork 133 (.force true 5 (.force false 36 (.force
    true 132 (.close true 0)))) (.force false 129 (.force true 0 (.close false 36)))))) (.force
    false 130 (.force false 154 (.fork 37 (.force true 5 (.force true 33 (.force false 40
    (.force false 129 (.close true 136))))) (.force false 36 (.force true 0 (.close false
    40)))))))) (.force false 147 (.fork 148 (.force true 20 (.fork 161 (.force true 33 (.force
    false 36 (.force false 40 (.force true 132 (.force true 160 (.close true 0)))))) (.force
    false 129 (.force true 132 (.force false 160 (.close true 0)))))) (.force false 144 (.force
    false 180 (.force true 24 (.fork 21 (.force true 5 (.force false 129 (.force true 136
    (.close true 0)))) (.force false 149 (.force true 0 (.close false 40))))))))))))) (.force
    false 60 (.force true 12 (.force false 68 (.force false 72 (.fork 145 (.force true 17
    (.force false 20 (.force false 24 (.force true 144 (.force false 130 (.force true 0 (.close
    false 129))))))) (.force false 147 (.fork 21 (.force true 5 (.force true 17 (.force false 24
    (.force false 129 (.force true 136 (.close true 0)))))) (.force false 20 (.fork 25 (.force
    true 9 (.force false 129 (.force true 132 (.force false 166 (.close true 0))))) (.force
    false 24 (.fork 161 (.force true 33 (.force true 0 (.close false 129))) (.force false 129
    (.force true 132 (.force true 136 (.close false 160))))))))))))))))) tree113_9))))))))
    (.force false 106 (.force true 10 (.fork 50 tree113_11 (.force false 34 (.force false 58
    (.force true 3 (.force true 33 (.force true 48 (.fork 82 (.force true 80 (.fork 28 (.force
    true 12 (.force false 36 (.force false 40 (.fork 145 (.force true 17 (.fork 146 (.fork 193
    (.force true 65 (.force false 68 (.force false 72 (.force true 192 (.close true 0)))))
    (.force false 195 (.fork 133 (.force true 5 (.force false 68 (.force true 132 (.close true
    0)))) (.force false 129 (.force true 0 (.close false 68)))))) (.force false 130 (.force
    false 154 (.fork 69 (.force true 5 (.force true 65 (.force false 72 (.force false 129
    (.close true 136))))) (.force false 68 (.force true 0 (.close false 72)))))))) (.force false
    147 (.fork 148 (.force true 20 (.fork 193 (.force true 65 (.force false 68 (.force false 72
    (.force true 132 (.force true 192 (.close true 0)))))) (.force false 129 (.force true 132
    (.force false 192 (.close true 0)))))) (.force false 144 (.force false 212 (.force true 24
    (.fork 21 (.force true 5 (.force false 129 (.force true 136 (.close true 0)))) (.force false
    149 (.force true 0 (.close false 72))))))))))))) (.force false 92 (.force true 12 (.force
    false 36 (.force false 40 (.fork 145 (.force true 17 (.force false 20 (.force false 24
    (.force true 144 (.force false 130 (.force true 0 (.close false 129))))))) (.force false 147
    (.fork 21 (.force true 5 (.force true 17 (.force false 24 (.force false 129 (.force true 136
    (.close true 0)))))) (.force false 20 (.fork 25 (.force true 9 (.force false 129 (.force
    true 132 (.force false 198 (.close true 0))))) (.force false 24 (.fork 193 (.force true 65
    (.force true 0 (.close false 129))) (.force false 129 (.force true 132 (.force true 136
    (.close false 192))))))))))))))))) tree113_12)))))))))))

private def tree113_14 : Tree :=
  .force false 20 (.fork 35 (.force true 3 (.force true 33 (.force false 40 (.fork 133 (.force
    true 5 (.force false 68 (.force true 132 (.force false 160 (.fork 193 (.force true 65
    (.force false 72 (.force true 192 (.close true 0)))) (.force false 195 (.force true 0
    (.close false 72)))))))) (.force false 165 (.fork 162 (.fork 193 (.force true 65 (.force
    false 68 (.force false 72 (.force true 192 (.close true 0))))) (.force false 129 (.force
    true 144 (.force false 195 (.force false 216 (.close true 0)))))) (.force false 130 (.fork
    69 (.force true 65 (.force false 72 (.force false 129 (.force true 136 (.close true 0)))))
    (.force false 68 (.fork 73 (.force true 9 (.force true 65 (.close false 129))) (.force false
    72 (.force true 192 (.force true 0 (.close false 129)))))))))))))) (.force false 34 (.fork
    41 (.force true 9 (.force true 33 (.force false 72 (.fork 145 (.force true 144 (.force false
    136 (.fork 133 (.force true 5 (.force false 68 (.force true 132 (.close true 0)))) (.force
    false 165 (.force true 0 (.close false 68)))))) (.force false 153 (.fork 133 (.force true 5
    (.force false 68 (.force true 132 (.force false 160 (.close true 0))))) (.force false 129
    (.force true 130 (.force false 165 (.force false 198 (.close true 0))))))))))) (.force false
    40 (.fork 69 (.force true 5 (.force true 65 (.force false 72 (.fork 161 (.force true 160
    (.force false 132 (.force true 0 (.close false 129)))) (.force false 165 (.fork 131 (.force
    true 130 (.force false 192 (.close true 0))) (.force false 129 (.force true 136 (.force
    false 195 (.close true 0)))))))))) (.force false 68 (.fork 73 (.force true 9 (.force true 65
    (.fork 145 (.force true 144 (.force false 216 (.force true 0 (.close false 129)))) (.force
    false 153 (.fork 131 (.force true 130 (.force false 192 (.close true 0))) (.force false 129
    (.force true 132 (.force false 195 (.close true 0))))))))) (.force false 72 (.fork 25
    (.force true 9 (.force true 17 (.force true 24 (.fork 37 (.force true 5 (.force true 33
    (.force true 36 (.force false 129 (.force true 130 (.close true 0)))))) (.fork 133 (.force
    true 132 (.force true 0 (.close false 129))) (.fork 161 (.force true 160 (.force true 0
    (.close false 129))) (.force false 129 (.force true 130 (.force false 165 (.close true
    0)))))))))) (.fork 137 (.force true 136 (.fork 37 (.force true 5 (.force true 33 (.force
    true 36 (.force true 0 (.close false 129))))) (.fork 133 (.force true 132 (.force true 0
    (.close false 195))) (.fork 161 (.force true 160 (.force true 0 (.close false 195))) (.force
    false 165 (.force true 0 (.close false 129))))))) (.fork 145 (.force true 144 (.fork 37
    (.force true 5 (.force true 33 (.force true 36 (.force true 0 (.close false 129))))) (.fork
    133 (.force true 132 (.force true 0 (.close false 195))) (.fork 161 (.force true 160 (.force
    true 0 (.close false 195))) (.force false 165 (.force true 0 (.close false 129)))))))
    (.force false 153 (.fork 37 (.force true 5 (.force true 33 (.force true 36 (.force false 129
    (.force true 130 (.close true 0)))))) (.fork 133 (.force true 132 (.force true 0 (.close
    false 129))) (.fork 161 (.force true 160 (.force true 0 (.close false 129))) (.force false
    129 (.force true 130 (.force false 165 (.close true 0)))))))))))))))))))

private def tree113_15 : Tree :=
  .force true 96 (.fork 42 (.force true 10 (.force false 72 (.force true 9 (.force true 65
    (.force false 66 (.force false 68 (.fork 146 (.fork 56 (.force true 48 (.fork 21 (.force
    true 5 (.force true 17 (.force false 129 (.force true 130 (.force false 153 (.close true
    0)))))) (.force false 20 (.fork 145 (.force true 17 (.force true 144 (.force false 136
    (.force true 0 (.close false 129))))) (.force false 153 (.fork 161 (.force true 33 (.force
    true 0 (.close false 129))) (.force false 129 (.force true 130 (.force true 132 (.close
    false 160)))))))))) (.force false 24 (.force false 40 (.fork 21 (.force true 5 (.force true
    17 (.force false 129 (.force true 130 (.close true 0))))) (.fork 52 (.force true 36 (.force
    true 48 (.fork 133 (.force true 0 (.close false 129)) (.force false 132 (.force true 144
    (.force false 165 (.close true 0))))))) (.force false 20 (.force true 144 (.fork 131 (.force
    true 3 (.force true 130 (.force true 0 (.close false 129)))) (.force false 129 (.force true
    132 (.close true 0))))))))))) (.force false 150 (.force false 154 (.fork 19 (.force true 3
    (.force true 17 (.force false 129 (.force false 130 (.force true 132 (.force false 172
    (.close true 0))))))) (.force false 18 (.force true 34 (.force true 48 (.force false 130
    (.force false 40 (.force true 0 (.close false 129))))))))))))))))) (.force false 106 (.force
    true 10 (.fork 50 (.force true 48 (.force false 40 (.force true 9 (.force false 24 (.force
    true 33 (.force false 72 (.fork 21 (.force true 5 (.force true 17 (.force false 68 (.force
    false 129 (.force true 192 (.force false 165 (.force false 226 (.close true 0))))))))
    (.force false 20 (.fork 131 (.force true 3 (.fork 133 (.force true 5 (.force false 68
    (.force true 132 (.force false 160 (.close true 0))))) (.force false 165 (.fork 145 (.force
    true 144 (.force true 0 (.close false 68))) (.force false 129 (.force true 0 (.close false
    68))))))) (.force false 163 (.fork 133 (.force true 5 (.force false 68 (.force true 132
    (.force true 0 (.close false 129))))) (.force false 129 (.force true 144 (.force false 165
    (.close true 0))))))))))))))) (.force false 58 (.force true 48 (.fork 19 (.force true 3
    (.force true 17 (.force false 20 (.force false 34 (.fork 137 (.force true 9 (.force false 40
    (.force false 72 (.force true 136 (.force false 144 (.fork 193 (.force true 65 (.force false
    68 (.force true 192 (.close true 0)))) (.force false 195 (.force true 0 (.close false
    68))))))))) (.force false 153 (.fork 41 (.force true 9 (.force true 33 (.force false 72
    (.force false 129 (.force true 0 (.close false 68)))))) (.force false 40 (.fork 146 (.fork
    193 (.force true 65 (.force false 68 (.force false 72 (.force true 192 (.close true 0)))))
    (.force false 129 (.force true 160 (.force false 195 (.close true 0))))) (.force false 130
    (.fork 69 (.force true 5 (.force true 65 (.force false 72 (.close false 129)))) (.force
    false 68 (.fork 73 (.force true 65 (.force false 129 (.force true 132 (.close true 0))))
    (.force false 72 (.force true 192 (.force true 0 (.close false 129))))))))))))))))) (.force
    false 18 (.fork 21 (.force true 5 (.force true 17 (.force false 68 (.fork 137 (.force true 9
    (.force false 40 (.force false 72 (.force true 136 (.force false 144 (.fork 35 (.force true
    3 (.force true 33 (.force false 129 (.force true 192 (.force false 165 (.force false 226
    (.close true 0))))))) (.force false 34 (.force true 0 (.close false 129))))))))) (.force
    false 153 (.fork 35 (.force true 3 (.force true 33 (.force false 40 (.close false 129))))
    (.force false 34 (.fork 148 (.fork 161 (.force true 33 (.force false 40 (.force true 160
    (.force true 0 (.close false 72))))) (.force false 129 (.force true 130 (.force false 165
    (.close true 0))))) (.force false 132 (.fork 41 (.force true 9 (.force true 33 (.force false
    72 (.force false 129 (.force true 130 (.close true 0)))))) (.force false 40 (.force true 160
    (.force false 129 (.force true 130 (.close true 0))))))))))))))) tree113_14)))))))))

private def tree113_16 : Tree :=
  .force false 20 (.force false 36 (.fork 74 (.force true 10 (.fork 50 (.force true 48 (.fork 25
    (.force true 9 (.force true 17 (.force false 40 (.force false 129 (.force true 160 (.force
    false 201 (.force false 226 (.close true 0)))))))) (.force false 24 (.fork 41 (.force true 9
    (.force true 33 (.force false 129 (.force true 144 (.force false 201 (.close true 0))))))
    (.force false 40 (.fork 131 (.force true 3 (.fork 162 (.force true 160 (.force true 0
    (.close false 129))) (.force false 226 (.force true 0 (.close false 129))))) (.force false
    195 (.fork 146 (.force true 18 (.force true 144 (.force true 0 (.close false 129)))) (.force
    false 130 (.force true 160 (.force true 0 (.close false 129)))))))))))) (.force false 58
    (.force true 48 (.fork 19 (.force true 3 (.force true 17 (.force false 34 (.force false 129
    (.force true 160 (.force false 195 (.close true 0))))))) (.force false 18 (.fork 35 (.force
    true 3 (.force true 33 (.force false 129 (.force true 144 (.force false 195 (.force false
    216 (.close true 0))))))) (.force false 34 (.fork 131 (.force true 130 (.force false 192
    (.force true 0 (.close false 129)))) (.force false 195 (.fork 137 (.force true 9 (.force
    true 0 (.close false 129))) (.force false 129 (.force true 144 (.force true 160 (.force
    false 201 (.close true 0)))))))))))))))) (.force false 66 (.force false 72 (.fork 26 (.force
    true 10 (.fork 162 (.fork 41 (.force true 9 (.force true 33 (.force false 129 (.force true
    130 (.close true 0))))) (.fork 56 (.force true 24 (.force true 48 (.fork 137 (.force true 0
    (.close false 129)) (.force false 136 (.force true 160 (.force false 153 (.close true
    0))))))) (.force false 40 (.force true 160 (.fork 131 (.force true 3 (.force true 130
    (.force true 0 (.close false 129)))) (.force false 129 (.force true 136 (.close true
    0)))))))) (.force false 170 (.fork 35 (.force true 3 (.force true 33 (.force false 129
    (.force false 130 (.force true 136 (.force true 144 (.close true 0))))))) (.force false 34
    (.force true 48 (.force true 18 (.force false 130 (.force true 0 (.close false 129))))))))))
    (.fork 42 (.force true 10 (.fork 146 (.fork 25 (.force true 9 (.force true 17 (.force false
    129 (.force true 130 (.close true 0))))) (.fork 56 (.force true 40 (.force true 48 (.fork
    137 (.force true 0 (.close false 129)) (.force false 136 (.force true 144 (.force false 169
    (.close true 0))))))) (.force false 24 (.force true 144 (.fork 131 (.force true 3 (.force
    true 130 (.force true 0 (.close false 129)))) (.force false 129 (.force true 136 (.close
    true 0)))))))) (.force false 154 (.fork 19 (.force true 3 (.force true 17 (.force false 129
    (.force false 130 (.force true 136 (.force true 160 (.close true 0))))))) (.force false 18
    (.force true 34 (.force true 48 (.force false 130 (.force true 0 (.close false 129))))))))))
    (.fork 50 (.force true 48 (.fork 25 (.force true 9 (.force true 17 (.force false 40 (.force
    false 129 (.force true 160 (.close true 0)))))) (.force false 24 (.fork 41 (.force true 9
    (.force true 33 (.force false 129 (.force true 144 (.close true 0))))) (.force false 40
    (.force true 136 (.fork 131 (.force true 3 (.force true 0 (.close false 129))) (.force false
    129 (.force true 144 (.force true 160 (.close true 0))))))))))) (.force false 58 (.force
    true 48 (.fork 19 (.force true 3 (.force true 17 (.force false 34 (.force false 129 (.force
    true 160 (.close true 0)))))) (.force false 18 (.fork 35 (.force true 3 (.force true 33
    (.force false 129 (.force true 144 (.close true 0))))) (.force false 34 (.force true 130
    (.fork 137 (.force true 9 (.force true 0 (.close false 129))) (.force false 129 (.force true
    144 (.force true 160 (.close true 0)))))))))))))))))))

private def tree113_17 : Tree :=
  .force false 24 (.fork 35 (.force true 3 (.force true 33 (.force false 40 (.force false 66
    (.fork 145 (.force true 144 (.force false 178 (.fork 133 (.force true 5 (.force false 68
    (.force true 132 (.close true 0)))) (.force false 165 (.force true 0 (.close false 68))))))
    (.force false 147 (.fork 133 (.force true 5 (.force false 68 (.force true 132 (.force false
    160 (.close true 0))))) (.force false 129 (.force true 136 (.force false 165 (.close true
    0))))))))))) (.force false 34 (.fork 41 (.force true 9 (.force true 33 (.fork 133 (.force
    true 5 (.force false 68 (.force true 132 (.force false 160 (.fork 67 (.force true 3 (.force
    true 65 (.force false 129 (.force true 144 (.force false 201 (.close true 0)))))) (.force
    false 66 (.force true 0 (.close false 129)))))))) (.force false 165 (.fork 67 (.force true 3
    (.force true 65 (.force false 68 (.close false 129)))) (.force false 66 (.fork 69 (.force
    true 65 (.force false 129 (.force true 130 (.force false 201 (.close true 0))))) (.force
    false 68 (.fork 168 (.force true 0 (.close false 129)) (.force false 136 (.force true 192
    (.force true 0 (.close false 129))))))))))))) (.force false 40 (.fork 67 (.force true 3
    (.force true 65 (.force false 68 (.fork 145 (.force true 144 (.force false 130 (.force true
    0 (.close false 129)))) (.force false 147 (.fork 137 (.force true 136 (.force false 192
    (.close true 0))) (.force false 129 (.force true 132 (.force false 201 (.close true
    0)))))))))) (.force false 66 (.fork 69 (.force true 5 (.force true 65 (.fork 161 (.force
    true 160 (.force false 228 (.force true 0 (.close false 129)))) (.force false 165 (.fork 137
    (.force true 136 (.force false 192 (.close true 0))) (.force false 129 (.force true 130
    (.force false 201 (.close true 0))))))))) (.force false 68 (.fork 19 (.force true 3 (.force
    true 17 (.force true 18 (.fork 37 (.force true 5 (.force true 33 (.force true 36 (.force
    false 129 (.force true 136 (.close true 0)))))) (.fork 133 (.force true 132 (.force true 0
    (.close false 129))) (.fork 161 (.force true 160 (.force true 0 (.close false 129))) (.force
    false 129 (.force true 136 (.force false 165 (.close true 0)))))))))) (.fork 131 (.force
    true 130 (.fork 37 (.force true 5 (.force true 33 (.force true 36 (.force true 0 (.close
    false 129))))) (.fork 133 (.force true 132 (.force true 0 (.close false 201))) (.fork 161
    (.force true 160 (.force true 0 (.close false 201))) (.force false 165 (.force true 0
    (.close false 129))))))) (.fork 145 (.force true 144 (.fork 37 (.force true 5 (.force true
    33 (.force true 36 (.force true 0 (.close false 129))))) (.fork 133 (.force true 132 (.force
    true 0 (.close false 201))) (.fork 161 (.force true 160 (.force true 0 (.close false 201)))
    (.force false 165 (.force true 0 (.close false 129))))))) (.force false 147 (.fork 37
    (.force true 5 (.force true 33 (.force true 36 (.force false 129 (.force true 136 (.close
    true 0)))))) (.fork 133 (.force true 132 (.force true 0 (.close false 129))) (.fork 161
    (.force true 160 (.force true 0 (.close false 129))) (.force false 129 (.force true 136
    (.force false 165 (.close true 0)))))))))))))))))))

private def tree113_18 : Tree :=
  .force true 48 (.fork 26 (.force true 10 (.fork 98 (.force true 96 (.force false 40 (.force
    true 9 (.force false 24 (.force true 33 (.force false 72 (.fork 21 (.force true 5 (.force
    true 17 (.force false 68 (.force false 129 (.force true 192 (.force false 165 (.close true
    0))))))) (.force false 20 (.fork 131 (.force true 3 (.fork 146 (.force true 144 (.fork 133
    (.force true 5 (.force false 68 (.force true 132 (.force false 160 (.close true 0)))))
    (.force false 129 (.force false 165 (.close true 0))))) (.force false 178 (.fork 133 (.force
    true 5 (.force false 68 (.force true 132 (.close true 0)))) (.force false 165 (.force true 0
    (.close false 68))))))) (.force false 163 (.fork 133 (.force true 5 (.force false 68 (.force
    true 132 (.force true 0 (.close false 129))))) (.force false 129 (.force true 144 (.force
    false 165 (.close true 0))))))))))))))) (.force false 106 (.force true 96 (.fork 21 (.force
    true 5 (.force true 17 (.force false 24 (.force false 68 (.fork 131 (.force true 3 (.force
    false 34 (.force false 66 (.force true 130 (.force false 144 (.fork 161 (.force true 33
    (.force false 40 (.force true 160 (.close true 0)))) (.force false 165 (.force true 0
    (.close false 40))))))))) (.force false 147 (.fork 35 (.force true 3 (.force true 33 (.force
    false 40 (.force false 66 (.force false 129 (.force true 136 (.force false 165 (.close true
    0)))))))) (.force false 34 (.fork 148 (.fork 161 (.force true 33 (.force false 40 (.force
    true 160 (.force true 0 (.close false 66))))) (.force false 129 (.force false 165 (.close
    true 0)))) (.force false 132 (.fork 41 (.force true 9 (.force true 33 (.close false 129)))
    (.force false 40 (.force true 160 (.force false 129 (.force true 136 (.force false 202
    (.close true 0))))))))))))))))) (.force false 20 (.fork 25 (.force true 9 (.force true 17
    (.force false 40 (.fork 131 (.force true 3 (.force false 34 (.force false 66 (.force true
    130 (.force false 144 (.fork 69 (.force true 5 (.force true 65 (.force false 129 (.force
    true 160 (.force false 201 (.force false 228 (.close true 0))))))) (.force false 68 (.force
    true 0 (.close false 129))))))))) (.force false 147 (.fork 35 (.force true 3 (.force true 33
    (.force false 66 (.force false 129 (.force true 0 (.close false 68)))))) (.force false 34
    (.fork 67 (.force true 65 (.force false 68 (.force false 129 (.force true 132 (.force false
    201 (.close true 0)))))) (.force false 66 (.fork 69 (.force true 5 (.force true 65 (.close
    false 129))) (.force false 68 (.fork 152 (.force true 0 (.close false 129)) (.force false
    136 (.force true 192 (.force true 0 (.close false 129)))))))))))))))) tree113_17)))))))
    (.force false 24 (.force false 58 (.force true 9 (.force true 10 (.force true 17 (.force
    false 18 (.force false 20 (.fork 104 (.force true 96 (.fork 161 (.force true 33 (.fork 164
    (.fork 67 (.force true 3 (.force true 65 (.force false 68 (.force false 129 (.close true
    132))))) (.force false 66 (.fork 69 (.force true 5 (.force true 65 (.force false 129 (.force
    true 130 (.force false 201 (.close true 0)))))) (.force false 68 (.force true 132 (.force
    true 0 (.close false 129))))))) (.force false 172 (.force false 228 (.fork 67 (.force true 3
    (.force true 65 (.force false 129 (.force false 201 (.close true 0))))) (.force false 66
    (.force true 0 (.close false 129)))))))) (.force false 169 (.fork 162 (.force true 34 (.fork
    67 (.force true 3 (.force true 65 (.force false 68 (.close false 129)))) (.force false 66
    (.force true 130 (.force false 129 (.close true 0)))))) (.force false 160 (.force false 226
    (.force true 36 (.fork 35 (.force true 3 (.force false 129 (.force true 132 (.close true
    0)))) (.force false 163 (.force true 0 (.close false 68))))))))))) (.force false 40 (.force
    false 72 (.fork 194 (.fork 69 (.force true 5 (.force true 65 (.force false 129 (.force true
    130 (.close true 0))))) (.fork 100 (.force true 36 (.force true 96 (.fork 133 (.force true 0
    (.close false 129)) (.force false 132 (.force true 192 (.force false 165 (.close true
    0))))))) (.force false 68 (.force true 192 (.fork 131 (.force true 3 (.force true 130
    (.force true 0 (.close false 129)))) (.force false 129 (.force true 132 (.close true
    0)))))))) (.force false 198 (.fork 67 (.force true 3 (.force true 65 (.force false 129
    (.force false 130 (.force true 132 (.force true 160 (.close true 0))))))) (.force false 66
    (.force true 96 (.force true 34 (.force false 130 (.force true 0 (.close false
    129))))))))))))))))))))

private def tree113_19 : Tree :=
  .force false 18 (.force false 24 (.fork 100 (.force true 96 (.fork 42 (.force true 10 (.fork
    161 (.force true 33 (.fork 164 (.fork 67 (.force true 3 (.force true 65 (.force false 72
    (.force false 129 (.force true 136 (.force false 197 (.close true 0))))))) (.force false 66
    (.fork 193 (.force true 65 (.force false 72 (.force true 192 (.close true 0)))) (.force
    false 197 (.force true 0 (.close false 72)))))) (.force false 132 (.force false 172 (.fork
    67 (.force true 3 (.force true 65 (.force false 72 (.force false 129 (.close true 136)))))
    (.force false 66 (.force true 0 (.close false 72)))))))) (.force false 165 (.fork 162
    (.force true 34 (.fork 67 (.force true 3 (.force true 65 (.force false 72 (.close false
    129)))) (.force false 66 (.force true 130 (.force false 129 (.close true 0)))))) (.force
    false 160 (.force false 226 (.force true 40 (.fork 35 (.force true 3 (.force false 129
    (.force true 136 (.close true 0)))) (.force false 163 (.force true 0 (.close false
    72))))))))))) (.force false 106 (.force true 10 (.fork 35 (.force true 3 (.force true 33
    (.force false 40 (.force false 129 (.force true 136 (.force false 165 (.close true 0)))))))
    (.force false 34 (.fork 161 (.force true 33 (.force false 40 (.force true 160 (.force false
    132 (.force true 0 (.close false 129)))))) (.force false 165 (.fork 41 (.force true 9
    (.force false 129 (.force true 130 (.force false 198 (.close true 0))))) (.force false 40
    (.fork 193 (.force true 65 (.force true 0 (.close false 129))) (.force false 129 (.force
    true 130 (.force true 136 (.close false 192))))))))))))))) (.force false 36 (.force false 68
    (.fork 42 (.force true 10 (.fork 194 (.fork 73 (.force true 9 (.force true 65 (.force false
    129 (.force true 130 (.close true 0))))) (.fork 104 (.force true 40 (.force true 96 (.fork
    137 (.force true 0 (.close false 129)) (.force false 136 (.force true 192 (.force false 169
    (.close true 0))))))) (.force false 72 (.force true 192 (.fork 131 (.force true 3 (.force
    true 130 (.force true 0 (.close false 129)))) (.force false 129 (.force true 136 (.close
    true 0)))))))) (.force false 202 (.fork 67 (.force true 3 (.force true 65 (.force false 129
    (.force false 130 (.force true 136 (.force true 160 (.close true 0))))))) (.force false 66
    (.force true 96 (.force true 34 (.force false 130 (.force true 0 (.close false 129))))))))))
    (.fork 74 (.force true 10 (.fork 162 (.fork 41 (.force true 9 (.force true 33 (.force false
    129 (.force true 130 (.close true 0))))) (.fork 104 (.force true 72 (.force true 96 (.fork
    137 (.force true 0 (.close false 129)) (.force false 136 (.force true 160 (.force false 201
    (.close true 0))))))) (.force false 40 (.force true 160 (.fork 131 (.force true 3 (.force
    true 130 (.force true 0 (.close false 129)))) (.force false 129 (.force true 136 (.close
    true 0)))))))) (.force false 170 (.fork 35 (.force true 3 (.force true 33 (.force false 129
    (.force false 130 (.force true 136 (.force true 192 (.close true 0))))))) (.force false 34
    (.force true 66 (.force true 96 (.force false 130 (.force true 0 (.close false 129))))))))))
    (.fork 98 (.force true 96 (.fork 41 (.force true 9 (.force true 33 (.force false 72 (.force
    false 129 (.force true 192 (.close true 0)))))) (.force false 40 (.fork 73 (.force true 9
    (.force true 65 (.force false 129 (.force true 160 (.close true 0))))) (.force false 72
    (.force true 136 (.fork 131 (.force true 3 (.force true 0 (.close false 129))) (.force false
    129 (.force true 160 (.force true 192 (.close true 0))))))))))) (.force false 106 (.force
    true 96 (.fork 35 (.force true 3 (.force true 33 (.force false 66 (.force false 129 (.force
    true 192 (.close true 0)))))) (.force false 34 (.fork 67 (.force true 3 (.force true 65
    (.force false 129 (.force true 160 (.close true 0))))) (.force false 66 (.force true 130
    (.fork 137 (.force true 9 (.force true 0 (.close false 129))) (.force false 129 (.force true
    160 (.force true 192 (.close true 0)))))))))))))))))))

private def tree113_20 : Tree :=
  .force true 80 (.fork 28 (.force true 12 (.fork 100 tree113_15 (.force false 68 (.force false
    108 (.force true 5 (.force true 65 (.force true 96 (.fork 52 (.force true 48 (.fork 26
    (.force true 10 (.force false 66 (.force false 72 (.fork 145 (.force true 17 (.fork 146
    (.fork 35 (.force true 3 (.force true 33 (.force false 40 (.force false 129 (.force true 136
    (.force false 165 (.close true 0))))))) (.force false 34 (.force true 130 (.fork 137 (.force
    true 9 (.force false 40 (.force true 136 (.close true 0)))) (.force false 129 (.force true 0
    (.close false 40))))))) (.force false 150 (.force false 178 (.fork 161 (.force true 33
    (.force false 40 (.force true 160 (.close true 0)))) (.force false 165 (.force true 0
    (.close false 40)))))))) (.force false 149 (.fork 146 (.force true 18 (.fork 35 (.force true
    3 (.force true 33 (.force false 40 (.close false 129)))) (.force false 34 (.force true 130
    (.force false 129 (.close true 0)))))) (.force false 144 (.force false 178 (.force true 24
    (.fork 19 (.force true 3 (.force false 129 (.force true 136 (.force false 172 (.close true
    0))))) (.force false 147 (.force true 0 (.close false 40))))))))))))) (.force false 58
    (.force true 10 (.force false 66 (.force false 72 (.fork 19 (.force true 3 (.force true 17
    (.force false 24 (.force false 129 (.force true 136 (.force false 149 (.force false 172
    (.close true 0)))))))) (.force false 18 (.fork 145 (.force true 17 (.force false 24 (.force
    true 144 (.force false 132 (.force true 0 (.close false 129)))))) (.force false 149 (.fork
    25 (.force true 9 (.force false 129 (.force true 130 (.close true 0)))) (.force false 24
    (.fork 161 (.force true 33 (.force true 0 (.close false 129))) (.force false 129 (.force
    true 130 (.force true 136 (.close false 160))))))))))))))))) tree113_16)))))))) (.force
    false 92 (.force true 12 (.fork 52 tree113_18 (.force false 20 (.force false 60 (.force true
    5 (.force true 17 (.force true 48 (.fork 26 (.force true 10 (.fork 98 (.force true 96
    (.force false 36 (.force false 68 (.fork 131 (.force true 3 (.fork 137 (.force true 9
    (.force false 40 (.force false 72 (.force true 136 (.force false 144 (.close true 0))))))
    (.force false 153 (.fork 146 (.fork 41 (.force true 9 (.force true 33 (.force false 72
    (.force false 129 (.force true 192 (.close true 0)))))) (.force false 40 (.force true 0
    (.close false 72)))) (.force false 178 (.fork 41 (.force true 9 (.force true 33 (.force
    false 72 (.force false 129 (.force true 192 (.close true 0)))))) (.force false 40 (.force
    true 160 (.force true 0 (.close false 72)))))))))) (.force false 147 (.fork 137 (.force true
    9 (.force false 40 (.force false 72 (.force true 136 (.force true 0 (.close false 129))))))
    (.force false 129 (.force false 153 (.force true 0 (.close false 40)))))))))) (.force false
    106 (.force true 96 (.force false 36 (.force false 68 (.fork 131 (.force true 3 (.force
    false 34 (.force false 66 (.force true 130 (.force false 144 (.force true 0 (.close false
    129))))))) (.force false 147 (.fork 137 (.force true 9 (.fork 35 (.force true 3 (.force true
    33 (.force false 66 (.force false 129 (.force true 192 (.force false 216 (.close true
    0))))))) (.force false 34 (.fork 161 (.force true 160 (.force true 0 (.close false 66)))
    (.force false 129 (.force true 0 (.close false 66))))))) (.force false 129 (.force false 153
    (.force true 0 (.close false 34))))))))))))) tree113_19))))))))))

private def tree113_21 : Tree :=
  .force false 20 (.fork 37 (.force true 5 (.force true 33 (.force false 40 (.fork 131 (.force
    true 3 (.force false 66 (.force true 130 (.force false 160 (.fork 193 (.force true 65
    (.force false 72 (.force true 192 (.close true 0)))) (.force false 197 (.force true 0
    (.close false 72)))))))) (.force false 163 (.fork 67 (.force true 65 (.force false 72
    (.force false 129 (.force true 136 (.force false 197 (.close true 0)))))) (.force false 66
    (.fork 164 (.fork 193 (.force true 65 (.force false 72 (.force true 192 (.close true 0))))
    (.force false 129 (.force true 144 (.force false 197 (.force false 216 (.close true 0))))))
    (.force false 132 (.fork 73 (.force true 9 (.force true 65 (.close false 129))) (.force
    false 72 (.force true 192 (.force true 0 (.close false 129)))))))))))))) (.force false 36
    (.fork 41 (.force true 9 (.force true 33 (.force false 72 (.fork 145 (.force true 144
    (.force false 136 (.fork 131 (.force true 3 (.force false 66 (.force true 130 (.close true
    0)))) (.force false 163 (.force true 0 (.close false 66)))))) (.force false 153 (.fork 131
    (.force true 3 (.force false 66 (.force true 130 (.force false 160 (.close true 0)))))
    (.force false 129 (.force true 132 (.force false 163 (.force false 198 (.close true
    0))))))))))) (.force false 40 (.fork 67 (.force true 3 (.force true 65 (.force false 72
    (.fork 161 (.force true 160 (.force false 130 (.force true 0 (.close false 129)))) (.force
    false 163 (.fork 133 (.force true 132 (.force false 192 (.close true 0))) (.force false 129
    (.force true 136 (.force false 197 (.close true 0)))))))))) (.force false 66 (.fork 73
    (.force true 9 (.force true 65 (.fork 145 (.force true 144 (.force false 216 (.force true 0
    (.close false 129)))) (.force false 153 (.fork 133 (.force true 132 (.force false 192
    (.close true 0))) (.force false 129 (.force true 130 (.force false 197 (.close true
    0))))))))) (.force false 72 (.fork 25 (.force true 9 (.force true 17 (.force true 24 (.fork
    35 (.force true 3 (.force true 33 (.force true 34 (.force false 129 (.force true 132 (.close
    true 0)))))) (.fork 131 (.force true 130 (.force true 0 (.close false 129))) (.fork 161
    (.force true 160 (.force true 0 (.close false 129))) (.force false 129 (.force true 132
    (.force false 163 (.close true 0)))))))))) (.fork 137 (.force true 136 (.fork 35 (.force
    true 3 (.force true 33 (.force true 34 (.force true 0 (.close false 129))))) (.fork 131
    (.force true 130 (.force true 0 (.close false 197))) (.fork 161 (.force true 160 (.force
    true 0 (.close false 197))) (.force false 163 (.force true 0 (.close false 129))))))) (.fork
    145 (.force true 144 (.fork 35 (.force true 3 (.force true 33 (.force true 34 (.force true 0
    (.close false 129))))) (.fork 131 (.force true 130 (.force true 0 (.close false 197)))
    (.fork 161 (.force true 160 (.force true 0 (.close false 197))) (.force false 163 (.force
    true 0 (.close false 129))))))) (.force false 153 (.fork 35 (.force true 3 (.force true 33
    (.force true 34 (.force false 129 (.force true 132 (.close true 0)))))) (.fork 131 (.force
    true 130 (.force true 0 (.close false 129))) (.fork 161 (.force true 160 (.force true 0
    (.close false 129))) (.force false 129 (.force true 132 (.force false 163 (.close true
    0)))))))))))))))))))

private def tree113_22 : Tree :=
  .force true 96 (.fork 44 (.force true 12 (.force false 72 (.force true 9 (.force true 65
    (.force false 66 (.force false 68 (.fork 146 (.fork 56 (.force true 48 (.fork 21 (.force
    true 5 (.force true 17 (.force false 129 (.force true 130 (.force false 153 (.force false
    170 (.close true 0))))))) (.force false 20 (.fork 145 (.force true 17 (.force true 144
    (.force false 136 (.force true 0 (.close false 129))))) (.force false 153 (.fork 161 (.force
    true 33 (.force true 0 (.close false 129))) (.force false 129 (.force true 130 (.force true
    132 (.close false 160)))))))))) (.force false 24 (.force false 40 (.fork 21 (.force true 5
    (.force true 17 (.force false 129 (.force true 130 (.close true 0))))) (.fork 52 (.force
    true 36 (.force true 48 (.fork 133 (.force true 0 (.close false 129)) (.force false 132
    (.force true 144 (.force false 165 (.close true 0))))))) (.force false 20 (.force true 144
    (.fork 131 (.force true 3 (.force true 130 (.force true 0 (.close false 129)))) (.force
    false 129 (.force true 132 (.close true 0))))))))))) (.force false 150 (.fork 19 (.force
    true 3 (.force true 17 (.force false 129 (.force false 130 (.force true 132 (.force false
    153 (.close true 0))))))) (.force false 18 (.force true 34 (.force true 48 (.force false 130
    (.force false 170 (.force false 24 (.force true 0 (.close false 129))))))))))))))))) (.force
    false 108 (.force true 12 (.fork 52 (.force true 48 (.force false 40 (.force true 9 (.force
    false 24 (.force true 33 (.force false 72 (.fork 19 (.force true 3 (.force true 17 (.force
    false 66 (.force false 129 (.force true 192 (.force false 163 (.force false 228 (.close true
    0)))))))) (.force false 18 (.fork 131 (.force true 3 (.force false 66 (.force true 130
    (.force false 160 (.force true 0 (.close false 129)))))) (.force false 163 (.fork 133
    (.force true 5 (.fork 145 (.force true 144 (.force true 0 (.close false 66))) (.force false
    129 (.force true 0 (.close false 66))))) (.force false 129 (.force true 144 (.force false
    165 (.close true 0))))))))))))))) (.force false 60 (.force true 48 (.fork 19 (.force true 3
    (.force true 17 (.force false 20 (.force false 66 (.fork 137 (.force true 9 (.force false 40
    (.force false 72 (.force true 136 (.force false 144 (.fork 161 (.force true 33 (.force false
    36 (.force true 160 (.close true 0)))) (.force false 163 (.force true 0 (.close false
    36))))))))) (.force false 153 (.fork 146 (.fork 161 (.force true 33 (.force false 36 (.force
    false 40 (.force true 160 (.force true 0 (.close false 72)))))) (.force false 129 (.force
    false 163 (.force true 0 (.close false 36))))) (.force false 130 (.fork 37 (.force true 5
    (.force true 33 (.force false 40 (.close false 129)))) (.force false 36 (.fork 41 (.force
    true 9 (.force true 33 (.force false 72 (.force false 129 (.force true 132 (.close true
    0)))))) (.force false 40 (.force true 160 (.force false 129 (.force true 132 (.close true
    0)))))))))))))))) (.force false 18 (.fork 21 (.force true 5 (.force true 17 (.force false 36
    (.fork 137 (.force true 9 (.force false 40 (.force false 72 (.force true 136 (.force false
    144 (.fork 67 (.force true 3 (.force true 65 (.force false 129 (.force true 160 (.force
    false 197 (.close true 0)))))) (.force false 66 (.force true 0 (.close false 129)))))))))
    (.force false 153 (.fork 41 (.force true 9 (.force true 33 (.force false 72 (.force false
    129 (.force true 0 (.close false 66)))))) (.force false 40 (.fork 67 (.force true 3 (.force
    true 65 (.force false 72 (.close false 129)))) (.force false 66 (.fork 148 (.fork 193
    (.force true 65 (.force false 72 (.force true 192 (.close true 0)))) (.force false 129
    (.force true 130 (.force false 197 (.close true 0))))) (.force false 132 (.fork 73 (.force
    true 65 (.force false 129 (.force true 130 (.close true 0)))) (.force false 72 (.force true
    192 (.force true 0 (.close false 129)))))))))))))))) tree113_21)))))))))

private def tree113_23 : Tree :=
  .force false 18 (.force false 34 (.fork 76 (.force true 12 (.fork 52 (.force true 48 (.fork 25
    (.force true 9 (.force true 17 (.force false 40 (.force false 129 (.force true 160 (.force
    false 201 (.force false 228 (.close true 0)))))))) (.force false 24 (.fork 41 (.force true 9
    (.force true 33 (.force false 129 (.force true 144 (.force false 201 (.close true 0))))))
    (.force false 40 (.fork 133 (.force true 5 (.fork 164 (.force true 160 (.force true 0
    (.close false 129))) (.force false 228 (.force true 0 (.close false 129))))) (.force false
    197 (.fork 148 (.force true 20 (.force true 144 (.force true 0 (.close false 129)))) (.force
    false 132 (.force true 160 (.force true 0 (.close false 129)))))))))))) (.force false 60
    (.force true 48 (.fork 21 (.force true 5 (.force true 17 (.force false 36 (.force false 129
    (.force true 160 (.force false 197 (.close true 0))))))) (.force false 20 (.fork 37 (.force
    true 5 (.force true 33 (.force false 129 (.force true 144 (.force false 197 (.force false
    216 (.close true 0))))))) (.force false 36 (.fork 133 (.force true 132 (.force false 192
    (.force true 0 (.close false 129)))) (.force false 197 (.fork 137 (.force true 9 (.force
    true 0 (.close false 129))) (.force false 129 (.force true 144 (.force true 160 (.force
    false 201 (.close true 0)))))))))))))))) (.force false 68 (.force false 72 (.fork 28 (.force
    true 12 (.fork 164 (.fork 41 (.force true 9 (.force true 33 (.force false 129 (.force true
    132 (.close true 0))))) (.fork 56 (.force true 24 (.force true 48 (.fork 137 (.force true 0
    (.close false 129)) (.force false 136 (.force true 160 (.force false 153 (.close true
    0))))))) (.force false 40 (.force true 160 (.fork 133 (.force true 5 (.force true 132
    (.force true 0 (.close false 129)))) (.force false 129 (.force true 136 (.close true
    0)))))))) (.force false 172 (.fork 37 (.force true 5 (.force true 33 (.force false 129
    (.force false 132 (.force true 136 (.force true 144 (.close true 0))))))) (.force false 36
    (.force true 48 (.force true 20 (.force false 132 (.force true 0 (.close false 129))))))))))
    (.fork 44 (.force true 12 (.fork 148 (.fork 25 (.force true 9 (.force true 17 (.force false
    129 (.force true 132 (.close true 0))))) (.fork 56 (.force true 40 (.force true 48 (.fork
    137 (.force true 0 (.close false 129)) (.force false 136 (.force true 144 (.force false 169
    (.close true 0))))))) (.force false 24 (.force true 144 (.fork 133 (.force true 5 (.force
    true 132 (.force true 0 (.close false 129)))) (.force false 129 (.force true 136 (.close
    true 0)))))))) (.force false 156 (.fork 21 (.force true 5 (.force true 17 (.force false 129
    (.force false 132 (.force true 136 (.force true 160 (.close true 0))))))) (.force false 20
    (.force true 36 (.force true 48 (.force false 132 (.force true 0 (.close false 129))))))))))
    (.fork 52 (.force true 48 (.fork 25 (.force true 9 (.force true 17 (.force false 40 (.force
    false 129 (.force true 160 (.close true 0)))))) (.force false 24 (.fork 41 (.force true 9
    (.force true 33 (.force false 129 (.force true 144 (.close true 0))))) (.force false 40
    (.force true 136 (.fork 133 (.force true 5 (.force true 0 (.close false 129))) (.force false
    129 (.force true 144 (.force true 160 (.close true 0))))))))))) (.force false 60 (.force
    true 48 (.fork 21 (.force true 5 (.force true 17 (.force false 36 (.force false 129 (.force
    true 160 (.close true 0)))))) (.force false 20 (.fork 37 (.force true 5 (.force true 33
    (.force false 129 (.force true 144 (.close true 0))))) (.force false 36 (.force true 132
    (.fork 137 (.force true 9 (.force true 0 (.close false 129))) (.force false 129 (.force true
    144 (.force true 160 (.close true 0)))))))))))))))))))

private def tree113_24 : Tree :=
  .force false 24 (.fork 37 (.force true 5 (.force true 33 (.force false 40 (.force false 68
    (.fork 145 (.force true 144 (.force false 180 (.fork 131 (.force true 3 (.force false 66
    (.force true 130 (.close true 0)))) (.force false 163 (.force true 0 (.close false 66))))))
    (.force false 149 (.fork 131 (.force true 3 (.force false 66 (.force true 130 (.force false
    160 (.close true 0))))) (.force false 129 (.force true 136 (.force false 163 (.close true
    0))))))))))) (.force false 36 (.fork 41 (.force true 9 (.force true 33 (.fork 131 (.force
    true 3 (.force false 66 (.force true 130 (.force false 160 (.fork 69 (.force true 5 (.force
    true 65 (.force false 129 (.force true 144 (.force false 201 (.close true 0)))))) (.force
    false 68 (.force true 0 (.close false 129)))))))) (.force false 163 (.fork 67 (.force true
    65 (.force false 68 (.force false 129 (.force true 132 (.force false 201 (.close true
    0)))))) (.force false 66 (.fork 69 (.force true 5 (.force true 65 (.close false 129)))
    (.force false 68 (.fork 168 (.force true 0 (.close false 129)) (.force false 136 (.force
    true 192 (.force true 0 (.close false 129))))))))))))) (.force false 40 (.fork 67 (.force
    true 3 (.force true 65 (.force false 68 (.fork 161 (.force true 160 (.force false 226
    (.force true 0 (.close false 129)))) (.force false 163 (.fork 137 (.force true 136 (.force
    false 192 (.close true 0))) (.force false 129 (.force true 132 (.force false 201 (.close
    true 0)))))))))) (.force false 66 (.fork 69 (.force true 5 (.force true 65 (.fork 145
    (.force true 144 (.force false 132 (.force true 0 (.close false 129)))) (.force false 149
    (.fork 137 (.force true 136 (.force false 192 (.close true 0))) (.force false 129 (.force
    true 130 (.force false 201 (.close true 0))))))))) (.force false 68 (.fork 21 (.force true 5
    (.force true 17 (.force true 20 (.fork 35 (.force true 3 (.force true 33 (.force true 34
    (.force false 129 (.force true 136 (.close true 0)))))) (.fork 131 (.force true 130 (.force
    true 0 (.close false 129))) (.fork 161 (.force true 160 (.force true 0 (.close false 129)))
    (.force false 129 (.force true 136 (.force false 163 (.close true 0)))))))))) (.fork 133
    (.force true 132 (.fork 35 (.force true 3 (.force true 33 (.force true 34 (.force true 0
    (.close false 129))))) (.fork 131 (.force true 130 (.force true 0 (.close false 201)))
    (.fork 161 (.force true 160 (.force true 0 (.close false 201))) (.force false 163 (.force
    true 0 (.close false 129))))))) (.fork 145 (.force true 144 (.fork 35 (.force true 3 (.force
    true 33 (.force true 34 (.force true 0 (.close false 129))))) (.fork 131 (.force true 130
    (.force true 0 (.close false 201))) (.fork 161 (.force true 160 (.force true 0 (.close false
    201))) (.force false 163 (.force true 0 (.close false 129))))))) (.force false 149 (.fork 35
    (.force true 3 (.force true 33 (.force true 34 (.force false 129 (.force true 136 (.close
    true 0)))))) (.fork 131 (.force true 130 (.force true 0 (.close false 129))) (.fork 161
    (.force true 160 (.force true 0 (.close false 129))) (.force false 129 (.force true 136
    (.force false 163 (.close true 0)))))))))))))))))))

private def tree113_25 : Tree :=
  .force true 48 (.fork 28 (.force true 12 (.fork 100 (.force true 96 (.force false 40 (.force
    true 9 (.force false 24 (.force true 33 (.force false 72 (.fork 19 (.force true 3 (.force
    true 17 (.force false 66 (.force false 129 (.force true 192 (.force false 163 (.close true
    0))))))) (.force false 18 (.fork 131 (.force true 3 (.force false 66 (.force true 130
    (.force false 160 (.force true 0 (.close false 129)))))) (.force false 163 (.fork 133
    (.force true 5 (.fork 148 (.force true 144 (.force true 0 (.close false 66))) (.force false
    180 (.force true 0 (.close false 66))))) (.force false 129 (.force true 144 (.force false
    165 (.close true 0))))))))))))))) (.force false 108 (.force true 96 (.fork 19 (.force true 3
    (.force true 17 (.force false 24 (.force false 66 (.fork 133 (.force true 5 (.force false 36
    (.force false 68 (.force true 132 (.force false 144 (.fork 161 (.force true 33 (.force false
    40 (.force true 160 (.close true 0)))) (.force false 163 (.force true 0 (.close false
    40))))))))) (.force false 149 (.fork 146 (.fork 161 (.force true 33 (.force false 36 (.force
    false 40 (.force true 160 (.force true 0 (.close false 68)))))) (.force false 129 (.force
    false 163 (.force true 0 (.close false 36))))) (.force false 130 (.fork 37 (.force true 5
    (.force true 33 (.force false 40 (.force false 68 (.force false 129 (.force true 136 (.close
    true 0))))))) (.force false 36 (.fork 41 (.force true 9 (.force true 33 (.close false 129)))
    (.force false 40 (.force true 160 (.force false 129 (.force true 136 (.force false 204
    (.close true 0))))))))))))))))) (.force false 18 (.fork 25 (.force true 9 (.force true 17
    (.force false 40 (.fork 133 (.force true 5 (.force false 36 (.force false 68 (.force true
    132 (.force false 144 (.fork 67 (.force true 3 (.force true 65 (.force false 129 (.force
    true 160 (.force false 201 (.force false 226 (.close true 0))))))) (.force false 66 (.force
    true 0 (.close false 129))))))))) (.force false 149 (.fork 37 (.force true 5 (.force true 33
    (.force false 68 (.force false 129 (.force true 0 (.close false 66)))))) (.force false 36
    (.fork 67 (.force true 3 (.force true 65 (.force false 68 (.close false 129)))) (.force
    false 66 (.fork 69 (.force true 65 (.force false 129 (.force true 130 (.force false 201
    (.close true 0))))) (.force false 68 (.fork 152 (.force true 0 (.close false 129)) (.force
    false 136 (.force true 192 (.force true 0 (.close false 129))))))))))))))))
    tree113_24))))))) (.force false 24 (.force false 60 (.force true 9 (.force true 12 (.force
    true 17 (.force false 18 (.force false 20 (.fork 104 (.force true 96 (.fork 161 (.force true
    33 (.fork 162 (.fork 67 (.force true 3 (.force true 65 (.force false 68 (.force false 129
    (.force true 132 (.force false 201 (.close true 0))))))) (.force false 66 (.force true 130
    (.fork 133 (.force true 5 (.force false 68 (.force true 132 (.close true 0)))) (.force false
    129 (.force true 0 (.close false 68))))))) (.force false 170 (.force false 226 (.fork 69
    (.force true 5 (.force true 65 (.force false 129 (.force false 201 (.close true 0)))))
    (.force false 68 (.force true 0 (.close false 129)))))))) (.force false 169 (.fork 162
    (.force true 34 (.fork 67 (.force true 3 (.force true 65 (.force false 68 (.close false
    129)))) (.force false 66 (.force true 130 (.force false 129 (.close true 0)))))) (.force
    false 160 (.force false 226 (.force true 36 (.fork 35 (.force true 3 (.force false 129
    (.force true 132 (.force false 204 (.close true 0))))) (.force false 163 (.force true 0
    (.close false 68))))))))))) (.force false 40 (.force false 72 (.fork 194 (.fork 69 (.force
    true 5 (.force true 65 (.force false 129 (.force true 130 (.close true 0))))) (.fork 100
    (.force true 36 (.force true 96 (.fork 133 (.force true 0 (.close false 129)) (.force false
    132 (.force true 192 (.force false 165 (.close true 0))))))) (.force false 68 (.force true
    192 (.fork 131 (.force true 3 (.force true 130 (.force true 0 (.close false 129)))) (.force
    false 129 (.force true 132 (.close true 0)))))))) (.force false 198 (.fork 67 (.force true 3
    (.force true 65 (.force false 129 (.force false 130 (.force true 132 (.force true 160
    (.close true 0))))))) (.force false 66 (.force true 96 (.force true 34 (.force false 130
    (.force true 0 (.close false 129))))))))))))))))))))

private def tree113_26 : Tree :=
  .force false 20 (.force false 24 (.fork 98 (.force true 96 (.fork 44 (.force true 12 (.fork
    161 (.force true 33 (.fork 162 (.fork 193 (.force true 65 (.force false 68 (.force false 72
    (.force true 192 (.close true 0))))) (.force false 195 (.fork 133 (.force true 5 (.force
    false 68 (.force true 132 (.close true 0)))) (.force false 129 (.force true 0 (.close false
    68)))))) (.force false 130 (.force false 170 (.fork 69 (.force true 5 (.force true 65
    (.force false 72 (.force false 129 (.close true 136))))) (.force false 68 (.force true 0
    (.close false 72)))))))) (.force false 163 (.fork 164 (.force true 36 (.fork 193 (.force
    true 65 (.force false 68 (.force false 72 (.force true 132 (.force true 192 (.close true
    0)))))) (.force false 129 (.force true 132 (.force false 192 (.close true 0)))))) (.force
    false 160 (.force false 228 (.force true 40 (.fork 37 (.force true 5 (.force false 129
    (.force true 136 (.close true 0)))) (.force false 165 (.force true 0 (.close false
    72))))))))))) (.force false 108 (.force true 12 (.fork 161 (.force true 33 (.force false 36
    (.force false 40 (.force true 160 (.force false 130 (.force true 0 (.close false 129)))))))
    (.force false 163 (.fork 37 (.force true 5 (.force true 33 (.force false 40 (.force false
    129 (.force true 136 (.close true 0)))))) (.force false 36 (.fork 41 (.force true 9 (.force
    false 129 (.force true 132 (.force false 198 (.close true 0))))) (.force false 40 (.fork 193
    (.force true 65 (.force true 0 (.close false 129))) (.force false 129 (.force true 132
    (.force true 136 (.close false 192))))))))))))))) (.force false 34 (.force false 66 (.fork
    44 (.force true 12 (.fork 196 (.fork 73 (.force true 9 (.force true 65 (.force false 129
    (.force true 132 (.close true 0))))) (.fork 104 (.force true 40 (.force true 96 (.fork 137
    (.force true 0 (.close false 129)) (.force false 136 (.force true 192 (.force false 169
    (.close true 0))))))) (.force false 72 (.force true 192 (.fork 133 (.force true 5 (.force
    true 132 (.force true 0 (.close false 129)))) (.force false 129 (.force true 136 (.close
    true 0)))))))) (.force false 204 (.fork 69 (.force true 5 (.force true 65 (.force false 129
    (.force false 132 (.force true 136 (.force true 160 (.close true 0))))))) (.force false 68
    (.force true 96 (.force true 36 (.force false 132 (.force true 0 (.close false 129))))))))))
    (.fork 76 (.force true 12 (.fork 164 (.fork 41 (.force true 9 (.force true 33 (.force false
    129 (.force true 132 (.close true 0))))) (.fork 104 (.force true 72 (.force true 96 (.fork
    137 (.force true 0 (.close false 129)) (.force false 136 (.force true 160 (.force false 201
    (.close true 0))))))) (.force false 40 (.force true 160 (.fork 133 (.force true 5 (.force
    true 132 (.force true 0 (.close false 129)))) (.force false 129 (.force true 136 (.close
    true 0)))))))) (.force false 172 (.fork 37 (.force true 5 (.force true 33 (.force false 129
    (.force false 132 (.force true 136 (.force true 192 (.close true 0))))))) (.force false 36
    (.force true 68 (.force true 96 (.force false 132 (.force true 0 (.close false 129))))))))))
    (.fork 100 (.force true 96 (.fork 41 (.force true 9 (.force true 33 (.force false 72 (.force
    false 129 (.force true 192 (.close true 0)))))) (.force false 40 (.fork 73 (.force true 9
    (.force true 65 (.force false 129 (.force true 160 (.close true 0))))) (.force false 72
    (.force true 136 (.fork 133 (.force true 5 (.force true 0 (.close false 129))) (.force false
    129 (.force true 160 (.force true 192 (.close true 0))))))))))) (.force false 108 (.force
    true 96 (.fork 37 (.force true 5 (.force true 33 (.force false 68 (.force false 129 (.force
    true 192 (.close true 0)))))) (.force false 36 (.fork 69 (.force true 5 (.force true 65
    (.force false 129 (.force true 160 (.close true 0))))) (.force false 68 (.force true 132
    (.fork 137 (.force true 9 (.force true 0 (.close false 129))) (.force false 129 (.force true
    160 (.force true 192 (.close true 0)))))))))))))))))))

private def tree113_27 : Tree :=
  .force false 86 (.force true 80 (.fork 26 (.force true 10 (.fork 98 tree113_22 (.force false
    66 (.force false 106 (.force true 3 (.force true 65 (.force true 96 (.fork 50 (.force true
    48 (.fork 28 (.force true 12 (.force false 68 (.force false 72 (.fork 145 (.force true 17
    (.fork 146 (.fork 161 (.force true 33 (.force false 36 (.force false 40 (.force true 160
    (.close true 0))))) (.force false 163 (.fork 133 (.force true 5 (.force false 36 (.force
    true 132 (.close true 0)))) (.force false 129 (.force true 0 (.close false 36)))))) (.force
    false 130 (.force false 150 (.fork 37 (.force true 5 (.force true 33 (.force false 40
    (.force false 129 (.force true 136 (.close true 0)))))) (.force false 36 (.force true 132
    (.force true 0 (.close false 40))))))))) (.force false 147 (.fork 148 (.force true 20 (.fork
    161 (.force true 33 (.force false 36 (.force false 40 (.force true 132 (.force true 160
    (.close true 0)))))) (.force false 129 (.force true 132 (.force false 160 (.close true
    0)))))) (.force false 144 (.force false 180 (.force true 24 (.fork 21 (.force true 5 (.force
    false 129 (.force true 136 (.force false 170 (.close true 0))))) (.force false 149 (.force
    true 0 (.close false 40))))))))))))) (.force false 60 (.force true 12 (.force false 68
    (.force false 72 (.fork 145 (.force true 17 (.force false 20 (.force false 24 (.force true
    144 (.force false 130 (.force true 0 (.close false 129))))))) (.force false 147 (.fork 21
    (.force true 5 (.force true 17 (.force false 24 (.force false 129 (.force true 136 (.force
    false 170 (.close true 0))))))) (.force false 20 (.fork 25 (.force true 9 (.force false 129
    (.force true 132 (.close true 0)))) (.force false 24 (.fork 161 (.force true 33 (.force true
    0 (.close false 129))) (.force false 129 (.force true 132 (.force true 136 (.close false
    160))))))))))))))))) tree113_23)))))))) (.force false 90 (.force true 10 (.fork 50
    tree113_25 (.force false 18 (.force false 58 (.force true 3 (.force true 17 (.force true 48
    (.fork 28 (.force true 12 (.fork 100 (.force true 96 (.force false 34 (.force false 66
    (.fork 133 (.force true 5 (.fork 137 (.force true 9 (.force false 40 (.force false 72
    (.force true 136 (.force false 144 (.close true 0)))))) (.force false 153 (.fork 148 (.fork
    41 (.force true 9 (.force true 33 (.force false 72 (.force false 129 (.force true 192
    (.close true 0)))))) (.force false 40 (.force true 0 (.close false 72)))) (.force false 180
    (.fork 41 (.force true 9 (.force true 33 (.force false 72 (.force false 129 (.force true 192
    (.close true 0)))))) (.force false 40 (.force true 160 (.force true 0 (.close false
    72)))))))))) (.force false 149 (.fork 137 (.force true 9 (.force false 40 (.force false 72
    (.force true 136 (.force true 0 (.close false 129)))))) (.force false 129 (.force false 153
    (.force true 0 (.close false 40)))))))))) (.force false 108 (.force true 96 (.force false 34
    (.force false 66 (.fork 133 (.force true 5 (.force false 36 (.force false 68 (.force true
    132 (.force false 144 (.force true 0 (.close false 129))))))) (.force false 149 (.fork 137
    (.force true 9 (.fork 37 (.force true 5 (.force true 33 (.force false 68 (.force false 129
    (.force true 192 (.force false 216 (.close true 0))))))) (.force false 36 (.fork 161 (.force
    true 160 (.force true 0 (.close false 68))) (.force false 129 (.force true 0 (.close false
    68))))))) (.force false 129 (.force false 153 (.force true 0 (.close false 36)))))))))))))
    tree113_26)))))))))))

private def tree113_28 : Tree :=
  .force false 20 (.fork 37 (.force true 5 (.force true 33 (.force false 40 (.fork 131 (.force
    true 3 (.force false 66 (.force true 130 (.force false 160 (.fork 193 (.force true 65
    (.force false 72 (.force true 192 (.close true 0)))) (.force false 197 (.force true 0
    (.close false 72)))))))) (.force false 163 (.fork 67 (.force true 65 (.force false 72
    (.force false 129 (.force true 136 (.force false 197 (.close true 0)))))) (.force false 66
    (.fork 164 (.fork 193 (.force true 65 (.force false 72 (.force true 192 (.close true 0))))
    (.force false 129 (.force true 144 (.force false 197 (.close true 0))))) (.force false 132
    (.fork 73 (.force true 9 (.force true 65 (.close false 129))) (.force false 72 (.force true
    192 (.force true 0 (.close false 129)))))))))))))) (.force false 36 (.fork 41 (.force true 9
    (.force true 33 (.force false 72 (.fork 145 (.force true 144 (.force false 184 (.fork 131
    (.force true 3 (.force false 66 (.force true 130 (.close true 0)))) (.force false 163
    (.force true 0 (.close false 66)))))) (.force false 153 (.fork 131 (.force true 3 (.force
    false 66 (.force true 130 (.force false 160 (.close true 0))))) (.force false 129 (.force
    true 132 (.force false 163 (.close true 0)))))))))) (.force false 40 (.fork 67 (.force true
    3 (.force true 65 (.force false 72 (.fork 161 (.force true 160 (.force false 226 (.force
    true 0 (.close false 129)))) (.force false 163 (.fork 133 (.force true 132 (.force false 192
    (.close true 0))) (.force false 129 (.force true 136 (.force false 197 (.close true
    0)))))))))) (.force false 66 (.fork 73 (.force true 9 (.force true 65 (.fork 145 (.force
    true 144 (.force false 136 (.force true 0 (.close false 129)))) (.force false 153 (.fork 133
    (.force true 132 (.force false 192 (.close true 0))) (.force false 129 (.force true 130
    (.force false 197 (.close true 0))))))))) (.force false 72 (.fork 25 (.force true 9 (.force
    true 17 (.force true 24 (.fork 35 (.force true 3 (.force true 33 (.force true 34 (.force
    false 129 (.force true 132 (.close true 0)))))) (.fork 131 (.force true 130 (.force true 0
    (.close false 129))) (.fork 161 (.force true 160 (.force true 0 (.close false 129))) (.force
    false 129 (.force true 132 (.force false 163 (.close true 0)))))))))) (.fork 137 (.force
    true 136 (.fork 35 (.force true 3 (.force true 33 (.force true 34 (.force true 0 (.close
    false 129))))) (.fork 131 (.force true 130 (.force true 0 (.close false 197))) (.fork 161
    (.force true 160 (.force true 0 (.close false 197))) (.force false 163 (.force true 0
    (.close false 129))))))) (.fork 145 (.force true 144 (.fork 35 (.force true 3 (.force true
    33 (.force true 34 (.force true 0 (.close false 129))))) (.fork 131 (.force true 130 (.force
    true 0 (.close false 197))) (.fork 161 (.force true 160 (.force true 0 (.close false 197)))
    (.force false 163 (.force true 0 (.close false 129))))))) (.force false 153 (.fork 35
    (.force true 3 (.force true 33 (.force true 34 (.force false 129 (.force true 132 (.close
    true 0)))))) (.fork 131 (.force true 130 (.force true 0 (.close false 129))) (.fork 161
    (.force true 160 (.force true 0 (.close false 129))) (.force false 129 (.force true 132
    (.force false 163 (.close true 0)))))))))))))))))))

private def tree113_29 : Tree :=
  .force true 96 (.fork 42 (.force true 10 (.fork 82 (.force true 80 (.force false 72 (.force
    true 9 (.force false 24 (.force false 40 (.force true 65 (.fork 21 (.force true 5 (.force
    true 17 (.force false 36 (.force false 129 (.force true 160 (.force false 197 (.force false
    226 (.close true 0)))))))) (.force false 20 (.fork 37 (.force true 5 (.force true 33 (.force
    false 129 (.force true 144 (.force false 197 (.force true 0 (.close false 66))))))) (.force
    false 36 (.fork 70 (.force true 6 (.fork 131 (.force true 3 (.fork 162 (.force true 160
    (.force true 0 (.close false 129))) (.force false 226 (.force true 0 (.close false 129)))))
    (.force false 195 (.fork 146 (.force true 18 (.force true 144 (.force true 0 (.close false
    129)))) (.force false 130 (.force true 160 (.force true 0 (.close false 129)))))))) (.force
    false 66 (.force false 68 (.force true 132 (.fork 131 (.force true 3 (.force true 0 (.close
    false 129))) (.force false 129 (.force true 144 (.force true 160 (.close true
    0))))))))))))))))))) (.force false 90 (.force true 80 (.force false 86 (.force true 6 (.fork
    19 (.force true 3 (.force true 17 (.force false 20 (.force false 66 (.fork 137 (.force true
    9 (.force false 40 (.force false 72 (.force true 136 (.force false 144 (.fork 161 (.force
    true 33 (.force false 36 (.force true 160 (.close true 0)))) (.force false 163 (.force true
    0 (.close false 36))))))))) (.force false 153 (.fork 146 (.fork 161 (.force true 33 (.force
    false 36 (.force false 40 (.force true 160 (.force true 0 (.close false 72)))))) (.force
    false 129 (.force false 163 (.force true 0 (.close false 36))))) (.force false 130 (.fork 37
    (.force true 5 (.force true 33 (.force false 40 (.close false 129)))) (.force false 36
    (.fork 41 (.force true 9 (.force true 33 (.force false 72 (.force false 129 (.force true 132
    (.close true 0)))))) (.force false 40 (.force true 160 (.force false 129 (.force true 132
    (.force false 204 (.close true 0))))))))))))))))) (.force false 18 (.fork 21 (.force true 5
    (.force true 17 (.force false 36 (.fork 137 (.force true 9 (.force false 40 (.force false 72
    (.force true 136 (.force false 144 (.fork 67 (.force true 3 (.force true 65 (.force false
    129 (.force true 160 (.force false 197 (.force false 226 (.close true 0))))))) (.force false
    66 (.force true 0 (.close false 129))))))))) (.force false 153 (.fork 41 (.force true 9
    (.force true 33 (.force false 72 (.force false 129 (.force true 0 (.close false 66))))))
    (.force false 40 (.fork 67 (.force true 3 (.force true 65 (.force false 72 (.close false
    129)))) (.force false 66 (.fork 148 (.fork 193 (.force true 65 (.force false 72 (.force true
    192 (.close true 0)))) (.force false 129 (.force true 130 (.force false 197 (.close true
    0))))) (.force false 132 (.fork 73 (.force true 65 (.force false 129 (.force true 130
    (.close true 0)))) (.force false 72 (.force true 192 (.force true 0 (.close false
    129)))))))))))))))) tree113_28))))))))) (.force false 40 (.force false 106 (.force true 9
    (.force true 10 (.force true 33 (.force false 34 (.force false 36 (.fork 88 (.force true 80
    (.force false 86 (.force true 6 (.fork 19 (.force true 3 (.force true 17 (.force false 20
    (.force false 129 (.force true 132 (.force false 153 (.force false 204 (.close true
    0)))))))) (.force false 18 (.fork 21 (.force true 5 (.force true 17 (.force false 129
    (.force true 130 (.force false 153 (.close true 0)))))) (.force false 20 (.fork 145 (.force
    true 144 (.force false 136 (.force true 0 (.close false 129)))) (.force false 153 (.fork 193
    (.force true 65 (.force true 0 (.close false 129))) (.force false 129 (.force true 130
    (.force true 132 (.close false 192)))))))))))))) (.force false 24 (.force false 72 (.fork 70
    (.force true 6 (.fork 146 (.fork 21 (.force true 5 (.force true 17 (.force false 129 (.force
    true 130 (.close true 0))))) (.fork 84 (.force true 68 (.force true 80 (.fork 133 (.force
    true 0 (.close false 129)) (.force false 132 (.force true 144 (.force false 197 (.close true
    0))))))) (.force false 20 (.force true 144 (.fork 131 (.force true 3 (.force true 130
    (.force true 0 (.close false 129)))) (.force false 129 (.force true 132 (.close true
    0)))))))) (.force false 150 (.fork 19 (.force true 3 (.force true 17 (.force false 129
    (.force false 130 (.force true 132 (.force true 192 (.close true 0))))))) (.force false 18
    (.force true 66 (.force true 80 (.force false 130 (.force true 0 (.close false 129))))))))))
    (.fork 82 (.force true 80 (.fork 21 (.force true 5 (.force true 17 (.force false 68 (.force
    false 129 (.force true 192 (.close true 0)))))) (.force false 20 (.fork 69 (.force true 5
    (.force true 65 (.force false 129 (.force true 144 (.close true 0))))) (.force false 68
    (.force true 132 (.fork 131 (.force true 3 (.force true 0 (.close false 129))) (.force false
    129 (.force true 144 (.force true 192 (.close true 0))))))))))) (.force false 86 (.force
    true 80 (.fork 19 (.force true 3 (.force true 17 (.force false 66 (.force false 129 (.force
    true 192 (.close true 0)))))) (.force false 18 (.fork 67 (.force true 3 (.force true 65
    (.force false 129 (.force true 144 (.close true 0))))) (.force false 66 (.force true 130
    (.fork 133 (.force true 5 (.force true 0 (.close false 129))) (.force false 129 (.force true
    144 (.force true 192 (.close true 0)))))))))))))))))))))))))

private def tree113_30 : Tree :=
  .force false 20 (.force false 68 (.fork 42 (.force true 10 (.fork 82 (.force true 80 (.fork 25
    (.force true 9 (.force true 17 (.force false 72 (.force false 129 (.force true 192 (.force
    false 169 (.force false 226 (.close true 0)))))))) (.force false 24 (.fork 131 (.force true
    3 (.fork 137 (.force true 9 (.force false 72 (.force true 136 (.force false 160 (.close true
    0))))) (.force false 169 (.fork 145 (.force true 144 (.force true 0 (.close false 72)))
    (.force false 129 (.force true 0 (.close false 72))))))) (.force false 163 (.fork 137
    (.force true 9 (.force false 72 (.force true 136 (.force true 0 (.close false 129)))))
    (.force false 129 (.force true 144 (.force false 169 (.close true 0)))))))))) (.force false
    90 (.force true 80 (.fork 19 (.force true 3 (.force true 17 (.force false 66 (.force false
    129 (.force true 192 (.force false 163 (.close true 0))))))) (.force false 18 (.fork 131
    (.force true 3 (.force false 66 (.force true 130 (.force false 160 (.force true 0 (.close
    false 129)))))) (.force false 163 (.fork 137 (.force true 9 (.fork 152 (.force true 144
    (.force true 0 (.close false 66))) (.force false 184 (.force true 0 (.close false 66)))))
    (.force false 129 (.force true 144 (.force false 169 (.close true 0))))))))))))) (.force
    false 34 (.force false 40 (.fork 26 (.force true 10 (.fork 194 (.fork 73 (.force true 9
    (.force true 65 (.force false 129 (.force true 130 (.close true 0))))) (.fork 88 (.force
    true 24 (.force true 80 (.fork 137 (.force true 0 (.close false 129)) (.force false 136
    (.force true 192 (.force false 153 (.close true 0))))))) (.force false 72 (.force true 192
    (.fork 131 (.force true 3 (.force true 130 (.force true 0 (.close false 129)))) (.force
    false 129 (.force true 136 (.close true 0)))))))) (.force false 202 (.fork 67 (.force true 3
    (.force true 65 (.force false 129 (.force false 130 (.force true 136 (.force true 144
    (.close true 0))))))) (.force false 66 (.force true 80 (.force true 18 (.force false 130
    (.force true 0 (.close false 129)))))))))) (.fork 74 (.force true 10 (.fork 146 (.fork 25
    (.force true 9 (.force true 17 (.force false 129 (.force true 130 (.close true 0))))) (.fork
    88 (.force true 72 (.force true 80 (.fork 137 (.force true 0 (.close false 129)) (.force
    false 136 (.force true 144 (.force false 201 (.close true 0))))))) (.force false 24 (.force
    true 144 (.fork 131 (.force true 3 (.force true 130 (.force true 0 (.close false 129))))
    (.force false 129 (.force true 136 (.close true 0)))))))) (.force false 154 (.fork 19
    (.force true 3 (.force true 17 (.force false 129 (.force false 130 (.force true 136 (.force
    true 192 (.close true 0))))))) (.force false 18 (.force true 66 (.force true 80 (.force
    false 130 (.force true 0 (.close false 129)))))))))) (.fork 82 (.force true 80 (.fork 25
    (.force true 9 (.force true 17 (.force false 72 (.force false 129 (.force true 192 (.close
    true 0)))))) (.force false 24 (.fork 73 (.force true 9 (.force true 65 (.force false 129
    (.force true 144 (.close true 0))))) (.force false 72 (.force true 136 (.fork 131 (.force
    true 3 (.force true 0 (.close false 129))) (.force false 129 (.force true 144 (.force true
    192 (.close true 0))))))))))) (.force false 90 (.force true 80 (.fork 19 (.force true 3
    (.force true 17 (.force false 66 (.force false 129 (.force true 192 (.close true 0))))))
    (.force false 18 (.fork 67 (.force true 3 (.force true 65 (.force false 129 (.force true 144
    (.close true 0))))) (.force false 66 (.force true 130 (.fork 137 (.force true 9 (.force true
    0 (.close false 129))) (.force false 129 (.force true 144 (.force true 192 (.close true
    0)))))))))))))))))))

private def tree113_31 : Tree :=
  .force false 24 (.fork 35 (.force true 3 (.force true 33 (.force false 36 (.force false 66
    (.fork 145 (.force true 144 (.force false 130 (.fork 137 (.force true 9 (.force false 72
    (.force true 136 (.close true 0)))) (.force false 169 (.force true 0 (.close false 72))))))
    (.force false 147 (.fork 137 (.force true 9 (.force false 72 (.force true 136 (.force false
    160 (.close true 0))))) (.force false 129 (.force true 132 (.force false 169 (.force false
    204 (.close true 0)))))))))))) (.force false 34 (.fork 37 (.force true 5 (.force true 33
    (.fork 137 (.force true 9 (.force false 72 (.force true 136 (.force false 160 (.fork 67
    (.force true 3 (.force true 65 (.force false 129 (.force true 144 (.force false 197 (.force
    false 210 (.close true 0))))))) (.force false 66 (.force true 0 (.close false 129))))))))
    (.force false 169 (.fork 67 (.force true 3 (.force true 65 (.force false 72 (.close false
    129)))) (.force false 66 (.fork 164 (.fork 193 (.force true 65 (.force false 72 (.force true
    192 (.close true 0)))) (.force false 129 (.force true 130 (.force false 197 (.close true
    0))))) (.force false 132 (.fork 73 (.force true 65 (.force false 129 (.force true 130
    (.close true 0)))) (.force false 72 (.force true 192 (.force true 0 (.close false
    129))))))))))))) (.force false 36 (.fork 67 (.force true 3 (.force true 65 (.force false 72
    (.fork 145 (.force true 144 (.force false 210 (.force true 0 (.close false 129)))) (.force
    false 147 (.fork 133 (.force true 132 (.force false 192 (.close true 0))) (.force false 129
    (.force true 136 (.force false 197 (.close true 0)))))))))) (.force false 66 (.fork 73
    (.force true 9 (.force true 65 (.fork 161 (.force true 160 (.force false 136 (.force true 0
    (.close false 129)))) (.force false 169 (.fork 133 (.force true 132 (.force false 192
    (.close true 0))) (.force false 129 (.force true 130 (.force false 197 (.close true
    0))))))))) (.force false 72 (.fork 19 (.force true 3 (.force true 17 (.force true 18 (.fork
    41 (.force true 9 (.force true 33 (.force true 40 (.force false 129 (.force true 132 (.close
    true 0)))))) (.fork 137 (.force true 136 (.force true 0 (.close false 129))) (.fork 161
    (.force true 160 (.force true 0 (.close false 129))) (.force false 129 (.force true 132
    (.force false 169 (.close true 0)))))))))) (.fork 131 (.force true 130 (.fork 41 (.force
    true 9 (.force true 33 (.force true 40 (.force true 0 (.close false 129))))) (.fork 137
    (.force true 136 (.force true 0 (.close false 197))) (.fork 161 (.force true 160 (.force
    true 0 (.close false 197))) (.force false 169 (.force true 0 (.close false 129))))))) (.fork
    145 (.force true 144 (.fork 41 (.force true 9 (.force true 33 (.force true 40 (.force true 0
    (.close false 129))))) (.fork 137 (.force true 136 (.force true 0 (.close false 197)))
    (.fork 161 (.force true 160 (.force true 0 (.close false 197))) (.force false 169 (.force
    true 0 (.close false 129))))))) (.force false 147 (.fork 41 (.force true 9 (.force true 33
    (.force true 40 (.force false 129 (.force true 132 (.close true 0)))))) (.fork 137 (.force
    true 136 (.force true 0 (.close false 129))) (.fork 161 (.force true 160 (.force true 0
    (.close false 129))) (.force false 129 (.force true 132 (.force false 169 (.close true
    0)))))))))))))))))))

private def tree113_32 : Tree :=
  .force true 80 (.fork 26 (.force true 10 (.fork 98 (.force true 96 (.force false 72 (.force
    true 9 (.force false 24 (.force false 40 (.force true 65 (.fork 21 (.force true 5 (.force
    true 17 (.force false 36 (.force false 129 (.force true 160 (.force false 197 (.force true 0
    (.close false 66)))))))) (.force false 20 (.fork 37 (.force true 5 (.force true 33 (.force
    false 129 (.force true 144 (.force false 197 (.force false 210 (.close true 0))))))) (.force
    false 36 (.fork 70 (.force true 6 (.fork 131 (.force true 3 (.fork 146 (.force true 144
    (.force true 0 (.close false 129))) (.force false 210 (.force true 0 (.close false 129)))))
    (.force false 195 (.fork 146 (.force true 18 (.force true 144 (.force true 0 (.close false
    129)))) (.force false 130 (.force true 160 (.force true 0 (.close false 129)))))))) (.force
    false 66 (.force false 68 (.force true 132 (.fork 131 (.force true 3 (.force true 0 (.close
    false 129))) (.force false 129 (.force true 144 (.force true 160 (.close true
    0))))))))))))))))))) (.force false 106 (.force true 96 (.force false 102 (.force true 6
    (.fork 21 (.force true 5 (.force true 17 (.force false 24 (.force false 36 (.fork 131
    (.force true 3 (.force false 34 (.force false 66 (.force true 130 (.force false 144 (.fork
    193 (.force true 65 (.force false 72 (.force true 192 (.close true 0)))) (.force false 197
    (.force true 0 (.close false 72))))))))) (.force false 147 (.fork 35 (.force true 3 (.force
    true 33 (.force false 66 (.force false 129 (.force true 0 (.close false 72)))))) (.force
    false 34 (.fork 67 (.force true 65 (.force false 72 (.force false 129 (.force true 136
    (.force false 197 (.close true 0)))))) (.force false 66 (.fork 148 (.fork 193 (.force true
    65 (.force false 72 (.force true 192 (.close true 0)))) (.force false 129 (.force true 160
    (.force false 197 (.close true 0))))) (.force false 132 (.fork 73 (.force true 9 (.force
    true 65 (.close false 129))) (.force false 72 (.force true 192 (.force true 0 (.close false
    129))))))))))))))))) (.force false 20 (.fork 25 (.force true 9 (.force true 17 (.force false
    72 (.fork 131 (.force true 3 (.force false 34 (.force false 66 (.force true 130 (.force
    false 144 (.fork 37 (.force true 5 (.force true 33 (.force false 129 (.force true 192
    (.force false 169 (.force false 228 (.close true 0))))))) (.force false 36 (.force true 0
    (.close false 129))))))))) (.force false 147 (.fork 35 (.force true 3 (.force true 33
    (.force false 36 (.force false 66 (.force false 129 (.force true 132 (.force false 169
    (.close true 0)))))))) (.force false 34 (.fork 37 (.force true 5 (.force true 33 (.close
    false 129))) (.force false 36 (.fork 152 (.fork 161 (.force true 160 (.force true 0 (.close
    false 66))) (.force false 129 (.force true 132 (.force false 169 (.close true 0))))) (.force
    false 136 (.force true 160 (.force false 129 (.force true 132 (.close true 0)))))))))))))))
    tree113_31))))))))) (.force false 24 (.force false 90 (.force true 9 (.force true 10 (.force
    true 17 (.force false 18 (.force false 20 (.fork 104 (.force true 96 (.force false 102
    (.force true 6 (.fork 35 (.force true 3 (.force true 33 (.force false 36 (.force false 129
    (.force true 132 (.force false 169 (.force false 204 (.close true 0)))))))) (.force false 34
    (.fork 37 (.force true 5 (.force true 33 (.force false 129 (.force true 130 (.force false
    169 (.close true 0)))))) (.force false 36 (.fork 161 (.force true 160 (.force false 136
    (.force true 0 (.close false 129)))) (.force false 169 (.fork 193 (.force true 65 (.force
    true 0 (.close false 129))) (.force false 129 (.force true 130 (.force true 132 (.close
    false 192)))))))))))))) (.force false 40 (.force false 72 (.fork 70 (.force true 6 (.fork
    162 (.fork 37 (.force true 5 (.force true 33 (.force false 129 (.force true 130 (.close true
    0))))) (.fork 100 (.force true 68 (.force true 96 (.fork 133 (.force true 0 (.close false
    129)) (.force false 132 (.force true 160 (.force false 197 (.close true 0))))))) (.force
    false 36 (.force true 160 (.fork 131 (.force true 3 (.force true 130 (.force true 0 (.close
    false 129)))) (.force false 129 (.force true 132 (.close true 0)))))))) (.force false 166
    (.fork 35 (.force true 3 (.force true 33 (.force false 129 (.force false 130 (.force true
    132 (.force true 192 (.close true 0))))))) (.force false 34 (.force true 66 (.force true 96
    (.force false 130 (.force true 0 (.close false 129)))))))))) (.fork 98 (.force true 96
    (.fork 37 (.force true 5 (.force true 33 (.force false 68 (.force false 129 (.force true 192
    (.close true 0)))))) (.force false 36 (.fork 69 (.force true 5 (.force true 65 (.force false
    129 (.force true 160 (.close true 0))))) (.force false 68 (.force true 132 (.fork 131
    (.force true 3 (.force true 0 (.close false 129))) (.force false 129 (.force true 160
    (.force true 192 (.close true 0))))))))))) (.force false 102 (.force true 96 (.fork 35
    (.force true 3 (.force true 33 (.force false 66 (.force false 129 (.force true 192 (.close
    true 0)))))) (.force false 34 (.fork 67 (.force true 3 (.force true 65 (.force false 129
    (.force true 160 (.close true 0))))) (.force false 66 (.force true 130 (.fork 133 (.force
    true 5 (.force true 0 (.close false 129))) (.force false 129 (.force true 160 (.force true
    192 (.close true 0)))))))))))))))))))))))))

private def tree113_33 : Tree :=
  .force false 18 (.force false 24 (.fork 100 (.force true 96 (.fork 42 (.force true 10 (.fork
    161 (.force true 33 (.fork 162 (.fork 67 (.force true 3 (.force true 65 (.force false 72
    (.force false 129 (.force true 136 (.force false 197 (.close true 0))))))) (.force false 66
    (.force true 130 (.fork 137 (.force true 9 (.force false 72 (.force true 136 (.close true
    0)))) (.force false 129 (.force true 0 (.close false 72))))))) (.force false 166 (.force
    false 226 (.fork 193 (.force true 65 (.force false 72 (.force true 192 (.close true 0))))
    (.force false 197 (.force true 0 (.close false 72)))))))) (.force false 165 (.fork 162
    (.force true 34 (.fork 67 (.force true 3 (.force true 65 (.force false 72 (.close false
    129)))) (.force false 66 (.force true 130 (.force false 129 (.close true 0)))))) (.force
    false 160 (.force false 226 (.force true 40 (.fork 35 (.force true 3 (.force false 129
    (.force true 136 (.force false 204 (.close true 0))))) (.force false 163 (.force true 0
    (.close false 72))))))))))) (.force false 106 (.force true 10 (.fork 35 (.force true 3
    (.force true 33 (.force false 40 (.force false 129 (.force true 136 (.force false 165
    (.force false 204 (.close true 0)))))))) (.force false 34 (.fork 161 (.force true 33 (.force
    false 40 (.force true 160 (.force false 132 (.force true 0 (.close false 129)))))) (.force
    false 165 (.fork 41 (.force true 9 (.force false 129 (.force true 130 (.close true 0))))
    (.force false 40 (.fork 193 (.force true 65 (.force true 0 (.close false 129))) (.force
    false 129 (.force true 130 (.force true 136 (.close false 192))))))))))))))) (.force false
    36 (.force false 68 (.fork 42 (.force true 10 (.fork 194 (.fork 73 (.force true 9 (.force
    true 65 (.force false 129 (.force true 130 (.close true 0))))) (.fork 104 (.force true 40
    (.force true 96 (.fork 137 (.force true 0 (.close false 129)) (.force false 136 (.force true
    192 (.force false 169 (.close true 0))))))) (.force false 72 (.force true 192 (.fork 131
    (.force true 3 (.force true 130 (.force true 0 (.close false 129)))) (.force false 129
    (.force true 136 (.close true 0)))))))) (.force false 202 (.fork 67 (.force true 3 (.force
    true 65 (.force false 129 (.force false 130 (.force true 136 (.force true 160 (.close true
    0))))))) (.force false 66 (.force true 96 (.force true 34 (.force false 130 (.force true 0
    (.close false 129)))))))))) (.fork 74 (.force true 10 (.fork 162 (.fork 41 (.force true 9
    (.force true 33 (.force false 129 (.force true 130 (.close true 0))))) (.fork 104 (.force
    true 72 (.force true 96 (.fork 137 (.force true 0 (.close false 129)) (.force false 136
    (.force true 160 (.force false 201 (.close true 0))))))) (.force false 40 (.force true 160
    (.fork 131 (.force true 3 (.force true 130 (.force true 0 (.close false 129)))) (.force
    false 129 (.force true 136 (.close true 0)))))))) (.force false 170 (.fork 35 (.force true 3
    (.force true 33 (.force false 129 (.force false 130 (.force true 136 (.force true 192
    (.close true 0))))))) (.force false 34 (.force true 66 (.force true 96 (.force false 130
    (.force true 0 (.close false 129)))))))))) (.fork 98 (.force true 96 (.fork 41 (.force true
    9 (.force true 33 (.force false 72 (.force false 129 (.force true 192 (.close true 0))))))
    (.force false 40 (.fork 73 (.force true 9 (.force true 65 (.force false 129 (.force true 160
    (.close true 0))))) (.force false 72 (.force true 136 (.fork 131 (.force true 3 (.force true
    0 (.close false 129))) (.force false 129 (.force true 160 (.force true 192 (.close true
    0))))))))))) (.force false 106 (.force true 96 (.fork 35 (.force true 3 (.force true 33
    (.force false 66 (.force false 129 (.force true 192 (.close true 0)))))) (.force false 34
    (.fork 67 (.force true 3 (.force true 65 (.force false 129 (.force true 160 (.close true
    0))))) (.force false 66 (.force true 130 (.fork 137 (.force true 9 (.force true 0 (.close
    false 129))) (.force false 129 (.force true 160 (.force true 192 (.close true
    0)))))))))))))))))))

private def tree113_34 : Tree :=
  .force true 48 (.fork 28 (.force true 12 (.fork 100 tree113_29 (.force false 36 (.force false
    108 (.force true 5 (.force true 33 (.force true 96 (.force false 102 (.force true 6 (.fork
    84 (.force true 80 (.fork 26 (.force true 10 (.force false 34 (.force false 40 (.fork 145
    (.force true 17 (.fork 146 (.fork 67 (.force true 3 (.force true 65 (.force false 72 (.force
    false 129 (.force true 136 (.force false 197 (.close true 0))))))) (.force false 66 (.force
    true 130 (.fork 137 (.force true 9 (.force false 72 (.force true 136 (.close true 0))))
    (.force false 129 (.force true 0 (.close false 72))))))) (.force false 150 (.force false 210
    (.fork 193 (.force true 65 (.force false 72 (.force true 192 (.close true 0)))) (.force
    false 197 (.force true 0 (.close false 72)))))))) (.force false 149 (.fork 146 (.force true
    18 (.fork 67 (.force true 3 (.force true 65 (.force false 72 (.close false 129)))) (.force
    false 66 (.force true 130 (.force false 129 (.close true 0)))))) (.force false 144 (.force
    false 210 (.force true 24 (.fork 19 (.force true 3 (.force false 129 (.force true 136
    (.force false 204 (.close true 0))))) (.force false 147 (.force true 0 (.close false
    72))))))))))))) (.force false 90 (.force true 10 (.force false 34 (.force false 40 (.fork 19
    (.force true 3 (.force true 17 (.force false 24 (.force false 129 (.force true 136 (.force
    false 149 (.force false 204 (.close true 0)))))))) (.force false 18 (.fork 145 (.force true
    17 (.force false 24 (.force true 144 (.force false 132 (.force true 0 (.close false
    129)))))) (.force false 149 (.fork 25 (.force true 9 (.force false 129 (.force true 130
    (.close true 0)))) (.force false 24 (.fork 193 (.force true 65 (.force true 0 (.close false
    129))) (.force false 129 (.force true 130 (.force true 136 (.close false
    192))))))))))))))))) tree113_30)))))))))) (.force false 60 (.force true 12 (.fork 84
    tree113_32 (.force false 20 (.force false 92 (.force true 5 (.force true 17 (.force true 80
    (.force false 86 (.force true 6 (.fork 26 (.force true 10 (.fork 98 (.force true 96 (.force
    false 36 (.force false 68 (.fork 131 (.force true 3 (.fork 137 (.force true 9 (.force false
    40 (.force false 72 (.force true 136 (.force false 144 (.close true 0)))))) (.force false
    153 (.fork 41 (.force true 9 (.force true 33 (.force false 72 (.force false 129 (.force true
    192 (.force false 210 (.close true 0))))))) (.force false 40 (.fork 161 (.force true 160
    (.force true 0 (.close false 72))) (.force false 129 (.force true 0 (.close false
    72))))))))) (.force false 147 (.fork 137 (.force true 9 (.force false 40 (.force false 72
    (.force true 136 (.force true 0 (.close false 129)))))) (.force false 129 (.force false 153
    (.force true 0 (.close false 40)))))))))) (.force false 106 (.force true 96 (.force false 36
    (.force false 68 (.fork 131 (.force true 3 (.force false 34 (.force false 66 (.force true
    130 (.force false 144 (.force true 0 (.close false 129))))))) (.force false 147 (.fork 137
    (.force true 9 (.fork 35 (.force true 3 (.force true 33 (.force false 66 (.force false 129
    (.force true 192 (.close true 0)))))) (.force false 34 (.fork 152 (.force true 0 (.close
    false 66)) (.force false 184 (.force true 0 (.close false 66))))))) (.force false 129
    (.force false 153 (.force true 0 (.close false 34))))))))))))) tree113_33))))))))))))

private def tree113_35 : Tree :=
  .force false 20 (.fork 35 (.force true 3 (.force true 33 (.force false 40 (.fork 133 (.force
    true 5 (.force false 68 (.force true 132 (.force false 160 (.fork 193 (.force true 65
    (.force false 72 (.force true 192 (.close true 0)))) (.force false 195 (.force true 0
    (.close false 72)))))))) (.force false 165 (.fork 162 (.fork 193 (.force true 65 (.force
    false 68 (.force false 72 (.force true 192 (.close true 0))))) (.force false 129 (.force
    true 144 (.force false 195 (.close true 0))))) (.force false 130 (.fork 69 (.force true 65
    (.force false 72 (.force false 129 (.force true 136 (.close true 0))))) (.force false 68
    (.fork 73 (.force true 9 (.force true 65 (.close false 129))) (.force false 72 (.force true
    192 (.force true 0 (.close false 129)))))))))))))) (.force false 34 (.fork 41 (.force true 9
    (.force true 33 (.force false 72 (.fork 145 (.force true 144 (.force false 184 (.fork 133
    (.force true 5 (.force false 68 (.force true 132 (.close true 0)))) (.force false 165
    (.force true 0 (.close false 68)))))) (.force false 153 (.fork 133 (.force true 5 (.force
    false 68 (.force true 132 (.force false 160 (.close true 0))))) (.force false 129 (.force
    true 130 (.force false 165 (.close true 0)))))))))) (.force false 40 (.fork 69 (.force true
    5 (.force true 65 (.force false 72 (.fork 161 (.force true 160 (.force false 228 (.force
    true 0 (.close false 129)))) (.force false 165 (.fork 131 (.force true 130 (.force false 192
    (.close true 0))) (.force false 129 (.force true 136 (.force false 195 (.close true
    0)))))))))) (.force false 68 (.fork 73 (.force true 9 (.force true 65 (.fork 145 (.force
    true 144 (.force false 136 (.force true 0 (.close false 129)))) (.force false 153 (.fork 131
    (.force true 130 (.force false 192 (.close true 0))) (.force false 129 (.force true 132
    (.force false 195 (.close true 0))))))))) (.force false 72 (.fork 25 (.force true 9 (.force
    true 17 (.force true 24 (.fork 37 (.force true 5 (.force true 33 (.force true 36 (.force
    false 129 (.force true 130 (.close true 0)))))) (.fork 133 (.force true 132 (.force true 0
    (.close false 129))) (.fork 161 (.force true 160 (.force true 0 (.close false 129))) (.force
    false 129 (.force true 130 (.force false 165 (.close true 0)))))))))) (.fork 137 (.force
    true 136 (.fork 37 (.force true 5 (.force true 33 (.force true 36 (.force true 0 (.close
    false 129))))) (.fork 133 (.force true 132 (.force true 0 (.close false 195))) (.fork 161
    (.force true 160 (.force true 0 (.close false 195))) (.force false 165 (.force true 0
    (.close false 129))))))) (.fork 145 (.force true 144 (.fork 37 (.force true 5 (.force true
    33 (.force true 36 (.force true 0 (.close false 129))))) (.fork 133 (.force true 132 (.force
    true 0 (.close false 195))) (.fork 161 (.force true 160 (.force true 0 (.close false 195)))
    (.force false 165 (.force true 0 (.close false 129))))))) (.force false 153 (.fork 37
    (.force true 5 (.force true 33 (.force true 36 (.force false 129 (.force true 130 (.close
    true 0)))))) (.fork 133 (.force true 132 (.force true 0 (.close false 129))) (.fork 161
    (.force true 160 (.force true 0 (.close false 129))) (.force false 129 (.force true 130
    (.force false 165 (.close true 0)))))))))))))))))))

private def tree113_36 : Tree :=
  .force true 96 (.fork 44 (.force true 12 (.fork 84 (.force true 80 (.force false 72 (.force
    true 9 (.force false 24 (.force false 40 (.force true 65 (.fork 19 (.force true 3 (.force
    true 17 (.force false 34 (.force false 129 (.force true 160 (.force false 195 (.force false
    228 (.close true 0)))))))) (.force false 18 (.fork 35 (.force true 3 (.force true 33 (.force
    false 129 (.force true 144 (.force false 195 (.force true 0 (.close false 68))))))) (.force
    false 34 (.fork 70 (.force true 6 (.fork 131 (.force true 130 (.force false 192 (.force true
    0 (.close false 129)))) (.force false 195 (.fork 133 (.force true 5 (.force true 0 (.close
    false 129))) (.force false 129 (.force true 144 (.force true 160 (.force false 197 (.close
    true 0))))))))) (.force false 66 (.force false 68 (.force true 130 (.fork 133 (.force true 5
    (.force true 0 (.close false 129))) (.force false 129 (.force true 144 (.force true 160
    (.close true 0))))))))))))))))))) (.force false 92 (.force true 80 (.force false 86 (.force
    true 6 (.fork 19 (.force true 3 (.force true 17 (.force false 20 (.force false 34 (.fork 137
    (.force true 9 (.force false 40 (.force false 72 (.force true 136 (.force false 144 (.fork
    193 (.force true 65 (.force false 68 (.force true 192 (.close true 0)))) (.force false 195
    (.force true 0 (.close false 68))))))))) (.force false 153 (.fork 41 (.force true 9 (.force
    true 33 (.force false 72 (.force false 129 (.force true 0 (.close false 68)))))) (.force
    false 40 (.fork 146 (.fork 193 (.force true 65 (.force false 68 (.force false 72 (.force
    true 192 (.close true 0))))) (.force false 129 (.force true 160 (.force false 195 (.force
    false 228 (.close true 0)))))) (.force false 130 (.fork 69 (.force true 5 (.force true 65
    (.force false 72 (.close false 129)))) (.force false 68 (.fork 73 (.force true 65 (.force
    false 129 (.force true 132 (.close true 0)))) (.force false 72 (.force true 192 (.force true
    0 (.close false 129))))))))))))))))) (.force false 18 (.fork 21 (.force true 5 (.force true
    17 (.force false 68 (.fork 137 (.force true 9 (.force false 40 (.force false 72 (.force true
    136 (.force false 144 (.fork 35 (.force true 3 (.force true 33 (.force false 129 (.force
    true 192 (.force false 165 (.close true 0)))))) (.force false 34 (.force true 0 (.close
    false 129))))))))) (.force false 153 (.fork 35 (.force true 3 (.force true 33 (.force false
    40 (.close false 129)))) (.force false 34 (.fork 148 (.fork 161 (.force true 33 (.force
    false 40 (.force true 160 (.force true 0 (.close false 72))))) (.force false 129 (.force
    true 130 (.force false 165 (.force false 202 (.close true 0)))))) (.force false 132 (.fork
    41 (.force true 9 (.force true 33 (.force false 72 (.force false 129 (.force true 130
    (.close true 0)))))) (.force false 40 (.force true 160 (.force false 129 (.force true 130
    (.force false 202 (.close true 0)))))))))))))))) tree113_35))))))))) (.force false 40
    (.force false 108 (.force true 9 (.force true 12 (.force true 33 (.force false 34 (.force
    false 36 (.fork 88 (.force true 80 (.force false 86 (.force true 6 (.fork 19 (.force true 3
    (.force true 17 (.force false 20 (.force false 129 (.force true 132 (.force false 153
    (.close true 0))))))) (.force false 18 (.fork 21 (.force true 5 (.force true 17 (.force
    false 129 (.force true 130 (.force false 153 (.force false 202 (.close true 0))))))) (.force
    false 20 (.fork 145 (.force true 144 (.force false 136 (.force true 0 (.close false 129))))
    (.force false 153 (.fork 193 (.force true 65 (.force true 0 (.close false 129))) (.force
    false 129 (.force true 130 (.force true 132 (.close false 192)))))))))))))) (.force false 24
    (.force false 72 (.fork 70 (.force true 6 (.fork 146 (.fork 21 (.force true 5 (.force true
    17 (.force false 129 (.force true 130 (.close true 0))))) (.fork 84 (.force true 68 (.force
    true 80 (.fork 133 (.force true 0 (.close false 129)) (.force false 132 (.force true 144
    (.force false 197 (.close true 0))))))) (.force false 20 (.force true 144 (.fork 131 (.force
    true 3 (.force true 130 (.force true 0 (.close false 129)))) (.force false 129 (.force true
    132 (.close true 0)))))))) (.force false 150 (.fork 19 (.force true 3 (.force true 17
    (.force false 129 (.force false 130 (.force true 132 (.force true 192 (.close true 0)))))))
    (.force false 18 (.force true 66 (.force true 80 (.force false 130 (.force true 0 (.close
    false 129)))))))))) (.fork 82 (.force true 80 (.fork 21 (.force true 5 (.force true 17
    (.force false 68 (.force false 129 (.force true 192 (.close true 0)))))) (.force false 20
    (.fork 69 (.force true 5 (.force true 65 (.force false 129 (.force true 144 (.close true
    0))))) (.force false 68 (.force true 132 (.fork 131 (.force true 3 (.force true 0 (.close
    false 129))) (.force false 129 (.force true 144 (.force true 192 (.close true 0)))))))))))
    (.force false 86 (.force true 80 (.fork 19 (.force true 3 (.force true 17 (.force false 66
    (.force false 129 (.force true 192 (.close true 0)))))) (.force false 18 (.fork 67 (.force
    true 3 (.force true 65 (.force false 129 (.force true 144 (.close true 0))))) (.force false
    66 (.force true 130 (.fork 133 (.force true 5 (.force true 0 (.close false 129))) (.force
    false 129 (.force true 144 (.force true 192 (.close true 0)))))))))))))))))))))))))

private def tree113_37 : Tree :=
  .force false 18 (.force false 66 (.fork 44 (.force true 12 (.fork 84 (.force true 80 (.fork 25
    (.force true 9 (.force true 17 (.force false 72 (.force false 129 (.force true 192 (.force
    false 169 (.force false 228 (.close true 0)))))))) (.force false 24 (.fork 133 (.force true
    5 (.fork 137 (.force true 9 (.force false 72 (.force true 136 (.force false 160 (.close true
    0))))) (.force false 169 (.fork 145 (.force true 144 (.force true 0 (.close false 72)))
    (.force false 129 (.force true 0 (.close false 72))))))) (.force false 165 (.fork 137
    (.force true 9 (.force false 72 (.force true 136 (.force true 0 (.close false 129)))))
    (.force false 129 (.force true 144 (.force false 169 (.close true 0)))))))))) (.force false
    92 (.force true 80 (.fork 21 (.force true 5 (.force true 17 (.force false 68 (.force false
    129 (.force true 192 (.force false 165 (.close true 0))))))) (.force false 20 (.fork 133
    (.force true 5 (.force false 68 (.force true 132 (.force false 160 (.force true 0 (.close
    false 129)))))) (.force false 165 (.fork 137 (.force true 9 (.fork 152 (.force true 144
    (.force true 0 (.close false 68))) (.force false 184 (.force true 0 (.close false 68)))))
    (.force false 129 (.force true 144 (.force false 169 (.close true 0))))))))))))) (.force
    false 36 (.force false 40 (.fork 28 (.force true 12 (.fork 196 (.fork 73 (.force true 9
    (.force true 65 (.force false 129 (.force true 132 (.close true 0))))) (.fork 88 (.force
    true 24 (.force true 80 (.fork 137 (.force true 0 (.close false 129)) (.force false 136
    (.force true 192 (.force false 153 (.close true 0))))))) (.force false 72 (.force true 192
    (.fork 133 (.force true 5 (.force true 132 (.force true 0 (.close false 129)))) (.force
    false 129 (.force true 136 (.close true 0)))))))) (.force false 204 (.fork 69 (.force true 5
    (.force true 65 (.force false 129 (.force false 132 (.force true 136 (.force true 144
    (.close true 0))))))) (.force false 68 (.force true 80 (.force true 20 (.force false 132
    (.force true 0 (.close false 129)))))))))) (.fork 76 (.force true 12 (.fork 148 (.fork 25
    (.force true 9 (.force true 17 (.force false 129 (.force true 132 (.close true 0))))) (.fork
    88 (.force true 72 (.force true 80 (.fork 137 (.force true 0 (.close false 129)) (.force
    false 136 (.force true 144 (.force false 201 (.close true 0))))))) (.force false 24 (.force
    true 144 (.fork 133 (.force true 5 (.force true 132 (.force true 0 (.close false 129))))
    (.force false 129 (.force true 136 (.close true 0)))))))) (.force false 156 (.fork 21
    (.force true 5 (.force true 17 (.force false 129 (.force false 132 (.force true 136 (.force
    true 192 (.close true 0))))))) (.force false 20 (.force true 68 (.force true 80 (.force
    false 132 (.force true 0 (.close false 129)))))))))) (.fork 84 (.force true 80 (.fork 25
    (.force true 9 (.force true 17 (.force false 72 (.force false 129 (.force true 192 (.close
    true 0)))))) (.force false 24 (.fork 73 (.force true 9 (.force true 65 (.force false 129
    (.force true 144 (.close true 0))))) (.force false 72 (.force true 136 (.fork 133 (.force
    true 5 (.force true 0 (.close false 129))) (.force false 129 (.force true 144 (.force true
    192 (.close true 0))))))))))) (.force false 92 (.force true 80 (.fork 21 (.force true 5
    (.force true 17 (.force false 68 (.force false 129 (.force true 192 (.close true 0))))))
    (.force false 20 (.fork 69 (.force true 5 (.force true 65 (.force false 129 (.force true 144
    (.close true 0))))) (.force false 68 (.force true 132 (.fork 137 (.force true 9 (.force true
    0 (.close false 129))) (.force false 129 (.force true 144 (.force true 192 (.close true
    0)))))))))))))))))))

private def tree113_38 : Tree :=
  .force false 24 (.fork 35 (.force true 3 (.force true 33 (.force false 36 (.fork 137 (.force
    true 9 (.force false 72 (.force true 136 (.force false 160 (.fork 193 (.force true 65
    (.force false 68 (.force true 192 (.close true 0)))) (.force false 195 (.force true 0
    (.close false 68)))))))) (.force false 169 (.fork 162 (.fork 193 (.force true 65 (.force
    false 68 (.force false 72 (.force true 192 (.close true 0))))) (.force false 129 (.force
    true 144 (.force false 195 (.force false 212 (.close true 0)))))) (.force false 130 (.fork
    69 (.force true 5 (.force true 65 (.force false 72 (.close false 129)))) (.force false 68
    (.fork 73 (.force true 65 (.force false 129 (.force true 132 (.close true 0)))) (.force
    false 72 (.force true 192 (.force true 0 (.close false 129)))))))))))))) (.force false 34
    (.fork 37 (.force true 5 (.force true 33 (.force false 68 (.fork 145 (.force true 144
    (.force false 132 (.fork 137 (.force true 9 (.force false 72 (.force true 136 (.close true
    0)))) (.force false 169 (.force true 0 (.close false 72)))))) (.force false 149 (.fork 137
    (.force true 9 (.force false 72 (.force true 136 (.force false 160 (.close true 0)))))
    (.force false 129 (.force true 130 (.force false 169 (.force false 202 (.close true
    0))))))))))) (.force false 36 (.fork 69 (.force true 5 (.force true 65 (.force false 72
    (.fork 145 (.force true 144 (.force false 212 (.force true 0 (.close false 129)))) (.force
    false 149 (.fork 131 (.force true 130 (.force false 192 (.close true 0))) (.force false 129
    (.force true 136 (.force false 195 (.close true 0)))))))))) (.force false 68 (.fork 73
    (.force true 9 (.force true 65 (.fork 161 (.force true 160 (.force false 136 (.force true 0
    (.close false 129)))) (.force false 169 (.fork 131 (.force true 130 (.force false 192
    (.close true 0))) (.force false 129 (.force true 132 (.force false 195 (.close true
    0))))))))) (.force false 72 (.fork 21 (.force true 5 (.force true 17 (.force true 20 (.fork
    41 (.force true 9 (.force true 33 (.force true 40 (.force false 129 (.force true 130 (.close
    true 0)))))) (.fork 137 (.force true 136 (.force true 0 (.close false 129))) (.fork 161
    (.force true 160 (.force true 0 (.close false 129))) (.force false 129 (.force true 130
    (.force false 169 (.close true 0)))))))))) (.fork 133 (.force true 132 (.fork 41 (.force
    true 9 (.force true 33 (.force true 40 (.force true 0 (.close false 129))))) (.fork 137
    (.force true 136 (.force true 0 (.close false 195))) (.fork 161 (.force true 160 (.force
    true 0 (.close false 195))) (.force false 169 (.force true 0 (.close false 129))))))) (.fork
    145 (.force true 144 (.fork 41 (.force true 9 (.force true 33 (.force true 40 (.force true 0
    (.close false 129))))) (.fork 137 (.force true 136 (.force true 0 (.close false 195)))
    (.fork 161 (.force true 160 (.force true 0 (.close false 195))) (.force false 169 (.force
    true 0 (.close false 129))))))) (.force false 149 (.fork 41 (.force true 9 (.force true 33
    (.force true 40 (.force false 129 (.force true 130 (.close true 0)))))) (.fork 137 (.force
    true 136 (.force true 0 (.close false 129))) (.fork 161 (.force true 160 (.force true 0
    (.close false 129))) (.force false 129 (.force true 130 (.force false 169 (.close true
    0)))))))))))))))))))

private def tree113_39 : Tree :=
  .force true 80 (.fork 28 (.force true 12 (.fork 100 (.force true 96 (.force false 72 (.force
    true 9 (.force false 24 (.force false 40 (.force true 65 (.fork 19 (.force true 3 (.force
    true 17 (.force false 34 (.force false 129 (.force true 160 (.force false 195 (.force true 0
    (.close false 68)))))))) (.force false 18 (.fork 35 (.force true 3 (.force true 33 (.force
    false 129 (.force true 144 (.force false 195 (.force false 212 (.close true 0))))))) (.force
    false 34 (.fork 70 (.force true 6 (.fork 131 (.force true 130 (.force false 192 (.force true
    0 (.close false 129)))) (.force false 195 (.fork 133 (.force true 5 (.force true 0 (.close
    false 129))) (.force false 129 (.force true 144 (.force true 160 (.force false 197 (.close
    true 0))))))))) (.force false 66 (.force false 68 (.force true 130 (.fork 133 (.force true 5
    (.force true 0 (.close false 129))) (.force false 129 (.force true 144 (.force true 160
    (.close true 0))))))))))))))))))) (.force false 108 (.force true 96 (.force false 102
    (.force true 6 (.fork 19 (.force true 3 (.force true 17 (.force false 24 (.force false 34
    (.fork 133 (.force true 5 (.force false 36 (.force false 68 (.force true 132 (.force false
    144 (.fork 193 (.force true 65 (.force false 72 (.force true 192 (.close true 0)))) (.force
    false 195 (.force true 0 (.close false 72))))))))) (.force false 149 (.fork 37 (.force true
    5 (.force true 33 (.force false 68 (.force false 129 (.force true 0 (.close false 72))))))
    (.force false 36 (.fork 146 (.fork 193 (.force true 65 (.force false 68 (.force false 72
    (.force true 192 (.close true 0))))) (.force false 129 (.force true 160 (.force false 195
    (.close true 0))))) (.force false 130 (.fork 69 (.force true 65 (.force false 72 (.force
    false 129 (.force true 136 (.close true 0))))) (.force false 68 (.fork 73 (.force true 9
    (.force true 65 (.close false 129))) (.force false 72 (.force true 192 (.force true 0
    (.close false 129))))))))))))))))) (.force false 18 (.fork 25 (.force true 9 (.force true 17
    (.force false 72 (.fork 133 (.force true 5 (.force false 36 (.force false 68 (.force true
    132 (.force false 144 (.fork 35 (.force true 3 (.force true 33 (.force false 129 (.force
    true 192 (.force false 169 (.force false 226 (.close true 0))))))) (.force false 34 (.force
    true 0 (.close false 129))))))))) (.force false 149 (.fork 35 (.force true 3 (.force true 33
    (.force false 36 (.close false 129)))) (.force false 34 (.fork 37 (.force true 5 (.force
    true 33 (.force false 68 (.force false 129 (.force true 130 (.force false 169 (.close true
    0))))))) (.force false 36 (.fork 152 (.fork 161 (.force true 160 (.force true 0 (.close
    false 68))) (.force false 129 (.force true 130 (.force false 169 (.close true 0))))) (.force
    false 136 (.force true 160 (.force false 129 (.force true 130 (.close true 0)))))))))))))))
    tree113_38))))))))) (.force false 24 (.force false 92 (.force true 9 (.force true 12 (.force
    true 17 (.force false 18 (.force false 20 (.fork 104 (.force true 96 (.force false 102
    (.force true 6 (.fork 35 (.force true 3 (.force true 33 (.force false 36 (.force false 129
    (.force true 132 (.force false 169 (.close true 0))))))) (.force false 34 (.fork 37 (.force
    true 5 (.force true 33 (.force false 129 (.force true 130 (.force false 169 (.force false
    202 (.close true 0))))))) (.force false 36 (.fork 161 (.force true 160 (.force false 136
    (.force true 0 (.close false 129)))) (.force false 169 (.fork 193 (.force true 65 (.force
    true 0 (.close false 129))) (.force false 129 (.force true 130 (.force true 132 (.close
    false 192)))))))))))))) (.force false 40 (.force false 72 (.fork 70 (.force true 6 (.fork
    162 (.fork 37 (.force true 5 (.force true 33 (.force false 129 (.force true 130 (.close true
    0))))) (.fork 100 (.force true 68 (.force true 96 (.fork 133 (.force true 0 (.close false
    129)) (.force false 132 (.force true 160 (.force false 197 (.close true 0))))))) (.force
    false 36 (.force true 160 (.fork 131 (.force true 3 (.force true 130 (.force true 0 (.close
    false 129)))) (.force false 129 (.force true 132 (.close true 0)))))))) (.force false 166
    (.fork 35 (.force true 3 (.force true 33 (.force false 129 (.force false 130 (.force true
    132 (.force true 192 (.close true 0))))))) (.force false 34 (.force true 66 (.force true 96
    (.force false 130 (.force true 0 (.close false 129)))))))))) (.fork 98 (.force true 96
    (.fork 37 (.force true 5 (.force true 33 (.force false 68 (.force false 129 (.force true 192
    (.close true 0)))))) (.force false 36 (.fork 69 (.force true 5 (.force true 65 (.force false
    129 (.force true 160 (.close true 0))))) (.force false 68 (.force true 132 (.fork 131
    (.force true 3 (.force true 0 (.close false 129))) (.force false 129 (.force true 160
    (.force true 192 (.close true 0))))))))))) (.force false 102 (.force true 96 (.fork 35
    (.force true 3 (.force true 33 (.force false 66 (.force false 129 (.force true 192 (.close
    true 0)))))) (.force false 34 (.fork 67 (.force true 3 (.force true 65 (.force false 129
    (.force true 160 (.close true 0))))) (.force false 66 (.force true 130 (.fork 133 (.force
    true 5 (.force true 0 (.close false 129))) (.force false 129 (.force true 160 (.force true
    192 (.close true 0)))))))))))))))))))))))))

private def tree113_40 : Tree :=
  .force false 20 (.force false 24 (.fork 98 (.force true 96 (.fork 44 (.force true 12 (.fork
    161 (.force true 33 (.fork 162 (.fork 193 (.force true 65 (.force false 68 (.force false 72
    (.force true 192 (.close true 0))))) (.force false 195 (.fork 133 (.force true 5 (.force
    false 68 (.force true 132 (.close true 0)))) (.force false 129 (.force true 0 (.close false
    68)))))) (.force false 130 (.force false 166 (.fork 69 (.force true 5 (.force true 65
    (.force false 72 (.force false 129 (.force true 136 (.close true 0)))))) (.force false 68
    (.force true 132 (.force true 0 (.close false 72))))))))) (.force false 163 (.fork 164
    (.force true 36 (.fork 193 (.force true 65 (.force false 68 (.force false 72 (.force true
    132 (.force true 192 (.close true 0)))))) (.force false 129 (.force true 132 (.force false
    192 (.close true 0)))))) (.force false 160 (.force false 228 (.force true 40 (.fork 37
    (.force true 5 (.force false 129 (.force true 136 (.force false 202 (.close true 0)))))
    (.force false 165 (.force true 0 (.close false 72))))))))))) (.force false 108 (.force true
    12 (.fork 161 (.force true 33 (.force false 36 (.force false 40 (.force true 160 (.force
    false 130 (.force true 0 (.close false 129))))))) (.force false 163 (.fork 37 (.force true 5
    (.force true 33 (.force false 40 (.force false 129 (.force true 136 (.force false 202
    (.close true 0))))))) (.force false 36 (.fork 41 (.force true 9 (.force false 129 (.force
    true 132 (.close true 0)))) (.force false 40 (.fork 193 (.force true 65 (.force true 0
    (.close false 129))) (.force false 129 (.force true 132 (.force true 136 (.close false
    192))))))))))))))) (.force false 34 (.force false 66 (.fork 44 (.force true 12 (.fork 196
    (.fork 73 (.force true 9 (.force true 65 (.force false 129 (.force true 132 (.close true
    0))))) (.fork 104 (.force true 40 (.force true 96 (.fork 137 (.force true 0 (.close false
    129)) (.force false 136 (.force true 192 (.force false 169 (.close true 0))))))) (.force
    false 72 (.force true 192 (.fork 133 (.force true 5 (.force true 132 (.force true 0 (.close
    false 129)))) (.force false 129 (.force true 136 (.close true 0)))))))) (.force false 204
    (.fork 69 (.force true 5 (.force true 65 (.force false 129 (.force false 132 (.force true
    136 (.force true 160 (.close true 0))))))) (.force false 68 (.force true 96 (.force true 36
    (.force false 132 (.force true 0 (.close false 129)))))))))) (.fork 76 (.force true 12
    (.fork 164 (.fork 41 (.force true 9 (.force true 33 (.force false 129 (.force true 132
    (.close true 0))))) (.fork 104 (.force true 72 (.force true 96 (.fork 137 (.force true 0
    (.close false 129)) (.force false 136 (.force true 160 (.force false 201 (.close true
    0))))))) (.force false 40 (.force true 160 (.fork 133 (.force true 5 (.force true 132
    (.force true 0 (.close false 129)))) (.force false 129 (.force true 136 (.close true
    0)))))))) (.force false 172 (.fork 37 (.force true 5 (.force true 33 (.force false 129
    (.force false 132 (.force true 136 (.force true 192 (.close true 0))))))) (.force false 36
    (.force true 68 (.force true 96 (.force false 132 (.force true 0 (.close false 129))))))))))
    (.fork 100 (.force true 96 (.fork 41 (.force true 9 (.force true 33 (.force false 72 (.force
    false 129 (.force true 192 (.close true 0)))))) (.force false 40 (.fork 73 (.force true 9
    (.force true 65 (.force false 129 (.force true 160 (.close true 0))))) (.force false 72
    (.force true 136 (.fork 133 (.force true 5 (.force true 0 (.close false 129))) (.force false
    129 (.force true 160 (.force true 192 (.close true 0))))))))))) (.force false 108 (.force
    true 96 (.fork 37 (.force true 5 (.force true 33 (.force false 68 (.force false 129 (.force
    true 192 (.close true 0)))))) (.force false 36 (.fork 69 (.force true 5 (.force true 65
    (.force false 129 (.force true 160 (.close true 0))))) (.force false 68 (.force true 132
    (.fork 137 (.force true 9 (.force true 0 (.close false 129))) (.force false 129 (.force true
    160 (.force true 192 (.close true 0)))))))))))))))))))

private def tree113_41 : Tree :=
  .force false 54 (.force true 48 (.fork 26 (.force true 10 (.fork 98 tree113_36 (.force false
    34 (.force false 106 (.force true 3 (.force true 33 (.force true 96 (.force false 102
    (.force true 6 (.fork 82 (.force true 80 (.fork 28 (.force true 12 (.force false 36 (.force
    false 40 (.fork 145 (.force true 17 (.fork 146 (.fork 193 (.force true 65 (.force false 68
    (.force false 72 (.force true 192 (.close true 0))))) (.force false 195 (.fork 133 (.force
    true 5 (.force false 68 (.force true 132 (.close true 0)))) (.force false 129 (.force true 0
    (.close false 68)))))) (.force false 130 (.force false 150 (.fork 69 (.force true 5 (.force
    true 65 (.force false 72 (.force false 129 (.force true 136 (.close true 0)))))) (.force
    false 68 (.force true 132 (.force true 0 (.close false 72))))))))) (.force false 147 (.fork
    148 (.force true 20 (.fork 193 (.force true 65 (.force false 68 (.force false 72 (.force
    true 132 (.force true 192 (.close true 0)))))) (.force false 129 (.force true 132 (.force
    false 192 (.close true 0)))))) (.force false 144 (.force false 212 (.force true 24 (.fork 21
    (.force true 5 (.force false 129 (.force true 136 (.force false 202 (.close true 0)))))
    (.force false 149 (.force true 0 (.close false 72))))))))))))) (.force false 92 (.force true
    12 (.force false 36 (.force false 40 (.fork 145 (.force true 17 (.force false 20 (.force
    false 24 (.force true 144 (.force false 130 (.force true 0 (.close false 129))))))) (.force
    false 147 (.fork 21 (.force true 5 (.force true 17 (.force false 24 (.force false 129
    (.force true 136 (.force false 202 (.close true 0))))))) (.force false 20 (.fork 25 (.force
    true 9 (.force false 129 (.force true 132 (.close true 0)))) (.force false 24 (.fork 193
    (.force true 65 (.force true 0 (.close false 129))) (.force false 129 (.force true 132
    (.force true 136 (.close false 192))))))))))))))))) tree113_37)))))))))) (.force false 58
    (.force true 10 (.fork 82 tree113_39 (.force false 18 (.force false 90 (.force true 3
    (.force true 17 (.force true 80 (.force false 86 (.force true 6 (.fork 28 (.force true 12
    (.fork 100 (.force true 96 (.force false 34 (.force false 66 (.fork 133 (.force true 5
    (.fork 137 (.force true 9 (.force false 40 (.force false 72 (.force true 136 (.force false
    144 (.close true 0)))))) (.force false 153 (.fork 41 (.force true 9 (.force true 33 (.force
    false 72 (.force false 129 (.force true 192 (.force false 212 (.close true 0))))))) (.force
    false 40 (.fork 161 (.force true 160 (.force true 0 (.close false 72))) (.force false 129
    (.force true 0 (.close false 72))))))))) (.force false 149 (.fork 137 (.force true 9 (.force
    false 40 (.force false 72 (.force true 136 (.force true 0 (.close false 129)))))) (.force
    false 129 (.force false 153 (.force true 0 (.close false 40)))))))))) (.force false 108
    (.force true 96 (.force false 34 (.force false 66 (.fork 133 (.force true 5 (.force false 36
    (.force false 68 (.force true 132 (.force false 144 (.force true 0 (.close false 129)))))))
    (.force false 149 (.fork 137 (.force true 9 (.fork 37 (.force true 5 (.force true 33 (.force
    false 68 (.force false 129 (.force true 192 (.close true 0)))))) (.force false 36 (.fork 152
    (.force true 0 (.close false 68)) (.force false 184 (.force true 0 (.close false 68)))))))
    (.force false 129 (.force false 153 (.force true 0 (.close false 36)))))))))))))
    tree113_40)))))))))))))

private def tree113 : Tree :=
  (.fork 22 (.force true 6 (.fork 98 tree113_6 tree113_13)) (.fork 38 (.force true 6 (.fork 82
    tree113_20 tree113_27)) (.fork 50 tree113_34 tree113_41)))

private def tree51 : Tree :=
  (.close true 3)

private def tree23_0 : Tree :=
  .force false 198 (.fork 74 (.force true 10 (.force false 130 (.force true 18 (.force false 58
    (.fork 76 (.force true 12 (.fork 148 (.force true 20 (.force false 36 (.force true 96
    (.force true 160 (.force false 232 (.force false 240 (.force true 0 (.close false 24))))))))
    (.force false 132 (.force true 160 (.force false 156 (.fork 52 (.force true 20 (.fork 41
    (.force true 9 (.force true 33 (.force false 136 (.force true 192 (.force false 240 (.close
    true 0)))))) (.force false 40 (.force true 72 (.force true 96 (.force false 136 (.force
    false 240 (.close true 0)))))))) (.force false 36 (.force true 68 (.force true 96 (.force
    false 232 (.force false 240 (.force true 0 (.close false 40))))))))))))) (.fork 84 (.force
    true 20 (.fork 140 (.force true 12 (.force false 36 (.force true 96 (.force true 160 (.force
    false 232 (.force false 240 (.force true 0 (.close false 24)))))))) (.force false 132
    (.force true 160 (.force false 156 (.fork 44 (.fork 49 (.force true 17 (.force true 33
    (.fork 73 (.force true 9 (.force false 136 (.force true 192 (.force false 240 (.close true
    0))))) (.force false 89 (.force true 0 (.close false 136)))))) (.force false 48 (.force true
    96 (.force false 232 (.force true 0 (.close false 89)))))) (.force false 36 (.force true 96
    (.force false 232 (.force false 240 (.force true 0 (.close false 40)))))))))))) (.force
    false 68 (.force true 96 (.fork 28 (.force true 12 (.force true 20 (.force false 36 (.force
    true 160 (.force true 29 (.force false 232 (.force false 240 (.force false 40 (.force false
    48 (.close true 192)))))))))) (.force false 92 (.fork 168 (.force true 160 (.force false 240
    (.force true 192 (.fork 44 (.force true 12 (.force true 40 (.force false 132 (.force true
    144 (.force true 0 (.close false 48)))))) (.force false 36 (.force true 20 (.force false 132
    (.force true 0 (.close false 153))))))))) (.force false 232 (.force true 72 (.force true 192
    (.force false 240 (.force false 80 (.force true 160 (.force true 17 (.fork 41 (.force true 9
    (.force false 153 (.close true 0))) (.force false 40 (.force true 0 (.close false
    132)))))))))))))))))))))) (.force false 66 (.force true 18 (.force false 130 (.force true 10
    (.force false 58 (.fork 76 (.force true 12 (.fork 148 (.force true 20 (.force false 36
    (.force true 96 (.force true 160 (.force false 232 (.force false 240 (.force true 0 (.close
    false 24)))))))) (.force false 132 (.force true 160 (.force false 156 (.fork 52 (.force true
    20 (.fork 41 (.force true 9 (.force true 33 (.fork 81 (.force true 17 (.force false 144
    (.force true 192 (.force false 232 (.close true 0))))) (.force false 89 (.force true 0
    (.close false 144)))))) (.force false 40 (.force true 96 (.force false 240 (.force true 0
    (.close false 89))))))) (.force false 36 (.force true 68 (.force true 96 (.force false 232
    (.force false 240 (.force true 0 (.close false 40))))))))))))) (.fork 84 (.force true 20
    (.fork 140 (.force true 12 (.force false 36 (.force true 96 (.force true 160 (.force false
    232 (.force false 240 (.force true 0 (.close false 24)))))))) (.force false 132 (.force true
    160 (.force false 156 (.fork 44 (.fork 49 (.force true 17 (.force true 33 (.force false 144
    (.force true 192 (.force false 232 (.close true 0)))))) (.force false 48 (.force true 80
    (.force true 96 (.force false 144 (.force false 232 (.close true 0))))))) (.force false 36
    (.force true 96 (.force false 232 (.force false 240 (.force true 0 (.close false
    40)))))))))))) (.force false 68 (.force true 96 (.fork 28 (.force true 12 (.force true 20
    (.force false 36 (.force true 160 (.force true 29 (.force false 232 (.force false 240
    (.force false 40 (.force false 48 (.close true 192)))))))))) (.force false 92 (.fork 73
    (.force true 9 (.force true 65 (.fork 145 (.force true 17 (.fork 44 (.force true 12 (.fork
    148 (.force true 20 (.force false 48 (.force true 144 (.force true 160 (.force false 232
    (.close true 0)))))) (.force false 132 (.force true 160 (.force false 156 (.force false 232
    (.force false 240 (.close true 0)))))))) (.force false 40 (.force true 160 (.force false 240
    (.force true 0 (.close false 36))))))) (.force false 153 (.fork 44 (.force true 12 (.fork
    148 (.force true 20 (.force true 0 (.close false 48))) (.force false 132 (.force true 160
    (.force false 232 (.force false 240 (.close true 0))))))) (.force false 40 (.force true 136
    (.force true 160 (.force false 240 (.force true 0 (.close false 36))))))))))) (.force false
    72 (.force true 192 (.force false 240 (.force true 160 (.fork 41 (.force true 9 (.force true
    33 (.fork 44 (.force true 12 (.force false 132 (.close true 0))) (.force false 36 (.force
    false 172 (.close true 0)))))) (.force false 40 (.force true 12 (.force false 132 (.force
    true 0 (.close false 153)))))))))))))))))))))))

private def tree23_1 : Tree :=
  .force false 195 (.force false 197 (.force true 226 (.fork 73 (.force true 9 (.force false 129
    (.force true 17 (.force false 57 (.fork 76 (.force true 12 (.fork 148 (.force true 20
    (.force false 36 (.force true 96 (.force true 160 (.force false 232 (.force false 240
    (.force true 0 (.close false 24)))))))) (.force false 132 (.force true 160 (.force false 156
    (.fork 52 (.force true 20 (.fork 42 (.force true 10 (.force true 34 (.force false 136
    (.force true 192 (.force false 240 (.close true 0)))))) (.force false 40 (.force true 72
    (.force true 96 (.force false 136 (.force false 240 (.close true 0)))))))) (.force false 36
    (.force true 68 (.force true 96 (.force false 232 (.force false 240 (.force true 0 (.close
    false 40))))))))))))) (.fork 84 (.force true 20 (.fork 140 (.force true 12 (.force false 36
    (.force true 96 (.force true 160 (.force false 232 (.force false 240 (.force true 0 (.close
    false 24)))))))) (.force false 132 (.force true 160 (.force false 156 (.fork 44 (.fork 50
    (.force true 18 (.force true 34 (.fork 74 (.force true 10 (.force false 136 (.force true 192
    (.force false 240 (.close true 0))))) (.force false 90 (.force true 0 (.close false
    136)))))) (.force false 48 (.force true 96 (.force false 232 (.force true 0 (.close false
    90)))))) (.force false 36 (.force true 96 (.force false 232 (.force false 240 (.force true 0
    (.close false 40)))))))))))) (.force false 68 (.force true 96 (.fork 28 (.force true 12
    (.force true 20 (.force false 36 (.force true 160 (.force true 30 (.force false 232 (.force
    false 240 (.force false 40 (.force false 48 (.close true 192)))))))))) (.force false 92
    (.fork 168 (.force true 160 (.force false 240 (.force true 192 (.fork 44 (.force true 12
    (.force true 40 (.force false 132 (.force true 144 (.force true 0 (.close false 48))))))
    (.force false 36 (.force true 20 (.force false 132 (.force true 0 (.close false 154)))))))))
    (.force false 232 (.force true 72 (.force true 192 (.force false 240 (.force false 80
    (.force true 160 (.force true 18 (.fork 42 (.force true 10 (.force false 154 (.close true
    0))) (.force false 40 (.force true 0 (.close false 132)))))))))))))))))))))) (.force false
    65 (.force true 17 (.force false 129 (.force true 9 (.force false 57 (.fork 76 (.force true
    12 (.fork 148 (.force true 20 (.force false 36 (.force true 96 (.force true 160 (.force
    false 232 (.force false 240 (.force true 0 (.close false 24)))))))) (.force false 132
    (.force true 160 (.force false 156 (.fork 52 (.force true 20 (.fork 42 (.force true 10
    (.force true 34 (.fork 82 (.force true 18 (.force false 144 (.force true 192 (.force false
    232 (.close true 0))))) (.force false 90 (.force true 0 (.close false 144)))))) (.force
    false 40 (.force true 96 (.force false 240 (.force true 0 (.close false 90))))))) (.force
    false 36 (.force true 68 (.force true 96 (.force false 232 (.force false 240 (.force true 0
    (.close false 40))))))))))))) (.fork 84 (.force true 20 (.fork 140 (.force true 12 (.force
    false 36 (.force true 96 (.force true 160 (.force false 232 (.force false 240 (.force true 0
    (.close false 24)))))))) (.force false 132 (.force true 160 (.force false 156 (.fork 44
    (.fork 50 (.force true 18 (.force true 34 (.force false 144 (.force true 192 (.force false
    232 (.close true 0)))))) (.force false 48 (.force true 80 (.force true 96 (.force false 144
    (.force false 232 (.close true 0))))))) (.force false 36 (.force true 96 (.force false 232
    (.force false 240 (.force true 0 (.close false 40)))))))))))) (.force false 68 (.force true
    96 (.fork 28 (.force true 12 (.force true 20 (.force false 36 (.force true 160 (.force true
    30 (.force false 232 (.force false 240 (.force false 40 (.force false 48 (.close true
    192)))))))))) (.force false 92 (.fork 74 (.force true 10 (.force true 66 (.fork 146 (.force
    true 18 (.fork 44 (.force true 12 (.fork 148 (.force true 20 (.force false 48 (.force true
    144 (.force true 160 (.force false 232 (.close true 0)))))) (.force false 132 (.force true
    160 (.force false 156 (.force false 232 (.force false 240 (.close true 0)))))))) (.force
    false 40 (.force true 160 (.force false 240 (.force true 0 (.close false 36))))))) (.force
    false 154 (.fork 44 (.force true 12 (.fork 148 (.force true 20 (.force true 0 (.close false
    48))) (.force false 132 (.force true 160 (.force false 232 (.force false 240 (.close true
    0))))))) (.force false 40 (.force true 136 (.force true 160 (.force false 240 (.force true 0
    (.close false 36))))))))))) (.force false 72 (.force true 192 (.force false 240 (.force true
    160 (.fork 42 (.force true 10 (.force true 34 (.fork 44 (.force true 12 (.force false 132
    (.close true 0))) (.force false 36 (.force false 172 (.close true 0)))))) (.force false 40
    (.force true 12 (.force false 132 (.force true 0 (.close false 154)))))))))))))))))))))))))

private def tree23_2 : Tree :=
  .force true 10 (.force false 130 (.force true 18 (.force false 90 (.fork 193 (.force true 225
    (.fork 44 (.force true 12 (.fork 148 (.force true 20 (.force false 68 (.force true 96
    (.force true 192 (.force false 232 (.force false 240 (.force true 0 (.close false 24))))))))
    (.force false 132 (.force true 192 (.force false 156 (.fork 84 (.force true 20 (.fork 73
    (.force true 9 (.force true 65 (.force false 136 (.force true 160 (.force false 240 (.close
    true 0)))))) (.force false 72 (.force true 96 (.force false 240 (.force true 0 (.close false
    48))))))) (.force false 68 (.force true 96 (.force false 232 (.force false 240 (.force true
    0 (.close false 48)))))))))))) (.fork 52 (.force true 20 (.fork 140 (.force true 12 (.force
    false 68 (.force true 96 (.force true 192 (.force false 232 (.force false 240 (.force true 0
    (.close false 24)))))))) (.force false 132 (.force true 192 (.force false 156 (.fork 76
    (.fork 81 (.force true 17 (.force true 65 (.fork 41 (.force true 9 (.force false 136 (.force
    true 160 (.force false 240 (.close true 0))))) (.force false 57 (.force true 0 (.close false
    136)))))) (.force false 80 (.force true 96 (.force false 232 (.force true 0 (.close false
    57)))))) (.force false 68 (.force true 96 (.force false 232 (.force false 240 (.force true 0
    (.close false 72)))))))))))) (.force false 36 (.force true 96 (.fork 28 (.force true 12
    (.force true 20 (.force false 68 (.force true 192 (.force true 29 (.force false 232 (.force
    false 240 (.force false 72 (.force false 80 (.close true 160)))))))))) (.force false 60
    (.fork 49 (.force true 17 (.force true 33 (.fork 137 (.force true 9 (.fork 76 (.force true
    12 (.fork 148 (.force true 20 (.force false 80 (.force true 144 (.force true 192 (.force
    false 232 (.close true 0)))))) (.force false 132 (.force true 192 (.force false 156 (.force
    false 232 (.force false 240 (.close true 0)))))))) (.force false 72 (.force true 192 (.force
    false 240 (.force true 0 (.close false 68))))))) (.force false 153 (.fork 168 (.force true
    160 (.force false 240 (.force true 0 (.close false 68)))) (.force false 232 (.force true 192
    (.force false 240 (.force true 0 (.close false 68)))))))))) (.force false 48 (.force true
    160 (.force false 232 (.force true 192 (.fork 76 (.force true 12 (.force true 72 (.force
    false 132 (.force true 144 (.force true 0 (.close false 80)))))) (.force false 68 (.force
    true 20 (.force false 132 (.force true 0 (.close false 153)))))))))))))))))) (.force false
    197 (.fork 73 (.force true 9 (.force false 129 (.force true 17 (.force false 57 (.fork 44
    (.force true 12 (.force true 40 (.force false 136 (.force true 144 (.force true 192 (.force
    false 240 (.close true 0))))))) (.fork 52 (.force true 20 (.fork 76 (.force true 12 (.force
    true 72 (.force false 136 (.force true 144 (.force true 160 (.force false 240 (.close true
    0))))))) (.force false 68 (.force true 96 (.force false 80 (.force true 144 (.force true 192
    (.force false 156 (.force false 232 (.close true 0)))))))))) (.force false 36 (.force true
    96 (.force false 48 (.force true 144 (.force true 160 (.force false 232 (.force true 0
    (.close false 80)))))))))))))) (.force false 65 (.force true 17 (.force false 129 (.force
    true 9 (.force false 57 (.fork 44 (.force true 12 (.force true 40 (.force false 72 (.force
    true 192 (.fork 84 (.force true 20 (.force true 80 (.force false 156 (.force false 240
    (.close true 0))))) (.force false 68 (.force true 96 (.force false 240 (.close true
    0))))))))) (.fork 52 (.force true 20 (.fork 76 (.force true 12 (.force false 156 (.force
    true 0 (.close false 232)))) (.force false 68 (.force true 96 (.force false 72 (.force true
    192 (.force false 240 (.close true 0)))))))) (.force false 36 (.force true 96 (.force false
    48 (.force true 160 (.force false 232 (.force true 0 (.close false 156))))))))))))))))))))

private def tree23_3 : Tree :=
  .force false 34 (.force true 18 (.force false 130 (.force true 10 (.force false 90 (.fork 193
    (.force true 225 (.fork 44 (.force true 12 (.fork 148 (.force true 20 (.force false 68
    (.force true 96 (.force true 192 (.force false 232 (.force false 240 (.force true 0 (.close
    false 24)))))))) (.force false 132 (.force true 192 (.force false 156 (.fork 84 (.force true
    20 (.fork 73 (.force true 9 (.force true 65 (.fork 49 (.force true 17 (.force false 144
    (.force true 160 (.force false 232 (.close true 0))))) (.force false 57 (.force true 0
    (.close false 144)))))) (.force false 72 (.force true 96 (.force false 240 (.force true 0
    (.close false 57))))))) (.force false 68 (.force true 96 (.force false 232 (.force false 240
    (.force true 0 (.close false 72)))))))))))) (.fork 52 (.force true 20 (.fork 140 (.force
    true 12 (.force false 68 (.force true 96 (.force true 192 (.force false 232 (.force false
    240 (.force true 0 (.close false 24)))))))) (.force false 132 (.force true 192 (.force false
    156 (.fork 76 (.fork 81 (.force true 17 (.force true 65 (.force false 144 (.force true 160
    (.force false 232 (.close true 0)))))) (.force false 80 (.force true 96 (.force false 232
    (.force true 0 (.close false 40)))))) (.force false 68 (.force true 96 (.force false 232
    (.force false 240 (.force true 0 (.close false 40)))))))))))) (.force false 36 (.force true
    96 (.fork 28 (.force true 12 (.force true 20 (.force false 68 (.force true 192 (.force true
    29 (.force false 232 (.force false 240 (.force false 72 (.force false 80 (.close true
    160)))))))))) (.force false 60 (.fork 41 (.force true 9 (.force true 33 (.fork 145 (.force
    true 17 (.fork 76 (.force true 12 (.fork 148 (.force true 20 (.force false 80 (.force true
    144 (.force true 192 (.force false 232 (.close true 0)))))) (.force false 132 (.force true
    192 (.force false 156 (.force false 232 (.force false 240 (.close true 0)))))))) (.force
    false 72 (.force true 192 (.force false 240 (.force true 0 (.close false 68))))))) (.force
    false 153 (.fork 76 (.force true 12 (.fork 148 (.force true 20 (.force true 0 (.close false
    80))) (.force false 132 (.force true 192 (.force false 232 (.force false 240 (.close true
    0))))))) (.force false 72 (.force true 136 (.force true 192 (.force false 240 (.force true 0
    (.close false 68))))))))))) (.force false 40 (.force true 160 (.force false 240 (.force true
    192 (.fork 73 (.force true 9 (.force true 65 (.fork 76 (.force true 12 (.force false 132
    (.close true 0))) (.force false 68 (.force false 204 (.close true 0)))))) (.force false 72
    (.force true 12 (.force false 132 (.force true 0 (.close false 153)))))))))))))))))) (.force
    false 197 (.fork 73 (.force true 9 (.force false 129 (.force true 17 (.force false 57 (.fork
    44 (.force true 12 (.fork 84 (.force true 20 (.force false 156 (.force true 0 (.close false
    232)))) (.force false 68 (.force true 96 (.force true 36 (.force false 80 (.force true 192
    (.force false 232 (.close true 0))))))))) (.fork 52 (.force true 20 (.force true 48 (.force
    false 80 (.force true 192 (.fork 76 (.force true 12 (.force true 72 (.force false 156
    (.force false 232 (.close true 0))))) (.force false 68 (.force true 96 (.force false 232
    (.close true 0))))))))) (.force false 36 (.force true 96 (.force false 40 (.force true 160
    (.force false 240 (.force true 0 (.close false 156))))))))))))) (.force false 65 (.force
    true 17 (.force false 129 (.force true 9 (.force false 57 (.fork 44 (.force true 12 (.fork
    84 (.force true 20 (.force true 80 (.force false 144 (.force true 160 (.close true 0)))))
    (.force false 68 (.force true 96 (.force true 36 (.force false 72 (.force true 136 (.force
    true 192 (.force false 156 (.force false 240 (.close true 0))))))))))) (.fork 52 (.force
    true 20 (.force true 48 (.force false 144 (.force true 192 (.force true 0 (.close false
    40)))))) (.force false 36 (.force true 96 (.force false 40 (.force true 136 (.force true 160
    (.force false 240 (.force true 0 (.close false 72))))))))))))))))))))))

private def tree23_4 : Tree :=
  .force true 9 (.force false 129 (.force true 17 (.force false 89 (.fork 194 (.force true 226
    (.fork 44 (.force true 12 (.fork 148 (.force true 20 (.force false 68 (.force true 96
    (.force true 192 (.force false 232 (.force false 240 (.force true 0 (.close false 24))))))))
    (.force false 132 (.force true 192 (.force false 156 (.fork 84 (.force true 20 (.fork 74
    (.force true 10 (.force true 66 (.force false 136 (.force true 160 (.force false 240 (.close
    true 0)))))) (.force false 72 (.force true 96 (.force false 240 (.force true 0 (.close false
    48))))))) (.force false 68 (.force true 96 (.force false 232 (.force false 240 (.force true
    0 (.close false 48)))))))))))) (.fork 52 (.force true 20 (.fork 140 (.force true 12 (.force
    false 68 (.force true 96 (.force true 192 (.force false 232 (.force false 240 (.force true 0
    (.close false 24)))))))) (.force false 132 (.force true 192 (.force false 156 (.fork 76
    (.fork 82 (.force true 18 (.force true 66 (.fork 42 (.force true 10 (.force false 136
    (.force true 160 (.force false 240 (.close true 0))))) (.force false 58 (.force true 0
    (.close false 136)))))) (.force false 80 (.force true 96 (.force false 232 (.force true 0
    (.close false 58)))))) (.force false 68 (.force true 96 (.force false 232 (.force false 240
    (.force true 0 (.close false 72)))))))))))) (.force false 36 (.force true 96 (.fork 28
    (.force true 12 (.force true 20 (.force false 68 (.force true 192 (.force true 30 (.force
    false 232 (.force false 240 (.force false 72 (.force false 80 (.close true 160))))))))))
    (.force false 60 (.fork 50 (.force true 18 (.force true 34 (.fork 138 (.force true 10 (.fork
    76 (.force true 12 (.fork 148 (.force true 20 (.force false 80 (.force true 144 (.force true
    192 (.force false 232 (.close true 0)))))) (.force false 132 (.force true 192 (.force false
    156 (.force false 232 (.force false 240 (.close true 0)))))))) (.force false 72 (.force true
    192 (.force false 240 (.force true 0 (.close false 68))))))) (.force false 154 (.fork 168
    (.force true 160 (.force false 240 (.force true 0 (.close false 68)))) (.force false 232
    (.force true 192 (.force false 240 (.force true 0 (.close false 68)))))))))) (.force false
    48 (.force true 160 (.force false 232 (.force true 192 (.fork 76 (.force true 12 (.force
    true 72 (.force false 132 (.force true 144 (.force true 0 (.close false 80)))))) (.force
    false 68 (.force true 20 (.force false 132 (.force true 0 (.close false
    154)))))))))))))))))) (.force false 198 (.fork 74 (.force true 10 (.force false 130 (.force
    true 18 (.force false 58 (.fork 44 (.force true 12 (.force true 40 (.force false 136 (.force
    true 144 (.force true 192 (.force false 240 (.close true 0))))))) (.fork 52 (.force true 20
    (.fork 76 (.force true 12 (.force true 72 (.force false 136 (.force true 144 (.force true
    160 (.force false 240 (.close true 0))))))) (.force false 68 (.force true 96 (.force false
    80 (.force true 144 (.force true 192 (.force false 156 (.force false 232 (.close true
    0)))))))))) (.force false 36 (.force true 96 (.force false 48 (.force true 144 (.force true
    160 (.force false 232 (.force true 0 (.close false 80)))))))))))))) (.force false 66 (.force
    true 18 (.force false 130 (.force true 10 (.force false 58 (.fork 44 (.force true 12 (.force
    true 40 (.force false 72 (.force true 192 (.fork 84 (.force true 20 (.force true 80 (.force
    false 156 (.force false 240 (.close true 0))))) (.force false 68 (.force true 96 (.force
    false 240 (.close true 0))))))))) (.fork 52 (.force true 20 (.fork 76 (.force true 12
    (.force false 156 (.force true 0 (.close false 232)))) (.force false 68 (.force true 96
    (.force false 72 (.force true 192 (.force false 240 (.close true 0)))))))) (.force false 36
    (.force true 96 (.force false 48 (.force true 160 (.force false 232 (.force true 0 (.close
    false 156))))))))))))))))))))

private def tree23_5 : Tree :=
  .force false 33 (.force true 17 (.force false 129 (.force true 9 (.force false 89 (.fork 194
    (.force true 226 (.fork 44 (.force true 12 (.fork 148 (.force true 20 (.force false 68
    (.force true 96 (.force true 192 (.force false 232 (.force false 240 (.force true 0 (.close
    false 24)))))))) (.force false 132 (.force true 192 (.force false 156 (.fork 84 (.force true
    20 (.fork 74 (.force true 10 (.force true 66 (.fork 50 (.force true 18 (.force false 144
    (.force true 160 (.force false 232 (.close true 0))))) (.force false 58 (.force true 0
    (.close false 144)))))) (.force false 72 (.force true 96 (.force false 240 (.force true 0
    (.close false 58))))))) (.force false 68 (.force true 96 (.force false 232 (.force false 240
    (.force true 0 (.close false 72)))))))))))) (.fork 52 (.force true 20 (.fork 140 (.force
    true 12 (.force false 68 (.force true 96 (.force true 192 (.force false 232 (.force false
    240 (.force true 0 (.close false 24)))))))) (.force false 132 (.force true 192 (.force false
    156 (.fork 76 (.fork 82 (.force true 18 (.force true 66 (.force false 144 (.force true 160
    (.force false 232 (.close true 0)))))) (.force false 80 (.force true 96 (.force false 232
    (.force true 0 (.close false 40)))))) (.force false 68 (.force true 96 (.force false 232
    (.force false 240 (.force true 0 (.close false 40)))))))))))) (.force false 36 (.force true
    96 (.fork 28 (.force true 12 (.force true 20 (.force false 68 (.force true 192 (.force true
    30 (.force false 232 (.force false 240 (.force false 72 (.force false 80 (.close true
    160)))))))))) (.force false 60 (.fork 42 (.force true 10 (.force true 34 (.fork 146 (.force
    true 18 (.fork 76 (.force true 12 (.fork 148 (.force true 20 (.force false 80 (.force true
    144 (.force true 192 (.force false 232 (.close true 0)))))) (.force false 132 (.force true
    192 (.force false 156 (.force false 232 (.force false 240 (.close true 0)))))))) (.force
    false 72 (.force true 192 (.force false 240 (.force true 0 (.close false 68))))))) (.force
    false 154 (.fork 76 (.force true 12 (.fork 148 (.force true 20 (.force true 0 (.close false
    80))) (.force false 132 (.force true 192 (.force false 232 (.force false 240 (.close true
    0))))))) (.force false 72 (.force true 136 (.force true 192 (.force false 240 (.force true 0
    (.close false 68))))))))))) (.force false 40 (.force true 160 (.force false 240 (.force true
    192 (.fork 74 (.force true 10 (.force true 66 (.fork 76 (.force true 12 (.force false 132
    (.close true 0))) (.force false 68 (.force false 204 (.close true 0)))))) (.force false 72
    (.force true 12 (.force false 132 (.force true 0 (.close false 154)))))))))))))))))) (.force
    false 198 (.fork 74 (.force true 10 (.force false 130 (.force true 18 (.force false 58
    (.fork 44 (.force true 12 (.fork 84 (.force true 20 (.force false 156 (.force true 0 (.close
    false 232)))) (.force false 68 (.force true 96 (.force true 36 (.force false 80 (.force true
    192 (.force false 232 (.close true 0))))))))) (.fork 52 (.force true 20 (.force true 48
    (.force false 80 (.force true 192 (.fork 76 (.force true 12 (.force true 72 (.force false
    156 (.force false 232 (.close true 0))))) (.force false 68 (.force true 96 (.force false 232
    (.close true 0))))))))) (.force false 36 (.force true 96 (.force false 40 (.force true 160
    (.force false 240 (.force true 0 (.close false 156))))))))))))) (.force false 66 (.force
    true 18 (.force false 130 (.force true 10 (.force false 58 (.fork 44 (.force true 12 (.fork
    84 (.force true 20 (.force true 80 (.force false 144 (.force true 160 (.close true 0)))))
    (.force false 68 (.force true 96 (.force true 36 (.force false 72 (.force true 136 (.force
    true 192 (.force false 156 (.force false 240 (.close true 0))))))))))) (.fork 52 (.force
    true 20 (.force true 48 (.force false 144 (.force true 192 (.force true 0 (.close false
    40)))))) (.force false 36 (.force true 96 (.force false 40 (.force true 136 (.force true 160
    (.force false 240 (.force true 0 (.close false 72))))))))))))))))))))))

private def tree23_6 : Tree :=
  .force true 10 (.force false 66 (.force true 18 (.force false 154 (.fork 193 (.force true 225
    (.fork 44 (.force true 12 (.fork 84 (.force true 20 (.force false 132 (.force true 160
    (.force true 192 (.force false 232 (.force false 240 (.force true 0 (.close false 24))))))))
    (.force false 68 (.force true 192 (.force false 92 (.fork 73 (.force true 9 (.force true 65
    (.force false 136 (.force true 160 (.force false 240 (.force true 0 (.close false 48)))))))
    (.force false 72 (.force true 96 (.force false 240 (.force true 40 (.force false 136 (.force
    true 160 (.force true 0 (.close false 48)))))))))))))) (.fork 52 (.force true 20 (.fork 76
    (.force true 12 (.force false 132 (.force true 160 (.force true 192 (.force false 232
    (.force false 240 (.force true 0 (.close false 24)))))))) (.force false 68 (.force true 192
    (.force false 92 (.fork 73 (.force true 9 (.force true 65 (.fork 49 (.force true 17 (.force
    false 144 (.force true 160 (.force false 172 (.force false 232 (.close true 0)))))) (.force
    false 57 (.fork 140 (.force true 0 (.close false 144)) (.force false 132 (.force false 136
    (.close true 160)))))))) (.force false 72 (.force true 96 (.force false 240 (.force true 160
    (.force false 172 (.force true 0 (.close false 57))))))))))))) (.force false 36 (.force true
    160 (.fork 28 (.force true 12 (.force true 20 (.force false 68 (.force true 192 (.force true
    29 (.force false 232 (.force false 240 (.close true 96)))))))) (.force false 60 (.fork 49
    (.force true 17 (.force true 33 (.fork 73 (.force true 9 (.fork 104 (.force true 96 (.force
    false 240 (.force true 0 (.close false 68)))) (.force false 232 (.force true 192 (.force
    false 240 (.force true 0 (.close false 68))))))) (.force false 89 (.fork 104 (.force true 96
    (.force false 240 (.force true 0 (.close false 68)))) (.force false 232 (.force true 192
    (.force false 240 (.force true 0 (.close false 68)))))))))) (.force false 48 (.force true 96
    (.force false 232 (.force true 192 (.fork 76 (.force true 12 (.force false 132 (.force true
    0 (.close false 89)))) (.force false 68 (.force true 80 (.force true 20 (.force false 72
    (.force false 132 (.force true 136 (.force false 144 (.close true 0)))))))))))))))))))))
    (.force false 197 (.fork 73 (.force true 9 (.force false 129 (.force true 17 (.force false
    57 (.fork 44 (.force true 12 (.force true 40 (.force false 136 (.force true 192 (.fork 84
    (.force true 20 (.force false 132 (.force true 160 (.force false 240 (.close true 0)))))
    (.force false 92 (.force true 0 (.close false 48)))))))) (.fork 52 (.force true 20 (.fork 76
    (.force true 12 (.force false 132 (.force true 160 (.force true 0 (.close false 80)))))
    (.force false 92 (.fork 140 (.force true 0 (.close false 232)) (.force false 132 (.force
    true 160 (.force true 0 (.close false 136)))))))) (.force false 36 (.force true 160 (.force
    false 48 (.force true 96 (.force false 232 (.force true 0 (.close false 92)))))))))))))
    (.force false 65 (.force true 17 (.force false 129 (.force true 9 (.force false 57 (.fork 44
    (.force true 12 (.force true 40 (.force false 72 (.force true 80 (.force true 192 (.force
    false 240 (.close true 0))))))) (.fork 52 (.force true 20 (.fork 76 (.force true 12 (.force
    false 132 (.force true 160 (.force true 0 (.close false 72))))) (.force false 92 (.force
    true 80 (.force false 144 (.force true 160 (.force false 172 (.close true 0)))))))) (.force
    false 36 (.force true 160 (.force false 48 (.force true 80 (.force true 96 (.force false 144
    (.force false 232 (.close true 0)))))))))))))))))))))

private def tree23_7 : Tree :=
  .force false 34 (.force true 18 (.force false 66 (.force true 10 (.force false 154 (.fork 193
    (.force true 225 (.fork 44 (.force true 12 (.fork 84 (.force true 20 (.force false 132
    (.force true 160 (.force true 192 (.force false 232 (.force false 240 (.force true 0 (.close
    false 24)))))))) (.force false 68 (.force true 192 (.force false 92 (.fork 81 (.force true
    17 (.force true 65 (.fork 41 (.force true 9 (.force false 136 (.force true 160 (.force false
    240 (.close true 0))))) (.force false 57 (.fork 148 (.force true 20 (.force true 0 (.close
    false 136))) (.force false 132 (.force false 144 (.close true 160)))))))) (.force false 80
    (.force true 96 (.force false 232 (.force true 160 (.force false 132 (.force true 0 (.close
    false 57))))))))))))) (.fork 52 (.force true 20 (.fork 76 (.force true 12 (.force false 132
    (.force true 160 (.force true 192 (.force false 232 (.force false 240 (.force true 0 (.close
    false 24)))))))) (.force false 68 (.force true 192 (.force false 92 (.fork 81 (.force true
    17 (.force true 65 (.force false 144 (.force true 160 (.force false 172 (.force false 232
    (.close true 0))))))) (.force false 80 (.force true 96 (.force false 232 (.force true 48
    (.force false 144 (.force true 160 (.force true 0 (.close false 40)))))))))))))) (.force
    false 36 (.force true 160 (.fork 28 (.force true 12 (.force true 20 (.force false 68 (.force
    true 192 (.force true 29 (.force false 232 (.force false 240 (.close true 96)))))))) (.force
    false 60 (.fork 41 (.force true 9 (.force true 33 (.fork 81 (.force true 17 (.fork 104
    (.force true 96 (.force false 240 (.force true 0 (.close false 68)))) (.force false 232
    (.force true 192 (.force false 240 (.force true 0 (.close false 68))))))) (.force false 89
    (.fork 104 (.force true 72 (.force true 96 (.force false 136 (.force false 240 (.close true
    0))))) (.force false 232 (.force true 72 (.force true 192 (.force false 240 (.force true 0
    (.close false 68))))))))))) (.force false 40 (.force true 96 (.force false 240 (.force true
    192 (.fork 76 (.force true 12 (.force true 72 (.force false 132 (.force false 136 (.force
    true 144 (.close true 0)))))) (.force false 68 (.force false 204 (.force true 0 (.close
    false 89))))))))))))))))) (.force false 197 (.fork 73 (.force true 9 (.force false 129
    (.force true 17 (.force false 57 (.fork 44 (.force true 12 (.fork 84 (.force true 20 (.force
    false 132 (.force true 160 (.force true 0 (.close false 80))))) (.force false 92 (.force
    true 72 (.force false 136 (.force true 160 (.force true 0 (.close false 80)))))))) (.fork 52
    (.force true 20 (.force true 48 (.force false 80 (.force true 192 (.force true 0 (.close
    false 40)))))) (.force false 36 (.force true 160 (.force false 40 (.force true 72 (.force
    true 96 (.force false 136 (.force false 240 (.close true 0)))))))))))))) (.force false 65
    (.force true 17 (.force false 129 (.force true 9 (.force false 57 (.fork 44 (.force true 12
    (.fork 84 (.force true 20 (.force false 132 (.force true 160 (.force true 0 (.close false
    72))))) (.force false 92 (.fork 148 (.force true 20 (.force true 0 (.close false 232)))
    (.force false 132 (.force true 160 (.force true 0 (.close false 144)))))))) (.fork 52
    (.force true 20 (.force true 48 (.force false 144 (.force true 192 (.fork 76 (.force true 12
    (.force false 132 (.force true 160 (.force false 232 (.close true 0))))) (.force false 92
    (.force true 0 (.close false 40)))))))) (.force false 36 (.force true 160 (.force false 40
    (.force true 96 (.force false 240 (.force true 0 (.close false 92)))))))))))))))))))))

private def tree23_8 : Tree :=
  .fork 98 (.fork 161 (.fork 162 (.fork 193 (.force true 225 (.fork 194 (.fork 100 (.force true
    96 (.fork 56 (.fork 168 (.force true 160 (.force false 240 (.force true 192 (.force false
    132 (.force true 12 (.force true 20 (.close false 36))))))) (.force false 232 (.force true
    192 (.force false 240 (.force true 160 (.force false 132 (.force true 12 (.force true 20
    (.close false 36))))))))) (.force false 120 (.fork 168 (.force true 160 (.force false 240
    (.force true 192 (.force false 132 (.force true 12 (.force true 20 (.close false 36)))))))
    (.force false 232 (.force true 192 (.force false 240 (.force true 160 (.force false 132
    (.force true 12 (.force true 20 (.close false 36)))))))))))) (.fork 164 (.force true 160
    (.fork 44 (.force true 12 (.force false 68 (.force true 192 (.force false 232 (.force false
    240 (.force true 20 (.close true 96))))))) (.force false 36 (.force true 20 (.force false 68
    (.force true 192 (.force false 232 (.force false 240 (.force true 12 (.close true
    96)))))))))) (.force false 36 (.force false 228 (.force true 12 (.force true 20 (.close
    false 68))))))) tree23_0)) tree23_1) (.force false 166 (.fork 42 tree23_2 tree23_3)))
    (.force false 163 (.force false 165 (.fork 41 tree23_4 tree23_5)))) (.force false 102 (.fork
    161 (.fork 162 (.fork 42 tree23_6 tree23_7) (.force false 34 (.force false 166 (.force true
    10 (.force true 18 (.close false 66)))))) (.force false 163 (.force false 165 (.fork 41
    (.force true 9 (.force false 129 (.force true 17 (.force false 89 (.fork 42 (.force true 10
    (.force false 66 (.force true 18 (.force false 154 (.fork 76 (.force true 12 (.fork 52
    (.force true 20 (.force false 132 (.force true 192 (.force true 0 (.close false 48)))))
    (.force false 60 (.force true 40 (.force false 136 (.force true 192 (.force true 0 (.close
    false 48)))))))) (.fork 84 (.force true 20 (.force true 80 (.force false 48 (.force true 160
    (.force true 0 (.close false 72)))))) (.force false 68 (.force true 192 (.force false 72
    (.force true 96 (.force false 240 (.force true 0 (.close false 48))))))))))))) (.force false
    34 (.force true 18 (.force false 66 (.force true 10 (.force false 154 (.fork 76 (.force true
    12 (.force true 72 (.force false 136 (.force true 160 (.fork 52 (.force true 20 (.force
    false 132 (.force true 192 (.force false 240 (.close true 0))))) (.force false 60 (.force
    true 0 (.close false 80)))))))) (.fork 84 (.force true 20 (.fork 44 (.force true 12 (.force
    false 132 (.force true 192 (.force true 0 (.close false 48))))) (.force false 60 (.fork 140
    (.force true 0 (.close false 232)) (.force false 132 (.force true 192 (.force true 0 (.close
    false 136)))))))) (.force false 68 (.force true 192 (.force false 80 (.force true 96 (.force
    false 232 (.force true 0 (.close false 60))))))))))))))))))) (.force false 33 (.force true
    17 (.force false 129 (.force true 9 (.force false 89 (.fork 42 (.force true 10 (.force false
    66 (.force true 18 (.force false 154 (.fork 76 (.force true 12 (.fork 52 (.force true 20
    (.force false 132 (.force true 192 (.force true 0 (.close false 40))))) (.force false 60
    (.fork 148 (.force true 20 (.force true 0 (.close false 232))) (.force false 132 (.force
    true 192 (.force true 0 (.close false 144)))))))) (.fork 84 (.force true 20 (.force true 80
    (.force false 144 (.force true 160 (.fork 44 (.force true 12 (.force false 132 (.force true
    192 (.force false 232 (.close true 0))))) (.force false 60 (.force true 0 (.close false
    72)))))))) (.force false 68 (.force true 192 (.force false 72 (.force true 96 (.force false
    240 (.force true 0 (.close false 60))))))))))))) (.force false 34 (.force true 18 (.force
    false 66 (.force true 10 (.force false 154 (.fork 76 (.force true 12 (.force true 72 (.force
    false 40 (.force true 48 (.force true 160 (.force false 240 (.close true 0))))))) (.fork 84
    (.force true 20 (.fork 44 (.force true 12 (.force false 132 (.force true 192 (.force true 0
    (.close false 40))))) (.force false 60 (.force true 48 (.force false 144 (.force true 192
    (.force false 204 (.close true 0)))))))) (.force false 68 (.force true 192 (.force false 80
    (.force true 96 (.force false 232 (.force true 0 (.close false 40)))))))))))))))))))))))))

private def tree23_9 : Tree :=
  .fork 194 (.force true 226 (.fork 44 (.force true 12 (.fork 84 (.force true 20 (.force false
    132 (.force true 160 (.force true 192 (.force false 232 (.force false 240 (.force true 0
    (.close false 24)))))))) (.force false 68 (.force true 192 (.force false 92 (.fork 74
    (.force true 10 (.force true 66 (.force false 136 (.force true 160 (.force false 240 (.force
    true 0 (.close false 48))))))) (.force false 72 (.force true 96 (.force false 240 (.force
    true 40 (.force false 136 (.force true 160 (.force true 0 (.close false 48))))))))))))))
    (.fork 52 (.force true 20 (.fork 76 (.force true 12 (.force false 132 (.force true 160
    (.force true 192 (.force false 232 (.force false 240 (.force true 0 (.close false 24))))))))
    (.force false 68 (.force true 192 (.force false 92 (.fork 74 (.force true 10 (.force true 66
    (.fork 50 (.force true 18 (.force false 144 (.force true 160 (.force false 172 (.force false
    232 (.close true 0)))))) (.force false 58 (.fork 140 (.force true 0 (.close false 144))
    (.force false 132 (.force false 136 (.close true 160)))))))) (.force false 72 (.force true
    96 (.force false 240 (.force true 160 (.force false 172 (.force true 0 (.close false
    58))))))))))))) (.force false 36 (.force true 160 (.fork 28 (.force true 12 (.force true 20
    (.force false 68 (.force true 192 (.force true 30 (.force false 232 (.force false 240
    (.close true 96)))))))) (.force false 60 (.fork 50 (.force true 18 (.force true 34 (.fork 74
    (.force true 10 (.fork 104 (.force true 96 (.force false 240 (.force true 0 (.close false
    68)))) (.force false 232 (.force true 192 (.force false 240 (.force true 0 (.close false
    68))))))) (.force false 90 (.fork 104 (.force true 96 (.force false 240 (.force true 0
    (.close false 68)))) (.force false 232 (.force true 192 (.force false 240 (.force true 0
    (.close false 68)))))))))) (.force false 48 (.force true 96 (.force false 232 (.force true
    192 (.fork 76 (.force true 12 (.force false 132 (.force true 0 (.close false 90)))) (.force
    false 68 (.force true 80 (.force true 20 (.force false 72 (.force false 132 (.force true 136
    (.force false 144 (.close true 0))))))))))))))))))))) (.force false 198 (.fork 74 (.force
    true 10 (.force false 130 (.force true 18 (.force false 58 (.fork 44 (.force true 12 (.force
    true 40 (.force false 136 (.force true 192 (.fork 84 (.force true 20 (.force false 132
    (.force true 160 (.force false 240 (.close true 0))))) (.force false 92 (.force true 0
    (.close false 48)))))))) (.fork 52 (.force true 20 (.fork 76 (.force true 12 (.force false
    132 (.force true 160 (.force true 0 (.close false 80))))) (.force false 92 (.fork 140
    (.force true 0 (.close false 232)) (.force false 132 (.force true 160 (.force true 0 (.close
    false 136)))))))) (.force false 36 (.force true 160 (.force false 48 (.force true 96 (.force
    false 232 (.force true 0 (.close false 92))))))))))))) (.force false 66 (.force true 18
    (.force false 130 (.force true 10 (.force false 58 (.fork 44 (.force true 12 (.force true 40
    (.force false 72 (.force true 80 (.force true 192 (.force false 240 (.close true 0)))))))
    (.fork 52 (.force true 20 (.fork 76 (.force true 12 (.force false 132 (.force true 160
    (.force true 0 (.close false 72))))) (.force false 92 (.force true 80 (.force false 144
    (.force true 160 (.force false 172 (.close true 0)))))))) (.force false 36 (.force true 160
    (.force false 48 (.force true 80 (.force true 96 (.force false 144 (.force false 232 (.close
    true 0)))))))))))))))))

private def tree23_10 : Tree :=
  .fork 194 (.force true 226 (.fork 44 (.force true 12 (.fork 84 (.force true 20 (.force false
    132 (.force true 160 (.force true 192 (.force false 232 (.force false 240 (.force true 0
    (.close false 24)))))))) (.force false 68 (.force true 192 (.force false 92 (.fork 82
    (.force true 18 (.force true 66 (.fork 42 (.force true 10 (.force false 136 (.force true 160
    (.force false 240 (.close true 0))))) (.force false 58 (.fork 148 (.force true 20 (.force
    true 0 (.close false 136))) (.force false 132 (.force false 144 (.close true 160))))))))
    (.force false 80 (.force true 96 (.force false 232 (.force true 160 (.force false 132
    (.force true 0 (.close false 58))))))))))))) (.fork 52 (.force true 20 (.fork 76 (.force
    true 12 (.force false 132 (.force true 160 (.force true 192 (.force false 232 (.force false
    240 (.force true 0 (.close false 24)))))))) (.force false 68 (.force true 192 (.force false
    92 (.fork 82 (.force true 18 (.force true 66 (.force false 144 (.force true 160 (.force
    false 172 (.force false 232 (.close true 0))))))) (.force false 80 (.force true 96 (.force
    false 232 (.force true 48 (.force false 144 (.force true 160 (.force true 0 (.close false
    40)))))))))))))) (.force false 36 (.force true 160 (.fork 28 (.force true 12 (.force true 20
    (.force false 68 (.force true 192 (.force true 30 (.force false 232 (.force false 240
    (.close true 96)))))))) (.force false 60 (.fork 42 (.force true 10 (.force true 34 (.fork 82
    (.force true 18 (.fork 104 (.force true 96 (.force false 240 (.force true 0 (.close false
    68)))) (.force false 232 (.force true 192 (.force false 240 (.force true 0 (.close false
    68))))))) (.force false 90 (.fork 104 (.force true 72 (.force true 96 (.force false 136
    (.force false 240 (.close true 0))))) (.force false 232 (.force true 72 (.force true 192
    (.force false 240 (.force true 0 (.close false 68))))))))))) (.force false 40 (.force true
    96 (.force false 240 (.force true 192 (.fork 76 (.force true 12 (.force true 72 (.force
    false 132 (.force false 136 (.force true 144 (.close true 0)))))) (.force false 68 (.force
    false 204 (.force true 0 (.close false 90))))))))))))))))) (.force false 198 (.fork 74
    (.force true 10 (.force false 130 (.force true 18 (.force false 58 (.fork 44 (.force true 12
    (.fork 84 (.force true 20 (.force false 132 (.force true 160 (.force true 0 (.close false
    80))))) (.force false 92 (.force true 72 (.force false 136 (.force true 160 (.force true 0
    (.close false 80)))))))) (.fork 52 (.force true 20 (.force true 48 (.force false 80 (.force
    true 192 (.force true 0 (.close false 40)))))) (.force false 36 (.force true 160 (.force
    false 40 (.force true 72 (.force true 96 (.force false 136 (.force false 240 (.close true
    0)))))))))))))) (.force false 66 (.force true 18 (.force false 130 (.force true 10 (.force
    false 58 (.fork 44 (.force true 12 (.fork 84 (.force true 20 (.force false 132 (.force true
    160 (.force true 0 (.close false 72))))) (.force false 92 (.fork 148 (.force true 20 (.force
    true 0 (.close false 232))) (.force false 132 (.force true 160 (.force true 0 (.close false
    144)))))))) (.fork 52 (.force true 20 (.force true 48 (.force false 144 (.force true 192
    (.fork 76 (.force true 12 (.force false 132 (.force true 160 (.force false 232 (.close true
    0))))) (.force false 92 (.force true 0 (.close false 40)))))))) (.force false 36 (.force
    true 160 (.force false 40 (.force true 96 (.force false 240 (.force true 0 (.close false
    92))))))))))))))))

private def tree23_11 : Tree :=
  .force true 3 (.force true 5 (.force true 6 (.fork 97 tree23_8 (.force false 99 (.force false
    101 (.fork 161 (.fork 41 (.force true 9 (.force false 65 (.force true 17 (.force false 153
    (.fork 162 tree23_9 (.force false 166 (.fork 42 (.force true 10 (.force false 130 (.force
    true 18 (.force false 90 (.fork 76 (.force true 12 (.fork 52 (.force true 20 (.force false
    132 (.force true 192 (.force true 0 (.close false 48))))) (.force false 60 (.force true 40
    (.force false 136 (.force true 192 (.force true 0 (.close false 48)))))))) (.fork 84 (.force
    true 20 (.force true 80 (.force false 48 (.force true 160 (.force true 0 (.close false
    72)))))) (.force false 68 (.force true 192 (.force false 72 (.force true 96 (.force false
    240 (.force true 0 (.close false 48))))))))))))) (.force false 34 (.force true 18 (.force
    false 130 (.force true 10 (.force false 90 (.fork 76 (.force true 12 (.fork 52 (.force true
    20 (.force false 132 (.force true 192 (.force true 0 (.close false 40))))) (.force false 60
    (.fork 148 (.force true 20 (.force true 0 (.close false 232))) (.force false 132 (.force
    true 192 (.force true 0 (.close false 144)))))))) (.fork 84 (.force true 20 (.force true 80
    (.force false 144 (.force true 160 (.fork 44 (.force true 12 (.force false 132 (.force true
    192 (.force false 232 (.close true 0))))) (.force false 60 (.force true 0 (.close false
    72)))))))) (.force false 68 (.force true 192 (.force false 72 (.force true 96 (.force false
    240 (.force true 0 (.close false 60))))))))))))))))))))) (.force false 33 (.force true 17
    (.force false 65 (.force true 9 (.force false 153 (.fork 162 tree23_10 (.force false 166
    (.fork 42 (.force true 10 (.force false 130 (.force true 18 (.force false 90 (.fork 76
    (.force true 12 (.force true 72 (.force false 136 (.force true 160 (.fork 52 (.force true 20
    (.force false 132 (.force true 192 (.force false 240 (.close true 0))))) (.force false 60
    (.force true 0 (.close false 80)))))))) (.fork 84 (.force true 20 (.fork 44 (.force true 12
    (.force false 132 (.force true 192 (.force true 0 (.close false 48))))) (.force false 60
    (.fork 140 (.force true 0 (.close false 232)) (.force false 132 (.force true 192 (.force
    true 0 (.close false 136)))))))) (.force false 68 (.force true 192 (.force false 80 (.force
    true 96 (.force false 232 (.force true 0 (.close false 60))))))))))))) (.force false 34
    (.force true 18 (.force false 130 (.force true 10 (.force false 90 (.fork 76 (.force true 12
    (.force true 72 (.force false 40 (.force true 48 (.force true 160 (.force false 240 (.close
    true 0))))))) (.fork 84 (.force true 20 (.fork 44 (.force true 12 (.force false 132 (.force
    true 192 (.force true 0 (.close false 40))))) (.force false 60 (.force true 48 (.force false
    144 (.force true 192 (.force false 204 (.close true 0)))))))) (.force false 68 (.force true
    192 (.force false 80 (.force true 96 (.force false 232 (.force true 0 (.close false
    40))))))))))))))))))))))) (.force false 33 (.force false 163 (.force false 165 (.force true
    9 (.force true 17 (.close false 65))))))))))))

private def tree23 : Tree :=
  tree23_11

-- END generated trees

theorem exclude240 : ¬ ∃ x, Fits 240 22 x :=
  exclude (tree := tree240) (by decide +kernel)

theorem exclude113 : ¬ ∃ x, Fits 113 22 x :=
  exclude (tree := tree113) (by decide +kernel)

theorem exclude51 : ¬ ∃ x, Fits 51 22 x :=
  exclude (tree := tree51) (by decide +kernel)

theorem exclude23 : ¬ ∃ x, Fits 23 22 x :=
  exclude (tree := tree23) (by decide +kernel)

/-- Normalized exclusions only, with the omitted pair degrees as inputs. -/
theorem normalized {q : Nat} (hq : q ∈ [240, 113, 51, 23]) : ¬ ∃ x, Fits q 22 x := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact exclude240
  · exact exclude113
  · exact exclude51
  · exact exclude23

end AutoMath.ZarankiewiczK44Eight.TwoHoles
