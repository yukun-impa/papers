/-
Uniform local mex verification for the proposed tile model of the subtraction
game with moves `{4, 5, 10, 15t + 14}` (`t ≥ 1`).

Reference:
- `projects/subtraction-residue-fourteen/PROBLEM.md`
- `research/notes/2bf60f629f26.md`
- `research/search/theorem-scout/subtraction_4510.py`
-/

namespace AutoMath.SubtractionResidueFourteenLocal

/-- The eleven tile words appearing in the candidate periodic decomposition. -/
inductive Tile where
  | H
  | B
  | D
  | J1
  | J
  | K0
  | K1
  | K2
  | K
  | E0
  | E
  deriving DecidableEq, Repr

/-- Explicit Grundy entries for each tile symbol. -/
def tileWord : Tile → List Nat
  | .H  => [0, 0, 0, 0, 1, 1, 1, 1, 2, 0, 2, 2, 3, 1, 3]
  | .B  => [0, 0, 0, 0, 1, 1, 1, 1, 2, 0, 3, 2, 3, 1, 2]
  | .D  => [0, 0, 2, 0, 1, 1, 3, 1, 2, 0, 4, 2, 0, 1, 2]
  | .J1 => [0, 4, 2, 0, 1, 3, 0, 1, 2, 0, 1, 2, 0, 1, 2]
  | .J  => [0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2]
  | .K0 => [3, 4, 2, 0, 2, 0, 0, 1, 3, 1, 1, 2, 0, 2, 3]
  | .K1 => [4, 1, 2, 0, 3, 0, 0, 1, 2, 1, 1, 2, 0, 4, 2]
  | .K2 => [3, 1, 2, 0, 4, 0, 0, 1, 2, 1, 1, 2, 0, 4, 2]
  | .K  => [3, 1, 2, 0, 4, 0, 0, 1, 2, 1, 1, 2, 0, 3, 2]
  | .E0 => [3, 1, 3]
  | .E  => [3, 1, 2]

/-- Tile symbol `R(k, u)` with `T = t + 2` explicit. -/
def tileCode (T k u : Nat) : Tile :=
  if 4 ≤ u then
    if k + 2 ≤ u then .H else .B
  else if u = 3 then
    if k ≤ 1 then .H else .D
  else if u = 2 then
    if k = 0 then .H else if k = 1 then .J1 else .J
  else if u = 1 then
    if k = 0 then .K0
    else if k = 1 then .K1
    else if k + 2 ≤ T then .K2
    else .K
  else
    if k = 0 then .E0 else .E

/-- The stated tile word `R(k, u)` as a list of Grundy values. -/
def R (T k u : Nat) : List Nat :=
  tileWord (tileCode T k u)

/-- Preceding ten symbols before tile `(k, u)`, with `none` for illegal options. -/
def leftWord (T k u : Nat) : List (Option Nat) :=
  if u < T then
    ((R T k (u + 1)).drop 5).map some
  else if 0 < k then
    (((R T (k - 1) 1).drop 8) ++ R T (k - 1) 0).map some
  else
    List.replicate 10 none

/-- Delayed word for the fourth move `c = 15t + 14` at tile `(k, u)`,
with `none` for illegal options. -/
def delayWord (T k u : Nat) : List (Option Nat) :=
  if 3 ≤ u then
    if 0 < k then
      (((R T (k - 1) (u - 1)).drop 4) ++ ((R T (k - 1) (u - 2)).take 4)).map some
    else
      List.replicate 15 none
  else if u = 2 then
    let prev :=
      if 0 < k then
        (((R T (k - 1) 1).drop 4) ++ R T (k - 1) 0).map some
      else
        List.replicate 14 none
    prev ++ (((R T k T).take 1).map some)
  else if u = 1 then
    (((R T k T).drop 1) ++ ((R T k (T - 1)).take 1)).map some
  else
    (((R T k (T - 1)).drop 1).take 3).map some

/-- Local tile context: preceding 10 symbols, current tile word, and delayed word. -/
structure Context where
  left : List (Option Nat)
  word : List Nat
  delay : List (Option Nat)
  deriving DecidableEq, Repr

/-- Context at `(T, k, u)` with `T = t + 2`. -/
def context (T k u : Nat) : Context :=
  { left := leftWord T k u, word := R T k u, delay := delayWord T k u }

/-- Safe lookup into an `Option Nat` list, returning `none` out of bounds. -/
def optAt (xs : List (Option Nat)) (i : Nat) : Option Nat :=
  match xs[i]? with
  | some v => v
  | none => none

/-- Legal move options at column `z` of context `c`: moves `4, 5, 10, c`.
Illegal options (`none`) do not witness any value. -/
def colOption (c : Context) (z x : Nat) : Prop :=
  let window := c.left ++ c.word.map some
  optAt window (10 + z - 4) = some x ∨
  optAt window (10 + z - 5) = some x ∨
  optAt window (10 + z - 10) = some x ∨
  optAt c.delay z = some x

instance (c : Context) (z x : Nat) : Decidable (colOption c z x) := by
  unfold colOption
  infer_instance

/-- Mex rule at legal column `z`: exclusion of `word[z]` and presence of all smaller values. -/
def colMex (c : Context) (z : Nat) : Prop :=
  match c.word[z]? with
  | none => True
  | some val => ¬ colOption c z val ∧ ∀ x < val, colOption c z x

instance (c : Context) (z : Nat) : Decidable (colMex c z) := by
  unfold colMex
  cases c.word[z]? <;> infer_instance

/-- Every legal column of `c` satisfies the local mex rule, with matching lengths. -/
def contextLocalMex (c : Context) : Prop :=
  c.left.length = 10 ∧
  c.delay.length = c.word.length ∧
  ∀ z < c.word.length, colMex c z

instance (c : Context) : Decidable (contextLocalMex c) := by
  unfold contextLocalMex
  infer_instance

/-- Witness `(T, k, u)` triples realizing all 44 distinct tile contexts. -/
def witnessTriples : List (Nat × Nat × Nat) :=
  [ (3, 0, 3), (5, 4, 0), (4, 3, 0), (3, 2, 0), (4, 1, 0), (4, 2, 0), (3, 1, 0), (3, 0, 0),
    (4, 0, 3), (3, 0, 2), (5, 1, 4), (6, 3, 5), (5, 2, 4), (4, 1, 3), (7, 5, 6), (6, 4, 5),
    (5, 3, 4), (4, 2, 3), (3, 1, 2), (3, 0, 1), (7, 6, 6), (6, 5, 5), (5, 4, 4), (4, 3, 3),
    (3, 2, 2), (3, 3, 2), (4, 3, 2), (4, 3, 1), (3, 2, 1), (4, 2, 1), (6, 6, 6), (5, 5, 5),
    (4, 4, 4), (3, 3, 3), (5, 2, 5), (5, 3, 5), (4, 2, 4), (6, 5, 6), (5, 4, 5), (4, 3, 4),
    (3, 2, 3), (3, 1, 1), (4, 1, 4), (3, 1, 3) ]

/-- The 44 reachable contexts generated by `witnessTriples`. -/
def reachableContexts : List Context :=
  witnessTriples.map (fun p => context p.1 p.2.1 p.2.2)

theorem reachableContexts_length : reachableContexts.length = 44 := by
  decide

theorem reachableContexts_distinct : reachableContexts.Nodup := by
  decide

theorem reachableContexts_columns :
    (reachableContexts.map (fun c => c.word.length)).sum = 576 := by
  decide

theorem witnessTriples_valid :
    ∀ p ∈ witnessTriples, 3 ≤ p.1 ∧ p.2.2 ≤ p.1 := by
  decide

/-- Kernel-checked local mex across all 44 contexts (576 legal columns). -/
theorem all_reachable_localMex :
    ∀ c ∈ reachableContexts, contextLocalMex c := by
  decide

/-- Specific check: `T = 3`, round zero (`k = 0`) contexts and `u = 2, z = 14` current-round read. -/
theorem T3_round0_and_u2_z14 :
    context 3 0 3 ∈ reachableContexts ∧
    context 3 0 2 ∈ reachableContexts ∧
    context 3 0 1 ∈ reachableContexts ∧
    context 3 0 0 ∈ reachableContexts ∧
    optAt (delayWord 3 0 2) 14 = some 0 ∧
    (R 3 0 3)[0]? = some 0 := by
  decide

private theorem tileCode_zero (T k : Nat) :
    tileCode T k 0 = if k = 0 then .E0 else .E := by
  unfold tileCode
  simp only [show ¬ (4 ≤ (0 : Nat)) by omega, show (0 : Nat) ≠ 3 by omega,
    show (0 : Nat) ≠ 2 by omega, show (0 : Nat) ≠ 1 by omega, ↓reduceIte]

private theorem tileCode_one (T k : Nat) :
    tileCode T k 1 =
      if k = 0 then .K0 else if k = 1 then .K1 else if k + 2 ≤ T then .K2 else .K := by
  unfold tileCode
  simp only [show ¬ (4 ≤ (1 : Nat)) by omega, show (1 : Nat) ≠ 3 by omega,
    show (1 : Nat) ≠ 2 by omega, ↓reduceIte]

private theorem tileCode_two (T k : Nat) :
    tileCode T k 2 = if k = 0 then .H else if k = 1 then .J1 else .J := by
  unfold tileCode
  simp only [show ¬ (4 ≤ (2 : Nat)) by omega, show (2 : Nat) ≠ 3 by omega, ↓reduceIte]

private theorem tileCode_three (T k : Nat) :
    tileCode T k 3 = if k ≤ 1 then .H else .D := by
  unfold tileCode
  simp only [show ¬ (4 ≤ (3 : Nat)) by omega, ↓reduceIte]

private theorem tileCode_ge_four {T k u : Nat} (hu : 4 ≤ u) :
    tileCode T k u = if k + 2 ≤ u then .H else .B := by
  unfold tileCode
  simp only [hu, ↓reduceIte]

theorem delay_u2_z14_current_round (T k : Nat) (_hT : 3 ≤ T) :
    optAt (delayWord T k 2) 14 = (R T k T)[0]? := by
  unfold delayWord R
  simp only [show ¬ (3 ≤ (2 : Nat)) by omega, ↓reduceIte]
  by_cases hk : 0 < k
  · simp only [hk, ↓reduceIte, tileCode_one, tileCode_zero]
    by_cases hT3 : T = 3
    · subst hT3
      simp only [tileCode_three]
      repeat (first | omega | decide | split)
    · have hT4 : 4 ≤ T := by omega
      simp only [tileCode_ge_four hT4]
      repeat (first | omega | decide | split)
  · simp only [hk, ↓reduceIte]
    by_cases hT3 : T = 3
    · subst hT3
      simp only [tileCode_three]
      repeat (first | omega | decide | split)
    · have hT4 : 4 ≤ T := by omega
      simp only [tileCode_ge_four hT4]
      repeat (first | omega | decide | split)

theorem delay_u2_z14_is_zero (T k : Nat) (hT : 3 ≤ T) :
    optAt (delayWord T k 2) 14 = some 0 := by
  rw [delay_u2_z14_current_round T k hT]
  unfold R
  by_cases hT3 : T = 3
  · subst hT3
    simp only [tileCode_three]
    repeat (first | omega | decide | split)
  · have hT4 : 4 ≤ T := by omega
    simp only [tileCode_ge_four hT4]
    repeat (first | omega | decide | split)

private theorem coverage_u0 (T k : Nat) (hT : 3 ≤ T) :
    context T k 0 ∈ reachableContexts := by
  unfold context leftWord delayWord R
  have hlt : (0 : Nat) < T := by omega
  simp only [hlt, ↓reduceIte, show ¬ (3 ≤ (0 : Nat)) by omega,
    show (0 : Nat) ≠ 2 by omega, show (0 : Nat) ≠ 1 by omega,
    show (0 : Nat) + 1 = 1 by rfl, tileCode_zero, tileCode_one]
  by_cases hT3 : T = 3
  · subst hT3
    simp only [show (3 : Nat) - 1 = 2 by rfl, tileCode_two]
    repeat (first | omega | decide | split)
  · by_cases hT4 : T = 4
    · subst hT4
      simp only [show (4 : Nat) - 1 = 3 by rfl, tileCode_three]
      repeat (first | omega | decide | split)
    · have hT5 : 4 ≤ T - 1 := by omega
      simp only [tileCode_ge_four hT5]
      repeat (first | omega | decide | split)

private theorem coverage_u1 (T k : Nat) (hT : 3 ≤ T) :
    context T k 1 ∈ reachableContexts := by
  unfold context leftWord delayWord R
  have hlt : (1 : Nat) < T := by omega
  simp only [hlt, ↓reduceIte, show ¬ (3 ≤ (1 : Nat)) by omega,
    show (1 : Nat) ≠ 2 by omega, show (1 : Nat) + 1 = 2 by rfl,
    tileCode_one, tileCode_two]
  by_cases hT3 : T = 3
  · subst hT3
    simp only [show (3 : Nat) - 1 = 2 by rfl, tileCode_three, tileCode_two]
    repeat (first | omega | decide | split)
  · by_cases hT4 : T = 4
    · subst hT4
      simp only [show (4 : Nat) - 1 = 3 by rfl, tileCode_ge_four (by omega : 4 ≤ 4), tileCode_three]
      repeat (first | omega | decide | split)
    · have hT_ge4 : 4 ≤ T := by omega
      have hTm1_ge4 : 4 ≤ T - 1 := by omega
      simp only [tileCode_ge_four hT_ge4, tileCode_ge_four hTm1_ge4]
      repeat (first | omega | decide | split)

private theorem coverage_u2 (T k : Nat) (hT : 3 ≤ T) :
    context T k 2 ∈ reachableContexts := by
  unfold context leftWord delayWord R
  have hlt : (2 : Nat) < T := by omega
  simp only [hlt, ↓reduceIte, show ¬ (3 ≤ (2 : Nat)) by omega,
    show (2 : Nat) + 1 = 3 by rfl,
    tileCode_two, tileCode_three, tileCode_zero, tileCode_one]
  by_cases hT3 : T = 3
  · subst hT3
    simp only [tileCode_three]
    repeat (first | omega | decide | split)
  · have hT4 : 4 ≤ T := by omega
    simp only [tileCode_ge_four hT4]
    repeat (first | omega | decide | split)

private theorem coverage_u3 (T k : Nat) (hT : 3 ≤ T) :
    context T k 3 ∈ reachableContexts := by
  unfold context leftWord delayWord R
  simp only [show (3 : Nat) ≤ 3 by omega, ↓reduceIte,
    show (3 : Nat) + 1 = 4 by rfl, show (3 : Nat) - 1 = 2 by rfl, show (3 : Nat) - 2 = 1 by rfl,
    tileCode_three, tileCode_zero, tileCode_one, tileCode_two]
  by_cases hT3 : T = 3
  · subst hT3
    simp only [show ¬ ((3 : Nat) < 3) by omega, ↓reduceIte]
    repeat (first | omega | decide | split)
  · have hlt : (3 : Nat) < T := by omega
    simp only [hlt, ↓reduceIte, tileCode_ge_four (by omega : 4 ≤ 4)]
    repeat (first | omega | decide | split)

private theorem coverage_uge4 (T k u : Nat) (hu4 : 4 ≤ u) (huT : u ≤ T) :
    context T k u ∈ reachableContexts := by
  unfold context leftWord delayWord R
  have hu3 : 3 ≤ u := by omega
  simp only [hu3, ↓reduceIte, tileCode_ge_four hu4]
  by_cases hu_eq_T : u = T
  · subst hu_eq_T
    simp only [show ¬ (u < u) by omega, ↓reduceIte, tileCode_zero, tileCode_one]
    by_cases hu4eq : u = 4
    · subst hu4eq
      simp only [show (4 : Nat) - 1 = 3 by rfl, show (4 : Nat) - 2 = 2 by rfl,
        tileCode_three, tileCode_two]
      repeat (first | omega | decide | split)
    · by_cases hu5eq : u = 5
      · subst hu5eq
        simp only [show (5 : Nat) - 1 = 4 by rfl, show (5 : Nat) - 2 = 3 by rfl,
          tileCode_ge_four (by omega : 4 ≤ 4), tileCode_three]
        repeat (first | omega | decide | split)
      · have h1 : 4 ≤ u - 1 := by omega
        have h2 : 4 ≤ u - 2 := by omega
        simp only [tileCode_ge_four h1, tileCode_ge_four h2]
        repeat (first | omega | decide | split)
  · have hu_lt_T : u < T := by omega
    have hu1 : 4 ≤ u + 1 := by omega
    simp only [hu_lt_T, ↓reduceIte, tileCode_ge_four hu1]
    by_cases hu4eq : u = 4
    · subst hu4eq
      simp only [show (4 : Nat) - 1 = 3 by rfl, show (4 : Nat) - 2 = 2 by rfl,
        tileCode_three, tileCode_two]
      repeat (first | omega | decide | split)
    · by_cases hu5eq : u = 5
      · subst hu5eq
        simp only [show (5 : Nat) - 1 = 4 by rfl, show (5 : Nat) - 2 = 3 by rfl,
          tileCode_ge_four (by omega : 4 ≤ 4), tileCode_three]
        repeat (first | omega | decide | split)
      · have h1 : 4 ≤ u - 1 := by omega
        have h2 : 4 ≤ u - 2 := by omega
        simp only [tileCode_ge_four h1, tileCode_ge_four h2]
        repeat (first | omega | decide | split)

/-- Every reachable tile `(k, u)` for any `t ≥ 1` (`T = t + 2`) produces one of the 44 contexts. -/
theorem context_mem_reachable (t k u : Nat) (ht : 1 ≤ t) (hu : u ≤ t + 2) :
    context (t + 2) k u ∈ reachableContexts := by
  have hT : 3 ≤ t + 2 := by omega
  by_cases h0 : u = 0
  · subst h0; exact coverage_u0 (t + 2) k hT
  · by_cases h1 : u = 1
    · subst h1; exact coverage_u1 (t + 2) k hT
    · by_cases h2 : u = 2
      · subst h2; exact coverage_u2 (t + 2) k hT
      · by_cases h3 : u = 3
        · subst h3; exact coverage_u3 (t + 2) k hT
        · have hu4 : 4 ≤ u := by omega
          exact coverage_uge4 (t + 2) k u hu4 hu

/-- Uniform local mex theorem for all `t ≥ 1`, round `k`, and tile `u ≤ t + 2`. -/
theorem uniform_local_mex (t k u : Nat) (ht : 1 ≤ t) (hu : u ≤ t + 2) :
    contextLocalMex (context (t + 2) k u) :=
  all_reachable_localMex _ (context_mem_reachable t k u ht hu)

end AutoMath.SubtractionResidueFourteenLocal
