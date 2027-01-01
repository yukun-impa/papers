import AutoMath.SubtractionResidueFourteenLocal

/-!
# The Grundy sequence for subtraction moves 4, 5, 10 and 15t + 14

Coordinates count tiles from the right. Each round starts with tile T and
ends in the three letters of tile 0. We identify the entries of the local
mex windows with the guarded heap lookups, including all round boundaries.
-/

namespace AutoMath.SubtractionResidueFourteen

open SubtractionResidueFourteenLocal

abbrev T (t : Nat) := t + 2
abbrev c (t : Nat) := 15 * t + 14
abbrev p (t : Nat) := c t + 19

theorem p_eq (t : Nat) : p t = 15 * T t + 3 := by
  unfold p c T
  omega

theorem p_pos (t : Nat) : 0 < p t := by
  rw [p_eq]
  omega

def Valid (t u z : Nat) : Prop :=
  u ≤ T t ∧ z < 15 ∧ (u = 0 → z < 3)

def heap (t k u z : Nat) : Nat :=
  k * p t + (15 * (T t - u) + z)

def coords (t n : Nat) : Nat × Nat × Nat :=
  let r := n % p t
  (n / p t, T t - r / 15, r % 15)

theorem coords_heap {t u z : Nat} (k : Nat) (h : Valid t u z) :
    coords t (heap t k u z) = (k, u, z) := by
  unfold Valid at h
  have hr : 15 * (T t - u) + z < p t := by rw [p_eq]; omega
  unfold coords heap
  rw [Nat.mul_comm k, Nat.mul_add_div (p_pos t), Nat.div_eq_of_lt hr,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  dsimp only
  rw [Nat.mul_add_div (by decide : 0 < 15), Nat.div_eq_of_lt h.2.1,
      Nat.mul_add_mod, Nat.mod_eq_of_lt h.2.1, Nat.add_zero, Nat.add_zero,
      Nat.sub_sub_self h.1]

theorem coords_spec (t n : Nat) :
    let (k, u, z) := coords t n
    Valid t u z ∧ heap t k u z = n := by
  have hr := Nat.mod_lt n (p_pos t)
  have hp := p_eq t
  have hn := Nat.div_add_mod' n (p t)
  dsimp only [coords, Valid, heap]
  omega

/-- It suffices to prove a heap property for arbitrary valid coordinates. -/
theorem decompose (t n : Nat) :
    ∃ k u z, Valid t u z ∧ heap t k u z = n := by
  have h := coords_spec t n
  generalize coords t n = triple at h
  obtain ⟨k, u, z⟩ := triple
  exact ⟨k, u, z, h⟩

theorem R_length (a k u : Nat) :
    (R a k u).length = if u = 0 then 3 else 15 := by
  unfold R tileCode
  repeat (first | rfl | omega | split)

theorem Valid.lt_length {t u z : Nat} (h : Valid t u z) (k : Nat) :
    z < (R (T t) k u).length := by
  unfold Valid at h
  rw [R_length]
  split <;> omega

/-- Read the infinite tile word. The default is unreachable by `read_heap`. -/
def cand (t n : Nat) : Nat :=
  let (k, u, z) := coords t n
  ((R (T t) k u)[z]?).getD 0

theorem cand_heap {t u z : Nat} (k : Nat) (h : Valid t u z) :
    cand t (heap t k u z) = ((R (T t) k u)[z]?).getD 0 := by
  unfold cand
  rw [coords_heap k h]

theorem read_heap {t u z : Nat} (k : Nat) (h : Valid t u z) :
    (R (T t) k u)[z]? = some (cand t (heap t k u z)) := by
  rw [cand_heap k h, List.getElem?_eq_getElem (h.lt_length k)]
  rfl

/-- The value of a legal move, with the guard checked before subtraction. -/
def predAt (t n s : Nat) : Option Nat :=
  if s ≤ n then some (cand t (n - s)) else none

/-- Identify a predecessor by adding the move back. This proves legality
at the same time, avoiding equations with truncated subtraction. -/
private theorem read_pred {t k u z n s : Nat} (h : Valid t u z)
    (hn : n = heap t k u z + s) :
    (R (T t) k u)[z]? = predAt t n s := by
  rw [read_heap k h, hn]
  simp [predAt]

private theorem optAt_map (xs : List Nat) (i : Nat) :
    optAt (xs.map some) i = xs[i]? := by
  unfold optAt
  rw [List.getElem?_map]
  cases xs[i]? <;> rfl

private theorem optAt_none (n i : Nat) :
    optAt (List.replicate n none) i = none := by
  unfold optAt
  rw [List.getElem?_replicate]
  by_cases hi : i < n <;> simp [hi]

private theorem optAt_left {xs ys : List (Option Nat)} {i : Nat} (h : i < xs.length) :
    optAt (xs ++ ys) i = optAt xs i := by
  unfold optAt
  rw [List.getElem?_append_left h]

private theorem optAt_right {xs ys : List (Option Nat)} {i : Nat} (h : xs.length ≤ i) :
    optAt (xs ++ ys) i = optAt ys (i - xs.length) := by
  unfold optAt
  rw [List.getElem?_append_right h]

theorem heap_succ (t k u z : Nat) :
    heap t (k + 1) u z = heap t k u z + p t := by
  unfold heap
  rw [Nat.succ_mul]
  omega

/-- The ten-letter prefix handles any backward distance up to ten.
At the start of a positive round its first seven letters come from the
last full tile and its last three letters from the short ending. -/
theorem small_lookup {t u z s : Nat} (k : Nat) (ht : 1 ≤ t)
    (h : Valid t u z) (hs : s ≤ 10) :
    optAt (leftWord (T t) k u ++ (R (T t) k u).map some) (10 + z - s) =
      predAt t (heap t k u z) s := by
  have hl : (leftWord (T t) k u).length = 10 :=
    (uniform_local_mex t k u ht h.1).1
  unfold Valid at h
  by_cases hz : s ≤ z
  · rw [optAt_right (by omega), hl, optAt_map]
    apply read_pred
    · unfold Valid; omega
    · unfold heap; omega
  rw [optAt_left (by omega)]
  unfold leftWord
  by_cases hu : u < T t
  · rw [ite_eq_left hu, optAt_map, List.getElem?_drop]
    apply read_pred
    · unfold Valid; omega
    · unfold heap; omega
  rw [ite_eq_right hu]
  have huT : u = T t := by omega
  subst u
  cases k with
  | zero =>
    rw [ite_eq_right (by decide), optAt_none, predAt, ite_eq_right]
    simp only [heap, Nat.zero_mul]
    omega
  | succ k =>
    have hp := p_eq t
    have hT : 3 ≤ T t := by unfold T; omega
    rw [ite_eq_left (Nat.succ_pos k), Nat.succ_sub_one, optAt_map, heap_succ]
    have h7 : ((R (T t) k 1).drop 8).length = 7 := by
      rw [List.length_drop, R_length]; rfl
    by_cases hi : 10 + z - s < 7
    · rw [List.getElem?_append_left (by omega), List.getElem?_drop]
      apply read_pred
      · unfold Valid; omega
      · unfold heap; omega
    · rw [List.getElem?_append_right (by omega), h7]
      apply read_pred
      · unfold Valid; omega
      · unfold heap; omega

/-- In tiles u ≥ 3, moving back by c reads 19 places forward in the
previous round. The first eleven columns start at offset 4 of tile u-1. -/
private theorem delay_ge_three {t u z : Nat} (k : Nat) (h : Valid t u z)
    (hu : 3 ≤ u) :
    optAt (delayWord (T t) k u) z = predAt t (heap t k u z) (c t) := by
  unfold Valid at h
  have hp := p_eq t
  have hc : p t = c t + 19 := rfl
  rw [delayWord, ite_eq_left hu]
  cases k with
  | zero =>
    rw [ite_eq_right (by decide), optAt_none, predAt, ite_eq_right]
    simp only [heap, Nat.zero_mul]
    omega
  | succ k =>
    rw [ite_eq_left (Nat.succ_pos k), Nat.succ_sub_one, optAt_map, heap_succ]
    have h11 : ((R (T t) k (u - 1)).drop 4).length = 11 := by
      rw [List.length_drop, R_length, ite_eq_right (by omega)]
    by_cases hz : z < 11
    · rw [List.getElem?_append_left (by omega), List.getElem?_drop]
      apply read_pred
      · unfold Valid; omega
      · unfold heap; omega
    · rw [List.getElem?_append_right (by omega), h11, List.getElem?_take_of_lt (by omega)]
      apply read_pred
      · unfold Valid; omega
      · unfold heap; omega

/-- Tile 2 reaches the end of the previous round at z = 13 and starts
reading this round at z = 14. In round zero only column 14 is legal. -/
private theorem delay_two {t z : Nat} (k : Nat) (hT : 3 ≤ T t) (hz : z < 15) :
    optAt (delayWord (T t) k 2) z = predAt t (heap t k 2 z) (c t) := by
  have hp := p_eq t
  have hc : p t = c t + 19 := rfl
  by_cases h14 : z = 14
  · subst z
    rw [delay_u2_z14_current_round _ _ hT]
    apply read_pred
    · unfold Valid; omega
    · unfold heap; omega
  simp only [delayWord, show ¬ (3 ≤ (2 : Nat)) by decide, ↓reduceIte]
  cases k with
  | zero =>
    rw [ite_eq_right (by decide), optAt_left (by rw [List.length_replicate]; omega),
        optAt_none, predAt, ite_eq_right]
    simp only [heap, Nat.zero_mul]
    omega
  | succ k =>
    rw [ite_eq_left (Nat.succ_pos k), Nat.succ_sub_one, heap_succ]
    have h11 : ((R (T t) k 1).drop 4).length = 11 := by
      rw [List.length_drop, R_length]; rfl
    rw [optAt_left (by
      rw [List.length_map, List.length_append, h11, R_length, ite_eq_left rfl]
      omega), optAt_map]
    by_cases hfull : z < 11
    · rw [List.getElem?_append_left (by omega), List.getElem?_drop]
      apply read_pred
      · unfold Valid; omega
      · unfold heap; omega
    · -- z = 11, 12, 13 read the three ending columns 0, 1, 2.
      rw [List.getElem?_append_right (by omega), h11]
      apply read_pred
      · unfold Valid; omega
      · unfold heap; omega

/-- All fourth-move lookups. The two final tiles both read the current
round. Tile T-1 is valid even at t = 1, when it is tile 2. -/
theorem delay_lookup {t u z : Nat} (k : Nat) (ht : 1 ≤ t) (h : Valid t u z) :
    optAt (delayWord (T t) k u) z = predAt t (heap t k u z) (c t) := by
  by_cases h3 : 3 ≤ u
  · exact delay_ge_three k h h3
  have hT : 3 ≤ T t := by unfold T; omega
  have hp := p_eq t
  have hc : p t = c t + 19 := rfl
  unfold Valid at h
  by_cases h2 : u = 2
  · subst u; exact delay_two k hT h.2.1
  rw [delayWord, ite_eq_right h3, ite_eq_right h2]
  by_cases h1 : u = 1
  · rw [ite_eq_left h1, optAt_map]
    have h14 : ((R (T t) k (T t)).drop 1).length = 14 := by
      rw [List.length_drop, R_length, ite_eq_right (by omega)]
    by_cases hz : z < 14
    · rw [List.getElem?_append_left (by omega), List.getElem?_drop]
      apply read_pred
      · unfold Valid; omega
      · unfold heap; omega
    · rw [List.getElem?_append_right (by omega), h14, List.getElem?_take_of_lt (by omega)]
      apply read_pred
      · unfold Valid; omega
      · unfold heap; omega
  · rw [ite_eq_right h1, optAt_map, List.getElem?_take_of_lt (by omega), List.getElem?_drop]
    apply read_pred
    · unfold Valid; omega
    · unfold heap; omega

/-- The four guarded lookups in the frozen statement. -/
def option (t : Nat) (g : Nat → Nat) (n x : Nat) : Prop :=
  (4 ≤ n ∧ g (n - 4) = x) ∨ (5 ≤ n ∧ g (n - 5) = x) ∨
  (10 ≤ n ∧ g (n - 10) = x) ∨ (c t ≤ n ∧ g (n - c t) = x)

def grundy (t : Nat) (g : Nat → Nat) : Prop :=
  ∀ n, ¬ option t g n (g n) ∧ ∀ x < g n, option t g n x

private theorem predAt_some (t n s x : Nat) :
    predAt t n s = some x ↔ s ≤ n ∧ cand t (n - s) = x := by
  by_cases h : s ≤ n <;> simp [predAt, h]

theorem colOption_iff {t u z : Nat} (k : Nat) (ht : 1 ≤ t) (h : Valid t u z) (x : Nat) :
    colOption (context (T t) k u) z x ↔ option t (cand t) (heap t k u z) x := by
  simp only [colOption, context, small_lookup k ht h (by decide : 4 ≤ 10),
    small_lookup k ht h (by decide : 5 ≤ 10), small_lookup k ht h (by decide : 10 ≤ 10),
    delay_lookup k ht h, predAt_some, option]

/-- The infinite tile word satisfies mex at every heap. -/
theorem cand_grundy (t : Nat) (ht : 1 ≤ t) : grundy t (cand t) := by
  intro n
  obtain ⟨k, u, z, h, rfl⟩ := decompose t n
  have hm : colMex (context (T t) k u) z :=
    (uniform_local_mex t k u ht h.1).2.2 z (h.lt_length k)
  have hr : (context (T t) k u).word[z]? = some (cand t (heap t k u z)) := read_heap k h
  unfold colMex at hm
  rw [hr] at hm
  exact ⟨fun ho => hm.1 ((colOption_iff k ht h _).mpr ho),
         fun x hx => (colOption_iff k ht h x).mp (hm.2 x hx)⟩

private theorem option_congr {t n : Nat} {g f : Nat → Nat}
    (ih : ∀ m, m < n → g m = f m) (x : Nat) :
    option t g n x ↔ option t f n x := by
  have step (s : Nat) (hs : 0 < s) :
      (s ≤ n ∧ g (n - s) = x) ↔ (s ≤ n ∧ f (n - s) = x) := by
    by_cases h : s ≤ n
    · rw [ih _ (by omega)]
    · simp [h]
  unfold option
  rw [step 4 (by decide), step 5 (by decide), step 10 (by decide),
      step (c t) (by unfold c; omega)]

/-- All legal moves go to smaller heaps, so the recurrence determines the
word without any prior periodicity hypothesis. -/
theorem eq_cand {t : Nat} (ht : 1 ≤ t) {g : Nat → Nat} (hg : grundy t g) :
    g = cand t := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hm := cand_grundy t ht n
    have ho := option_congr (t := t) ih
    apply Nat.le_antisymm
    · apply Nat.le_of_not_lt
      intro hlt
      exact hm.1 ((ho _).mp ((hg n).2 _ hlt))
    · apply Nat.le_of_not_lt
      intro hlt
      exact (hg n).1 ((ho _).mpr (hm.2 _ hlt))

theorem grundy_exists_unique (t : Nat) (ht : 1 ≤ t) :
    (∃ g, grundy t g) ∧ ∀ g, grundy t g → g = cand t :=
  ⟨⟨cand t, cand_grundy t ht⟩, fun _ hg => eq_cand ht hg⟩

end AutoMath.SubtractionResidueFourteen
