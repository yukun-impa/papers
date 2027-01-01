import AutoMath.Statements.SubtractionResidueFourteen
import AutoMath.SubtractionResidueFourteenGrundy

/-!
# Both minima for subtraction moves 4, 5, 10 and 15t + 14

The full rounds stabilize later than their projections onto losing positions.
For each sequence we find the exact final disagreement at distance p. A
single cyclic factor of the projected round forces p to divide every period.
-/

namespace AutoMath.SubtractionResidueFourteen

open SubtractionResidueFourteenLocal

def Repeats (f : ℕ → ℕ) (m q : ℕ) : Prop :=
  0 < q ∧ ∀ n, m ≤ n → f (n + q) = f n

theorem Repeats.iterate {f : ℕ → ℕ} {m q n : ℕ} (h : Repeats f m q)
    (hn : m ≤ n) (i : ℕ) : f (n + i * q) = f n := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, h.2 _ (by omega), ih]

/-- A discrepancy at distance d precedes *every* onset. Otherwise move
both of its ends by the same multiple of the proposed shift q. -/
theorem before_onset {f : ℕ → ℕ} {a d n m q : ℕ}
    (hd : Repeats f a d) (hne : f (n + d) ≠ f n) (hq : Repeats f m q) :
    n < m := by
  by_contra! h
  have ha : a ≤ a * q := Nat.le_mul_of_pos_right a hq.1
  apply hne
  calc
    f (n + d) = f (n + d + a * q) := (hq.iterate (by omega) a).symm
    _ = f (n + a * q + d) := by rw [Nat.add_right_comm]
    _ = f (n + a * q) := hd.2 _ (by omega)
    _ = f n := hq.iterate h a

private theorem round_lower {t k u z b : ℕ} (h : Valid t u z)
    (hn : b * p t ≤ heap t k u z) : b ≤ k := by
  by_contra! hlt
  have hmul := Nat.mul_le_mul_right (p t) (show k + 1 ≤ b by omega)
  rw [Nat.succ_mul] at hmul
  have hp := p_eq t
  unfold Valid at h
  unfold heap at hn
  omega

/-! ## The full word -/

private theorem stable_round {t k u : ℕ} (ht : 1 ≤ t) (hk : t + 1 ≤ k)
    (hu : u ≤ T t) : R (T t) (k + 1) u = R (T t) k u := by
  have hT : T t = t + 2 := rfl
  simp [R, tileCode, show ¬ (k + 1 + 2 ≤ u) by omega, show ¬ (k + 2 ≤ u) by omega,
    show ¬ (k + 1 ≤ 1) by omega, show ¬ (k ≤ 1) by omega, show k ≠ 0 by omega,
    show k ≠ 1 by omega, show ¬ (k + 1 + 2 ≤ T t) by omega, show ¬ (k + 2 ≤ T t) by omega]

private theorem last_K {t : ℕ} (ht : 1 ≤ t) :
    R (T t) t 1 = tileWord (if t = 1 then .K1 else .K2) ∧
    R (T t) (t + 1) 1 = tileWord .K := by
  simp [R, tileCode, T, show t ≠ 0 by omega]

theorem grundy_repeat {t : ℕ} (ht : 1 ≤ t) :
    Repeats (cand t) ((t + 1) * p t - 4) (p t) := by
  refine ⟨p_pos t, ?_⟩
  intro n hn
  obtain ⟨k, u, z, h, rfl⟩ := decompose t n
  rw [← heap_succ, cand_heap _ h, cand_heap _ h]
  rw [Nat.succ_mul] at hn
  have hp := p_eq t
  have hT : 3 ≤ T t := by unfold T; omega
  have hk : t ≤ k := round_lower h (by omega)
  rcases hk.eq_or_lt with rfl | hlt
  · -- The only remaining letters of round t are K[14] and E.
    unfold Valid at h
    unfold heap at hn
    rcases show u = 0 ∨ u = 1 ∧ z = 14 by omega with rfl | ⟨rfl, rfl⟩
    · simp [R, tileCode, show t ≠ 0 by omega]
    · rw [(last_K ht).1, (last_K ht).2]
      split <;> rfl
  · rw [stable_round ht hlt h.1]

theorem grundy_last {t : ℕ} (ht : 1 ≤ t) :
    let n := (t + 1) * p t - 5
    cand t n = 4 ∧ cand t (n + p t) = 3 := by
  have hT : 3 ≤ T t := by unfold T; omega
  have h : Valid t 1 13 := by unfold Valid; omega
  have hn : (t + 1) * p t - 5 = heap t t 1 13 := by
    have hp := p_eq t
    rw [Nat.succ_mul]
    unfold heap
    omega
  dsimp only
  rw [hn, ← heap_succ, cand_heap _ h, cand_heap _ h, (last_K ht).1, (last_K ht).2]
  split <;> exact ⟨rfl, rfl⟩

theorem grundy_onset {t m q : ℕ} (ht : 1 ≤ t) (hq : Repeats (cand t) m q) :
    (t + 1) * p t - 4 ≤ m := by
  obtain ⟨h₁, h₂⟩ := grundy_last ht
  have := before_onset (n := (t + 1) * p t - 5) (grundy_repeat ht) (by omega) hq
  omega

/-! ## Projection onto losing positions -/

def bit (x : ℕ) : ℕ := if x = 0 then 1 else 0
def loss (t n : ℕ) := bit (cand t n)
private def bits (a : Tile) := (tileWord a).map bit

private theorem loss_heap {t u z : ℕ} (k : ℕ) (h : Valid t u z) :
    loss t (heap t k u z) = ((bits (tileCode (T t) k u))[z]?).getD 0 := by
  unfold loss bits
  rw [List.getElem?_map, ← R, read_heap k h]
  rfl

/-- Projected rounds from round 2 onward read H^(t-1) D J K E.
Tile indices run from T down to 0. -/
private def face : ℕ → Tile
  | 0 => .E
  | 1 => .K
  | 2 => .J
  | 3 => .D
  | _ + 4 => .H

/-- In round 1 only the tile at u = 3 still has a different projection. -/
private theorem project_tile {t k u : ℕ} (hk : 1 ≤ k) (hu : k = 1 → u ≠ 3) :
    bits (tileCode (T t) k u) = bits (face u) := by
  match u with
  | 0 => simp [tileCode, show k ≠ 0 by omega, face]
  | 1 =>
    simp [tileCode, show k ≠ 0 by omega]
    split_ifs <;> rfl
  | 2 =>
    simp [tileCode, show k ≠ 0 by omega]
    split_ifs <;> rfl
  | 3 => simp [tileCode, show ¬ (k ≤ 1) by omega, face]
  | i + 4 =>
    rw [tileCode, ite_eq_left (by omega)]
    split <;> rfl

private theorem stable_loss {t k u z : ℕ} (hk : 2 ≤ k) (h : Valid t u z) :
    loss t (heap t k u z) = ((bits (face u))[z]?).getD 0 := by
  rw [loss_heap _ h, project_tile (by omega) (by omega)]

theorem loss_repeat {t : ℕ} (ht : 1 ≤ t) :
    Repeats (loss t) (2 * c t + 3) (p t) := by
  refine ⟨p_pos t, ?_⟩
  intro n hn
  obtain ⟨k, u, z, h, rfl⟩ := decompose t n
  have hc : p t = c t + 19 := rfl
  have hp := p_eq t
  have hT : 3 ≤ T t := by unfold T; omega
  have hk : 1 ≤ k := round_lower h (by rw [one_mul]; omega)
  rw [← heap_succ, stable_loss (by omega) h, loss_heap k h]
  by_cases hu : k = 1 ∧ u = 3
  · obtain ⟨rfl, rfl⟩ := hu
    unfold Valid at h
    unfold heap at hn
    rw [one_mul] at hn
    rcases show z = 13 ∨ z = 14 by omega with rfl | rfl <;> rfl
  · rw [project_tile hk (by omega)]

theorem loss_last {t : ℕ} (ht : 1 ≤ t) :
    loss t (2 * c t + 2) = 0 ∧ loss t (2 * c t + 2 + p t) = 1 := by
  have hT : 3 ≤ T t := by unfold T; omega
  have h : Valid t 3 12 := by unfold Valid; omega
  have hn : 2 * c t + 2 = heap t 1 3 12 := by
    have hc : p t = c t + 19 := rfl
    have hp := p_eq t
    unfold heap
    rw [one_mul]
    omega
  rw [hn, ← heap_succ, loss_heap _ h, loss_heap _ h]
  exact ⟨rfl, rfl⟩

theorem loss_onset {t m q : ℕ} (ht : 1 ≤ t) (hq : Repeats (loss t) m q) :
    2 * c t + 3 ≤ m := by
  obtain ⟨h₁, h₂⟩ := loss_last ht
  exact before_onset (n := 2 * c t + 2) (loss_repeat ht) (by omega) hq

/-! ## A unique cyclic marker -/

def Marker (f : ℕ → ℕ) (n : ℕ) : Prop :=
  f n = 0 ∧ f (n + 1) = 1 ∧ f (n + 2) = 0 ∧ f (n + 3) = 1

private def joined (a b : Tile) (i : ℕ) : ℕ :=
  ((bits a ++ bits b)[i]?).getD 0

private def JoinOK (a b : Tile) : Prop :=
  ∀ z : Fin (bits a).length, Marker (joined a b) z.val ↔ a = .K ∧ z.val = 2

/-- Check all starts in the left tile, including those whose four letters
use the right tile. The last two joins cross a round boundary. -/
private theorem seven_joins :
    JoinOK .H .H ∧ JoinOK .H .D ∧ JoinOK .D .J ∧ JoinOK .J .K ∧
    JoinOK .K .E ∧ JoinOK .E .H ∧ JoinOK .E .D := by
  unfold JoinOK Marker
  decide

private def nextTile (t u : ℕ) := if u = 0 then T t else u - 1

private theorem cyclic_join {t : ℕ} (ht : 1 ≤ t) (u : ℕ) :
    JoinOK (face u) (face (nextTile t u)) := by
  obtain ⟨hh, hd, dj, jk, ke, eh, ed⟩ := seven_joins
  match u with
  | 0 =>
    match t with
    | 0 => omega
    | 1 => exact ed
    | _ + 2 => exact eh
  | 1 => exact ke
  | 2 => exact jk
  | 3 => exact dj
  | 4 => exact hd
  | _ + 5 => exact hh

private theorem face_length (u : ℕ) :
    (bits (face u)).length = if u = 0 then 3 else 15 := by
  match u with
  | 0 | 1 | 2 | 3 | _ + 4 => rfl

/-- At most three letters are read past the starting column. If the
starting tile is E, the successor is the first tile of the *next* round. -/
private theorem read_join {t k u z i : ℕ} (ht : 1 ≤ t) (hk : 2 ≤ k)
    (h : Valid t u z) (hi : i ≤ 3) :
    loss t (heap t k u z + i) = joined (face u) (face (nextTile t u)) (z + i) := by
  have hT : 3 ≤ T t := by unfold T; omega
  unfold Valid at h
  unfold joined
  have hl := face_length u
  by_cases hz : z + i < (bits (face u)).length
  · rw [List.getElem?_append_left hz, show heap t k u z + i = heap t k u (z + i) by
        unfold heap; omega]
    apply stable_loss hk
    unfold Valid
    split at hl <;> omega
  rw [List.getElem?_append_right (by omega), hl]
  by_cases hu : u = 0
  · subst u
    rw [ite_eq_left rfl] at hl
    rw [ite_eq_left rfl, nextTile, ite_eq_left rfl]
    have hp := p_eq t
    rw [show heap t k 0 z + i = heap t (k + 1) (T t) (z + i - 3) by
      rw [heap_succ]; unfold heap; omega]
    apply stable_loss (by omega)
    unfold Valid
    omega
  · rw [ite_eq_right hu] at hl
    rw [ite_eq_right hu, nextTile, ite_eq_right hu]
    rw [show heap t k u z + i = heap t k (u - 1) (z + i - 15) by
      unfold heap; omega]
    apply stable_loss hk
    unfold Valid
    omega

/-- From round 2 on, the losing word has exactly one 0101 per round,
at zero-based column 2 of tile K. -/
theorem marker_heap {t k u z : ℕ} (ht : 1 ≤ t) (hk : 2 ≤ k) (h : Valid t u z) :
    Marker (loss t) (heap t k u z) ↔ u = 1 ∧ z = 2 := by
  have hz : z < (bits (face u)).length := by
    unfold Valid at h
    rw [face_length]
    split <;> omega
  have hu : face u = .K ↔ u = 1 := by
    match u with
    | 0 | 1 | 2 | 3 | _ + 4 => simp [face]
  have hj := cyclic_join ht u ⟨z, hz⟩
  rw [hu] at hj
  unfold Marker at hj ⊢
  have h₀ := read_join ht hk h (i := 0) (by decide)
  simp only [Nat.add_zero] at h₀
  rw [h₀, read_join ht hk h (i := 1) (by decide),
      read_join ht hk h (i := 2) (by decide), read_join ht hk h (i := 3) (by decide)]
  exact hj

/-- Every eventual shift preserves a sufficiently late marker. Its image
has the same tile and column, so only the round number can change. -/
theorem loss_period {t m q : ℕ} (ht : 1 ≤ t) (hq : Repeats (loss t) m q) :
    p t ∣ q := by
  let k := m + 2
  have hk : 2 ≤ k := by omega
  have h : Valid t 1 2 := by unfold Valid T; omega
  have hb : k * p t ≤ heap t k 1 2 := Nat.le_add_right _ _
  have hn : m ≤ heap t k 1 2 := by
    have := Nat.le_mul_of_pos_right k (p_pos t)
    omega
  have hshift : Marker (loss t) (heap t k 1 2 + q) := by
    unfold Marker
    rw [Nat.add_right_comm _ q 1, Nat.add_right_comm _ q 2, Nat.add_right_comm _ q 3,
        hq.2 _ hn, hq.2 _ (by omega), hq.2 _ (by omega), hq.2 _ (by omega)]
    exact (marker_heap ht hk h).mpr ⟨rfl, rfl⟩
  obtain ⟨k', u, z, h', he⟩ := decompose t (heap t k 1 2 + q)
  have hk' : k ≤ k' := round_lower h' (by rw [he]; omega)
  rw [← he] at hshift
  obtain ⟨rfl, rfl⟩ := (marker_heap ht (hk.trans hk') h').mp hshift
  refine ⟨k' - k, ?_⟩
  rw [Nat.mul_comm, Nat.sub_mul]
  unfold heap at he
  omega

theorem grundy_period {t m q : ℕ} (ht : 1 ≤ t) (hq : Repeats (cand t) m q) :
    p t ∣ q := by
  apply loss_period (m := m) ht
  exact ⟨hq.1, fun n hn => congrArg bit (hq.2 n hn)⟩

/-- Both minima are attained together for each of the two sequences. -/
theorem solution : AutoMath.Statements.SubtractionResidueFourteen := by
  intro t ht
  refine ⟨(grundy_exists_unique t ht).1, ?_⟩
  intro g hg
  rw [eq_cand (g := g) ht hg]
  constructor
  · refine ⟨grundy_repeat ht, ?_⟩
    intro m q hq
    exact ⟨Nat.le_of_dvd hq.1 (grundy_period ht hq), grundy_onset ht hq⟩
  · refine ⟨loss_repeat ht, ?_⟩
    intro m q hq
    exact ⟨Nat.le_of_dvd hq.1 (loss_period ht hq), loss_onset ht hq⟩

end AutoMath.SubtractionResidueFourteen
