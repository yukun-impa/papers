import Init

/-!
# The charging lemma behind the width-9 end-factor inequality

Abstract form of the counting step of the decoder (`LeftESpec`/`RightESpec`).
Edges `k` and cells `j` are natural numbers; `ch k j` says edge `k` charges cell
`j`.  If every charge goes backwards (`j ≤ k`), each edge charges at most one
cell and pays exactly that cell's factor (`E k = F j`), an uncharging edge pays
`17`, and each cell is charged by at most one edge, then (`charge_prod`)

  `∏_{k<n} E k = ∏_{j<n} (if j is charged by an edge < n then F j else 17)`.

If moreover every cell `j < n-1` with `F j ≠ 17` is charged and `8 ≤ F ≤ 17`,
then (`charge_bound`) `8 * ∏_{k<n} E k ≤ 17 * ∏_{j<n} F j`.

Init only.  See research/notes/f0e65164b56e.md.
-/

namespace AutoMath.TriangularStripNine

def prodR (g : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => prodR g n * g n

def anyR (p : Nat → Bool) : Nat → Bool
  | 0 => false
  | n + 1 => anyR p n || p n

theorem anyR_iff (p : Nat → Bool) : ∀ n, anyR p n = true ↔ ∃ k, k < n ∧ p k = true
  | 0 => by simp [anyR]
  | n + 1 => by
    rw [anyR, Bool.or_eq_true, anyR_iff p n]
    constructor
    · rintro (⟨k, hk, h⟩ | h)
      · exact ⟨k, by omega, h⟩
      · exact ⟨n, by omega, h⟩
    · rintro ⟨k, hk, h⟩
      by_cases e : k = n
      · subst e; exact Or.inr h
      · exact Or.inl ⟨k, by omega, h⟩

theorem prodR_congr (g g' : Nat → Nat) : ∀ n, (∀ j, j < n → g j = g' j) → prodR g n = prodR g' n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [prodR]
    rw [prodR_congr g g' n (fun j hj => h j (by omega)), h n (by omega)]

/-- Changing one factor from `17` to `X`. -/
theorem prodR_update (g g' : Nat → Nat) (c X : Nat) : ∀ n, c < n →
    (∀ j, j < n → j ≠ c → g j = g' j) → g c = 17 → g' c = X →
    17 * prodR g' n = X * prodR g n
  | 0, hc, _, _, _ => absurd hc (Nat.not_lt_zero _)
  | n + 1, hc, h, hg, hg' => by
    simp only [prodR]
    by_cases e : c = n
    · subst e
      rw [prodR_congr g' g c (fun j hj => (h j (by omega) (by omega)).symm), hg, hg']
      calc 17 * (prodR g c * X) = prodR g c * (17 * X) := Nat.mul_left_comm _ _ _
        _ = prodR g c * (X * 17) := by rw [Nat.mul_comm 17 X]
        _ = X * (prodR g c * 17) := Nat.mul_left_comm _ _ _
    · have ih := prodR_update g g' c X n (by omega) (fun j hj hjc => h j (by omega) hjc) hg hg'
      rw [← h n (by omega) (Ne.symm e), ← Nat.mul_assoc, ih, Nat.mul_assoc]

section
variable (E F : Nat → Nat) (ch : Nat → Nat → Bool)

/-- The charged-or-17 cell weight after `n` edges. -/
def chW (n j : Nat) : Nat := if anyR (fun k => ch k j) n = true then F j else 17

variable (hback : ∀ k j, ch k j = true → j ≤ k)
  (hnone : ∀ k, (∀ j, ch k j = false) → E k = 17)
  (hval : ∀ k j, ch k j = true → E k = F j)
  (hinj : ∀ k k' j, ch k j = true → ch k' j = true → k = k')
  (huniq : ∀ k j j', ch k j = true → ch k j' = true → j = j')
include hback hnone hval hinj huniq

theorem charge_prod : ∀ n, prodR E n = prodR (chW F ch n) n
  | 0 => rfl
  | n + 1 => by
    have ih := charge_prod n
    simp only [prodR]
    rw [ih]
    -- cell `n` is not charged by any edge `< n`
    have hn_old : anyR (fun k => ch k n) n = false := by
      cases h : anyR (fun k => ch k n) n
      · rfl
      · obtain ⟨k, hk, hc⟩ := (anyR_iff _ n).mp h
        have := hback k n hc
        omega
    by_cases hex : ∃ c, ch n c = true
    · obtain ⟨c, hc⟩ := hex
      have hE : E n = F c := hval n c hc
      have hother : ∀ j, j ≠ c → ch n j = false := fun j hj => by
        cases h : ch n j
        · rfl
        · exact absurd (huniq n j c h hc) hj
      have hsame : ∀ j, j < n → j ≠ c → chW F ch n j = chW F ch (n + 1) j := by
        intro j _ hj
        simp only [chW, anyR, hother j hj, Bool.or_false]
      by_cases hcn : c = n
      · subst hcn
        rw [prodR_congr (chW F ch c) (chW F ch (c + 1)) c (fun j hj => hsame j hj (by omega)), hE]
        simp only [chW, anyR, hc, Bool.or_true, if_true]
      · have hcl : c < n := by have := hback n c hc; omega
        have hH : chW F ch n c = 17 := by
          simp only [chW]
          cases h : anyR (fun k => ch k c) n
          · rfl
          · obtain ⟨k, hk, hk'⟩ := (anyR_iff _ n).mp h
            have := hinj k n c hk' hc
            omega
        have hH' : chW F ch (n + 1) c = F c := by
          simp only [chW, anyR, hc, Bool.or_true, if_true]
        have hlast : chW F ch (n + 1) n = 17 := by
          simp only [chW, anyR, hn_old, hother n (Ne.symm hcn), Bool.or_false]
          rfl
        have hu := prodR_update (chW F ch n) (chW F ch (n + 1)) c (F c) n hcl hsame hH hH'
        rw [hlast, hE, Nat.mul_comm (prodR (chW F ch (n + 1)) n) 17, hu, Nat.mul_comm]
    · have hall : ∀ j, ch n j = false := fun j => by
        cases h : ch n j
        · rfl
        · exact absurd ⟨j, h⟩ hex
      rw [hnone n hall,
        prodR_congr (chW F ch n) (chW F ch (n + 1)) n (fun j _ => by
          simp only [chW, anyR, hall j, Bool.or_false])]
      simp only [chW, anyR, hn_old, hall n, Bool.or_false]
      rfl

theorem charge_bound (n : Nat) (hn : 1 ≤ n)
    (hcomp : ∀ j, j + 1 < n → F j ≠ 17 → ∃ k, k < n ∧ ch k j = true)
    (hF : ∀ j, 8 ≤ F j ∧ F j ≤ 17) :
    8 * prodR E n ≤ 17 * prodR F n := by
  rw [charge_prod E F ch hback hnone hval hinj huniq n]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [prodR]
  have hP : prodR (chW F ch (m + 1)) m = prodR F m := by
    apply prodR_congr
    intro j hj
    simp only [chW]
    cases h : anyR (fun k => ch k j) (m + 1)
    · by_cases h17 : F j = 17
      · simp [h17]
      · obtain ⟨k, hk, hc⟩ := hcomp j (by omega) h17
        have := (anyR_iff (fun k => ch k j) (m + 1)).mpr ⟨k, hk, hc⟩
        rw [h] at this
        cases this
    · rfl
  rw [hP]
  have hlast : chW F ch (m + 1) m ≤ 17 := by
    simp only [chW]
    split
    · exact (hF m).2
    · exact Nat.le_refl _
  have h8 : 8 * chW F ch (m + 1) m ≤ 17 * F m :=
    calc 8 * chW F ch (m + 1) m ≤ 8 * 17 := Nat.mul_le_mul_left _ hlast
      _ = 17 * 8 := rfl
      _ ≤ 17 * F m := Nat.mul_le_mul_left _ (hF m).1
  rw [Nat.mul_left_comm, Nat.mul_left_comm 17]
  exact Nat.mul_le_mul_left _ h8

end

end AutoMath.TriangularStripNine
