import AutoMath.SquareRootsOfUnityQuartic

/-!
Cherukupally, arXiv:2603.17434v1, Conjecture 3.4 for n = s² − 1.
Lift the two divisibilities to a chain, then use the index-two exclusion.
-/
namespace AutoMath.SquareRootsOfUnitySquareList

open AutoMath.SquareRootsOfUnityEvenSquare

private theorem root_bounds {a n r : Int} (ha : 1 < a) (han : a < n)
    (e : n*r = a*a - 1) : 0 < r ∧ r < a := by
  have hs := Int.mul_self_lt_mul_self (by decide : (0:Int) ≤ 1) ha
  have ht := Int.mul_lt_mul_of_pos_right han (show 0 < a by omega)
  constructor
  · apply Int.lt_of_mul_lt_mul_left (a := n) _ (by omega)
    rw [Int.mul_zero]
    omega
  · apply Int.lt_of_mul_lt_mul_left (a := n) _ (by omega)
    omega

/-- Vieta descent with fixed parameter k. When r = 1 the other entry is k.
Otherwise b = kr − a gives the smaller pair (b,r) with the same relation. -/
theorem consecutive (k r a : Int) (hr : 0 < r) (hra : r < a)
    (e : a*(k*r - a) = r*r - 1) :
    ∃ j : Nat, r = G j k ∧ a = G (j+1) k := by
  by_cases h : r = 1
  · refine ⟨0, h, ?_⟩
    change a = k
    subst r
    have hz : a * (k - a) = a * 0 := by simpa using e
    have := Int.eq_of_mul_eq_mul_left (by omega : a ≠ 0) hz
    omega
  let b := k*r - a
  obtain ⟨hb, hbr⟩ := root_bounds (by omega : 1 < r) hra e
  have step : r*(k*b - r) = b*b - 1 := by unfold b; grind
  obtain ⟨j, hj, hj'⟩ := consecutive k b r hb hbr step
  refine ⟨j+1, hj', ?_⟩
  rw [G_step, ← hj', ← hj]
  unfold b
  omega
termination_by r.toNat
decreasing_by omega

/-- Natural subtraction in the filter is exact on the positive entries. -/
private theorem dvd_square_pred {x y : Nat} (hx : 1 ≤ x) :
    y ∣ x*x - 1 ↔ (y : Int) ∣ (x : Int)*x - 1 := by
  rw [← Int.ofNat_dvd, Int.ofNat_sub (Nat.le_trans hx (Nat.le_mul_self x)),
    Int.natCast_mul, Int.natCast_one]

/-- Each interior solution of the two divisibilities is a consecutive pair
in a chain of parameter at least three. -/
theorem chain_of_mutual {a n : Nat} (ha : 1 < a) (han : a < n - 1)
    (hn : n ∣ a*a - 1) (hd : a ∣ n*n - 1) :
    ∃ (i : Nat) (k : Int), 2 ≤ i ∧ 3 ≤ k ∧
      (a : Int) = G (i-1) k ∧ (n : Int) = G i k := by
  obtain ⟨r, hr⟩ := (dvd_square_pred (by omega : 1 ≤ a)).mp hn
  obtain ⟨t, ht⟩ := (dvd_square_pred (by omega : 1 ≤ n)).mp hd
  have ha' : 1 < (a : Int) := by omega
  have hn' : 1 < (n : Int) - a := by omega
  obtain ⟨hp, hlt⟩ := root_bounds ha' (by omega : (a : Int) < n) hr.symm
  -- n + r = n a² − r(n² − 1), so a divides n + r.
  let k : Int := (n : Int)*a - r*t
  have hk : (n : Int) + r = k*a := by unfold k; grind
  -- The strict interior bound gives (k − 2)na = (n − a)² − 1 > 0.
  have hk3 : 3 ≤ k := by
    have hs := Int.mul_self_lt_mul_self (by decide : (0:Int) ≤ 1) hn'
    have eq : ((n : Int)-a)*((n : Int)-a) - 1 = (k-2)*((n : Int)*a) := by grind
    have pos := Int.mul_pos (by omega : (0:Int) < n) (by omega : (0:Int) < a)
    have : 0 < k-2 := by
      apply Int.lt_of_mul_lt_mul_right (a := (n : Int)*a) _ (by omega)
      rw [Int.zero_mul]
      omega
    omega
  have step : (a : Int)*(k*r - a) = r*r - 1 := by grind
  obtain ⟨j, hj, hj'⟩ := consecutive k r a hp hlt step
  refine ⟨j+2, k, by omega, hk3, hj', ?_⟩
  rw [G_step, ← hj', ← hj]
  omega

/-- The list in the frozen statement. -/
def roots (n : Nat) : List Nat :=
  (List.range n).filter
    (fun a => 1 ≤ a && (a * a - 1) % n == 0 && (n * n - 1) % a == 0)

theorem mem_roots {a n : Nat} :
    a ∈ roots n ↔ a < n ∧ 1 ≤ a ∧ n ∣ a*a - 1 ∧ a ∣ n*n - 1 := by
  simp only [roots, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero, and_assoc]

/-- A unique interior solution determines the whole filtered list, in order. -/
theorem roots_eq_three {s n : Nat} (hs : 1 < s) (hsn : s < n - 1)
    (hn : n ∣ s*s - 1) (hd : s ∣ n*n - 1)
    (unique : ∀ a : Nat, 1 < a → a < n - 1 → n ∣ a*a - 1 → a ∣ n*n - 1 → a = s) :
    roots n = [1, s, n-1] := by
  have left : (roots n).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have right : [1, s, n-1].Pairwise (· < ·) := by simp [List.pairwise_cons]; omega
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ _ _ => by omega) left right
  apply (List.perm_ext_iff_of_nodup (left.imp Nat.ne_of_lt) (right.imp Nat.ne_of_lt)).mpr
  intro a
  rw [mem_roots]
  rw [List.mem_cons, List.mem_cons, List.mem_singleton]
  constructor
  · rintro ⟨hlt, hle, hn', hd'⟩
    by_cases h : a = 1
    · exact .inl h
    by_cases h' : a = n-1
    · exact .inr (.inr h')
    exact .inr (.inl (unique a (by omega) (by omega) hn' hd'))
  · rintro (rfl | rfl | rfl)
    · simp; omega
    · exact ⟨by omega, by omega, hn, hd⟩
    · refine ⟨by omega, by omega, ?_, ?_⟩
      · rw [dvd_square_pred (by omega), Int.ofNat_sub (by omega : 1 ≤ n), Int.natCast_one]
        exact ⟨(n : Int)-2, by grind⟩
      · rw [dvd_square_pred (by omega), Int.ofNat_sub (by omega : 1 ≤ n), Int.natCast_one]
        exact ⟨(n : Int)+1, by grind⟩

/-- The exact filtered list of Conjecture 3.4 when n + 1 is a square ≥ 9. -/
theorem filter_square_sub_one (s : Nat) (hs : 3 ≤ s) :
    let n := s*s - 1
    (List.range n).filter
      (fun a => 1 ≤ a && (a * a - 1) % n == 0 && (n * n - 1) % a == 0) =
      [1, s, n - 1] := by
  intro n
  have hsn : s < n - 1 := by
    have := Nat.mul_le_mul_right s hs
    omega
  have he : (n : Int) = (s : Int)*s - 1 := by
    unfold n
    rw [Int.ofNat_sub (by have := Nat.le_mul_self s; omega), Int.natCast_mul, Int.natCast_one]
  apply roots_eq_three (by omega) hsn (Nat.dvd_refl n)
  · rw [dvd_square_pred (by omega), he]
    exact ⟨(s : Int)*((s : Int)*s - 2), by grind⟩
  intro a ha han hn hd
  obtain ⟨i, k, hi, hk, h₁, h₂⟩ := chain_of_mutual ha han hn hd
  have hit : G i k = G 2 s := h₂.symm.trans he
  have hindex : i = 2 := by
    by_cases h : 2 < i
    · exact False.elim (SquareRootsOfUnityQuartic.chain_index_two i h k s hk hit)
    · omega
  subst i
  change (a : Int) = k at h₁
  change k*k - 1 = (s : Int)*s - 1 at hit
  have hbase : k = (s : Int) := by
    apply Int.eq_of_mul_eq_mul_left (by omega : k + s ≠ 0)
    grind
  omega

theorem length_square_sub_one (s : Nat) (hs : 3 ≤ s) :
    (roots (s*s - 1)).length = 3 :=
  congrArg List.length (filter_square_sub_one s hs)

end AutoMath.SquareRootsOfUnitySquareList
