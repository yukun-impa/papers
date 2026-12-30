import Init

/-!
Weighted first cover for snake-coil-gap-608, with capacities 1 on S and 16
on Z. This is the counting step conditional on balanced loads satisfying
the unit exchange inequality. It does not construct a minimizing array.
-/

namespace SnakeFirstLoad

/-! ### The cost of a unit move -/

private theorem deficit {s k u : Nat} (h : s + k ≤ 4 * u + 5) :
    k * s ≤ k * (4 * u) + 6 := by
  by_cases hk : 5 ≤ k
  · have := Nat.mul_le_mul_left k (show s ≤ 4 * u by omega)
    omega
  -- For k < 5 the possible excess is at most k(5-k).
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> omega

/-- The exchange inequality at a T corner gives an additive loss of at most six. -/
theorem scalar {r s u v : Nat} (move : 4 * r + s ≤ 4 * u + v + 5) :
    4 * r * s ≤ 16 * r * u + s * v + 6 := by
  by_cases hv : 4 * r ≤ v
  · have h := Nat.mul_le_mul_right s hv
    rw [Nat.mul_comm v s] at h
    omega
  let k := 4 * r - v
  have hk : k + v = 4 * r := by omega
  have bound : k * s ≤ 16 * r * u + 6 := calc
    k * s ≤ k * (4 * u) + 6 := deficit (by omega)
    _ ≤ 4 * r * (4 * u) + 6 :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _
    _ = 16 * r * u + 6 := by rw [show 16 = 4 * 4 from rfl]; ac_rfl
  rw [← hk, Nat.add_mul, Nat.mul_comm v s]
  omega

/-- The positive pair (1,3) with other loads (0,2) rules out loss five. -/
theorem scalar_sharp :
    let r := 1; let s := 3; let u := 0; let v := 2
    0 < r ∧ 0 < s ∧ 4 * r + s ≤ 4 * u + v + 5 ∧
      16 * r * u + s * v + 5 < 4 * r * s := by decide

/-! ### Finite sums -/

section
variable {α β : Type}

private def total (l : List α) (f : α → Nat) := (l.map f).sum

private theorem total_le {l : List α} {f g : α → Nat} (h : ∀ i ∈ l, f i ≤ g i) :
    total l f ≤ total l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons i l ih =>
    exact Nat.add_le_add (h i (by simp)) (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

private theorem total_const (l : List α) (c : Nat) : total l (fun _ => c) = c * l.length := by
  rw [total, List.map_const', List.sum_replicate_nat, Nat.mul_comm]

private theorem total_add (l : List α) (f g : α → Nat) :
    total l (fun i => f i + g i) = total l f + total l g := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change (f i + g i) + total l _ = (f i + total l f) + (g i + total l g)
    rw [ih]
    ac_rfl

private theorem total_mul (l : List α) (f : α → Nat) (c : Nat) :
    total l (fun i => f i * c) = total l f * c := by
  induction l with
  | nil => exact (Nat.zero_mul c).symm
  | cons i l ih =>
    change f i * c + total l _ = (f i + total l f) * c
    rw [ih, Nat.add_mul]

private theorem mul_total (l : List α) (c : Nat) (f : α → Nat) :
    total l (fun i => c * f i) = c * total l f := by
  simp only [Nat.mul_comm c, total_mul]

private theorem transpose (I : List α) (J : List β) (f : α → β → Nat) :
    total I (fun a => total J (f a)) = total J (fun b => total I (fun a => f a b)) := by
  induction I with
  | nil => simp [total, List.map_const', List.sum_replicate_nat]
  | cons a I ih =>
    change total J (f a) + total I _ =
      total J (fun b => f a b + total I (fun a' => f a' b))
    rw [total_add, ih]

/-- Any three directions on the list satisfying the predicate include a repeat. -/
def AtMostTwoOn (l : List α) (P : α → Prop) : Prop :=
  ∀ i ∈ l, ∀ j ∈ l, ∀ k ∈ l, P i → P j → P k → i = j ∨ i = k ∨ j = k

open Classical in
private noncomputable def fee (p : Prop) (c : Nat) : Nat := if p then c else 0

private theorem total_fee {l : List α} {P : α → Prop} (nd : l.Nodup)
    (deg : AtMostTwoOn l P) (c : Nat) : total l (fun i => fee (P i) c) ≤ 2 * c := by
  classical
  let m := l.filter (fun i => decide (P i))
  have count : total l (fun i => fee (P i) c) = m.length * c := by
    unfold m
    clear m deg nd
    induction l with
    | nil => simp [total]
    | cons i l ih =>
      change fee (P i) c + total l _ = _
      rw [ih]
      by_cases h : P i <;> simp [fee, h, Nat.add_mul, Nat.add_comm]
  have nm : m.Nodup := List.Pairwise.filter _ nd
  have mem (i : Nat) (hi : i < m.length) : m[i] ∈ l ∧ P m[i] := by
    have h := List.mem_filter.mp (show m[i] ∈ m from List.getElem_mem hi)
    exact ⟨h.1, of_decide_eq_true h.2⟩
  rw [count]
  apply Nat.mul_le_mul_right
  apply Nat.le_of_not_gt
  intro long
  have h0 := mem 0 (by omega)
  have h1 := mem 1 (by omega)
  have h2 := mem 2 long
  have h := deg _ h0.1 _ h1.1 _ h2.1 h0.2 h1.2 h2.2
  simp [nm.getElem_inj] at h

/-- A row or a column pays at most two exceptional fees, plus a weighted sum
of other-site loads and an optional rounding allowance per direction. -/
private theorem line_bound {l : List α} {P : α → Prop} {f : α → Nat} {n cap : Nat}
    (nd : l.Nodup) (len : l.length ≤ n) (deg : AtMostTwoOn l P) (mass : (l.map f).sum ≤ cap)
    (c weight extra r : Nat) :
    total l (fun i => (fee (P i) c + weight * f i + extra) * r) ≤
      (2 * c + weight * cap + extra * n) * r := by
  rw [total_mul, total_add, total_add, mul_total, total_const]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add
    (Nat.add_le_add (total_fee nd deg c) (Nat.mul_le_mul_left _ mass))
    (Nat.mul_le_mul_left _ len))

end

/-! ### One balanced site -/

/-- Local data at x in T. The lists I and J point to S and Z, respectively.
The predicates S, Z, T describe the *opposite* corner x+a+b. Only exhaustiveness
on I × J is needed. The loads u and v may be extended by zero off T. -/
structure Site (n B : Nat) where
  I : List (Fin n)
  J : List (Fin n)
  ndI : I.Nodup
  ndJ : J.Nodup
  lenI : I.length ≤ n
  lenJ : J.length ≤ n
  L : Nat
  r : Fin n → Nat
  s : Fin n → Nat
  sumR : (I.map r).sum = L
  sumS : (J.map s).sum = L
  capR : ∀ a ∈ I, r a ≤ B
  capS : ∀ b ∈ J, s b ≤ 16 * B
  S : Fin n → Fin n → Prop
  Z : Fin n → Fin n → Prop
  T : Fin n → Fin n → Prop
  corner : ∀ a ∈ I, ∀ b ∈ J, S a b ∨ Z a b ∨ T a b
  degS : ∀ a ∈ I, AtMostTwoOn J (S a)
  degZ : ∀ b ∈ J, AtMostTwoOn I (fun a => Z a b)
  u : Fin n → Fin n → Nat
  v : Fin n → Fin n → Nat
  rowU : ∀ a ∈ I, (J.map (u a)).sum ≤ B
  colV : ∀ b ∈ J, (I.map (fun a => v a b)).sum ≤ 16 * B
  move : ∀ a ∈ I, ∀ b ∈ J, T a b → 0 < r a → 0 < s b →
    4 * r a + s b ≤ 4 * u a b + v a b + 5

namespace Site
variable {n B : Nat} (x : Site n B)

private noncomputable def row (a b : Fin n) : Nat :=
  (fee (x.S a b) (64 * B) + 16 * x.u a b + 6) * x.r a

private noncomputable def col (b a : Fin n) : Nat :=
  (fee (x.Z a b) (4 * B) + x.v a b) * x.s b

private theorem pair_le (a : Fin n) (ha : a ∈ x.I) (b : Fin n) (hb : b ∈ x.J) :
    4 * x.r a * x.s b ≤ x.row a b + x.col b a := by
  by_cases hr : x.r a = 0
  · simp [hr]
  by_cases hs : x.s b = 0
  · simp [hs]
  unfold row col
  rcases x.corner a ha b hb with h | h | h
  · have pay := Nat.mul_le_mul_left (4 * x.r a) (x.capS b hb)
    rw [show 4 * x.r a * (16 * B) = 64 * B * x.r a by
      rw [show 64 = 4 * 16 from rfl]; ac_rfl] at pay
    simp only [fee, ite_eq_left h, Nat.add_mul]
    omega
  · have pay := Nat.mul_le_mul_right (x.s b) (Nat.mul_le_mul_left 4 (x.capR a ha))
    simp only [fee, ite_eq_left h, Nat.add_mul]
    omega
  · -- Round only a positive product, so six can be charged as 6r.
    have pay := scalar (x.move a ha b hb h (Nat.pos_of_ne_zero hr) (Nat.pos_of_ne_zero hs))
    simp only [Nat.add_mul]
    rw [show 16 * x.u a b * x.r a = 16 * x.r a * x.u a b by ac_rfl,
      Nat.mul_comm (x.v a b) (x.s b)]
    omega

private theorem row_le (a : Fin n) (ha : a ∈ x.I) :
    total x.J (x.row a) ≤ (128 * B + 16 * B + 6 * n) * x.r a := by
  have h := line_bound x.ndJ x.lenJ (x.degS a ha) (x.rowU a ha) (64 * B) 16 6 (x.r a)
  rw [← Nat.mul_assoc 2 64 B] at h
  exact h

private theorem col_le (b : Fin n) (hb : b ∈ x.J) :
    total x.I (x.col b) ≤ (8 * B + 16 * B) * x.s b := by
  have h := line_bound x.ndI x.lenI (x.degZ b hb) (x.colV b hb) (4 * B) 1 0 (x.s b)
  simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero, ← Nat.mul_assoc 2 4 B] at h
  exact h

/-- The S and Z exceptions contribute 128B and 8B per unit, the opposite
loads contribute 16B each, and rounding contributes at most 6n. -/
theorem quadratic :
    4 * x.L * x.L ≤ (128 * B + 8 * B + 16 * B + 16 * B + 6 * n) * x.L := by
  have hr : total x.I x.r = x.L := x.sumR
  have hs : total x.J x.s = x.L := x.sumS
  calc
    4 * x.L * x.L = total x.I (fun a => total x.J (fun b => 4 * x.r a * x.s b)) := by
      simp only [mul_total, total_mul, hr, hs]
    _ ≤ total x.I (fun a => total x.J (fun b => x.row a b + x.col b a)) :=
      total_le fun a ha => total_le (x.pair_le a ha)
    _ = total x.I (fun a => total x.J (x.row a)) +
        total x.J (fun b => total x.I (x.col b)) := by
      simp only [total_add]
      rw [transpose x.J x.I x.col]
    _ ≤ total x.I (fun a => (128 * B + 16 * B + 6 * n) * x.r a) +
        total x.J (fun b => (8 * B + 16 * B) * x.s b) :=
      Nat.add_le_add (total_le x.row_le) (total_le x.col_le)
    _ = _ := by
      rw [mul_total, mul_total, hr, hs, ← Nat.add_mul]
      ac_rfl

/-- Uniform local bound, including empty direction lists and zero load. -/
theorem bound : 4 * x.L ≤ 168 * B + 6 * n := by
  by_cases h : x.L = 0
  · simp [h]
  have := Nat.le_of_mul_le_mul_right x.quadratic (Nat.pos_of_ne_zero h)
  omega

end Site

/-- If each of m matched pairs accounts for B units on each side, summing the
site bounds loses less than one pair. No positivity of n, t or m is required. -/
theorem matching_bound {n B t m : Nat} (sites : List (Site n B))
    (size : sites.length = t) (mass : (sites.map Site.L).sum = m * B)
    (scale : B = 5 * n * t + 1) : m ≤ 42 * t := by
  have h : total sites (fun x => 4 * x.L) ≤ total sites (fun _ => 168 * B + 6 * n) :=
    total_le fun x _ => x.bound
  have load : total sites Site.L = m * B := mass
  rw [mul_total, load, total_const, size, Nat.add_mul, Nat.mul_assoc 168,
    Nat.mul_comm B t, Nat.mul_assoc 6] at h
  -- 4mB ≤ 168tB + 6nt, and the slack is strictly smaller than 4B.
  rw [Nat.mul_assoc 5] at scale
  have slack : 6 * (n * t) < 4 * B := by omega
  apply Nat.le_of_not_gt
  intro tooMany
  have lower := Nat.mul_le_mul_right B (Nat.succ_le_of_lt tooMany)
  rw [Nat.succ_mul, Nat.mul_assoc 42] at lower
  omega

end SnakeFirstLoad
