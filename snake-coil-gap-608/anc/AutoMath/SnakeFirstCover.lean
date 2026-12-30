import Init
import AutoMath.SnakeReturnArm

/-!
The finite weighted first cover for the proposed snake/coil gap.
The left cost is one and the right costs are arbitrary natural numbers.
We minimize over the right side of a cover and construct a matching by
induction on the left list. No graph expansion or duality theorem is needed.
-/

namespace SnakeFirstCover
open scoped Classical

section Generic

variable {α β : Type}

/-- Restrict a finite list to a predicate, preserving its order. -/
noncomputable def pick (l : List α) (P : α → Prop) := l.filter fun x => decide (P x)

@[simp] theorem mem_pick {x : α} {l : List α} {P : α → Prop} :
    x ∈ pick l P ↔ x ∈ l ∧ P x := by simp [pick]

theorem pick_sublist (l : List α) (P : α → Prop) : (pick l P).Sublist l :=
  List.filter_sublist

private theorem pick_mono (l : List α) {P Q : α → Prop} (h : ∀ x, P x → Q x) :
    (pick l P).Sublist (pick l Q) := by
  have e : pick (pick l Q) P = pick l P := by
    unfold pick
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    by_cases hp : P x
    · simp [hp, h x hp]
    · simp [hp]
  rw [← e]
  exact pick_sublist _ _

/-- With the right vertices in R paid for, these are the forced left vertices. -/
def Outside (G : α → β → Prop) (Z : List β) (R : β → Prop) (x : α) : Prop :=
  ∃ y ∈ Z, G x y ∧ ¬ R y

/-- The choice R is inspected only on Z, including vertices of zero capacity. -/
noncomputable def cost (G : α → β → Prop) (L : List α) (Z : List β)
    (c : β → Nat) (R : β → Prop) : Nat :=
  (pick L (Outside G Z R)).length + ((pick Z R).map c).sum

variable (G : α → β → Prop) (L : List α) (Z : List β) (c : β → Nat)

private theorem cost_cons (x : α) (R : β → Prop) :
    cost G (x :: L) Z c R = cost G L Z c R + if Outside G Z R x then 1 else 0 := by
  by_cases h : Outside G Z R x <;> simp [cost, pick, h, Nat.add_right_comm]

private theorem right_modular (R Q : β → Prop) :
    ((pick Z (fun y => R y ∨ Q y)).map c).sum + ((pick Z (fun y => R y ∧ Q y)).map c).sum =
    ((pick Z R).map c).sum + ((pick Z Q).map c).sum := by
  induction Z with
  | nil => rfl
  | cons y Z ih =>
    by_cases hr : R y <;> by_cases hq : Q y <;> simp [pick, hr, hq] at ih ⊢ <;> omega

private theorem length_pick_cons (x : α) (P : α → Prop) :
    (pick (x :: L) P).length = (pick L P).length + if P x then 1 else 0 := by
  by_cases h : P x <;> simp [pick, h]

private theorem indicator_submod {U I P Q : Prop} (hu : U → P ∧ Q) (hi : I → P ∨ Q) :
    (if U then 1 else 0) + (if I then 1 else 0) ≤
    (if P then 1 else 0) + (if Q then 1 else 0) := by
  grind

private theorem left_submodular (R Q : β → Prop) :
    (pick L (Outside G Z (fun y => R y ∨ Q y))).length +
    (pick L (Outside G Z (fun y => R y ∧ Q y))).length ≤
    (pick L (Outside G Z R)).length + (pick L (Outside G Z Q)).length := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons x L ih =>
    have hu : Outside G Z (fun y => R y ∨ Q y) x → Outside G Z R x ∧ Outside G Z Q x := by
      rintro ⟨y, hy, he, h⟩
      exact ⟨⟨y, hy, he, fun hr => h (.inl hr)⟩, ⟨y, hy, he, fun hq => h (.inr hq)⟩⟩
    have hi : Outside G Z (fun y => R y ∧ Q y) x → Outside G Z R x ∨ Outside G Z Q x := by
      rintro ⟨y, hy, he, h⟩
      by_cases hr : R y
      · exact .inr ⟨y, hy, he, fun hq => h ⟨hr, hq⟩⟩
      · exact .inl ⟨y, hy, he, hr⟩
    simp only [length_pick_cons]
    have h := indicator_submod hu hi
    omega

theorem cost_submodular (R Q : β → Prop) :
    cost G L Z c (fun y => R y ∨ Q y) + cost G L Z c (fun y => R y ∧ Q y) ≤
    cost G L Z c R + cost G L Z c Q := by
  unfold cost
  have := right_modular Z c R Q
  have := left_submodular G L Z R Q
  omega

/-- Descent on a natural value, also used with a constraint for tie-breaking. -/
private theorem argmin {γ : Type} (P : γ → Prop) (f : γ → Nat) (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → f x ≤ f y := by
  obtain ⟨x, hx⟩ := h
  suffices ∀ n, ∀ a, P a → f a = n → ∃ b, P b ∧ ∀ y, P y → f b ≤ f y from
    this _ x hx rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a ha he
    by_cases hlt : ∃ b, P b ∧ f b < n
    · obtain ⟨b, hb, hl⟩ := hlt
      exact ih _ hl b hb rfl
    · exact ⟨a, ha, fun y hy => he ▸ Nat.le_of_not_lt (fun h => hlt ⟨y, hy, h⟩)⟩

def Minimizes (f : (β → Prop) → Nat) (R : β → Prop) : Prop := ∀ Q, f R ≤ f Q

theorem min_union_inter {R Q : β → Prop} (hr : Minimizes (cost G L Z c) R)
    (hq : Minimizes (cost G L Z c) Q) :
    Minimizes (cost G L Z c) (fun y => R y ∨ Q y) ∧
    Minimizes (cost G L Z c) (fun y => R y ∧ Q y) := by
  have h := cost_submodular G L Z c R Q
  have hu := hr (fun y => R y ∨ Q y)
  have hi := hq (fun y => R y ∧ Q y)
  constructor <;> intro P <;> have := hr P <;> have := hq P <;> omega

/-- A minimizer with the most selected vertices in Z contains every minimizer on Z. -/
theorem greatest_min :
    ∃ R, Minimizes (cost G L Z c) R ∧
      ∀ Q, Minimizes (cost G L Z c) Q → ∀ y ∈ Z, Q y → R y := by
  obtain ⟨P, _, hp⟩ := argmin (fun _ => True) (cost G L Z c) ⟨fun _ => False, trivial⟩
  obtain ⟨R, hr, hmax⟩ := argmin (Minimizes (cost G L Z c))
    (fun Q => Z.length - (pick Z Q).length) ⟨P, fun Q => hp Q trivial⟩
  refine ⟨R, hr, ?_⟩
  intro Q hq y hy hqy
  let U := fun z => R z ∨ Q z
  have hsize := hmax U (min_union_inter G L Z c hr hq).1
  have hsub : (pick Z R).Sublist (pick Z U) := pick_mono Z (fun _ h => .inl h)
  have bound := (pick_sublist Z U).length_le
  have e := hsub.eq_of_length_le (by omega)
  have hm : y ∈ pick Z U := mem_pick.mpr ⟨hy, .inr hqy⟩
  rw [← e] at hm
  exact (mem_pick.mp hm).2

/-! ### Reserving a unit at a neighbour outside the greatest minimizer -/

private theorem positive_of_gap (R : β → Prop) (y : β)
    (gap : ∀ Q, Q y → cost G L Z c R < cost G L Z c Q) : 0 < c y := by
  by_cases h : c y = 0
  · let U := fun z => R z ∨ z = y
    have free : ((pick Z (fun z => z = y)).map c).sum = 0 := by
      apply List.sum_eq_zero_iff_forall_eq_nat.mpr
      intro n hn
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hn
      exact (mem_pick.mp hz).2 ▸ h
    have right := right_modular Z c R (fun z => z = y)
    have left : (pick L (Outside G Z U)).Sublist (pick L (Outside G Z R)) := by
      apply pick_mono
      rintro x ⟨z, hz, he, hn⟩
      exact ⟨z, hz, he, fun hr => hn (.inl hr)⟩
    have hl := left.length_le
    have hg := gap U (.inr rfl)
    unfold cost at hg
    dsimp only [U] at hl hg
    omega
  · omega

variable [DecidableEq β]

/-- Reserve one unit at y, leaving the right universe unchanged. -/
def lower (y : β) (z : β) : Nat := if z = y then c z - 1 else c z

private theorem sum_lower (y : β) (hpos : 0 < c y) (hz : Z.Nodup) :
    (Z.map (lower c y)).sum + (if y ∈ Z then 1 else 0) = (Z.map c).sum := by
  induction Z with
  | nil => simp
  | cons z Z ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp hz
    specialize ih ht
    by_cases h : z = y
    · subst z
      simp only [ite_eq_right hn] at ih
      simp only [List.mem_cons, true_or, ↓reduceIte, List.map_cons, List.sum_cons,
        lower, eq_self]
      omega
    · simp only [List.mem_cons, Ne.symm h, false_or, List.map_cons, List.sum_cons,
        lower, ite_eq_right h]
      omega

private theorem cost_lower (y : β) (hy : y ∈ Z) (hpos : 0 < c y) (hz : Z.Nodup)
    (Q : β → Prop) :
    cost G L Z (lower c y) Q + (if Q y then 1 else 0) = cost G L Z c Q := by
  have h := sum_lower (pick Z Q) c y hpos ((pick_sublist Z Q).nodup hz)
  simp only [mem_pick, hy, true_and] at h
  unfold cost
  omega

/-- Every choice containing y had at least one unit of slack. The reduced
problem has the very same minimum, attained at R. -/
private theorem reserve (hz : Z.Nodup) {R : β → Prop} (hr : Minimizes (cost G L Z c) R)
    (y : β) (hy : y ∈ Z) (hout : ¬ R y)
    (gap : ∀ Q, Q y → cost G L Z c R < cost G L Z c Q) :
    0 < c y ∧ Minimizes (cost G L Z (lower c y)) R ∧
    cost G L Z (lower c y) R = cost G L Z c R := by
  have hp := positive_of_gap G L Z c R y gap
  have he := cost_lower G L Z c y hy hp hz R
  rw [ite_eq_right hout, Nat.add_zero] at he
  refine ⟨hp, ?_, he⟩
  intro Q
  have h := cost_lower G L Z c y hy hp hz Q
  rw [he]
  by_cases hq : Q y
  · rw [ite_eq_left hq] at h
    have := gap Q hq
    omega
  · rw [ite_eq_right hq, Nat.add_zero] at h
    exact h ▸ hr Q

/-! ### A matching realizing the minimum -/

/-- All pairs are edges between the indicated lists. A left endpoint occurs
at most once and each right endpoint y occurs at most c y times. -/
structure Matching (M : List (α × β)) : Prop where
  edges : ∀ p ∈ M, p.1 ∈ L ∧ p.2 ∈ Z ∧ G p.1 p.2
  left : (M.map Prod.fst).Nodup
  right : ∀ y, (M.map Prod.snd).count y ≤ c y

private theorem add_edge {M : List (α × β)} {x : α} {y : β}
    (hx : x ∉ L) (hy : y ∈ Z) (he : G x y) (hp : 0 < c y)
    (h : Matching G L Z (lower c y) M) :
    Matching G (x :: L) Z c ((x, y) :: M) := by
  constructor
  · intro p hmem
    rcases List.mem_cons.mp hmem with rfl | hm
    · exact ⟨.head _, hy, he⟩
    · obtain ⟨ha, hb, hg⟩ := h.edges _ hm
      exact ⟨.tail _ ha, hb, hg⟩
  · rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, h.left⟩
    intro hm
    obtain ⟨p, hp', e⟩ := List.mem_map.mp hm
    change p.1 = x at e
    exact hx (e ▸ (h.edges p hp').1)
  · intro z
    have hb := h.right z
    change (y :: M.map Prod.snd).count z ≤ c z
    by_cases e : z = y
    · subst z
      rw [List.count_cons_self]
      simp [lower] at hb
      omega
    · rw [List.count_cons_of_ne (Ne.symm e)]
      simpa [lower, e] using hb

/-- The induction is on L alone. In particular Z still contains y when a
recursive call reduces its capacity from one to zero. -/
theorem matching_min (hl : L.Nodup) (hz : Z.Nodup) :
    ∃ M R, Matching G L Z c M ∧ Minimizes (cost G L Z c) R ∧ M.length = cost G L Z c R := by
  induction L generalizing c with
  | nil =>
    have zero : cost G [] Z c (fun _ => False) = 0 := by
      have empty : pick Z (fun _ => False) = [] := List.filter_eq_nil_iff.mpr (by simp)
      rw [cost, empty]
      rfl
    refine ⟨[], fun _ => False, ⟨by simp, by simp, by simp⟩, ?_, zero.symm⟩
    intro Q
    rw [zero]
    exact Nat.zero_le _
  | cons x L ih =>
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp hl
    obtain ⟨R, hr, hall⟩ := greatest_min G L Z c
    by_cases out : Outside G Z R x
    · -- No minimizing choice for the tail contains y.
      obtain ⟨y, hy, he, hn⟩ := out
      have gap : ∀ Q, Q y → cost G L Z c R < cost G L Z c Q := by
        intro Q hq
        apply Nat.lt_of_not_ge
        intro hle
        exact hn (hall Q (fun P => Nat.le_trans hle (hr P)) y hy hq)
      have charge : Outside G Z R x := ⟨y, hy, he, hn⟩
      obtain ⟨hp, hmin, hval⟩ := reserve G L Z c hz hr y hy hn gap
      obtain ⟨M, Q, hm, hq, hlen⟩ := ih (lower c y) ht
      refine ⟨(x, y) :: M, R, add_edge G L Z c hx hy he hp hm, ?_, ?_⟩
      · -- Any competing choice pays for x or already paid extra for y.
        intro P
        rw [cost_cons, cost_cons, ite_eq_left charge]
        by_cases hpy : P y
        · have := gap P hpy
          omega
        · rw [ite_eq_left (show Outside G Z P x from ⟨y, hy, he, hpy⟩)]
          exact Nat.add_le_add_right (hr P) 1
      · rw [List.length_cons, hlen, Nat.le_antisymm (hq R) (hmin Q), hval,
          cost_cons, ite_eq_left charge]
    · -- R already covers all edges incident to x.
      obtain ⟨M, Q, hm, hq, hlen⟩ := ih c ht
      refine ⟨M, R, ⟨?_, hm.left, hm.right⟩, ?_, ?_⟩
      · intro p hp
        obtain ⟨ha, hb, hg⟩ := hm.edges p hp
        exact ⟨.tail _ ha, hb, hg⟩
      · intro P
        rw [cost_cons, cost_cons, ite_eq_right out]
        have := hr P
        omega
      · rw [hlen, Nat.le_antisymm (hq R) (hr Q), cost_cons, ite_eq_right out, Nat.add_zero]

/-- Finite weighted cover. The two sides may have unrelated vertex types.
The returned cover costs exactly the length of the returned matching. -/
theorem weighted_cover (hl : L.Nodup) (hz : Z.Nodup) :
    ∃ (M : List (α × β)) (A : List α) (B : List β), Matching G L Z c M ∧ A.Sublist L ∧ B.Sublist Z ∧
      (∀ x ∈ L, ∀ y ∈ Z, G x y → x ∈ A ∨ y ∈ B) ∧
      A.length + (B.map c).sum = M.length := by
  obtain ⟨M, R, hm, _, he⟩ := matching_min G L Z c hl hz
  refine ⟨M, pick L (Outside G Z R), pick Z R, hm, pick_sublist _ _, pick_sublist _ _,
    ?_, he.symm⟩
  intro x hx y hy hxy
  by_cases h : R y
  · exact .inr (mem_pick.mpr ⟨hy, h⟩)
  · exact .inl (mem_pick.mpr ⟨hx, y, hy, hxy, h⟩)

/-! ### Controls -/

section Controls

/-- With no edges the constructed matching and the minimum cost are both zero.
The lists can themselves be empty. -/
theorem empty_graph (hl : L.Nodup) (hz : Z.Nodup) :
    ∃ (M : List (α × β)) (A : List α) (B : List β), Matching (fun _ _ => False) L Z c M ∧ M = [] ∧
      A.Sublist L ∧ B.Sublist Z ∧ A.length + (B.map c).sum = 0 := by
  obtain ⟨M, A, B, hm, ha, hb, _, he⟩ := weighted_cover (fun _ _ => False) L Z c hl hz
  have emp : M = [] := by
    cases M with
    | nil => rfl
    | cons p ps => exact False.elim (hm.edges p (.head _)).2.2
  exact ⟨M, A, B, hm, emp, ha, hb, by rw [he, emp]; rfl⟩

/-- One right vertex (0), adjacent to every left vertex. -/
noncomputable def star (k b : Nat) :=
  cost (fun (_ _ : Nat) => True) (List.range k) [0] (fun _ => b)

private theorem star_cost (k b : Nat) (R : Nat → Prop) :
    star k b R = if R 0 then b else k := by
  by_cases h : R 0
  · have e : pick (List.range k) (Outside (fun _ _ => True) [0] R) = [] :=
      List.filter_eq_nil_iff.mpr (by simp [Outside, h])
    unfold star cost
    rw [e]
    simp [pick, h]
  · have e : pick (List.range k) (Outside (fun _ _ => True) [0] R) = List.range k :=
      List.filter_eq_self.mpr (by simp [Outside, h])
    unfold star cost
    rw [e]
    simp [pick, h]

/-- At sixteen leaves every right choice minimizes. Reserving a unit at
the centre on the basis of the empty choice would lower the minimum. -/
theorem star_tie :
    (∀ R, Minimizes (star 16 16) R) ∧
    star 16 16 (fun _ => False) = 16 ∧ star 16 16 (fun _ => True) = 16 ∧
    Minimizes (star 16 15) (fun _ => True) ∧ star 16 15 (fun _ => True) = 15 ∧
    ¬ Minimizes (star 16 15) (fun _ => False) := by
  have smaller : Minimizes (star 16 15) (fun _ => True) := by
    intro Q
    simp [star_cost]
    split <;> decide
  refine ⟨?_, by simp [star_cost], by simp [star_cost], smaller, by simp [star_cost], ?_⟩
  · intro R Q
    simp [star_cost]
  · intro h
    have := h (fun _ => True)
    simp [star_cost] at this

/-- On seventeen leaves the minimum is sixteen and forces the centre.
The induction actually supplies sixteen feasible edges. -/
theorem star_seventeen :
    ∃ M R, Matching (fun _ _ => True) (List.range 17) [0] (fun _ => 16) M ∧
      M.length = 16 ∧ Minimizes (star 17 16) R ∧ R 0 := by
  obtain ⟨M, R, hm, hmin, he⟩ :=
    matching_min (fun (_ _ : Nat) => True) (List.range 17) [0] (fun _ => 16)
      List.nodup_range (by simp)
  change Minimizes (star 17 16) R at hmin
  change M.length = star 17 16 R at he
  have h := hmin (fun _ => True)
  have h0 : R 0 := by
    apply Classical.byContradiction
    intro hn
    simp [star_cost, hn] at h
  exact ⟨M, R, hm, by simpa [star_cost, h0] using he, hmin, h0⟩

end Controls
end Generic

/-! ### Specialization to the first cover in the cube -/

open SnakeReturnArm

variable {n : Nat} (S Z : List (Vtx n)) (T : Vtx n → Prop)

/-- The two endpoints have a common neighbour in T. The lists S and Z
restrict the endpoints through the edges field of Matching. -/
def Meet (A E : Vtx n) : Prop := ∃ L a b, T L ∧ flip L a = A ∧ flip L b = E

/-- Cardinality of the intersection, for a duplicate-free D. -/
def overlap (D V : List (Vtx n)) := (D.filter fun v => decide (v ∈ V)).length

/-- A normalized first cover and a feasible matching paying for it.
The implication is exactly the cover1 field with membership predicates. -/
theorem first_cover (hs : S.Nodup) (hz : Z.Nodup) (disj : ∀ v ∈ S, v ∉ Z) :
    ∃ (M : List (Vtx n × Vtx n)) (D : List (Vtx n)),
      Matching (Meet T) S Z (fun _ => 16) M ∧ D.Nodup ∧ D.Sublist (S ++ Z) ∧
      (∀ L a b, T L → flip L a ∈ S → flip L b ∈ Z → flip L a ∈ D ∨ flip L b ∈ D) ∧
      overlap D S + 16 * overlap D Z ≤ M.length := by
  obtain ⟨M, A, B, hm, ha, hb, cover, he⟩ :=
    weighted_cover (Meet T) S Z (fun _ => 16) hs hz
  have nd : (S ++ Z).Nodup := List.nodup_append.mpr
    ⟨hs, hz, fun v hv w hw e => disj v hv (e ▸ hw)⟩
  have sub := ha.append hb
  refine ⟨M, A ++ B, hm, sub.nodup nd, sub, ?_, ?_⟩
  · intro L a b ht hA hE
    rcases cover _ hA _ hE ⟨L, a, b, ht, rfl, rfl⟩ with h | h
    · exact .inl (List.mem_append.mpr (.inl h))
    · exact .inr (List.mem_append.mpr (.inr h))
  · have aS : (A.filter fun v => decide (v ∈ S)) = A :=
      List.filter_eq_self.mpr fun _ h => decide_eq_true (ha.subset h)
    have aZ : (A.filter fun v => decide (v ∈ Z)) = [] :=
      List.filter_eq_nil_iff.mpr fun v h hv => disj v (ha.subset h) (of_decide_eq_true hv)
    have bS : (B.filter fun v => decide (v ∈ S)) = [] :=
      List.filter_eq_nil_iff.mpr fun v h hv => disj v (of_decide_eq_true hv) (hb.subset h)
    have bZ : (B.filter fun v => decide (v ∈ Z)) = B :=
      List.filter_eq_self.mpr fun _ h => decide_eq_true (hb.subset h)
    simp only [overlap, List.filter_append, aS, aZ, bS, bZ, List.append_nil, List.nil_append]
    rw [List.map_const', List.sum_replicate_nat, Nat.mul_comm] at he
    exact Nat.le_of_eq he

/-- The geometric estimate on matchings is the remaining input. With T
given by a list of sites, take t to be its length. -/
theorem first_cover_of_bound (hs : S.Nodup) (hz : Z.Nodup) (disj : ∀ v ∈ S, v ∉ Z)
    (t : Nat) (bound : ∀ M, Matching (Meet T) S Z (fun _ => 16) M → M.length ≤ 42 * t) :
    ∃ D : List (Vtx n), D.Nodup ∧ D.Sublist (S ++ Z) ∧
      (∀ L a b, T L → flip L a ∈ S → flip L b ∈ Z → flip L a ∈ D ∨ flip L b ∈ D) ∧
      10 * overlap D S + 160 * overlap D Z ≤ 420 * t := by
  obtain ⟨M, D, hm, nd, sub, cover, pay⟩ := first_cover S Z T hs hz disj
  refine ⟨D, nd, sub, cover, ?_⟩
  have := bound M hm
  omega

end SnakeFirstCover
