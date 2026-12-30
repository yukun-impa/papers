import Init
import AutoMath.SnakeFirstCover
import AutoMath.SnakeSecondCover

/-!
Balanced integer arrays for the normalized first matching. Each original
vertex has a single row, even when several edges use it. We keep the
multiplicity in the row sum, and minimize a weighted sum of squares.

`exists_array` supplies the loads and exchange inequality for the first
cover in the proposed snake/coil gap argument. It requires no degree
bounds. The subsequent site count and density estimate are separate.
-/

namespace SnakeFirstArray
open SnakeReturnArm SnakeFirstCover SnakeSecondCover
open scoped Classical
noncomputable section

variable {n : Nat} {S Z T : List (Vtx n)} {M : List (Vtx n × Vtx n)}
  {B : Nat} {p : Vtx n → Fin n → Nat}

/-- Indicator of the rows on one side of the matching. -/
def side (U : List (Vtx n)) (v : Vtx n) : Nat := if v ∈ U then 1 else 0

/-- The total at a site from each side must agree, including at unused sites. -/
structure Feasible (S Z T : List (Vtx n)) (M : List (Vtx n × Vtx n))
    (B : Nat) (p : Vtx n → Fin n → Nat) : Prop where
  supp : ∀ v c, p v c ≠ 0 → (v ∈ S ∨ v ∈ Z) ∧ flip v c ∈ T
  row : ∀ v, fs (p v) = (ends M).count v * B
  balance : ∀ x, wmass (side S) p x = wmass (side Z) p x

/-! ### Initialization with repeated endpoints -/

private theorem lsum_count {α : Type} [DecidableEq α] (l : List α) (v : α) (B : Nat) :
    lsum l (fun w => if v = w then B else 0) = l.count v * B := by
  induction l with
  | nil => simp
  | cons w l ih =>
    by_cases e : v = w
    · subst w
      rw [lsum_cons, ih, List.count_cons_self, Nat.succ_mul, ite_eq_left rfl, Nat.add_comm]
    · rw [lsum_cons, ih, List.count_cons_of_ne (Ne.symm e), ite_eq_right e, Nat.zero_add]

theorem count_ends (M : List (Vtx n × Vtx n)) (v : Vtx n) :
    (ends M).count v = (M.map Prod.fst).count v + (M.map Prod.snd).count v := by
  induction M with
  | nil => rfl
  | cons e M ih =>
    simp only [ends, List.map_cons, List.count_cons, ih]
    omega

private theorem init_feasible (disj : ∀ v ∈ S, v ∉ Z)
    (hm : Matching (Meet (fun x => x ∈ T)) S Z (fun _ => 16) M)
    (site : Vtx n × Vtx n → Vtx n)
    (hs : ∀ e ∈ M, site e ∈ T)
    (hadj : ∀ e ∈ M, (∃ a, e.1 = flip (site e) a) ∧ (∃ b, e.2 = flip (site e) b))
    (B : Nat) : Feasible S Z T M B (init M site B) := by
  constructor
  · intro v c hc
    obtain ⟨e, he, hne⟩ := exists_of_lsum_ne_zero hc
    obtain ⟨hS, hZ, _⟩ := hm.edges e he
    by_cases h1 : v = e.1 ∧ flip v c = site e
    · exact ⟨.inl (h1.1 ▸ hS), h1.2 ▸ hs e he⟩
    by_cases h2 : v = e.2 ∧ flip v c = site e
    · exact ⟨.inr (h2.1 ▸ hZ), h2.2 ▸ hs e he⟩
    simp [h1, h2] at hne
  · intro v
    unfold init fs
    rw [lsum_comm, ← lsum_count, lsum_ends]
    apply lsum_congr
    intro e he
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hadj e he
    rw [lsum_add]
    congr 1
    · exact row_count ha B
    · exact row_count hb B
  · intro x
    rw [wmass_init _ hadj, wmass_init _ hadj]
    apply lsum_congr
    intro e he
    obtain ⟨hS, hZ, _⟩ := hm.edges e he
    have hnot : e.2 ∉ S := fun h => disj _ h hZ
    simp [side, hS, hZ, disj _ hS, hnot]

private theorem feasible_exists (disj : ∀ v ∈ S, v ∉ Z)
    (hm : Matching (Meet (fun x => x ∈ T)) S Z (fun _ => 16) M)
    (B : Nat) : ∃ p, Feasible S Z T M B p := by
  -- No default site in T is needed, even if M and T are both empty.
  have meet (e : Vtx n × Vtx n) :
      ∃ x, e ∈ M → x ∈ T ∧ (∃ a, e.1 = flip x a) ∧ (∃ b, e.2 = flip x b) := by
    by_cases he : e ∈ M
    · obtain ⟨x, a, b, hx, ha, hb⟩ := (hm.edges e he).2.2
      exact ⟨x, fun _ => ⟨hx, ⟨a, ha.symm⟩, ⟨b, hb.symm⟩⟩⟩
    · exact ⟨e.1, fun h => absurd h he⟩
  let site := fun e => Classical.choose (meet e)
  have spec := fun e => Classical.choose_spec (meet e)
  exact ⟨_, init_feasible disj hm site (fun e he => (spec e he).1)
    (fun e he => (spec e he).2) B⟩

theorem Feasible.caps (hp : Feasible S Z T M B p) (disj : ∀ v ∈ S, v ∉ Z)
    (hm : Matching (Meet (fun x => x ∈ T)) S Z (fun _ => 16) M) :
    (∀ v ∈ S, fs (p v) ≤ B) ∧ (∀ v ∈ Z, fs (p v) ≤ 16 * B) := by
  constructor
  · intro v hv
    have hz : v ∉ M.map Prod.snd := by
      intro h
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      exact disj _ hv (hm.edges e he).2.1
    rw [hp.row, count_ends, List.count_eq_zero_of_not_mem hz, Nat.add_zero]
    simpa using Nat.mul_le_mul_right B (List.nodup_iff_count.mp hm.left v)
  · intro v hv
    have hs : v ∉ M.map Prod.fst := by
      intro h
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      exact disj _ (hm.edges e he).1 hv
    rw [hp.row, count_ends, List.count_eq_zero_of_not_mem hs, Nat.zero_add]
    exact Nat.mul_le_mul_right B (hm.right v)

/-! ### From rows to sites -/

/-- Reindex each direction by the flip involution. The two lists need agree
only on cells carrying mass. We sum each row in `S ++ Z` once. -/
private theorem sum_wmass (hp : Feasible S Z T M B p) (hrows : (S ++ Z).Nodup)
    (ht : T.Nodup) (w : Vtx n → Nat) :
    lsum T (wmass w p) = lsum (S ++ Z) (fun v => w v * fs (p v)) := by
  have col (c : Fin n) :
      lsum T (fun x => w (flip x c) * p (flip x c) c) =
      lsum (S ++ Z) (fun v => w v * p v c) := by
    have nd := nodup_map_inj (f := fun x => flip x c) (fun _ _ h => flip_inj h) ht
    have nz (v) (h : w v * p v c ≠ 0) := hp.supp v c
      (show p v c ≠ 0 from fun e => h (by rw [e, Nat.mul_zero]))
    rw [← lsum_map T (fun x => flip x c) (fun v => w v * p v c)]
    apply Nat.le_antisymm
    · exact lsum_le_of_sub nd hrows _ fun v _ h => List.mem_append.mpr (nz v h).1
    · exact lsum_le_of_sub hrows nd _ fun v _ h =>
        List.mem_map.mpr ⟨flip v c, (nz v h).2, SnakeSecondCover.flip_flip _ _⟩
  unfold wmass fs
  rw [lsum_comm, lsum_congr (fun c _ => col c), lsum_comm]
  exact lsum_congr fun v _ => lsum_mul _ _ _

/-- At a fixed row, count every occurrence in the edge list. Then reverse
the sums so that each pair pays exactly once on its S side. -/
theorem Feasible.mass (hp : Feasible S Z T M B p) (hs : S.Nodup) (hz : Z.Nodup)
    (ht : T.Nodup) (disj : ∀ v ∈ S, v ∉ Z)
    (hm : Matching (Meet (fun x => x ∈ T)) S Z (fun _ => 16) M) :
    lsum T (wmass (side S) p) = M.length * B := by
  have nd : (S ++ Z).Nodup := List.nodup_append.mpr
    ⟨hs, hz, fun v hv w hw e => disj v hv (e ▸ hw)⟩
  have row (v) : side S v * fs (p v) =
      lsum (ends M) (fun w => side S v * (if v = w then B else 0)) := by
    rw [lsum_mul, lsum_count, hp.row]
  have unit (w : Vtx n) (hw : w ∈ S ++ Z) :
      lsum (S ++ Z) (fun v => side S v * (if v = w then B else 0)) = side S w * B := by
    rw [lsum_single nd hw (fun _ _ h => by simp [h])]
    simp
  rw [sum_wmass hp nd ht, lsum_congr (fun v _ => row v), lsum_comm, lsum_ends, ← lsum_const]
  apply lsum_congr
  intro e he
  obtain ⟨hS, hZ, _⟩ := hm.edges e he
  have hnot : e.2 ∉ S := fun h => disj _ h hZ
  rw [unit _ (List.mem_append.mpr (.inl hS)), unit _ (List.mem_append.mpr (.inr hZ))]
  simp [side, hS, hnot]

/-- Directions from x to a row of U. -/
def dirs (U : List (Vtx n)) (x : Vtx n) : List (Fin n) :=
  (List.finRange n).filter fun c => decide (flip x c ∈ U)

theorem sum_dirs (U : List (Vtx n)) (p : Vtx n → Fin n → Nat) (x : Vtx n) :
    ((dirs U x).map fun c => p (flip x c) c).sum = wmass (side U) p x := by
  unfold dirs wmass fs
  induction List.finRange n with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : flip x a ∈ U <;> simp [side, ha, ih]

private theorem sum_map {α : Type} (l : List α) (f : α → Nat) :
    (l.map f).sum = lsum l f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-! ### Moving a pair of units -/

def energy (S Z : List (Vtx n)) (p : Vtx n → Fin n → Nat) : Nat :=
  4 * pot S p + pot Z p

private def pair (A E : Vtx n) (a b : Fin n) (v : Vtx n) (c : Fin n) : Nat :=
  (if v = A ∧ c = a then 1 else 0) + (if v = E ∧ c = b then 1 else 0)

/-- Send one unit from (A,a) to (A,b) and one from (E,b) to (E,a). -/
def transfer (p : Vtx n → Fin n → Nat) (A E : Vtx n) (a b : Fin n)
    (v : Vtx n) (c : Fin n) : Nat :=
  p v c + pair A E b a v c - pair A E a b v c

private theorem pair_row (A E : Vtx n) (a b : Fin n) (v : Vtx n) :
    fs (pair A E a b v) = (if v = A then 1 else 0) + (if v = E then 1 else 0) := by
  unfold pair
  rw [fs_add, fs_ind', fs_ind']

private theorem pair_mass {x A E : Vtx n} {a b : Fin n}
    (ha : A = flip x a) (hb : E = flip x b) (w : Vtx n → Nat) (z : Vtx n) :
    wmass w (pair A E a b) z =
      (if z = x then w A else 0) + (if z = x then w E else 0) := by
  unfold pair
  rw [wmass_add, wmass_pt w ha, wmass_pt w hb]

private theorem pair_balance {x A E : Vtx n} {a b : Fin n}
    (ha : A = flip x a) (hb : E = flip x b)
    (disj : ∀ v ∈ S, v ∉ Z) (hA : A ∈ S) (hE : E ∈ Z) (z : Vtx n) :
    wmass (side S) (pair A E a b) z = wmass (side Z) (pair A E a b) z := by
  have hn : E ∉ S := fun h => disj _ h hE
  rw [pair_mass ha hb, pair_mass ha hb]
  simp [side, hA, hE, hn, disj _ hA]

/-- On U only the first unit changes a square. Its contribution is 2p+1. -/
private theorem pot_pair {U : List (Vtx n)} (nd : U.Nodup)
    (p : Vtx n → Fin n → Nat) {A E : Vtx n} (hA : A ∈ U) (hE : E ∉ U)
    (a b : Fin n) :
    pot U (fun v c => p v c + pair A E a b v c) = pot U p + (2 * p A a + 1) := by
  have pt := tot_pt nd hA a (fun v c => 2 * p v c + 1)
  change tot U _ = tot U (fun v c => p v c * p v c) + _
  rw [← pt, ← tot_add]
  apply lsum_congr
  intro v hv
  have ne : v ≠ E := fun e => hE (e ▸ hv)
  apply fs_congr
  intro c
  simp only [pair, ne, false_and, ite_false, Nat.add_zero]
  by_cases h : v = A ∧ c = a <;> simp [h, Nat.add_mul, Nat.mul_add] <;> omega

private theorem energy_pair (hs : S.Nodup) (hz : Z.Nodup) (disj : ∀ v ∈ S, v ∉ Z)
    (p : Vtx n → Fin n → Nat) {A E : Vtx n} (hA : A ∈ S) (hE : E ∈ Z)
    (a b : Fin n) :
    energy S Z (fun v c => p v c + pair A E a b v c) =
      energy S Z p + 2 * (4 * p A a + p E b) + 5 := by
  have swap : pair A E a b = pair E A b a := by
    funext v c
    exact Nat.add_comm _ _
  unfold energy
  rw [pot_pair hs p hA (fun h => disj _ h hE), swap, pot_pair hz p hE (disj _ hA)]
  omega

/-- The two decrements are exact since the rows differ and each source is positive. -/
private theorem transfer_eq {A E : Vtx n} {a b : Fin n} (hne : A ≠ E)
    (hr : 0 < p A a) (hs : 0 < p E b) (v : Vtx n) (c : Fin n) :
    transfer p A E a b v c + pair A E a b v c = p v c + pair A E b a v c := by
  apply Nat.sub_add_cancel
  apply Nat.le_trans _ (Nat.le_add_right _ _)
  by_cases h : v = A ∧ c = a
  · rw [h.1, h.2]
    simp [pair, hne]
    omega
  by_cases k : v = E ∧ c = b
  · rw [k.1, k.2]
    simp [pair, Ne.symm hne]
    omega
  simp [pair, h, k]

/-- The opposite corner receives one unit from each side. The exact energy
identity avoids subtraction in the minimality comparison. -/
theorem Feasible.move (hp : Feasible S Z T M B p)
    (hs : S.Nodup) (hz : Z.Nodup) (disj : ∀ v ∈ S, v ∉ Z)
    {x A E : Vtx n} {a b : Fin n} (ha : A = flip x a) (hb : E = flip x b)
    (hA : A ∈ S) (hE : E ∈ Z) (hy : flip A b ∈ T)
    (hr : 0 < p A a) (ht : 0 < p E b) :
    let q := transfer p A E a b
    Feasible S Z T M B q ∧
      energy S Z q + 2 * (4 * p A a + p E b) =
        energy S Z p + 2 * (4 * p A b + p E a) + 10 := by
  let q := transfer p A E a b
  have ne : A ≠ E := fun e => disj _ hA (e ▸ hE)
  have ab : a ≠ b := fun e => ne (by rw [ha, hb, e])
  have corner : flip E a = flip A b := by rw [ha, hb]; flipeq
  have ya : A = flip (flip A b) b := (SnakeSecondCover.flip_flip _ _).symm
  have ye : E = flip (flip A b) a := by rw [← corner, SnakeSecondCover.flip_flip]
  have pt : ∀ v c, q v c + pair A E a b v c = p v c + pair A E b a v c :=
    transfer_eq ne hr ht
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro v c hq
    by_cases h1 : v = A ∧ c = b
    · rw [h1.1, h1.2]
      exact ⟨.inl hA, hy⟩
    by_cases h2 : v = E ∧ c = a
    · rw [h2.1, h2.2, corner]
      exact ⟨.inr hE, hy⟩
    apply hp.supp
    have zero : pair A E b a v c = 0 := by simp [pair, h1, h2]
    exact fun e => hq (by simp [transfer, zero, e])
  · intro v
    have rows := fs_congr (pt v)
    rw [fs_add, fs_add, pair_row, pair_row, hp.row] at rows
    exact Nat.add_right_cancel rows
  · intro z
    have eqS := wmass_lin (side S) pt z
    rw [pair_balance ha hb disj hA hE, pair_balance ya ye disj hA hE, hp.balance] at eqS
    exact Nat.add_right_cancel (eqS.trans (wmass_lin (side Z) pt z).symm)
  · -- Restore the removed pair to q, or add the new pair to p. These
    -- give the same array, so both square increments can be counted positively.
    have eq : (fun v c => q v c + pair A E a b v c) =
        (fun v c => p v c + pair A E b a v c) := funext fun v => funext (pt v)
    have cost := congrArg (energy S Z) eq
    rw [energy_pair hs hz disj q hA hE, energy_pair hs hz disj p hA hE] at cost
    have r : q A a + 1 = p A a := by simpa [pair, ne, ab] using pt A a
    have s : q E b + 1 = p E b := by simpa [pair, Ne.symm ne, Ne.symm ab] using pt E b
    change energy S Z q + _ = _
    omega

/-! ### A minimizing array for the first cover -/

/-- The two directional sums use the same L. All row bounds apply to the
whole row, including the entries at possible opposite corners. -/
structure Balanced (S Z T : List (Vtx n)) (M : List (Vtx n × Vtx n)) (B : Nat)
    (p : Vtx n → Fin n → Nat) (L : Vtx n → Nat) : Prop extends Feasible S Z T M B p where
  capS : ∀ v ∈ S, fs (p v) ≤ B
  capZ : ∀ v ∈ Z, fs (p v) ≤ 16 * B
  sumS : ∀ x, ((dirs S x).map fun c => p (flip x c) c).sum = L x
  sumZ : ∀ x, ((dirs Z x).map fun c => p (flip x c) c).sum = L x
  mass : (T.map L).sum = M.length * B
  minimal : ∀ q, Feasible S Z T M B q → energy S Z p ≤ energy S Z q
  exchange : ∀ x ∈ T, ∀ a b, flip x a ∈ S → flip x b ∈ Z → flip (flip x a) b ∈ T →
    0 < p (flip x a) a → 0 < p (flip x b) b →
    4 * p (flip x a) a + p (flip x b) b ≤ 4 * p (flip x a) b + p (flip x b) a + 5

/-- Every normalized matching has a balanced minimizing array at scale
5 n |T| + 1. Only S and Z need be disjoint. No list has to be nonempty. -/
theorem exists_array (hs : S.Nodup) (hz : Z.Nodup) (ht : T.Nodup)
    (disj : ∀ v ∈ S, v ∉ Z)
    (hm : Matching (Meet (fun x => x ∈ T)) S Z (fun _ => 16) M) :
    ∃ p L, Balanced S Z T M (5 * n * T.length + 1) p L := by
  obtain ⟨p, hp, hmin⟩ := exists_min _ (energy S Z)
    (feasible_exists disj hm (5 * n * T.length + 1))
  obtain ⟨capS, capZ⟩ := hp.caps disj hm
  refine ⟨p, wmass (side S) p, hp, capS, capZ, sum_dirs S p, ?_, ?_, hmin, ?_⟩
  · exact fun x => (sum_dirs Z p x).trans (hp.balance x).symm
  · exact (sum_map _ _).trans (hp.mass hs hz ht disj hm)
  · intro x _ a b hA hE hy hr ht'
    obtain ⟨hq, delta⟩ := hp.move hs hz disj (x := x) (a := a) (b := b) rfl rfl hA hE hy hr ht'
    have := hmin _ hq
    omega

/-! ### Sharpness at unit scale -/

private theorem row_le_square (A : Vtx n) (p : Vtx n → Fin n → Nat) :
    fs (p A) ≤ pot [A] p := by
  simp only [pot, lsum_cons, lsum_nil, Nat.add_zero]
  exact fs_le fun c => Nat.le_mul_self (p A c)

/-- In Q₂ the rows 10 and 01 can both send their single unit to 00 or
both to 11. The move ties at the global minimum and an allowance of four
fails. This tests B = 1 independently of the later counting scale. -/
theorem unit_tie :
    let x : Vtx 2 := fun _ => false
    let y : Vtx 2 := fun _ => true
    let A := flip x 0
    let E := flip x 1
    let T := [x, y]
    let M := [(A, E)]
    let p := init M (fun _ => x) 1
    let q := transfer p A E 0 1
    flip A 1 = y ∧ flip E 0 = y ∧
    Matching (Meet (fun z => z ∈ T)) [A] [E] (fun _ => 16) M ∧
    Feasible [A] [E] T M 1 p ∧ Feasible [A] [E] T M 1 q ∧
    (∀ f, Feasible [A] [E] T M 1 f → energy [A] [E] p ≤ energy [A] [E] f) ∧
    p A 0 = 1 ∧ p E 1 = 1 ∧ p A 1 = 0 ∧ p E 0 = 0 ∧
    q A 0 = 0 ∧ q E 1 = 0 ∧ q A 1 = 1 ∧ q E 0 = 1 ∧
    energy [A] [E] p = 5 ∧ energy [A] [E] q = energy [A] [E] p ∧
    4 * p A 1 + p E 0 + 4 < 4 * p A 0 + p E 1 := by
  intro x y A E T M p q
  have hy : flip A 1 = y := by decide +kernel
  have he : flip E 0 = y := by decide +kernel
  have disj : ∀ v ∈ [A], v ∉ [E] := by decide +kernel
  have hm : Matching (Meet (fun z => z ∈ T)) [A] [E] (fun _ => 16) M := by
    constructor
    · intro e h
      obtain rfl := List.mem_singleton.mp h
      exact ⟨by simp, by simp, x, 0, 1, by simp [T], rfl, rfl⟩
    · simp [M]
    · exact fun _ => Nat.le_trans List.count_le_length (by decide +kernel)
  have hp : Feasible [A] [E] T M 1 p := by
    apply init_feasible disj hm
    · simp [T]
    · intro e h
      obtain rfl := List.mem_singleton.mp h
      exact ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩
  have hq := (hp.move (by simp) (by simp) disj (x := x) (a := 0) (b := 1)
    (A := A) (E := E) rfl rfl (by simp) (by simp) (by simp [hy, T])
    (by decide +kernel) (by decide +kernel)).1
  have hmin : ∀ f, Feasible [A] [E] T M 1 f → energy [A] [E] p ≤ energy [A] [E] f := by
    intro f hf
    have a := row_le_square A f
    have e := row_le_square E f
    rw [hf.row, show (ends M).count A = 1 by decide +kernel] at a
    rw [hf.row, show (ends M).count E = 1 by decide +kernel] at e
    rw [show energy [A] [E] p = 5 by decide +kernel, energy]
    omega
  exact ⟨hy, he, hm, hp, hq, hmin, by decide +kernel⟩

end
end SnakeFirstArray
