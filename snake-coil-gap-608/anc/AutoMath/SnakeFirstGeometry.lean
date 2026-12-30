import Init
import AutoMath.SnakeFirstCover
import AutoMath.SnakeFirstLoad
import AutoMath.SnakeSecondCover

/-!
First-cover geometry for snake-coil-gap-608. A balanced array satisfying
the unit exchange inequality gives the local records for the load estimate.
Existence of such an array for each matching suffices for the weighted cover.
-/

namespace SnakeFirstGeometry

open SnakeReturnArm SnakeFirstCover SnakeFirstLoad SnakeSecondCover

variable {n : Nat} {S Z T : List (Vtx n)}

/-- Directions from x to the indicated side of the cube partition. -/
def dirs (V : List (Vtx n)) (x : Vtx n) : List (Fin n) :=
  (List.finRange n).filter fun c => decide (flip x c ∈ V)

@[simp] theorem mem_dirs {V : List (Vtx n)} {x : Vtx n} {c : Fin n} :
    c ∈ dirs V x ↔ flip x c ∈ V := by
  simp [dirs]

theorem dirs_nodup (V : List (Vtx n)) (x : Vtx n) : (dirs V x).Nodup :=
  List.Pairwise.filter _ fin_nodup

theorem dirs_length (V : List (Vtx n)) (x : Vtx n) : (dirs V x).length ≤ n := by
  unfold dirs
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_finRange)

theorem sum_map_eq_lsum {α : Type} (l : List α) (f : α → Nat) :
    (l.map f).sum = lsum l f := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, List.sum_cons, lsum_cons, ih]

theorem sum_dirs_le (V : List (Vtx n)) (x : Vtx n) (f : Fin n → Nat) :
    ((dirs V x).map f).sum ≤ fs f := by
  rw [sum_map_eq_lsum]
  exact lsum_le_of_sub (dirs_nodup V x) fin_nodup f fun c _ _ => fin_mem c

/-- Only exhaustiveness and the two degree bounds enter the local argument. -/
structure Geometry (S Z T : List (Vtx n)) : Prop where
  full : ∀ y, y ∈ S ∨ y ∈ Z ∨ y ∈ T
  degS : ∀ A ∈ S, AtMostTwo (fun v => v ∈ S) A
  degZ : ∀ E ∈ Z, AtMostTwo (fun v => v ∈ Z) E

/-- The entry p A c is mass from A to flip A c. Only the total mass
depends on the matching size m. There is no support condition off T. -/
structure Balanced (S Z T : List (Vtx n)) (B m : Nat)
    (p : Vtx n → Fin n → Nat) (L : Vtx n → Nat) : Prop where
  capS : ∀ A ∈ S, fs (p A) ≤ B
  capZ : ∀ E ∈ Z, fs (p E) ≤ 16 * B
  sumS : ∀ x ∈ T, ((dirs S x).map fun a => p (flip x a) a).sum = L x
  sumZ : ∀ x ∈ T, ((dirs Z x).map fun b => p (flip x b) b).sum = L x
  mass : lsum T L = m * B

/-- The only move test required is at positive pairs with opposite corner in T. -/
def Exchange (S Z T : List (Vtx n)) (p : Vtx n → Fin n → Nat) : Prop :=
  ∀ x ∈ T, ∀ a ∈ dirs S x, ∀ b ∈ dirs Z x,
    flip (flip x a) b ∈ T → 0 < p (flip x a) a → 0 < p (flip x b) b →
      4 * p (flip x a) a + p (flip x b) b ≤ 4 * p (flip x a) b + p (flip x b) a + 5

variable {B m : Nat} {p : Vtx n → Fin n → Nat} {L : Vtx n → Nat}
    (g : Geometry S Z T) (h : Balanced S Z T B m p L) (e : Exchange S Z T p)

/-- Use the same opposite corner for all three classes. In a fixed column,
commuting flips makes these corners neighbours of the Z endpoint. -/
def site (x : Vtx n) (hx : x ∈ T) : Site n B where
  I := dirs S x
  J := dirs Z x
  ndI := dirs_nodup S x
  ndJ := dirs_nodup Z x
  lenI := dirs_length S x
  lenJ := dirs_length Z x
  L := L x
  r := fun a => p (flip x a) a
  s := fun b => p (flip x b) b
  sumR := h.sumS x hx
  sumS := h.sumZ x hx
  capR := fun a ha => Nat.le_trans (le_fs _ a) (h.capS _ (mem_dirs.mp ha))
  capS := fun b hb => Nat.le_trans (le_fs _ b) (h.capZ _ (mem_dirs.mp hb))
  S := fun a b => flip (flip x a) b ∈ S
  Z := fun a b => flip (flip x a) b ∈ Z
  T := fun a b => flip (flip x a) b ∈ T
  corner := fun _ _ _ _ => g.full _
  degS := fun _ ha i _ j _ k _ => g.degS _ (mem_dirs.mp ha) i j k
  degZ := by
    intro b hb i _ j _ k _
    have comm (a : Fin n) : flip (flip x a) b = flip (flip x b) a := by flipeq
    simp only [comm i, comm j, comm k]
    exact g.degZ _ (mem_dirs.mp hb) i j k
  u := fun a b => p (flip x a) b
  v := fun a b => p (flip x b) a
  rowU := fun a ha => Nat.le_trans (sum_dirs_le Z x (p (flip x a))) (h.capS _ (mem_dirs.mp ha))
  colV := fun b hb => Nat.le_trans (sum_dirs_le S x (p (flip x b))) (h.capZ _ (mem_dirs.mp hb))
  move := e x hx

/-- Keep even sites with L x = 0, in the original order of T. -/
def sites : List (Site n B) := T.attach.map fun x => site g h e x.val x.property

theorem sites_length : (sites g h e).length = T.length := by
  rw [sites, List.length_map, List.length_attach]

theorem sites_loads : (sites g h e).map Site.L = T.map L := by
  rw [sites, List.map_map]
  exact List.attach_map_val (f := L)

theorem sites_mass : ((sites g h e).map Site.L).sum = m * B := by
  rw [sites_loads, sum_map_eq_lsum, h.mass]

include g h e in
/-- Use m = M.length for a matching M. The proof also works when T is empty. -/
theorem matching_bound_of_array (scale : B = 5 * n * T.length + 1) : m ≤ 42 * T.length :=
  matching_bound (sites g h e) (sites_length g h e) (sites_mass g h e) scale

/-- A balanced array satisfying Exchange for every capacitated matching
suffices. The matching may use a right endpoint up to sixteen times. -/
theorem first_cover_of_arrays (g : Geometry S Z T)
    (hs : S.Nodup) (hz : Z.Nodup) (disj : ∀ v ∈ S, v ∉ Z)
    (arrays : ∀ M, Matching (Meet (fun x => x ∈ T)) S Z (fun _ => 16) M →
      ∃ p L, Balanced S Z T (5 * n * T.length + 1) M.length p L ∧ Exchange S Z T p) :
    ∃ D : List (Vtx n), D.Nodup ∧ D.Sublist (S ++ Z) ∧
      (∀ x a b, x ∈ T → flip x a ∈ S → flip x b ∈ Z → flip x a ∈ D ∨ flip x b ∈ D) ∧
      10 * overlap D S + 160 * overlap D Z ≤ 420 * T.length := by
  apply first_cover_of_bound S Z (fun x => x ∈ T) hs hz disj T.length
  intro M hm
  obtain ⟨p, L, h, e⟩ := arrays M hm
  exact matching_bound_of_array g h e rfl

/-! ### Three-cube control with a repeated right endpoint -/

namespace Control

def left : List (Vtx 3) := [mk 1, mk 2]
def right : List (Vtx 3) := [mk 4, mk 5]
def points : List (Vtx 3) := [mk 0, mk 3, mk 6, mk 7]
def pairs : List (Vtx 3 × Vtx 3) := [(mk 1, mk 4), (mk 2, mk 4)]

theorem matching :
    Matching (Meet (fun x => x ∈ points)) left right (fun _ => 16) pairs ∧
      (pairs.map Prod.snd).count (mk 4) = 2 := by
  refine ⟨⟨?_, by decide, fun _ => Nat.le_trans List.count_le_length (by decide)⟩, by decide⟩
  intro w hw
  simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact ⟨by decide, by decide, mk 0, 0, 2, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, mk 0, 1, 2, by decide, by decide, by decide⟩

private def bits (a b c : Bool) : Vtx 3 := fun i => if i = 0 then a else if i = 1 then b else c

theorem geometry : Geometry left right points := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  intro y
  have all : ∀ a b c : Bool, bits a b c ∈ left ∨ bits a b c ∈ right ∨ bits a b c ∈ points :=
    by decide +kernel
  have hy : y = bits (y 0) (y 1) (y 2) := by
    funext i
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> rfl
  rw [hy]
  exact all _ _ _

/-- Specify load by row and destination to test the crossed directions. -/
def entry (q : Nat) (v : Vtx 3) (c : Fin 3) : Nat :=
  let x := flip v c
  if v = mk 1 ∧ x = mk 0 then 61 else
  if v = mk 2 ∧ x = mk 0 then q else
  if v = mk 2 ∧ x = mk 6 then 61 - q else
  if v = mk 4 ∧ x = mk 0 then 61 + q else
  if v = mk 4 ∧ x = mk 6 then 61 - q else 0

def load (q : Nat) (x : Vtx 3) : Nat :=
  if x = mk 0 then 61 + q else if x = mk 6 then 61 - q else 0

theorem balanced24 : Balanced left right points 61 pairs.length (entry 24) (load 24) := by
  constructor <;> decide +kernel

theorem exchange24 : Exchange left right points (entry 24) := by
  unfold Exchange
  decide +kernel

theorem loads24 : (sites geometry balanced24 exchange24).map Site.L = [85, 0, 37, 0] := by
  rw [sites_loads]
  decide

/-- Both tests in exchange24 are active. Read the four entries from the
actual sites, in the order r, s, u, v. The return move swaps the indices. -/
theorem active24 :
    let x := site geometry balanced24 exchange24 (mk 0) (by decide)
    let y := site geometry balanced24 exchange24 (mk 6) (by decide)
    (x.I, x.J) = ([0, 1], [2]) ∧ (y.I, y.J) = ([2], [1]) ∧
    x.T 1 2 ∧ y.T 2 1 ∧
    (x.r 1, x.s 2, x.u 1 2, x.v 1 2) = (24, 85, 37, 37) ∧
    (y.r 2, y.s 1, y.u 2 1, y.v 2 1) = (37, 37, 24, 85) := by
  dsimp only [site]
  decide +kernel

theorem balanced25 : Balanced left right points 61 pairs.length (entry 25) (load 25) := by
  constructor <;> decide +kernel

theorem fails25 : ¬ Exchange left right points (entry 25) := by
  intro h
  have bad := h (mk 0) (by decide) 1 (by decide) 2 (by decide)
    (by decide) (by decide) (by decide)
  exact (by decide : ¬ 186 ≤ 185) bad

end Control

end SnakeFirstGeometry
