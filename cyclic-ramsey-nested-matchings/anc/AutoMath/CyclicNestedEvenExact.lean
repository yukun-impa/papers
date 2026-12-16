import AutoMath.CyclicNestedEvenSharp

/-!
Bašić–Damnjanović–Stevanović–Stošić, Conjecture 4.32, for even k ≥ 4
and b ≥ 12k+1. We formalize the even case of the lower construction in
Kucheriya–Petr–Yan, Proposition 3.9, for all b ≥ 3. The sharp upper bound
is `CyclicNestedEvenSharp.upper`.
-/

namespace AutoMath.CyclicNestedEvenExact

open CyclicNestedSixCore
open CyclicNestedOdd (RedNest chain_add farK farK_rotate)

/-! The vertices start at zero. We use d = k-1 and m = k exceptional
edges, keeping m separate to test what happens if the last one is omitted. -/

abbrev exceptional (d m x y : Nat) : Prop :=
  (x < m ∧ x + d = y) ∨ (y < m ∧ y + d = x)

def colour (d m n : Nat) : Colour := fun x y =>
  decide (x ≠ y ∧ (¬ farK d n x y ∨ exceptional d m x y))

private theorem red_iff (d m n x y : Nat) :
    colour d m n x y = true ↔ x ≠ y ∧ (¬ farK d n x y ∨ exceptional d m x y) :=
  decide_eq_true_iff

private theorem blue_iff {d m n x y : Nat} (ne : x ≠ y) :
    colour d m n x y = false ↔ farK d n x y ∧ ¬ exceptional d m x y := by
  unfold colour
  rw [decide_eq_false_iff_not, and_iff_right ne, not_or, Decidable.not_not]

theorem graph (d m n : Nat) : Graph n (colour d m n) := by
  constructor
  · intro x _
    simp [colour]
  · intro x y _ _
    apply Bool.eq_iff_iff.mpr
    rw [red_iff, red_iff]
    unfold farK exceptional
    omega

/-! ### Red matchings -/

/-- Both rank gaps are lower bounds for the corresponding arc lengths.
The complementary arc includes the step from the last point to the first. -/
private theorem farOfRanks {s n r d : Nat} {f : Fin s → Nat} (cyc : Cyclic n f r)
    (i j : Fin s) (forward : i.val + d ≤ j.val) (back : j.val + d ≤ i.val + s) :
    farK d n (f i) (f j) := by
  let p (a : Nat) := if ha : a < s then (f ⟨a, ha⟩ + r) % n else 0
  have atRank (a : Fin s) : p a.val = (f a + r) % n := by simp [p]
  have inc (a : Nat) (ha : a + 1 < s) : p a < p (a+1) := by
    simp only [p, dite_eq_left ha, dite_eq_left (show a < s by omega)]
    exact cyc.2 ⟨a, by omega⟩ ⟨a+1, ha⟩ (show a < a+1 by omega)
  have gap := chain_add inc i.val (j.val-i.val) (by omega)
  rw [show i.val + (j.val-i.val) = j.val by omega] at gap
  have first := chain_add inc 0 i.val (by omega)
  rw [Nat.zero_add] at first
  have last := chain_add inc j.val (s-1-j.val) (by omega)
  have endBound : p (j.val + (s-1-j.val)) < n := by
    have hn := cyc.1 i
    simp only [p, dite_eq_left (show j.val + (s-1-j.val) < s by omega)]
    exact Nat.mod_lt _ (by omega)
  apply (farK_rotate (cyc.1 i) (cyc.1 j) r).mp
  rw [← atRank i, ← atRank j]
  left
  omega

/-- Two exceptions either share an endpoint or have alternating endpoints.
In particular no rotation can order them as the nested pairs (a,e), (b,c). -/
private theorem exceptionsClash {a b c e d n r : Nat}
    (ha : a < n) (hb : b < n) (hc : c < n) (he : e < n)
    (outer : exceptional d (d+1) a e) (inner : exceptional d (d+1) b c)
    (ab : (a+r) % n < (b+r) % n) (bc : (b+r) % n < (c+r) % n)
    (ce : (c+r) % n < (e+r) % n) : False := by
  have wa := wrap ha r
  have wb := wrap hb r
  have wc := wrap hc r
  have we := wrap he r
  have last := Nat.mod_lt (e+r) (show 0 < n by omega)
  unfold exceptional at outer inner
  omega

private theorem noRed (k n : Nat) (hk : 4 ≤ k) (even : k % 2 = 0) :
    ¬ RedNest k n (colour (k-1) k n) := by
  rintro ⟨f, r, cyc, red⟩
  -- For k = 2h the two central left ranks are h-1 and h.
  have forced (a : Fin (2*k)) (lo : k/2-1 ≤ a.val) (hi : a.val ≤ k/2) :
      exceptional (k-1) (k-1+1) (f a) (f a.rev) := by
    have rev := Fin.val_rev a
    have far := farOfRanks (d := k-1) cyc a a.rev (by omega) (by omega)
    rw [show k-1+1 = k by omega]
    exact ((red_iff _ _ _ _ _).mp (red a)).2.resolve_left (fun h => h far)
  let i : Fin (2*k) := ⟨k/2-1, by omega⟩
  let j : Fin (2*k) := ⟨k/2, by omega⟩
  have iv : i.val = k/2-1 := rfl
  have jv : j.val = k/2 := rfl
  have ir := Fin.val_rev i
  have jr := Fin.val_rev j
  have ij : i < j := by omega
  have mid : j < j.rev := by omega
  have ji : j.rev < i.rev := by omega
  exact exceptionsClash (cyc.1 i) (cyc.1 j) (cyc.1 j.rev) (cyc.1 i.rev)
    (forced i (by omega) (by omega)) (forced j (by omega) (by omega))
    (cyc.2 _ _ ij) (cyc.2 _ _ mid) (cyc.2 _ _ ji)

/-! ### Blue paths -/

/-- Progress over any subpath, including a suffix starting at a given rank. -/
private theorem advance {d b : Nat} (p : Fin b → Nat)
    (step : ∀ i : Fin b, ∀ hi : i.val + 1 < b, p i + d ≤ p ⟨i.val+1, hi⟩)
    (i : Fin b) (t : Nat) (ht : i.val + t < b) :
    p i + d * t ≤ p ⟨i.val+t, ht⟩ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_right (ih (by omega)) d)
      (step ⟨i.val+t, by omega⟩ ht)

/-- The span is exhausted. The prefix and suffix at i leave no slack. -/
private theorem tight {d b : Nat} (p : Fin b → Nat)
    (bound : ∀ i, p i < d*(b-1)+1)
    (step : ∀ i : Fin b, ∀ hi : i.val + 1 < b, p i + d ≤ p ⟨i.val+1, hi⟩)
    (i : Fin b) : p i = d*i.val := by
  have pos : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have lo : p ⟨0, pos⟩ + d*i.val ≤ p i := by
    simpa using advance p step ⟨0, pos⟩ i.val (by simp)
  have hi := Nat.lt_of_le_of_lt (advance p step i (b-1-i.val) (by omega)) (bound _)
  have total : d*i.val + d*(b-1-i.val) = d*(b-1) := by
    rw [← Nat.mul_add, show i.val + (b-1-i.val) = b-1 by omega]
  omega

/-- Transfer a clockwise step of length d back through the cut. -/
private theorem unrotate {x y n r d : Nat} (hx : x < n) (hy : y < n)
    (eq : (x+r) % n + d = (y+r) % n) :
    x+d = y ∨ x+d = y+n := by
  have wx := wrap hx r
  have wy := wrap hy r
  omega

private theorem room (d b : Nat) (hb : 3 ≤ b) : d+d < d*(b-1)+1 := by
  rw [← Nat.mul_two]
  exact Nat.lt_succ_of_le (Nat.mul_le_mul_left d (by omega))

private theorem noBlue (d b n : Nat) (hb : 3 ≤ b) (hn : n = d*(b-1)+1) :
    ¬ Blue n b (colour d (d+1) n) := by
  rintro ⟨g, r, cyc, blue⟩
  let p (i : Fin b) := (g i + r) % n
  have bound (i) : p i < d*(b-1)+1 := hn ▸ Nat.mod_lt _ (show 0 < n by omega)
  have allowed (i : Fin b) (hi : i.val + 1 < b) :
      farK d n (g i) (g ⟨i.val+1, hi⟩) ∧ ¬ exceptional d (d+1) (g i) (g ⟨i.val+1, hi⟩) := by
    have ij : i < (⟨i.val+1, hi⟩ : Fin b) := Nat.lt_succ_self _
    exact (blue_iff (distinct cyc _ _ (by omega))).mp (blue i hi)
  have step (i : Fin b) (hi : i.val + 1 < b) : p i + d ≤ p ⟨i.val+1, hi⟩ := by
    let j : Fin b := ⟨i.val+1, hi⟩
    have rot : farK d n (p i) (p j) :=
      (farK_rotate (cyc.1 i) (cyc.1 j) r).mpr (allowed i hi).1
    have inc : p i < p j := cyc.2 i j (Nat.lt_succ_self _)
    change p i + d ≤ p j
    unfold farK at rot
    omega
  have fixed := tight p bound step
  have big : d+d < n := by rw [hn]; exact room d b hb
  have jumps (i : Fin b) (hi : i.val + 1 < b) :
      d < g i ∧ (g i + d = g ⟨i.val+1, hi⟩ ∨ g i + d = g ⟨i.val+1, hi⟩ + n) := by
    let j : Fin b := ⟨i.val+1, hi⟩
    have eq : p i + d = p j := by rw [fixed, fixed]; exact (Nat.mul_succ d i.val).symm
    have jump := unrotate (cyc.1 i) (cyc.1 j) eq
    refine ⟨?_, jump⟩
    -- A start in [0,d] would give one of the exceptional edges without a wrap.
    have ordinary : ¬ exceptional d (d+1) (g i) (g j) := (allowed i hi).2
    unfold exceptional at ordinary
    omega
  -- A wrap between two starts would land below d. Thus all b-1 starts
  -- advance in the original linear order, where they cannot fit.
  have early (i : Nat) (hi : i+1 < b) : d + d*i < g ⟨i, by omega⟩ := by
    induction i with
    | zero => simpa using (jumps ⟨0, by omega⟩ hi).1
    | succ i ih =>
      have prev := ih (by omega)
      have jump := (jumps ⟨i, by omega⟩ (by simp; omega)).2
      dsimp only at jump
      have start := (jumps ⟨i+1, by omega⟩ hi).1
      have lt := cyc.1 ⟨i, by omega⟩
      rw [Nat.mul_succ]
      omega
  have last := early (b-2) (by omega)
  have stop := cyc.1 ⟨b-2, by omega⟩
  rw [show b-1 = b-2+1 by omega, Nat.mul_succ] at hn
  omega

/-- Indexing control. With only d exceptions the clockwise list
d, 2d, …, (b-1)d, d-1 is blue. Its first step uses the omitted pair. -/
theorem omittedLast (d b : Nat) (hd : 0 < d) (hb : 3 ≤ b) :
    Blue (d*(b-1)+1) b (colour d d (d*(b-1)+1)) := by
  let n := d*(b-1)+1
  have big : d+d < n := room d b hb
  have inside (i : Fin b) : d*i.val < n :=
    Nat.lt_succ_of_le (Nat.mul_le_mul_left d (by omega))
  let g (i : Fin b) := d*(i.val+1) % n
  have pos (i) : (g i + (n-d)) % n = d*i.val := by
    unfold g
    rw [Nat.mul_succ, Nat.mod_add_mod, Nat.add_assoc, Nat.add_sub_of_le (show d ≤ n by omega),
      Nat.add_mod_right, Nat.mod_eq_of_lt (inside i)]
  have cyc : Cyclic n g (n-d) := by
    refine ⟨fun _ => Nat.mod_lt _ (by omega), ?_⟩
    intro i j ij
    dsimp only
    rw [pos i, pos j]
    exact Nat.mul_lt_mul_of_pos_left ij hd
  refine ⟨g, n-d, cyc, ?_⟩
  intro i hi
  let j : Fin b := ⟨i.val+1, hi⟩
  have ij : i < j := Nat.lt_succ_self _
  have start : d ≤ g i := by
    have fits : d*(i.val+1) < n := inside j
    unfold g
    rw [Nat.mod_eq_of_lt fits, Nat.mul_succ]
    omega
  have eq : (g i + (n-d)) % n + d = (g j + (n-d)) % n := by
    rw [pos, pos]
    exact (Nat.mul_succ d i.val).symm
  have jump := unrotate (cyc.1 i) (cyc.1 j) eq
  change colour d d n (g i) (g j) = false
  rw [blue_iff (distinct cyc i j (by omega))]
  unfold farK exceptional
  omega

/-! ### Both sides of the threshold -/

/-- Kucheriya–Petr–Yan (Prop. 3.9) for even k ≥ 4 and b ≥ 3. -/
theorem lower (k b : Nat) (hk : 4 ≤ k) (even : k % 2 = 0) (hb : 3 ≤ b) :
    ∃ R, Graph ((k-1)*(b-1)+1) R ∧ ¬ RedNest k ((k-1)*(b-1)+1) R ∧
      ¬ Blue ((k-1)*(b-1)+1) b R := by
  refine ⟨colour (k-1) k _, graph _ _ _, noRed k _ hk even, ?_⟩
  have h := noBlue (k-1) b _ hb rfl
  rwa [show k-1+1 = k by omega] at h

/-- Conjecture 4.32 for even k ≥ 4 and b ≥ 12k+1, expressed by forcing
at (k-1)(b-1)+2 and a loopless avoiding colouring one vertex below. -/
theorem solution (k b : Nat) (hk : 4 ≤ k) (even : k % 2 = 0) (hb : 12*k+1 ≤ b) :
    (∀ R, SymmetricOn ((k-1)*(b-1)+2) R →
      RedNest k ((k-1)*(b-1)+2) R ∨ Blue ((k-1)*(b-1)+2) b R) ∧
    (∃ R, Graph ((k-1)*(b-1)+1) R ∧ ¬ RedNest k ((k-1)*(b-1)+1) R ∧
      ¬ Blue ((k-1)*(b-1)+1) b R) :=
  ⟨CyclicNestedEvenSharp.upper k b hk even hb, lower k b hk even (by omega)⟩

end AutoMath.CyclicNestedEvenExact
