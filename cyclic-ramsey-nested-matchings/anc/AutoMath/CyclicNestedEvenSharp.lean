import AutoMath.CyclicNestedSixCore
import AutoMath.CyclicNestedOdd

/-!
The upper implication of Bašić et al., Conjecture 4.32, for even k ≥ 4
and b ≥ 12k + 1 (arXiv:2604.16188, p. 15).

After each deletion the path labels force a short interval containing
k/2 nested red edges (`afterDeletion`). Different cuts may give unrelated
labels. The actual red edges suffice to show that all such short arcs
contain a common vertex (`redCommon`), contradicting its deletion.

We use natural numbers for lifted positions on the circle. All intervals
are half-open, so [x,y) has y-x vertices.
-/

namespace AutoMath.CyclicNestedEvenSharp

open CyclicNestedSixCore
open CyclicNestedOdd (RedNest Nest chain tot tot_add tot_one tot_le tot_zero tot_split
  tot_const_le fubini cnt weak_inv)

/-- A bounded nonempty set of naturals has a greatest element. -/
private theorem greatest (P : Nat → Prop) (n : Nat) (ex : ∃ i, i ≤ n ∧ P i) :
    ∃ i, i ≤ n ∧ P i ∧ ∀ j, j ≤ n → P j → j ≤ i := by
  induction n with
  | zero =>
    obtain ⟨i, hi, hp⟩ := ex
    exact ⟨i, hi, hp, by intros; omega⟩
  | succ n ih =>
    by_cases top : P (n+1)
    · exact ⟨n+1, Nat.le_refl _, top, fun _ h _ => h⟩
    have below (i) (hi : i ≤ n+1) (hp : P i) : i ≤ n := by
      have ne : i ≠ n+1 := fun e => top (e ▸ hp)
      omega
    obtain ⟨i, hi, hp⟩ := ex
    obtain ⟨j, hj, hq, hmax⟩ := ih ⟨i, below i hi hp, hp⟩
    exact ⟨j, by omega, hq, fun u hu pu => hmax u (below u hu pu) pu⟩

/-- The rotation sending s to 0 identifies the whole lifted interval
[s,s+N) with its offsets. In particular it preserves strict order there. -/
private theorem unroll {s x N : Nat} (hs : s ≤ x) (hx : x < s+N) :
    (x % N + (N - s % N)) % N = x - s := by
  have h := Nat.mod_lt s (show 0 < N by omega)
  have e : x = (x - s) + s := by omega
  have z : (s + (N - s % N)) % N = 0 := by
    rw [← Nat.mod_add_mod s, Nat.add_sub_of_le (Nat.le_of_lt h), Nat.mod_self]
  conv => lhs; rw [Nat.mod_add_mod, e, Nat.add_assoc, ← Nat.add_mod_mod (x-s), z, Nat.add_zero]
  exact Nat.mod_eq_of_lt (by omega)

/-- Start a new copy of a lifted point in [base,base+N). -/
private theorem representative {N : Nat} (hN : 0 < N) (base s : Nat) :
    ∃ u, u < N ∧ (base + u) % N = s % N := by
  let u := (s + (N - base % N)) % N
  refine ⟨u, Nat.mod_lt _ hN, ?_⟩
  have h := Nat.mod_lt base hN
  unfold u
  rw [Nat.add_mod_mod, ← Nat.mod_add_mod base, Nat.add_left_comm,
    Nat.add_sub_of_le (Nat.le_of_lt h), Nat.add_mod_right]

/-- A family of short arcs, invariant under lifting, with no two disjoint
members has a common vertex. Separation includes adjacent half-open arcs.
If they share even one vertex, the corresponding separation inequality fails. -/
private theorem commonPoint {N D : Nat} (big : 3*D < N)
    (arc : Nat → Nat → Prop)
    (shift : ∀ s t d, arc s d → s % N = t % N → arc t d)
    (meet : ∀ s t d e, arc s d → arc t e → s+d ≤ t → t+e ≤ s+N → False)
    (one : ∃ s d, d ≤ D ∧ arc s d) :
    ∃ p, p < N ∧ ∀ s d, d ≤ D → arc s d →
      ∃ i, i < d ∧ (s+i) % N = p := by
  obtain ⟨s₀, d₀, hd₀, a₀⟩ := one
  let base := s₀ + N - D
  have hN : 0 < N := by omega
  have a : arc (base+D) d₀ := by
    apply shift s₀ _ _ a₀
    rw [show base+D = s₀+N by unfold base; omega, Nat.add_mod_right]
  -- The fixed arc starts at D. Any wrapping arc would miss it.
  have nowrap (u d : Nat) (hu : u < N) (hd : d ≤ D) (ha : arc (base+u) d) :
      u+d ≤ N := by
    by_cases hw : u+d ≤ N
    · exact hw
    exact False.elim (meet _ _ _ _ a ha (by omega) (by omega))
  let starts (u : Nat) := ∃ d, d ≤ D ∧ arc (base+u) d
  obtain ⟨t, ht, ⟨e, he, lastArc⟩, largest⟩ :=
    greatest starts (N-1) ⟨D, by omega, d₀, hd₀, a⟩
  have endt := nowrap t e (by omega) he lastArc
  refine ⟨(base+t) % N, Nat.mod_lt _ hN, ?_⟩
  intro s d hd ha
  obtain ⟨u, hu, eq⟩ := representative hN base s
  have au := shift _ _ _ ha eq.symm
  have le := largest u (by omega) ⟨d, hd, au⟩
  have lt : t < u+d := Nat.lt_of_not_ge fun h => meet _ _ _ _ au lastArc (by omega) (by omega)
  refine ⟨t-u, by omega, ?_⟩
  rw [← Nat.mod_add_mod s, ← eq, Nat.mod_add_mod,
    show base+u+(t-u) = base+t by omega]

private def redAt (N : Nat) (R : Colour) (s i j : Nat) : Prop :=
  R ((s+i) % N) ((s+j) % N) = true

/-- Positions of a linear nest, with the relation required left to right. -/
private def LinearRed (N : Nat) (R : Colour) (s h l r : Nat) : Prop :=
  ∃ f : Nat → Nat, (∀ i, i < 2*h → l ≤ f i ∧ f i < r) ∧
    (∀ i j, i < j → j < 2*h → f i < f j) ∧
    ∀ i, i < h → redAt N R s (f i) (f (2*h-(i+1)))

variable {N h k l r s t : Nat} {R : Colour}

private theorem redSymm (hN : 0 < N) (sym : SymmetricOn N R) {i j : Nat}
    (edge : redAt N R s i j) : redAt N R s j i := by
  unfold redAt at *
  rw [sym _ _ (Nat.mod_lt _ hN) (Nat.mod_lt _ hN)]
  exact edge

/-- Translate an interval between cuts representing the same starting point. -/
private theorem translate {u : Nat} (eq : (s+l) % N = (t+u) % N)
    (a : LinearRed N R s h l r) :
    LinearRed N R t h u (u+(r-l)) := by
  obtain ⟨f, b, inc, edges⟩ := a
  let g (i : Nat) := u + (f i - l)
  have coord (i) (hi : i < 2*h) : (t + g i) % N = (s + f i) % N := by
    have := b _ hi
    unfold g
    rw [← Nat.add_assoc, ← Nat.mod_add_mod (t+u), ← eq, Nat.mod_add_mod,
      show s+l+(f i-l) = s+f i by omega]
  refine ⟨g, ?_, ?_, ?_⟩
  · intro i hi
    have := b _ hi
    unfold g
    omega
  · intro i j hij hj
    have := inc _ _ hij hj
    have := b i (by omega)
    unfold g
    omega
  · intro i hi
    unfold redAt
    rw [coord _ (by omega), coord _ (by omega)]
    exact edges i hi

private theorem fromLinear {a : Nat} (hN : 0 < N) (sym : SymmetricOn N R)
    (nest : LinearRed N R s k a (a+N)) : RedNest k N R := by
  obtain ⟨f, b, inc, edges⟩ := nest
  let g (i : Fin (2*k)) := (s+f i.val) % N
  have rot (i : Fin (2*k)) : (g i + (N - (s+a) % N)) % N = (s+f i.val) - (s+a) := by
    have := b _ i.isLt
    exact unroll (by omega) (by omega)
  refine ⟨g, N - (s+a) % N, ⟨fun _ => Nat.mod_lt _ hN, ?_⟩, ?_⟩
  · intro i j hij
    dsimp only
    rw [rot, rot]
    have := b _ i.isLt
    have := inc _ _ hij j.isLt
    omega
  · intro i
    change redAt N R s (f i.val) (f i.rev.val)
    rw [Fin.val_rev]
    by_cases hi : i.val < k
    · exact edges _ hi
    apply redSymm hN sym
    have he := edges (2*k-(i.val+1)) (by omega)
    rwa [show 2*k-(2*k-(i.val+1)+1) = i.val by omega] at he

/-- Fact 0. Start at the second half of f, traverse g, then the first half
of f lifted by one turn. Only the f-edges have their directions reversed. -/
private theorem combineRed {a b c z : Nat} (hN : 0 < N) (hp : 0 < h)
    (sym : SymmetricOn N R) (ab : b ≤ c) (cz : z ≤ a+N)
    (first : LinearRed N R s h a b) (second : LinearRed N R s h c z) :
    RedNest (2*h) N R := by
  obtain ⟨f, bf, mf, ef⟩ := first
  obtain ⟨g, bg, mg, eg⟩ := second
  have mid := bf h (by omega)
  have other := bg h (by omega)
  let q (i : Nat) :=
    if i < h then f (i+h) else if i < 3*h then g (i-h) else f (i-3*h)+N
  apply fromLinear (s := s) (a := f h) hN sym
  refine ⟨q, ?_, ?_, ?_⟩
  · intro i hi
    unfold q
    split
    · have := bf (i+h) (by omega)
      by_cases zero : i = 0
      · subst i; rw [Nat.zero_add]; omega
      have lt := mf h (i+h) (by omega) (by omega)
      omega
    split
    · have := bg (i-h) (by omega)
      omega
    · have := bf (i-3*h) (by omega)
      have := mf (i-3*h) h (by omega) (by omega)
      omega
  · intro i j hij hj
    unfold q
    split
    · have := bf (i+h) (by omega)
      split
      · exact mf _ _ (by omega) (by omega)
      split
      · have := bg (j-h) (by omega)
        omega
      · have := bf (j-3*h) (by omega)
        omega
    split
    · have := bg (i-h) (by omega)
      split
      · omega
      split
      · exact mg _ _ (by omega) (by omega)
      · have := bf (j-3*h) (by omega)
        omega
    · split
      · omega
      split
      · omega
      exact Nat.add_lt_add_right (mf _ _ (by omega) (by omega)) _
  · intro i hi
    by_cases small : i < h
    · have edge := redSymm hN sym (ef (h-(i+1)) (by omega))
      rw [show 2*h-(h-(i+1)+1) = i+h by omega] at edge
      unfold q redAt
      rw [ite_eq_left small, ite_eq_right (by omega), ite_eq_right (by omega),
        show 2*(2*h)-(i+1)-3*h = h-(i+1) by omega, ← Nat.add_assoc, Nat.add_mod_right]
      exact edge
    · unfold q
      rw [ite_eq_right small, ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        show 2*(2*h)-(i+1)-h = 2*h-(i-h+1) by omega]
      exact eg _ (by omega)

/-- Two red half-nests, possibly found in different orders, still obey
Fact 0 after we move the second into the coordinates of the first. -/
private theorem redCommon {D : Nat} (big : 3*D < N) (hp : 0 < h)
    (sym : SymmetricOn N R) (noRed : ¬ RedNest (2*h) N R)
    (one : ∃ s d, d ≤ D ∧ LinearRed N R s h 0 d) :
    ∃ p, p < N ∧ ∀ s d, d ≤ D → LinearRed N R s h 0 d →
      ∃ i, i < d ∧ (s+i) % N = p := by
  apply commonPoint big (fun s d => LinearRed N R s h 0 d) _ _ one
  · intro a b d ha eq
    simpa using translate (l := 0) (u := 0) (t := b) (by simpa using eq) ha
  · intro a b d e ha hb sep last
    have second := translate (t := a) (u := b-a)
      (show (b+0)%N = (a+(b-a))%N by rw [show a+(b-a) = b+0 by omega]) hb
    exact noRed (combineRed (by omega) hp sym (by omega) (by omega) ha second)

/-- Cut at the successor of p and delete p. Only the first N-1
positions may be used. -/
private def cut (N : Nat) (R : Colour) (p i j : Nat) :=
  R ((p+1+i) % N) ((p+1+j) % N)

private theorem labelBound {L p v : Nat} (hv : v < N-1)
    (noBlue : ¬ Blue N (L+1) R) :
    0 < label (cut N R p) v ∧ label (cut N R p) v ≤ L := by
  refine ⟨(label_spec _ _).1, Nat.le_of_not_lt ?_⟩
  intro large
  obtain ⟨g, inc, steps, last⟩ := extract (cut N R p) L v large
  let f (i : Fin (L+1)) := (p+1+g i) % N
  have rot (i : Fin (L+1)) : (f i + (N - (p+1) % N)) % N = g i := by
    have := to_last inc i
    unfold f
    rw [unroll (by omega) (by omega)]
    omega
  apply noBlue
  refine ⟨f, N - (p+1) % N, ⟨fun _ => Nat.mod_lt _ (by omega), ?_⟩, steps⟩
  intro i j hij
  dsimp only
  rw [rot, rot]
  exact inc i j hij

private theorem avoidsDeleted {p x y : Nat} (hp : p < N) (hy : y ≤ N-1) :
    ∀ i, i < y-x → (p+1+x+i) % N ≠ p := by
  intro i hi he
  have eq := unroll (s := p) (x := p+1+x+i) (N := N) (by omega) (by omega)
  have start := unroll (s := p) (x := p) (N := N) (by omega) (by omega)
  rw [he] at eq
  rw [Nat.mod_eq_of_lt hp] at eq start
  omega

/-! ### Counting positions without losing their order -/

private def tally (l r : Nat) (P : Nat → Prop) [DecidablePred P] :=
  tot (fun i => if P i then 1 else 0) l r

private theorem tallySub {u v : Nat} (lu : l ≤ u) (uv : u ≤ v) (vr : v ≤ r)
    (P : Nat → Prop) [DecidablePred P] : tally u v P ≤ tally l r P := by
  unfold tally
  rw [tot_split _ lu (by omega : u ≤ r), tot_split _ uv vr]
  omega

private theorem tallyNone {P : Nat → Prop} [DecidablePred P]
    (no : ∀ i, l ≤ i → i < r → ¬ P i) : tally l r P = 0 :=
  tot_zero fun i a b => ite_eq_right (no i a b)

/-- Count a band of labels (a,c], charging the two tails separately. -/
private theorem region (w : Nat → Nat) {a c m : Nat}
    (cap : ∀ t, a < t → t ≤ c → tally l r (fun i => w i = t) ≤ m) :
    r-l ≤ m*(c-a) + tally l r (fun i => w i ≤ a) + tally l r (fun i => c < w i) := by
  have band := tot_const_le (f := fun v => cnt w v l r) (lo := a+1) (hi := c+1)
    (c := m) (fun v hv hv' => cap v (by omega) (by omega))
  rw [fubini, show c+1-(a+1) = c-a by omega] at band
  let inside (i : Nat) := if a+1 ≤ w i ∧ w i < c+1 then 1 else 0
  let low (i : Nat) := if w i ≤ a then 1 else 0
  let high (i : Nat) := if c < w i then 1 else 0
  have cover : tot (fun _ => 1) l r ≤ tot (fun i => inside i + low i + high i) l r := by
    apply tot_le
    intro i _ _
    unfold inside low high
    split <;> split <;> split <;> omega
  rw [tot_one, tot_add, tot_add] at cover
  exact Nat.le_trans cover (Nat.add_le_add_right (Nat.add_le_add_right band _) _)

variable {w : Nat → Nat} {x y n L : Nat}

private theorem firstNest (hp : 0 < h) (len : (2*h-1)*L < n)
    (labels : ∀ i, i < n → 0 < w i ∧ w i ≤ L) : Nest w 0 n h := by
  apply Classical.byContradiction
  intro no
  have cap (v) (_ : 0 < v) (_ : v ≤ L) : tally 0 n (fun i => w i = v) ≤ 2*h-1 := by
    have small : ¬ 2*h ≤ tally 0 n (fun i => w i = v) := fun h => no (Nest.equal h)
    omega
  have sum := region w cap
  rw [tallyNone (fun i _ hi => Nat.not_le_of_lt (labels i hi).1),
      tallyNone (fun i _ hi => Nat.not_lt_of_le (labels i hi).2),
      Nat.sub_zero, Nat.sub_zero] at sum
  omega

/-- Adjoin one endpoint to 2h-1 equal interior labels. The resulting
nest omits the opposite endpoint. -/
private theorem interior (hp : 0 < h) (xy : x < y) (outer : w y ≤ w x)
    (noL : ¬ Nest w (x+1) (y+1) h) (noR : ¬ Nest w x y h)
    (v : Nat) : tally (x+1) y (fun i => w i = v) ≤ 2*h-2 := by
  by_cases many : 2*h-1 ≤ tally (x+1) y (fun i => w i = v)
  · exfalso
    obtain ⟨f, b, inc⟩ := CyclicNestedOdd.extract (fun i => w i = v) _ _ _ many
    by_cases small : v ≤ w x
    · apply noR
      refine ⟨fun i => if i = 0 then x else f (i-1), ?_, ?_, ?_⟩ <;> dsimp only
      · intro i hi
        split
        · omega
        have := b (i-1) (by omega)
        omega
      · intro i hi
        rw [ite_eq_right (show i+1 ≠ 0 by omega), Nat.add_sub_cancel]
        split
        · exact (b i (by omega)).1
        exact chain inc _ _ (by omega) (by omega)
      · intro i hi
        rw [ite_eq_right (show 2*h-1-i ≠ 0 by omega),
          (b (2*h-1-i-1) (by omega)).2.2]
        split
        · exact small
        rw [(b (i-1) (by omega)).2.2]
        exact Nat.le_refl _
    · apply noL
      refine ⟨fun i => if i < 2*h-1 then f i else y, ?_, ?_, ?_⟩ <;> dsimp only
      · intro i hi
        split
        · have := b i (by omega)
          omega
        omega
      · intro i hi
        rw [ite_eq_left (show i < 2*h-1 by omega)]
        split
        · exact inc _ (by omega)
        exact (b i (by omega)).2.1
      · intro i hi
        rw [ite_eq_left (show i < 2*h-1 by omega), (b i (by omega)).2.2]
        split
        · rw [(b (2*h-1-i) (by omega)).2.2]
          exact Nat.le_refl _
        omega
  omega

/-! ### Thresholds at the two boundaries -/

/-- k high labels to the left and k low labels to the right give a k-nest,
regardless of the order on either side. -/
private theorem across {a : Nat} (hi : k ≤ tally 0 x (fun i => a ≤ w i))
    (lo : k ≤ tally x n (fun i => w i ≤ a)) : Nest w 0 n k := by
  obtain ⟨f, bf, mf⟩ := CyclicNestedOdd.extract (fun i => a ≤ w i) _ _ _ hi
  obtain ⟨g, bg, mg⟩ := CyclicNestedOdd.extract (fun i => w i ≤ a) _ _ _ lo
  refine ⟨fun i => if i < k then f i else g (i-k), ?_, ?_, ?_⟩ <;> dsimp only
  · intro i hi
    split
    · have := bf i (by omega)
      have := bg i (by omega)
      omega
    · have := bg (i-k) (by omega)
      omega
  · intro i hi
    by_cases lt : i+1 < k
    · rw [ite_eq_left (show i < k by omega), ite_eq_left lt]
      exact mf i lt
    rw [ite_eq_right lt]
    split
    · have := bf i (by omega)
      have := bg (i+1-k) (by omega)
      omega
    exact chain mg _ _ (by omega) (by omega)
  · intro i hi
    rw [ite_eq_left hi, ite_eq_right (show ¬ 2*k-1-i < k by omega)]
    exact Nat.le_trans (bg _ (by omega)).2.2 (bf i hi).2.2

/-- The k-th largest label with multiplicity, or zero for a short prefix.
The maximality certificate makes the two thresholds comparable. -/
private theorem threshold (hk : 0 < k) (xn : x ≤ n)
    (labels : ∀ i, i < n → 0 < w i ∧ w i ≤ L)
    (none : ¬ Nest w 0 n k) :
    ∃ a, a ≤ L ∧ (a = 0 ∨ k ≤ tally 0 x (fun i => a ≤ w i)) ∧
      (∀ t, t ≤ L → k ≤ tally 0 x (fun i => t ≤ w i) → t ≤ a) ∧
      tally 0 x (fun i => a < w i) ≤ k-1 ∧ tally x n (fun i => w i ≤ a) ≤ k-1 := by
  obtain ⟨a, ha, good, largest⟩ :=
    greatest (fun a => a = 0 ∨ k ≤ tally 0 x (fun i => a ≤ w i)) L
      ⟨0, Nat.zero_le _, Or.inl rfl⟩
  refine ⟨a, ha, good, fun t ht h => largest t ht (.inr h), ?_, ?_⟩
  · by_cases top : a = L
    · rw [tallyNone]
      · omega
      intro i _ ix
      have := labels i (by omega)
      omega
    by_cases many : k ≤ tally 0 x (fun i => a < w i)
    · have := largest (a+1) (by omega) (.inr many)
      omega
    omega
  · rcases good with zero|many
    · rw [tallyNone]
      · omega
      intro i _ hin
      have := labels i hin
      omega
    have small : ¬ k ≤ tally x n (fun i => w i ≤ a) := fun h => none (across many h)
    omega

/-- The interior uses one less unit per label. More than 4(k-1)+1
labels between the thresholds would make the whole word too short. -/
private theorem sizeArithmetic {a c : Nat} (hk : 2 ≤ k) (ac : a ≤ c) (cl : c ≤ L)
    (xy : x < y) (yn : y < n) (len : (k-1)*L < n)
    (left : x ≤ (k-1)*a + (k-1))
    (middle : y-(x+1) ≤ (k-2)*(c-a) + 2*(k-1))
    (right : n-(y+1) ≤ (k-1)*(L-c) + (k-1)) :
    y+1-x ≤ 4*k*(k-1) := by
  have budget : (k-1)*L = (k-1)*a + (k-2)*(c-a) + (c-a) + (k-1)*(L-c) := by
    calc
      _ = (k-1)*(a+(c-a)+(L-c)) := by rw [Nat.add_sub_of_le ac, Nat.add_sub_of_le cl]
      _ = (k-1)*a + (k-1)*(c-a) + (k-1)*(L-c) := by rw [Nat.mul_add, Nat.mul_add]
      _ = _ := by
        have split : (k-1)*(c-a) = (k-2)*(c-a) + (c-a) := by
          rw [← Nat.succ_mul, show (k-2).succ = k-1 by omega]
        rw [split]
        omega
  have width : c-a ≤ 4*(k-1)+1 := by omega
  have prod := Nat.mul_le_mul_left (k-2) width
  rw [Nat.mul_add, Nat.mul_left_comm (k-2) 4, Nat.mul_one] at prod
  have net : k*(k-1) = (k-2)*(k-1) + 2*(k-1) := by
    rw [← Nat.add_mul, show k-2+2 = k by omega]
  rw [Nat.mul_assoc, net]
  omega

/-- For the prefix, open interior and suffix keep labels in (0,a],
(a,c] and (c,L] respectively. The two omitted endpoints cost at most
two positions regardless of their labels. -/
private theorem short (hk : 2 ≤ k) (xy : x < y) (yn : y < n)
    (len : (k-1)*L < n) (labels : ∀ i, i < n → 0 < w i ∧ w i ≤ L)
    (none : ¬ Nest w 0 n k)
    (left : ∀ v, tally 0 x (fun i => w i = v) ≤ k-1)
    (mid : ∀ v, tally (x+1) y (fun i => w i = v) ≤ k-2)
    (right : ∀ v, tally (y+1) n (fun i => w i = v) ≤ k-1) :
    y+1-x ≤ 4*k*(k-1) := by
  obtain ⟨a, ha, high, _, aboveA, belowA⟩ :=
    threshold (x := x) (by omega) (by omega) labels none
  obtain ⟨c, hc, _, largest, aboveC, belowC⟩ :=
    threshold (x := y+1) (by omega) (by omega) labels none
  have ac : a ≤ c := by
    rcases high with zero|many
    · omega
    exact largest a ha (Nat.le_trans many
      (tallySub (Nat.le_refl 0) (Nat.zero_le x) (by omega) _))
  apply sizeArithmetic hk ac hc xy yn len
  · have b := region w (a := 0) (c := a) (fun t _ _ => left t)
    rw [Nat.sub_zero, Nat.sub_zero, tallyNone (fun i _ hi =>
      Nat.not_le_of_lt (labels i (by omega)).1)] at b
    omega
  · have b := region w (a := a) (c := c) (fun t _ _ => mid t)
    have := tallySub (by omega : x ≤ x+1) xy (by omega : y ≤ n) (fun i => w i ≤ a)
    have := tallySub (Nat.zero_le (x+1)) xy (by omega : y ≤ y+1) (fun i => c < w i)
    omega
  · have b := region w (a := c) (c := L) (fun t _ _ => right t)
    rw [tallyNone (P := fun i => L < w i) (fun i _ hi =>
      Nat.not_lt_of_le (labels i hi).2)] at b
    omega

/-! ### From each deleted vertex to a short red arc -/

private theorem actual {p : Nat} (nest : Nest (label (cut N R p)) l r h) :
    LinearRed N R (p+1) h l r := by
  obtain ⟨f, b, inc, edges⟩ := nest
  refine ⟨f, b, chain inc, ?_⟩
  intro i hi
  rw [show 2*h-(i+1) = 2*h-1-i by omega]
  exact weak_inv (R := cut N R p) _ _ (chain inc _ _ (by omega) (by omega)) (edges i hi)

/-- Compose the rotation witnessing a nest in the cut graph with the inverse
of the change of coordinates. -/
private theorem liftRed {p : Nat} (hn : 0 < N) (nest : RedNest k N (cut N R p)) :
    RedNest k N R := by
  obtain ⟨f, r, ⟨b, inc⟩, edges⟩ := nest
  let g (i : Fin (2*k)) := (p+1+f i) % N
  let u := N - (p+1) % N
  have eq (i) : (g i + (u+r)) % N = (f i + r) % N := by
    have := b i
    unfold g u
    rw [← Nat.add_assoc, ← Nat.mod_add_mod, unroll (by omega) (by omega),
      Nat.add_sub_cancel_left]
  refine ⟨g, u+r, ⟨fun _ => Nat.mod_lt _ hn, ?_⟩, edges⟩
  intro i j hij
  dsimp only
  rw [eq, eq]
  exact inc i j hij

private theorem afterDeletion (hp : 0 < h) (hn : 0 < N)
    (len : (2*h-1)*L < N-1) (sym : SymmetricOn N R)
    (noRed : ¬ RedNest (2*h) N R) (noBlue : ¬ Blue N (L+1) R)
    (p : Nat) (pv : p < N) :
    ∃ s d, d ≤ 4*(2*h)*(2*h-1) ∧ LinearRed N R s h 0 d ∧
      ∀ i, i < d → (s+i) % N ≠ p := by
  let w := label (cut N R p)
  have labels (i) (hi : i < N-1) : 0 < w i ∧ w i ≤ L := labelBound hi noBlue

  -- Within this one cut the usual word-level combination applies.
  have exclude {a b c z u v : Nat} (sum : u+v = 2*h)
      (one : Nest w a b u) (two : Nest w c z v) (sep : b ≤ c) (cz : c ≤ z) (zn : z ≤ N) :
      False := by
    have sym' : SymmetricOn N (cut N R p) :=
      fun _ _ _ _ => sym _ _ (Nat.mod_lt _ hn) (Nat.mod_lt _ hn)
    have result := CyclicNestedOdd.combine sym' (fun i j ij _ => weak_inv i j ij)
      one two sep zn cz (by omega)
    rw [sum] at result
    exact noRed (liftRed hn result)
  have none : ¬ Nest w 0 (N-1) (2*h) := fun t =>
    exclude rfl t (Nest.zero w N N) (by omega) (by omega) (by omega)
  obtain ⟨x, y, _, yn, nest, noL, noR⟩ :=
    CyclicNestedOdd.minimal hp N 0 (N-1) (by omega) (firstNest hp len labels)
  obtain ⟨xy, outer⟩ := CyclicNestedOdd.outer hp nest noL noR
  have left (v) : tally 0 x (fun i => w i = v) ≤ 2*h-1 := by
    have : ¬ 2*h ≤ tally 0 x (fun i => w i = v) :=
      fun m => exclude (Nat.two_mul h).symm (Nest.equal m) nest (by omega) (by omega) (by omega)
    omega
  have right (v) : tally (y+1) (N-1) (fun i => w i = v) ≤ 2*h-1 := by
    have : ¬ 2*h ≤ tally (y+1) (N-1) (fun i => w i = v) :=
      fun m => exclude (Nat.two_mul h).symm nest (Nest.equal m) (by omega) (by omega) (by omega)
    omega
  -- Forget the labels before changing the cut.
  have half := actual nest
  have bound := short (by omega) xy yn len labels none left (interior hp xy outer noL noR) right
  refine ⟨p+1+x, y+1-x, bound, ?_, avoidsDeleted pv (by omega)⟩
  have shift := translate (s := p+1) (l := x) (t := p+1+x) (u := 0) rfl half
  simpa using shift

private theorem forcePatterns (hp : 0 < h) (len : (2*h-1)*L < N-1)
    (big : 3*(4*(2*h)*(2*h-1)) < N) (sym : SymmetricOn N R) :
    RedNest (2*h) N R ∨ Blue N (L+1) R := by
  by_cases red : RedNest (2*h) N R
  · exact .inl red
  by_cases blue : Blue N (L+1) R
  · exact .inr blue
  have hn : 0 < N := by omega
  have arcs := afterDeletion hp hn len sym red blue
  obtain ⟨s, d, hd, nest, _⟩ := arcs 0 hn
  obtain ⟨p, pv, common⟩ := redCommon big hp sym red ⟨s, d, hd, nest⟩
  obtain ⟨t, e, he, other, avoids⟩ := arcs p pv
  obtain ⟨i, hi, here⟩ := common t e he other
  exact False.elim (avoids i hi here)

/-- Every symmetric two-colouring at the conjectured order contains a red
cyclic nested matching with k edges or a blue clockwise path on b vertices.
No assumption on the diagonal is needed. -/
theorem upper (k b : Nat) (hk : 4 ≤ k) (even : k % 2 = 0) (hb : 12*k+1 ≤ b)
    (R : Colour) (sym : SymmetricOn ((k-1)*(b-1)+2) R) :
    RedNest k ((k-1)*(b-1)+2) R ∨ Blue ((k-1)*(b-1)+2) b R := by
  have big : 3*(4*k*(k-1)) < (k-1)*(b-1)+2 := by
    have prod := Nat.mul_le_mul_right (k-1) (show 12*k ≤ b-1 by omega)
    rw [Nat.mul_comm (b-1) (k-1), Nat.mul_assoc 12] at prod
    rw [Nat.mul_assoc 4]
    omega
  have h := forcePatterns (h := k/2) (L := b-1) (by omega)
    (by rw [show 2*(k/2) = k by omega]; omega)
    (by rwa [show 2*(k/2) = k by omega]) sym
  rwa [show 2*(k/2) = k by omega, show b-1+1 = b by omega] at h

end AutoMath.CyclicNestedEvenSharp
