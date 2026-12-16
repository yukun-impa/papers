import AutoMath.CyclicNestedEvenExact

/-!
Bašić et al., Conjecture 4.32 (arXiv:2604.16188, p. 15), for even k ≥ 4
and every b ≥ 7: R_cyc(M^nest_{2k}, P^mon_b) = (k-1)(b-1)+2.

The new ingredient is `window`. In a word of length (2h-1)L+1 over the
labels 1..L, some interval of at most 2(2h-1) positions contains h nested
weak inversions. The proof walks a chain of blocks of 2h-1 positions; the
c-th block holds h labels ≥ c unless the next block finishes a nest.

With k = 2h this gives, after each deletion, a red linear h-nest on an arc
of at most 2k-2 vertices. The cyclic part (`commonPoint`, `redCommon`,
`combineRed` and friends) is copied unchanged from the private helpers of
`CyclicNestedEvenSharp`, which stays as reviewed. The arcs pairwise meet,
and 3(2k-2) < (k-1)(b-1)+2 as soon as b ≥ 7, so they share a vertex.
Deleting that vertex gives the contradiction. The lower bound is
`CyclicNestedEvenExact.lower` (Kucheriya–Petr–Yan, Proposition 3.9).
-/

namespace AutoMath.CyclicNestedEvenWindow

open CyclicNestedSixCore
open CyclicNestedOdd (RedNest Nest chain tot tot_add tot_one tot_congr weak_inv)

/-! ### The window lemma -/

/-- The number of positions in [l,r) satisfying P. -/
def tally (l r : Nat) (P : Nat → Prop) [DecidablePred P] : Nat :=
  tot (fun i => if P i then 1 else 0) l r

theorem tally_split (w : Nat → Nat) (c l r : Nat) :
    tally l r (fun i => w i ≤ c) + tally l r (fun i => c+1 ≤ w i) = r - l := by
  unfold tally
  rw [← tot_add, ← tot_one]
  apply tot_congr
  intro i _ _
  dsimp only
  split <;> split <;> omega

theorem tally_all {l r : Nat} {P : Nat → Prop} [DecidablePred P]
    (all : ∀ i, l ≤ i → i < r → P i) : tally l r P = r - l := by
  unfold tally
  rw [← tot_one]
  exact tot_congr fun i a b => by simp [all i a b]

/-- k labels ≥ c in [a,x) and k labels ≤ c in [x,z) form a k-nest in [a,z). -/
theorem across {w : Nat → Nat} {a x z c k : Nat}
    (hi : k ≤ tally a x (fun i => c ≤ w i)) (lo : k ≤ tally x z (fun i => w i ≤ c)) :
    Nest w a z k := by
  obtain ⟨f, bf, mf⟩ := CyclicNestedOdd.extract (fun i => c ≤ w i) _ _ _ hi
  obtain ⟨g, bg, mg⟩ := CyclicNestedOdd.extract (fun i => w i ≤ c) _ _ _ lo
  refine ⟨fun i => if i < k then f i else g (i-k), ?_, ?_, ?_⟩ <;> dsimp only
  · intro i hi
    split
    · have := bf i (by omega)
      have := bg i (by omega)
      omega
    · have := bg (i-k) (by omega)
      have := bf 0 (by omega)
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

/-- WINDOW LEMMA. Let h ≥ 1 and d = 2h-1. A word of length at least dL+1
with labels in 1..L has an interval of at most 2d positions containing h
nested pairs i < j with w i ≥ w j. -/
theorem window (h L n : Nat) (w : Nat → Nat) (hh : 0 < h)
    (len : (2*h-1)*L + 1 ≤ n) (labels : ∀ i, i < n → 0 < w i ∧ w i ≤ L) :
    ∃ l r, l ≤ r ∧ r ≤ n ∧ r - l ≤ 2*(2*h-1) ∧ Nest w l r h := by
  obtain ⟨d, hd⟩ : ∃ d, d = 2*h-1 := ⟨_, rfl⟩
  rw [← hd] at len ⊢
  rw [Nat.mul_comm] at len
  have hL : 0 < L := by
    have := labels 0 (by omega)
    omega
  let Goal := ∃ l r, l ≤ r ∧ r ≤ n ∧ r - l ≤ 2*d ∧ Nest w l r h
  -- Block m (threshold m+1) is [a, h+m*d) with at most d positions.
  let Inv (m : Nat) := ∃ a, a ≤ h+m*d ∧ h+m*d-a ≤ d ∧
    h ≤ tally a (h+m*d) (fun i => m+1 ≤ w i)
  have chainStep : ∀ m, m+1 ≤ L → Goal ∨ Inv m := by
    intro m
    induction m with
    | zero =>
      intro _
      have hn : h ≤ n := by
        have := Nat.le_mul_of_pos_left d hL
        omega
      refine .inr ⟨0, by omega, by omega, ?_⟩
      rw [Nat.zero_mul, Nat.add_zero, tally_all (P := fun i => 0+1 ≤ w i)
        (fun i _ hi => by have := labels i (by omega); omega)]
      omega
    | succ m ih =>
      intro hm
      rcases ih (by omega) with done|⟨a, as, sa, many⟩
      · exact .inl done
      have step : (m+1)*d = m*d + d := by rw [Nat.add_mul, Nat.one_mul]
      have fits : (m+2)*d ≤ L*d := Nat.mul_le_mul_right d hm
      have step2 : (m+2)*d = m*d + d + d := by rw [Nat.add_mul, Nat.two_mul]; omega
      have parts := tally_split w (m+1) (h+m*d) (h+m*d+d)
      by_cases low : h ≤ tally (h+m*d) (h+m*d+d) (fun i => w i ≤ m+1)
      · exact .inl ⟨a, h+m*d+d, by omega, by omega, by omega, across many low⟩
      · refine .inr ⟨h+m*d, by omega, by omega, ?_⟩
        rw [step, ← Nat.add_assoc]
        omega
  rcases chainStep (L-1) (by omega) with done|⟨a, as, sa, many⟩
  · exact done
  have last : (L-1)*d + d = L*d := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hL]
  have all : tally (h+(L-1)*d) (h+(L-1)*d+h) (fun i => w i ≤ L-1+1) = h := by
    rw [tally_all (fun i _ hi => by have := labels i (by omega); omega)]
    omega
  exact ⟨a, h+(L-1)*d+h, by omega, by omega, by omega, across many (Nat.le_of_eq all.symm)⟩

/-! ### The cyclic part, copied from `CyclicNestedEvenSharp` -/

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

variable {N h k l r s t L : Nat} {R : Colour}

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

/-! ### The short arcs and the upper bound -/

/-- After deleting p, the label word on the other N-1 vertices has a
window of at most 2(2h-1) positions with h nested weak inversions. -/
private theorem afterDeletion (hp : 0 < h)
    (len : (2*h-1)*L + 1 ≤ N-1) (noBlue : ¬ Blue N (L+1) R)
    (p : Nat) (pv : p < N) :
    ∃ s d, d ≤ 2*(2*h-1) ∧ LinearRed N R s h 0 d ∧
      ∀ i, i < d → (s+i) % N ≠ p := by
  obtain ⟨l, r, _, rn, size, nest⟩ := window h L (N-1) (label (cut N R p)) hp len
    (fun _ hi => labelBound hi noBlue)
  refine ⟨p+1+l, r-l, size, ?_, avoidsDeleted pv rn⟩
  have shift := translate (s := p+1) (l := l) (t := p+1+l) (u := 0) rfl (actual nest)
  simpa using shift

private theorem forcePatterns (hp : 0 < h) (len : (2*h-1)*L + 1 ≤ N-1)
    (big : 3*(2*(2*h-1)) < N) (sym : SymmetricOn N R) :
    RedNest (2*h) N R ∨ Blue N (L+1) R := by
  by_cases red : RedNest (2*h) N R
  · exact .inl red
  by_cases blue : Blue N (L+1) R
  · exact .inr blue
  have hn : 0 < N := by omega
  have arcs := afterDeletion hp len blue
  obtain ⟨s, d, hd, nest, _⟩ := arcs 0 hn
  obtain ⟨p, pv, common⟩ := redCommon big hp sym red ⟨s, d, hd, nest⟩
  obtain ⟨t, e, he, other, avoids⟩ := arcs p pv
  obtain ⟨i, hi, here⟩ := common t e he other
  exact False.elim (avoids i hi here)

/-- Every symmetric two-colouring of (k-1)(b-1)+2 cyclically ordered
vertices contains a red cyclic nested matching with k edges or a blue
clockwise path on b vertices, for every even k ≥ 2 and b ≥ 7. -/
theorem upper (k b : Nat) (hk : 2 ≤ k) (even : k % 2 = 0) (hb : 7 ≤ b)
    (R : Colour) (sym : SymmetricOn ((k-1)*(b-1)+2) R) :
    RedNest k ((k-1)*(b-1)+2) R ∨ Blue ((k-1)*(b-1)+2) b R := by
  have big : 3*(2*(k-1)) < (k-1)*(b-1)+2 := by
    have prod := Nat.mul_le_mul_left (k-1) (show 6 ≤ b-1 by omega)
    omega
  have h := forcePatterns (h := k/2) (L := b-1) (N := (k-1)*(b-1)+2) (by omega)
    (by rw [show 2*(k/2)-1 = k-1 by omega]; omega)
    (by rwa [show 2*(k/2)-1 = k-1 by omega]) sym
  rwa [show 2*(k/2) = k by omega, show b-1+1 = b by omega] at h

/-- Conjecture 4.32 of Bašić et al. for even k ≥ 4 and b ≥ 7: forcing at
(k-1)(b-1)+2 and a loopless avoiding colouring one vertex below
(Kucheriya–Petr–Yan, Proposition 3.9). -/
theorem solution (k b : Nat) (hk : 4 ≤ k) (even : k % 2 = 0) (hb : 7 ≤ b) :
    (∀ R, SymmetricOn ((k-1)*(b-1)+2) R →
      RedNest k ((k-1)*(b-1)+2) R ∨ Blue ((k-1)*(b-1)+2) b R) ∧
    (∃ R, Graph ((k-1)*(b-1)+1) R ∧ ¬ RedNest k ((k-1)*(b-1)+1) R ∧
      ¬ Blue ((k-1)*(b-1)+1) b R) :=
  ⟨upper k b (by omega) even hb, CyclicNestedEvenExact.lower k b hk even (by omega)⟩

/-! ### k = 2

`upper` already covers k = 2. The matching lower colouring on b vertices
is `CyclicNestedEvenExact.colour 1 2 b`, whose red edges are {0,1} and
{1,2}. The blue part is copied from `CyclicNestedEvenExact`. This case is
also Gadagkar's theorem (aiXiv 2612.03481), there for all b ≥ 3. -/

section Two

open CyclicNestedEvenExact (colour exceptional graph)
open CyclicNestedOdd (farK farK_rotate chain_add)

private theorem red_iff (d m n x y : Nat) :
    colour d m n x y = true ↔ x ≠ y ∧ (¬ farK d n x y ∨ exceptional d m x y) :=
  decide_eq_true_iff

private theorem blue_iff {d m n x y : Nat} (ne : x ≠ y) :
    colour d m n x y = false ↔ farK d n x y ∧ ¬ exceptional d m x y := by
  unfold colour
  rw [decide_eq_false_iff_not, and_iff_right ne, not_or, Decidable.not_not]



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


/-- Two disjoint red chords would both have to contain vertex 1. -/
private theorem noRedTwo (n : Nat) : ¬ RedNest 2 n (colour 1 2 n) := by
  rintro ⟨f, r, cyc, red⟩
  have e0 := (red_iff 1 2 n _ _).mp (red 0)
  have e1 := (red_iff 1 2 n _ _).mp (red 1)
  have d01 := distinct cyc 0 1 (by decide)
  have d02 := distinct cyc 0 2 (by decide)
  have d31 := distinct cyc 3 1 (by decide)
  have d32 := distinct cyc 3 2 (by decide)
  have b0 := cyc.1 0
  have b1 := cyc.1 1
  have b2 := cyc.1 2
  have b3 := cyc.1 3
  change f 0 ≠ f 3 ∧ (¬ farK 1 n (f 0) (f 3) ∨ exceptional 1 2 (f 0) (f 3)) at e0
  change f 1 ≠ f 2 ∧ (¬ farK 1 n (f 1) (f 2) ∨ exceptional 1 2 (f 1) (f 2)) at e1
  unfold farK exceptional at e0 e1
  omega

/-- The case k = 2 of Conjecture 4.32 for b ≥ 7: R_cyc(M^nest_4, P^mon_b) = b+1. -/
theorem solution_two (b : Nat) (hb : 7 ≤ b) :
    (∀ R, SymmetricOn b.succ R → RedNest 2 b.succ R ∨ Blue b.succ b R) ∧
    (∃ R, Graph b R ∧ ¬ RedNest 2 b R ∧ ¬ Blue b b R) := by
  refine ⟨fun R sym => ?_, colour 1 2 b, graph 1 2 b, noRedTwo b,
    noBlue 1 b b (by omega) (by omega)⟩
  have h := upper 2 b (by omega) rfl hb R (by rwa [show (2-1)*(b-1)+2 = b.succ by omega])
  rwa [show (2-1)*(b-1)+2 = b.succ by omega] at h

end Two

end AutoMath.CyclicNestedEvenWindow
