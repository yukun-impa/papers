import AutoMath.SquareRootsOfUnityThreePrimes

/-!
A bound of four for the filter of Cherukupally's Conjecture 3.4 when
n > 729 is a product of four pairwise coprime nontrivial odd prime powers.
Three interior entries would give three sign columns whose pairwise
projections are surjective. Orienting at a smallest factor q makes
2 + the sum of the oriented traces congruent to 8 modulo q² and
divisible by (n/q)², yet strictly smaller than (n/q)² in magnitude.
-/
namespace AutoMath.SquareRootsOfUnityFourPrimes

open AutoMath.SquareRootsOfUnityComplement
open AutoMath.SquareRootsOfUnityThreePrimes
open AutoMath.SquareRootsOfUnityEvenSquare
open AutoMath.SquareRootsOfUnityIndexThree (G_three cube pell)

private theorem sign_mul {x y : Int} (hx : Sign x) (hy : Sign y) : Sign (x*y) := by
  unfold Sign
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

private theorem sign_sq {x : Int} (hx : Sign x) : x*x = 1 := by
  rcases hx with rfl | rfl <;> decide

/-- The first coordinate refers to the distinguished factor q. -/
structure Column where
  q : Int
  a : Int
  b : Int
  c : Int
  hq : Sign q
  ha : Sign a
  hb : Sign b
  hc : Sign c

/-- Flip a whole column if its first sign is negative. -/
def Column.orient (X : Column) : Column :=
  ⟨X.q*X.q, X.q*X.a, X.q*X.b, X.q*X.c, sign_mul X.hq X.hq,
    sign_mul X.hq X.ha, sign_mul X.hq X.hb, sign_mul X.hq X.hc⟩

/-- All four ordered pairs appear in these two columns. -/
def Covers (X Y : Column) : Prop :=
  ∀ x y, Sign x → Sign y →
    (x,y) = (X.q,Y.q) ∨ (x,y) = (X.a,Y.a) ∨ (x,y) = (X.b,Y.b) ∨ (x,y) = (X.c,Y.c)

private theorem Covers.symm {X Y : Column} (h : Covers X Y) : Covers Y X := by
  intro x y hx hy
  simpa only [Prod.mk.injEq, and_comm] using h y x hy hx

private theorem flip {s x y : Int} (hs : Sign s) (h : s*x = y) : x = s*y := by
  rw [← h, ← Int.mul_assoc, sign_sq hs, Int.one_mul]

private theorem Covers.orient {X Y : Column} (h : Covers X Y) :
    Covers X.orient Y.orient := by
  intro x y hx hy
  have z := h _ _ (sign_mul X.hq hx) (sign_mul Y.hq hy)
  simp only [Prod.mk.injEq, Column.orient] at z ⊢
  rcases z with z | z | z | z
  · exact .inl ⟨flip X.hq z.1, flip Y.hq z.2⟩
  · exact .inr (.inl ⟨flip X.hq z.1, flip Y.hq z.2⟩)
  · exact .inr (.inr (.inl ⟨flip X.hq z.1, flip Y.hq z.2⟩))
  · exact .inr (.inr (.inr ⟨flip X.hq z.1, flip Y.hq z.2⟩))

/-- The three remaining rows exhaust (+,−), (−,+), (−,−). In particular
each tail has sum −1, and a row cannot contain two pluses. -/
private theorem balance {X Y : Column} (h : Covers X Y) (hx : X.q = 1) (hy : Y.q = 1) :
    X.a + X.b + X.c = -1 ∧ Y.a + Y.b + Y.c = -1 ∧
    X.a + Y.a ≤ 0 ∧ X.b + Y.b ≤ 0 ∧ X.c + Y.c ≤ 0 := by
  have u := h 1 (-1) (.inl rfl) (.inr rfl)
  have v := h (-1) 1 (.inr rfl) (.inl rfl)
  have w := h (-1) (-1) (.inr rfl) (.inr rfl)
  simp only [Prod.mk.injEq] at u v w
  omega

/-- The three column sums on the tail total −3. Each row sum is
at most −1, so all three are −1. -/
theorem parity {X Y Z : Column} (hxy : Covers X Y) (hxz : Covers X Z)
    (hyz : Covers Y Z) :
    X.q*X.a + Y.q*Y.a + Z.q*Z.a = -1 ∧
    X.q*X.b + Y.q*Y.b + Z.q*Z.b = -1 ∧
    X.q*X.c + Y.q*Y.c + Z.q*Z.c = -1 := by
  have u := balance hxy.orient (sign_sq X.hq) (sign_sq Y.hq)
  have v := balance hxz.orient (sign_sq X.hq) (sign_sq Z.hq)
  have w := balance hyz.orient (sign_sq Y.hq) (sign_sq Z.hq)
  have a := X.orient.ha
  have b := X.orient.hb
  have c := X.orient.hc
  simp only [Column.orient, Sign] at u v w a b c
  omega

/-! ### Size of a single trace -/

/-- For n > 729 the small bases k ≤ 9 are immediate. For k ≥ 10
the cubic alone is large enough. -/
theorem base_square {k : Int} {i n : Nat} (hk : 3 ≤ k) (hi : 3 ≤ i)
    (hn : 729 < n) (he : (n : Int) = G i k) : 9*(k*k) < n := by
  by_cases h : k ≤ 9
  · have := Int.mul_self_le_mul_self (by omega) h
    omega
  have low : G 3 k ≤ G i k := by
    clear he
    induction hi with
    | refl => exact Int.le_refl _
    | step _ ih => exact Int.le_trans ih (pos k hk _).1.2
  rw [G_three, cube] at low
  have sq := Int.mul_self_le_mul_self (by decide : (0:Int) ≤ 10) (by omega : 10 ≤ k)
  have := Int.mul_le_mul_of_nonneg_right (by omega : 10 ≤ k) (by omega : 0 ≤ k*k-2)
  omega

/-- In n = qM, squaring gives (3k q²)² < n². Cancel q to get 3k q < M. -/
private theorem scaled_bound {k : Int} {n q M : Nat} (hk : 3 ≤ k)
    (hn : 729 < n) (he : n = q*M) (hq : q^4 ≤ n) (hs : 9*(k*k) < n) :
    3*(k*n) < ((M^2 : Nat) : Int) := by
  have np : (0:Int) < n := by omega
  have mp : (0:Int) < M := by
    have : M ≠ 0 := by intro e; simp [e] at he; omega
    omega
  have qp : (0:Int) < q := by
    have : q ≠ 0 := by intro e; simp [e] at he; omega
    omega
  have sq : (3*k*q*q)*(3*k*q*q) < (n : Int)*n := by
    have hq' : (q:Int)^4 ≤ n := by rw [← Int.natCast_pow]; omega
    have kk := Int.mul_pos (by omega : 0 < k) (by omega : 0 < k)
    calc
      _ = 9*(k*k)*(q:Int)^4 := by grind
      _ ≤ 9*(k*k)*(n:Int) := Int.mul_le_mul_of_nonneg_left hq' (by omega)
      _ < _ := Int.mul_lt_mul_of_pos_right hs np
  have lt : 3*k*q*q < (n:Int) := by
    by_cases h : (n:Int) ≤ 3*k*q*q
    · have := Int.mul_self_le_mul_self (Int.le_of_lt np) h
      omega
    omega
  have e : (n:Int) = (q:Int)*M := by rw [he, Int.natCast_mul]
  rw [e, Int.mul_comm (q:Int)] at lt
  have t := Int.lt_of_mul_lt_mul_right lt (Int.le_of_lt qp)
  simp only [e, Int.natCast_pow, show (M:Int)^2 = (M:Int)*M by grind, ← Int.mul_assoc]
  exact Int.mul_lt_mul_of_pos_right t mp

/-- The trace v = kn − 2x attached to an interior entry x away from
index two. The entry itself is only needed in the filter argument. -/
structure Trace (n : Nat) (k v : Int) : Prop where
  base : 3 ≤ k
  term : ∃ i : Nat, 3 ≤ i ∧ (n : Int) = G i k
  lower : 2 < v
  upper : v+2 < k*n
  eqn : v*v - 4 = (k*k-4)*n*n

private theorem Trace.small {n q M : Nat} {k v : Int} (h : Trace n k v)
    (hn : 729 < n) (he : n = q*M) (hq : q^4 ≤ n) :
    3*(v+2) < ((M^2 : Nat) : Int) := by
  obtain ⟨i, hi, e⟩ := h.term
  have := scaled_bound h.base hn he hq (base_square h.base hi hn e)
  have := h.upper
  omega

private theorem Trace.dvd {n : Nat} {k v : Int} (h : Trace n k v) :
    ((n^2 : Nat) : Int) ∣ v*v-4 := by
  rw [h.eqn, Int.natCast_pow]
  exact ⟨k*k-4, by grind⟩

private theorem Trace.lt {n : Nat} {k l v w : Int} (a : Trace n k v)
    (b : Trace n l w) (hn : 1 < n) (hkl : k < l) : v < w := by
  have np : (0 : Int) < n := by omega
  have hk := a.base
  have h := Int.mul_self_lt_mul_self (by omega : 0 ≤ k) hkl
  have h' := Int.mul_lt_mul_of_pos_right
    (Int.mul_lt_mul_of_pos_right (by omega : k*k-4 < l*l-4) np) np
  rw [← a.eqn, ← b.eqn] at h'
  have hw := b.lower
  by_cases hwv : w ≤ v
  · have := Int.mul_self_le_mul_self (by omega) hwv
    omega
  omega

private theorem Trace.unique {n : Nat} {k v w : Int}
    (a : Trace n k v) (b : Trace n k w) : v = w := by
  have av := a.lower
  have bw := b.lower
  have eq := a.eqn.trans b.eqn.symm
  apply Int.eq_of_mul_eq_mul_left (by omega : v+w ≠ 0)
  grind

/-! ### Choosing and lifting the four factors -/

/-- The properties of each odd prime power used by the lifting step. -/
structure Factor (Q : Nat) : Prop where
  large : 2 < Q
  odd : Q^2 % 2 = 1
  rigid : Rigid (Q^2)

private theorem prime_factor {p i : Nat} (hp : IsPrime p) (hp2 : 2 < p)
    (hi : 0 < i) : Factor (p^i) := by
  refine ⟨?_, odd_pow (odd_pow (odd_prime_mod_two hp hp2) i) 2, ?_⟩
  · cases i with
    | zero => omega
    | succ j =>
      rw [Nat.pow_succ]
      exact Nat.lt_of_lt_of_le hp2 (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
  · rw [← Nat.pow_mul]
    exact rigid_prime_pow hp hp2 _

/-- A factorization with q small enough for the trace estimate. -/
structure Split (n q a b c : Nat) : Prop where
  eqn : n = q*(a*b*c)
  small : q^4 ≤ n
  fq : Factor q
  fa : Factor a
  fb : Factor b
  fc : Factor c
  qa : Nat.Coprime q a
  qb : Nat.Coprime q b
  qc : Nat.Coprime q c
  ab : Nat.Coprime a b
  ac : Nat.Coprime a c
  bc : Nat.Coprime b c

private theorem fourth_le {n q a b c : Nat} (he : n = q*(a*b*c))
    (ha : q ≤ a) (hb : q ≤ b) (hc : q ≤ c) : q^4 ≤ n := by
  rw [he, show q^4 = q*(q*q*q) by grind]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc)

/-- No ordering assumption on the four powers is required. -/
private theorem choose_split {n P Q R S : Nat} (he : n = P*Q*R*S)
    (fp : Factor P) (fq : Factor Q) (fr : Factor R) (fs : Factor S)
    (pq : Nat.Coprime P Q) (pr : Nat.Coprime P R) (ps : Nat.Coprime P S)
    (qr : Nat.Coprime Q R) (qs : Nat.Coprime Q S) (rs : Nat.Coprime R S) :
    ∃ q a b c, Split n q a b c := by
  have least : (P ≤ Q ∧ P ≤ R ∧ P ≤ S) ∨ (Q ≤ P ∧ Q ≤ R ∧ Q ≤ S) ∨
      (R ≤ P ∧ R ≤ Q ∧ R ≤ S) ∨ (S ≤ P ∧ S ≤ Q ∧ S ≤ R) := by omega
  rcases least with ⟨u,v,w⟩ | ⟨u,v,w⟩ | ⟨u,v,w⟩ | ⟨u,v,w⟩
  · have e : n = P*(Q*R*S) := by rw [he]; grind
    exact ⟨P,Q,R,S, e, fourth_le e u v w, fp,fq,fr,fs, pq,pr,ps,qr,qs,rs⟩
  · have e : n = Q*(P*R*S) := by rw [he]; grind
    exact ⟨Q,P,R,S, e, fourth_le e u v w, fq,fp,fr,fs, pq.symm,qr,qs,pr,ps,rs⟩
  · have e : n = R*(P*Q*S) := by rw [he]; grind
    exact ⟨R,P,Q,S, e, fourth_le e u v w, fr,fp,fq,fs, pr.symm,qr.symm,rs,pq,ps,qs⟩
  · have e : n = S*(P*Q*R) := by rw [he]; grind
    exact ⟨S,P,Q,R, e, fourth_le e u v w, fs,fp,fq,fr, ps.symm,qs.symm,rs.symm,pq,pr,qr⟩

/-- Multiply by (Q²+1)/2 to use rigidity, then double back. -/
private theorem lift_sign {Q n : Nat} (f : Factor Q) (hd : Q ∣ n)
    {v : Int} (hv : ((n^2 : Nat) : Int) ∣ v*v-4) :
    ∃ s, Sign s ∧ ((Q^2 : Nat) : Int) ∣ v-2*s := by
  have d := Int.ofNat_dvd.mpr ((Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mpr hd)
  obtain ⟨t, ht⟩ := Int.dvd_trans d hv
  let M : Int := ((Q^2 : Nat) : Int)
  obtain ⟨u, hu⟩ : ∃ u : Int, 2*u = M+1 :=
    ⟨(M+1)/2, by have := f.odd; unfold M; omega⟩
  have h : M ∣ (u*v)*(u*v) - 1 := by
    refine ⟨u*u*t + M + 2, ?_⟩
    calc
      _ = u*u*(v*v-4) + (2*u)*(2*u) - 1 := by grind
      _ = _ := by rw [ht, hu]; unfold M; grind
  rcases f.rigid (u*v) h with ⟨r, hr⟩ | ⟨r, hr⟩
  · exact ⟨1, .inl rfl, 2*r-v, by unfold M at hu; grind⟩
  · exact ⟨-1, .inr rfl, 2*r-v, by unfold M at hu; grind⟩

private structure Lifted (q a b c : Nat) (v : Int) (X : Column) : Prop where
  dq : ((q^2 : Nat) : Int) ∣ v-2*X.q
  da : ((a^2 : Nat) : Int) ∣ v-2*X.a
  db : ((b^2 : Nat) : Int) ∣ v-2*X.b
  dc : ((c^2 : Nat) : Int) ∣ v-2*X.c

private theorem Trace.lift {n q a b c : Nat} {k v : Int}
    (h : Trace n k v) (s : Split n q a b c) : ∃ X, Lifted q a b c v X := by
  have m : a*b*c ∣ n := by rw [s.eqn]; exact Nat.dvd_mul_left _ _
  obtain ⟨x, hx, dx⟩ := lift_sign s.fq (by rw [s.eqn]; exact Nat.dvd_mul_right _ _) h.dvd
  obtain ⟨y, hy, dy⟩ := lift_sign s.fa
    (Nat.dvd_trans (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right _ _) _) m) h.dvd
  obtain ⟨z, hz, dz⟩ := lift_sign s.fb
    (Nat.dvd_trans (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left _ _) _) m) h.dvd
  obtain ⟨w, hw, dw⟩ := lift_sign s.fc (Nat.dvd_trans (Nat.dvd_mul_left _ _) m) h.dvd
  exact ⟨⟨x,y,z,w,hx,hy,hz,hw⟩, dx,dy,dz,dw⟩

/-! ### Surjectivity of the projections and the linear obstruction -/

/-- An absent pair would force n⁴ to divide the product of three
linear factors. Its absolute value is strictly between 0 and n⁴. -/
private theorem ordered_cover {n q a b c : Nat} {k l v w : Int} {X Y : Column}
    (s : Split n q a b c) (hn : 1 < n) (A : Trace n k v) (B : Trace n l w)
    (hkl : k < l) (U : Lifted q a b c v X) (V : Lifted q a b c w Y) :
    Covers X Y := by
  intro x y hx hy
  apply Classical.byContradiction
  intro missing
  simp only [not_or] at missing
  obtain ⟨mq, ma, mb, mc⟩ := missing
  have hq : Lift q v w X.q Y.q := ⟨X.hq, Y.hq, U.dq, V.dq⟩
  have ha : Lift a v w X.a Y.a := ⟨X.ha, Y.ha, U.da, V.da⟩
  have hb : Lift b v w X.b Y.b := ⟨X.hb, Y.hb, U.db, V.db⟩
  have hc : Lift c v w X.c Y.c := ⟨X.hc, Y.hc, U.dc, V.dc⟩
  have hd : ((n^4 : Nat) : Int) ∣ product v w x y := by
    rw [s.eqn, Nat.mul_pow]
    exact crt (((s.qa.mul_right s.qb).mul_right s.qc).pow 4 4)
      (factor_dvd hq hx hy mq)
      (fourth_power_dvd s.ab s.ac s.bc ha hb hc hx hy ma mb mc)
  obtain ⟨i, hi, ei⟩ := A.term
  obtain ⟨j, hj, ej⟩ := B.term
  have size := base_size hi hj A.base hkl (ei.symm.trans ej)
  rw [← ej] at size
  obtain ⟨hp, hlt⟩ := product_bounds hn A.lower (A.lt B hn hkl) A.upper B.upper size hx hy
  have d := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_natCast] at d
  exact Nat.not_le_of_lt hlt (Nat.le_of_dvd hp d)

private theorem covers_of_ne {n q a b c : Nat} {k l v w : Int} {X Y : Column}
    (s : Split n q a b c) (hn : 1 < n) (A : Trace n k v) (B : Trace n l w)
    (hkl : k ≠ l) (U : Lifted q a b c v X) (V : Lifted q a b c w Y) :
    Covers X Y := by
  by_cases h : k < l
  · exact ordered_cover s hn A B h U V
  · exact (ordered_cover s hn B A (by omega) V U).symm

private def form (x y z v w t : Int) : Int := 2 + (x*v + y*w + z*t)

private theorem form_mod {Q : Nat} {i j k v w t x y z r : Int}
    (hv : ((Q^2 : Nat) : Int) ∣ v-2*i)
    (hw : ((Q^2 : Nat) : Int) ∣ w-2*j)
    (ht : ((Q^2 : Nat) : Int) ∣ t-2*k)
    (hr : 2 + 2*(x*i + y*j + z*k) = r) :
    ((Q^2 : Nat) : Int) ∣ form x y z v w t - r := by
  have e : form x y z v w t - r = x*(v-2*i) + y*(w-2*j) + z*(t-2*k) := by
    rw [← hr]; unfold form; grind
  rw [e]
  exact Int.dvd_add (Int.dvd_add (Int.dvd_mul_of_dvd_right hv)
    (Int.dvd_mul_of_dvd_right hw)) (Int.dvd_mul_of_dvd_right ht)

/-- The distinguished row gives 8. The other rows give 0, so the
square of the complementary product divides the nonzero form. -/
private theorem form_divisibility {n q a b c : Nat} {v w t : Int} {X Y Z : Column}
    (s : Split n q a b c)
    (U : Lifted q a b c v X) (V : Lifted q a b c w Y) (W : Lifted q a b c t Z)
    (hxy : Covers X Y) (hxz : Covers X Z) (hyz : Covers Y Z) :
    let L := form X.q Y.q Z.q v w t
    L ≠ 0 ∧ (((a*b*c)^2 : Nat) : Int) ∣ L := by
  intro L
  obtain ⟨ha, hb, hc⟩ := parity hxy hxz hyz
  have dq : ((q^2 : Nat) : Int) ∣ L - 8 :=
    form_mod U.dq V.dq W.dq (by rw [sign_sq X.hq, sign_sq Y.hq, sign_sq Z.hq]; decide)
  constructor
  · intro h
    have hq := s.fq.large
    have h9 := Nat.pow_le_pow_left (by omega : 3 ≤ q) 2
    have := small_dvd dq (by omega) (by omega)
    omega
  · have da : ((a^2 : Nat) : Int) ∣ L - 0 := form_mod U.da V.da W.da (by omega)
    have db : ((b^2 : Nat) : Int) ∣ L - 0 := form_mod U.db V.db W.db (by omega)
    have dc : ((c^2 : Nat) : Int) ∣ L - 0 := form_mod U.dc V.dc W.dc (by omega)
    rw [Nat.mul_pow, Nat.mul_pow]
    simpa only [Int.sub_zero] using crt ((s.ac.pow 2 2).mul_left (s.bc.pow 2 2))
      (crt (s.ab.pow 2 2) da db) dc

private theorem form_bounds {v w t x y z M : Int}
    (hv : 2 < v) (hw : 2 < w) (ht : 2 < t)
    (bv : 3*(v+2) < M) (bw : 3*(w+2) < M) (bt : 3*(t+2) < M)
    (hx : Sign x) (hy : Sign y) (hz : Sign z) :
    -M < form x y z v w t ∧ form x y z v w t < M := by
  have aux (u s : Int) (hu : 2 < u) (hs : Sign s) : -u ≤ s*u ∧ s*u ≤ u := by
    rcases hs with rfl | rfl <;> simp <;> omega
  have := aux v x hv hx
  have := aux w y hw hy
  have := aux t z ht hz
  unfold form
  omega

/-- Three traces with pairwise distinct bases are impossible. -/
theorem no_three_traces {n q a b c : Nat} {k l m v w t : Int}
    (s : Split n q a b c) (hn : 729 < n)
    (A : Trace n k v) (B : Trace n l w) (C : Trace n m t)
    (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m) : False := by
  obtain ⟨X,U⟩ := A.lift s
  obtain ⟨Y,V⟩ := B.lift s
  obtain ⟨Z,W⟩ := C.lift s
  have hn' : 1 < n := by omega
  obtain ⟨hne, hd⟩ := form_divisibility s U V W
    (covers_of_ne s hn' A B hkl U V) (covers_of_ne s hn' A C hkm U W)
    (covers_of_ne s hn' B C hlm V W)
  obtain ⟨lo, hi⟩ := form_bounds A.lower B.lower C.lower
    (A.small hn s.eqn s.small) (B.small hn s.eqn s.small) (C.small hn s.eqn s.small)
    X.hq Y.hq Z.hq
  exact hne (small_dvd hd lo hi)

/-! ### The literal filter -/

open AutoMath.SquareRootsOfUnityOddSquare (V_eq_G)
open AutoMath.SquareRootsOfUnitySquareList (chain_of_mutual length_square_sub_one)

private def Interior (n x : Nat) : Prop :=
  1 < x ∧ x < n-1 ∧ n ∣ x*x-1 ∧ x ∣ n*n-1

/-- Adapt the descent and Pell calculation of ThreePrimes. -/
private theorem trace_of_interior {n x : Nat}
    (hns : ¬ ∃ s : Nat, 3 ≤ s ∧ n = s*s-1) (hx : Interior n x) :
    ∃ k : Int, Trace n k (k*n-2*x) := by
  obtain ⟨ha, han, hn, hd⟩ := hx
  obtain ⟨i, k, hi, hk, h₁, h₂⟩ := chain_of_mutual ha han hn hd
  have hi' : 3 ≤ i := by
    by_cases he : i = 2
    · subst i
      change (x : Int) = k at h₁
      change (n : Int) = k*k-1 at h₂
      rw [← h₁, ← Int.natCast_mul] at h₂
      exact False.elim (hns ⟨x, by omega, by omega⟩)
    omega
  refine ⟨k, hk, ⟨i, hi', h₂⟩, ?_, by omega, ?_⟩
  · have := Int.mul_le_mul_of_nonneg_right hk (Int.natCast_nonneg n)
    omega
  · cases i with
    | zero => omega
    | succ j =>
      change (x : Int) = G j k at h₁
      have e := pell (j+1) k
      rw [(V_eq_G j k).1, G_step j, ← h₂, ← h₁] at e
      grind

private theorem base_ne {n x y : Nat} {k l : Int}
    (A : Trace n k (k*n-2*x)) (B : Trace n l (l*n-2*y)) (h : x ≠ y) : k ≠ l := by
  intro e
  subst l
  have := A.unique B
  omega

private theorem length_of_no_three {n : Nat}
    (h : ∀ x y z, Interior n x → Interior n y → Interior n z →
      x ≠ y → x ≠ z → y ≠ z → False) : (roots n).length ≤ 4 := by
  have cover : ∃ x y : Nat, ∀ z, Interior n z → z = x ∨ z = y := by
    by_cases hx : ∃ x, Interior n x
    · obtain ⟨x,hx⟩ := hx
      by_cases hy : ∃ y, Interior n y ∧ x ≠ y
      · obtain ⟨y,hy,hxy⟩ := hy
        refine ⟨x,y,?_⟩
        intro z hz
        by_cases e : x = z
        · exact .inl e.symm
        by_cases f : y = z
        · exact .inr f.symm
        exact (h x y z hx hy hz hxy e f).elim
      · exact ⟨x,x, fun z hz => .inl (Classical.byContradiction
          (fun e => hy ⟨z,hz,Ne.symm e⟩))⟩
    · exact ⟨1,1, fun z hz => (hx ⟨z,hz⟩).elim⟩
  obtain ⟨x,y,hxy⟩ := cover
  have sub : roots n ⊆ [1,n-1,x,y] := by
    intro z hz
    obtain ⟨hlt, hle, hd, hd'⟩ := mem_roots.mp hz
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    by_cases hi : 1 < z ∧ z < n-1
    · exact .inr (.inr (hxy z ⟨hi.1, hi.2, hd, hd'⟩))
    omega
  exact (roots_nodup n).length_le_of_subset sub

theorem length_of_split {n q a b c : Nat} (hn : 729 < n) (s : Split n q a b c) :
    (roots n).length ≤ 4 := by
  by_cases hs : ∃ r : Nat, 3 ≤ r ∧ n = r*r-1
  · obtain ⟨r, hr, rfl⟩ := hs
    have eq : (roots (r*r-1)).length = 3 := length_square_sub_one r hr
    omega
  apply length_of_no_three
  intro x y z hx hy hz hxy hxz hyz
  obtain ⟨k,A⟩ := trace_of_interior hs hx
  obtain ⟨l,B⟩ := trace_of_interior hs hy
  obtain ⟨m,C⟩ := trace_of_interior hs hz
  exact no_three_traces s hn A B C (base_ne A B hxy) (base_ne A C hxz) (base_ne B C hyz)

/-- At most two interior solutions for a product of four pairwise
coprime nontrivial odd prime powers, with the frozen filter. -/
theorem length_le_four_odd_prime_powers (n p q r s i j k l : Nat) (hn : 729 < n)
    (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r) (hs : IsPrime s)
    (hp2 : 2 < p) (hq2 : 2 < q) (hr2 : 2 < r) (hs2 : 2 < s)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (he : n = p^i*q^j*r^k*s^l)
    (hpq : Nat.Coprime (p^i) (q^j)) (hpr : Nat.Coprime (p^i) (r^k))
    (hps : Nat.Coprime (p^i) (s^l)) (hqr : Nat.Coprime (q^j) (r^k))
    (hqs : Nat.Coprime (q^j) (s^l)) (hrs : Nat.Coprime (r^k) (s^l)) :
    ((List.range n).filter
      (fun a => 1 ≤ a && (a * a - 1) % n == 0 && (n * n - 1) % a == 0)).length ≤ 4 := by
  obtain ⟨_, _, _, _, split⟩ := choose_split he
    (prime_factor hp hp2 hi) (prime_factor hq hq2 hj)
    (prime_factor hr hr2 hk) (prime_factor hs hs2 hl) hpq hpr hps hqr hqs hrs
  exact length_of_split hn split

end AutoMath.SquareRootsOfUnityFourPrimes
