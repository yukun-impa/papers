/-! Finite sums, Boolean graph products and matching factors. -/

namespace AutoMath.QuadrangleMPF

/-! ## Finite sums and counts, Init only -/

/-- `sumN f n = f 0 + ... + f (n-1)`. -/
def sumN (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumN f n + f n

theorem sumN_congr {f g : Nat → Nat} : ∀ n, (∀ i, i < n → f i = g i) → sumN f n = sumN g n
  | 0, _ => rfl
  | n + 1, h => by
    show sumN f n + f n = sumN g n + g n
    rw [sumN_congr n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumN_add (f g : Nat → Nat) : ∀ n, sumN (fun i => f i + g i) n = sumN f n + sumN g n
  | 0 => rfl
  | n + 1 => by
    show sumN (fun i => f i + g i) n + (f n + g n) = (sumN f n + f n) + (sumN g n + g n)
    rw [sumN_add f g n]; omega

theorem sumN_mul (c : Nat) (f : Nat → Nat) : ∀ n, sumN (fun i => c * f i) n = c * sumN f n
  | 0 => (Nat.mul_zero c).symm
  | n + 1 => by
    show sumN (fun i => c * f i) n + c * f n = c * (sumN f n + f n)
    rw [sumN_mul c f n, Nat.mul_add]

theorem sumN_le {f g : Nat → Nat} : ∀ n, (∀ i, i < n → f i ≤ g i) → sumN f n ≤ sumN g n
  | 0, _ => Nat.le_refl _
  | n + 1, h => Nat.add_le_add (sumN_le n (fun i hi => h i (Nat.lt_succ_of_lt hi)))
      (h n (Nat.lt_succ_self n))

theorem sumN_const (c : Nat) : ∀ n, sumN (fun _ => c) n = n * c
  | 0 => (Nat.zero_mul c).symm
  | n + 1 => by
    show sumN (fun _ => c) n + c = (n + 1) * c
    rw [sumN_const c n, Nat.succ_mul]

theorem sumN_comm (F : Nat → Nat → Nat) (m : Nat) : ∀ n,
    sumN (fun i => sumN (F i) m) n = sumN (fun j => sumN (fun i => F i j) n) m
  | 0 => by
    show 0 = sumN (fun _ => 0) m
    rw [sumN_const]; exact (Nat.mul_zero m).symm
  | n + 1 => by
    show sumN (fun i => sumN (F i) m) n + sumN (F n) m
      = sumN (fun j => sumN (fun i => F i j) n + F n j) m
    rw [sumN_comm F m n, sumN_add (fun j => sumN (fun i => F i j) n) (F n) m]

theorem sumN_single (f : Nat → Nat) (c : Nat) : ∀ n, c < n →
    sumN (fun i => if i = c then f i else 0) n = f c
  | 0, h => absurd h (Nat.not_lt_zero c)
  | n + 1, h => by
    show sumN (fun i => if i = c then f i else 0) n + (if n = c then f n else 0) = f c
    by_cases hc : c = n
    · subst hc
      have : sumN (fun i => if i = c then f i else 0) c = 0 := by
        rw [sumN_congr (g := fun _ => 0) c (fun i hi => by
          have : i ≠ c := Nat.ne_of_lt hi
          simp [this])]
        rw [sumN_const]; exact Nat.zero_mul c |>.symm ▸ (Nat.mul_zero c)
      rw [this]; simp
    · have hcn : c < n := by omega
      rw [sumN_single f c n hcn]
      have : n ≠ c := fun e => hc e.symm
      simp [this]

/-- Extend a function on `Fin N` by zero. -/
def ext {N : Nat} (f : Fin N → Nat) (i : Nat) : Nat := if h : i < N then f ⟨i, h⟩ else 0

/-- Sum over `Fin N`. -/
def fsum {N : Nat} (f : Fin N → Nat) : Nat := sumN (ext f) N

theorem ext_lt {N : Nat} (f : Fin N → Nat) {i : Nat} (h : i < N) : ext f i = f ⟨i, h⟩ := by
  simp [ext, h]

theorem fsum_add {N : Nat} (f g : Fin N → Nat) :
    fsum (fun i => f i + g i) = fsum f + fsum g := by
  unfold fsum
  rw [← sumN_add]
  exact sumN_congr N (fun i hi => by simp [ext, hi])

theorem fsum_mul_left {N : Nat} (c : Nat) (f : Fin N → Nat) :
    fsum (fun i => c * f i) = c * fsum f := by
  unfold fsum
  rw [← sumN_mul]
  exact sumN_congr N (fun i hi => by simp [ext, hi])

theorem fsum_mul_right {N : Nat} (c : Nat) (f : Fin N → Nat) :
    fsum (fun i => f i * c) = fsum f * c := by
  rw [Nat.mul_comm (fsum f) c, ← fsum_mul_left]
  exact congrArg fsum (funext fun i => Nat.mul_comm _ _)

theorem fsum_le {N : Nat} {f g : Fin N → Nat} (h : ∀ i, f i ≤ g i) : fsum f ≤ fsum g := by
  unfold fsum
  exact sumN_le N (fun i hi => by rw [ext_lt f hi, ext_lt g hi]; exact h _)

theorem fsum_const {N : Nat} (c : Nat) : fsum (fun _ : Fin N => c) = N * c := by
  unfold fsum
  rw [← sumN_const]
  exact sumN_congr N (fun i hi => by simp [ext, hi])

theorem fsum_comm {N : Nat} (F : Fin N → Fin N → Nat) :
    fsum (fun i => fsum (F i)) = fsum (fun j => fsum (fun i => F i j)) := by
  let E : Nat → Nat → Nat := fun i j =>
    if h : i < N then (if h' : j < N then F ⟨i, h⟩ ⟨j, h'⟩ else 0) else 0
  have l : fsum (fun i => fsum (F i)) = sumN (fun i => sumN (E i) N) N := by
    unfold fsum
    refine sumN_congr N (fun i hi => ?_)
    rw [ext_lt _ hi]
    refine sumN_congr N (fun j hj => ?_)
    simp [E, ext, hi, hj]
  have r : fsum (fun j => fsum (fun i => F i j)) = sumN (fun j => sumN (fun i => E i j) N) N := by
    unfold fsum
    refine sumN_congr N (fun j hj => ?_)
    rw [ext_lt _ hj]
    refine sumN_congr N (fun i hi => ?_)
    simp [E, ext, hi, hj]
  rw [l, r, sumN_comm]

theorem fsum_single {N : Nat} (f : Fin N → Nat) (c : Fin N) :
    fsum (fun i => if i = c then f i else 0) = f c := by
  unfold fsum
  rw [← sumN_single (fun _ => f c) c.val N c.isLt]
  refine sumN_congr N (fun j hj => ?_)
  rw [ext_lt _ hj]
  by_cases hjc : j = c.val
  · simp [hjc]
  · have : (⟨j, hj⟩ : Fin N) ≠ c := fun e => hjc (by rw [← e])
    simp [this, hjc]

theorem le_fsum {N : Nat} (f : Fin N → Nat) (c : Fin N) : f c ≤ fsum f := by
  rw [← fsum_single f c]
  exact fsum_le (fun i => by
    by_cases h : i = c
    · simp [h]
    · simp [h])

/-- Indicator of a Boolean. -/
def ind (b : Bool) : Nat := if b then 1 else 0

@[simp] theorem ind_true : ind true = 1 := rfl
@[simp] theorem ind_false : ind false = 0 := rfl

theorem ind_le_one (b : Bool) : ind b ≤ 1 := by cases b <;> decide

/-- Number of `i : Fin N` with `p i`. -/
def cnt {N : Nat} (p : Fin N → Bool) : Nat := fsum (fun i => ind (p i))

theorem cnt_congr {N : Nat} {p q : Fin N → Bool} (h : ∀ i, p i = q i) : cnt p = cnt q :=
  congrArg cnt (funext h)

theorem cnt_le {N : Nat} {p q : Fin N → Bool} (h : ∀ i, p i = true → q i = true) :
    cnt p ≤ cnt q :=
  fsum_le (fun i => by
    cases hp : p i
    · exact Nat.zero_le _
    · rw [h i hp]; exact Nat.le_refl _)

theorem cnt_zero {N : Nat} {p : Fin N → Bool} (h : ∀ i, p i = false) : cnt p = 0 := by
  have : cnt p = fsum (fun _ : Fin N => 0) := congrArg fsum (funext fun i => by rw [h i]; rfl)
  rw [this, fsum_const, Nat.mul_zero]

theorem cnt_pos {N : Nat} {p : Fin N → Bool} {i : Fin N} (h : p i = true) : 1 ≤ cnt p := by
  have := le_fsum (fun i => ind (p i)) i
  simp only [h, ind_true] at this
  exact this

theorem cnt_eq_zero {N : Nat} {p : Fin N → Bool} (h : cnt p = 0) (i : Fin N) : p i = false := by
  cases hp : p i
  · rfl
  · have := cnt_pos hp; omega

theorem exists_of_cnt_pos {N : Nat} {p : Fin N → Bool} (h : 0 < cnt p) : ∃ i, p i = true := by
  apply Classical.byContradiction
  intro hn
  have : cnt p = 0 := cnt_zero (fun i => by
    cases hp : p i
    · rfl
    · exact absurd ⟨i, hp⟩ hn)
  omega

theorem cnt_unique {N : Nat} {p : Fin N → Bool} {c : Fin N} (hc : p c = true)
    (h : ∀ i, p i = true → i = c) : cnt p = 1 := by
  have : cnt p = fsum (fun i => if i = c then (fun _ => 1) i else 0) :=
    congrArg fsum (funext fun i => by
      by_cases hi : i = c
      · subst hi; simp [hc]
      · have : p i = false := by
          cases hp : p i
          · rfl
          · exact absurd (h i hp) hi
        simp [this, hi])
  rw [this, fsum_single]

theorem cnt_split {N : Nat} (p q : Fin N → Bool) :
    cnt p = cnt (fun i => p i && q i) + cnt (fun i => p i && !q i) := by
  unfold cnt
  rw [← fsum_add]
  exact congrArg fsum (funext fun i => by
    show ind (p i) = ind (p i && q i) + ind (p i && !q i)
    cases p i <;> cases q i <;> rfl)

theorem cnt_eq_one_point {N : Nat} (c : Fin N) : cnt (fun i => decide (i = c)) = 1 :=
  cnt_unique (c := c) (by simp) (fun i h => by simpa using h)

theorem two_le_cnt {N : Nat} {p : Fin N → Bool} {i j : Fin N} (hi : p i = true)
    (hj : p j = true) (hij : i ≠ j) : 2 ≤ cnt p := by
  rw [cnt_split p (fun w => decide (w = i))]
  have h1 : cnt (fun w => p w && decide (w = i)) = 1 :=
    cnt_unique (c := i) (by simp [hi]) (fun w h => by simp at h; exact h.2)
  have h2 : 1 ≤ cnt (fun w => p w && !decide (w = i)) :=
    cnt_pos (i := j) (by simp [hj]; exact fun e => hij e.symm)
  omega

theorem exists_two {N : Nat} {p : Fin N → Bool} (h : 2 ≤ cnt p) :
    ∃ i j, i ≠ j ∧ p i = true ∧ p j = true := by
  obtain ⟨i, hi⟩ := exists_of_cnt_pos (p := p) (by omega)
  rw [cnt_split p (fun w => decide (w = i))] at h
  have h1 : cnt (fun w => p w && decide (w = i)) ≤ 1 := by
    rw [← cnt_eq_one_point i]; exact cnt_le (fun w hw => by simp at hw ⊢; exact hw.2)
  obtain ⟨j, hj⟩ := exists_of_cnt_pos (p := fun w => p w && !decide (w = i)) (by omega)
  simp at hj
  exact ⟨i, j, fun e => hj.2 e.symm, hi, hj.1⟩

theorem eq_of_cnt_le_one {N : Nat} {p : Fin N → Bool} (h : cnt p ≤ 1) {i j : Fin N}
    (hi : p i = true) (hj : p j = true) : i = j :=
  Classical.byContradiction fun hij => by have := two_le_cnt hi hj hij; omega

/-- If `p ⊆ q` and `cnt q ≤ cnt p` then `q ⊆ p`. -/
theorem sub_of_cnt {N : Nat} {p q : Fin N → Bool} (hpq : ∀ i, p i = true → q i = true)
    (hc : cnt q ≤ cnt p) (i : Fin N) (hq : q i = true) : p i = true := by
  rw [cnt_split q p] at hc
  have e : cnt (fun w => q w && p w) = cnt p :=
    cnt_congr (fun w => by
      cases hp : p w
      · simp
      · simp [hpq w hp])
  have z : cnt (fun w => q w && !p w) = 0 := by omega
  have := cnt_eq_zero z i
  simp [hq] at this
  exact this

/-- Counting is invariant under an involution. -/
theorem cnt_invol {N : Nat} (phi : Fin N → Fin N) (hphi : ∀ x, phi (phi x) = x)
    (p : Fin N → Bool) : cnt p = cnt (fun w => p (phi w)) := by
  unfold cnt
  have e1 : fsum (fun z => ind (p z))
      = fsum (fun z => fsum (fun w => if w = phi z then ind (p z) else 0)) :=
    congrArg fsum (funext fun z => (fsum_single (fun _ => ind (p z)) (phi z)).symm)
  have e2 : ∀ w, fsum (fun z => if w = phi z then ind (p z) else 0) = ind (p (phi w)) := by
    intro w
    rw [← fsum_single (fun _ => ind (p (phi w))) (phi w)]
    refine congrArg fsum (funext fun z => ?_)
    by_cases hz : z = phi w
    · subst hz; simp [hphi]
    · have : w ≠ phi z := fun e => hz (by rw [e, hphi])
      simp [hz, this]
  rw [e1, fsum_comm]
  exact congrArg fsum (funext e2)

/-! ## Graphs and factorizations -/

/-- A symmetric irreflexive Boolean relation. -/
structure Simple {N : Nat} (R : Fin N → Fin N → Bool) : Prop where
  symm : ∀ x y, R x y = R y x
  irrefl : ∀ x, R x x = false

/-- `A_G = A_H A_K` entrywise: an edge `xz` of `G` has exactly one `h` with `H x h` and
`K h z`; a non-edge (including `x = z`) has none. -/
def IsProd {N : Nat} (G H K : Fin N → Fin N → Bool) : Prop :=
  ∀ x z, (G x z = true → ∃ h, H x h = true ∧ K h z = true) ∧
    (∀ h h', H x h = true → K h z = true → H x h' = true → K h' z = true → h = h') ∧
    (G x z = false → ∀ h, ¬ (H x h = true ∧ K h z = true))

/-- `G` has a matrix product factorization by simple graphs `H`, `K`. -/
def HasMPF {N : Nat} (G : Fin N → Fin N → Bool) : Prop :=
  ∃ H K : Fin N → Fin N → Bool, Simple H ∧ Simple K ∧ IsProd G H K

/-- A fixed-point-free involutory automorphism moving every vertex to a non-neighbour. -/
def GoodInvolution {N : Nat} (G : Fin N → Fin N → Bool) (phi : Fin N → Fin N) : Prop :=
  (∀ x, phi (phi x) = x) ∧ (∀ x y, G (phi x) (phi y) = G x y) ∧
    ∀ x, phi x ≠ x ∧ G x (phi x) = false

section Factor
variable {N : Nat} {G H K : Fin N → Fin N → Bool}

theorem path_adj (hP : IsProd G H K) {x h z : Fin N} (h1 : H x h = true) (h2 : K h z = true) :
    G x z = true := by
  cases hg : G x z
  · exact absurd ⟨h1, h2⟩ ((hP x z).2.2 hg h)
  · rfl

/-- Since `G` is symmetric, `(K, H)` is also a factorization. -/
theorem prod_swap (hG : Simple G) (hH : Simple H) (hK : Simple K) (hP : IsProd G H K) :
    IsProd G K H := by
  intro x z
  refine ⟨fun hg => ?_, fun h h' a b c d => ?_, fun hg h hh => ?_⟩
  · rw [hG.symm] at hg
    obtain ⟨h, h1, h2⟩ := (hP z x).1 hg
    exact ⟨h, by rw [hK.symm]; exact h2, by rw [hH.symm]; exact h1⟩
  · rw [hK.symm] at a c; rw [hH.symm] at b d
    exact (hP z x).2.1 h h' b a d c
  · rw [hG.symm] at hg
    exact (hP z x).2.2 hg h ⟨by rw [hH.symm]; exact hh.2, by rw [hK.symm]; exact hh.1⟩

theorem cnt_prod (hP : IsProd G H K) (x z : Fin N) :
    cnt (fun h => H x h && K h z) = ind (G x z) := by
  cases hg : G x z
  · apply cnt_zero; intro h
    cases h1 : H x h <;> cases h2 : K h z <;> try rfl
    exact absurd ⟨h1, h2⟩ ((hP x z).2.2 hg h)
  · obtain ⟨h0, h1, h2⟩ := (hP x z).1 hg
    exact cnt_unique (c := h0) (by simp [h1, h2]) (fun h hh => by
      simp at hh; exact (hP x z).2.1 h h0 hh.1 hh.2 h1 h2)

/-! ### Step 1: degrees -/

theorem degK_le (hG : Simple G) (hH : Simple H) (hK : Simple K) (hP : IsProd G H K)
    {x h : Fin N} (hxh : H x h = true) : cnt (K h) ≤ cnt (K x) := by
  have hP' := prod_swap hG hH hK hP
  have e1 : cnt (K h) = fsum (fun y => cnt (fun k => K h y && (K x k && H k y))) := by
    unfold cnt
    refine congrArg fsum (funext fun y => ?_)
    cases hy : K h y
    · show 0 = _
      exact (cnt_zero (fun k => rfl)).symm
    · have hg : G x y = true := path_adj hP hxh hy
      show 1 = cnt (fun k => true && (K x k && H k y))
      rw [cnt_congr (q := fun k => K x k && H k y) (fun k => by simp), cnt_prod hP' x y, hg]; rfl
  have e2 : ∀ k, cnt (fun y => K h y && (K x k && H k y)) ≤ ind (K x k) := by
    intro k
    cases hk : K x k
    · rw [cnt_zero (fun y => by simp)]; exact Nat.le_refl _
    · have : cnt (fun y => K h y && (true && H k y)) = cnt (fun y => H k y && K y h) :=
        cnt_congr (fun y => by rw [hK.symm h y]; cases H k y <;> cases K y h <;> rfl)
      rw [this, cnt_prod hP]; exact ind_le_one _
  rw [e1]
  unfold cnt
  rw [fsum_comm (fun y k => ind (K h y && (K x k && H k y)))]
  exact fsum_le e2

theorem degK_eq (hG : Simple G) (hH : Simple H) (hK : Simple K) (hP : IsProd G H K)
    {x h : Fin N} (hxh : H x h = true) : cnt (K h) = cnt (K x) :=
  Nat.le_antisymm (degK_le hG hH hK hP hxh) (degK_le hG hH hK hP (by rw [hH.symm]; exact hxh))

/-- `d_G = d_H d_K` pointwise. -/
theorem deg_mul (hG : Simple G) (hH : Simple H) (hK : Simple K) (hP : IsProd G H K)
    (x : Fin N) : cnt (G x) = cnt (H x) * cnt (K x) := by
  have e1 : cnt (G x) = fsum (fun z => fsum (fun h => ind (H x h && K h z))) := by
    unfold cnt
    exact congrArg fsum (funext fun z => (cnt_prod hP x z).symm)
  rw [e1, fsum_comm (fun z h => ind (H x h && K h z))]
  unfold cnt
  rw [← fsum_mul_right]
  refine congrArg fsum (funext fun h => ?_)
  cases hh : H x h
  · show fsum (fun z => ind (false && K h z)) = 0 * _
    rw [Nat.zero_mul]; exact cnt_zero (fun z => rfl)
  · show fsum (fun z => ind (true && K h z)) = 1 * _
    rw [Nat.one_mul]
    exact degK_eq hG hH hK hP hh

/-- Step 4: a factor that is a perfect matching gives a good involution. -/
theorem involution_of_matching (hG : Simple G) (hH : Simple H) (hK : Simple K)
    (hP : IsProd G H K) (h1 : ∀ x, cnt (H x) = 1) : ∃ phi, GoodInvolution G phi := by
  have ex : ∀ x, ∃ h, H x h = true := fun x => exists_of_cnt_pos (by rw [h1 x]; decide)
  obtain ⟨phi, hphi⟩ := Classical.axiomOfChoice ex
  have uniq : ∀ x h, H x h = true → h = phi x := fun x h hh =>
    eq_of_cnt_le_one (Nat.le_of_eq (h1 x)) hh (hphi x)
  have inv : ∀ x, phi (phi x) = x := fun x =>
    (uniq (phi x) x (by rw [hH.symm]; exact hphi x)).symm
  have kform : ∀ y z, K y z = G (phi y) z := by
    intro y z
    cases hg : G (phi y) z
    · cases hk : K y z
      · rfl
      · exact absurd ⟨by rw [hH.symm]; exact hphi y, hk⟩ ((hP (phi y) z).2.2 hg y)
    · obtain ⟨h, hh1, hh2⟩ := (hP (phi y) z).1 hg
      have : h = y := by rw [uniq _ _ hh1, inv]
      rw [← this]; exact hh2
  refine ⟨phi, inv, fun x y => ?_, fun x => ⟨fun e => ?_, ?_⟩⟩
  · rw [← kform, hK.symm, kform, inv, hG.symm]
  · have := hphi x; rw [e, hH.irrefl] at this; cases this
  · rw [hG.symm, ← kform, hK.irrefl]

/-- Step 4, converse (Akbari–Elahimanesh–Miraftab, Thm 3.4): a good involution gives
the factorization `H` = its matching, `A_K = P A_G`. -/
theorem mpf_of_involution (hG : Simple G) (phi : Fin N → Fin N)
    (hphi : GoodInvolution G phi) : HasMPF G := by
  obtain ⟨inv, aut, fp⟩ := hphi
  refine ⟨fun x y => decide (phi x = y), fun y z => G (phi y) z, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro x y
    by_cases h : phi x = y
    · have : phi y = x := by rw [← h, inv]
      simp [h, this]
    · have : phi y ≠ x := fun e => h (by rw [← e, inv])
      simp [h, this]
  · intro x; simp [(fp x).1]
  · intro y z
    show G (phi y) z = G (phi z) y
    rw [← aut (phi y) z, inv, hG.symm]
  · intro x
    show G (phi x) x = false
    rw [hG.symm]; exact (fp x).2
  · intro x z
    refine ⟨fun hg => ⟨phi x, by simp, by show G (phi (phi x)) z = true; rw [inv]; exact hg⟩,
      fun h h' a _ c _ => ?_, fun hg h hh => ?_⟩
    · simp at a c; rw [← a, ← c]
    · obtain ⟨a, b⟩ := hh
      simp at a; subst a
      change G (phi (phi x)) z = true at b
      rw [inv, hg] at b; cases b


end Factor
end AutoMath.QuadrangleMPF
