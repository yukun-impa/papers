import AutoMath.LatinSquareMPF

/-! # Finite obstruction for the cyclic square of order four (Init only)

Instead of testing a
fixed five rows, we supply two further indices for each possible pair of
rows at zero. Their local conditions alone contradict factorization.
Both the domains and the rejection tests are checked by kernel reduction. -/

namespace AutoMath.LatinSquareMPF.Four
open AutoMath.QuadrangleMPF

abbrev Row := Nat × Nat

def cyc (r c : Fin 4) := r + c
def target : Nat :=
  55035052243189975165082045361802363146314656530309051325272190165218945217950
def gm (x : Nat) := (target >>> (16 * x)) &&& 65535
def byteTable : Nat := 95125173855764218123276304889944061997689682402263585766959741291920687686033329201817409157123347502415384089435969498586180241031507595463600295898153685276653211633572815512294064538494957912327413386667662218713394765509704508661031522276467630197481635010039778342554499416459730172574551513689147646224

def popc (m : Nat) : Nat :=
  ((byteTable >>> (4 * (m &&& 255))) &&& 15) + ((byteTable >>> (4 * ((m >>> 8) &&& 255))) &&& 15)

/-- Subsets of size `n` of the low `i` bits of `c`. -/
def sub : Nat → Nat → Nat → List Nat
  | 0, _, n => if n == 0 then [0] else []
  | _ + 1, _, 0 => [0]
  | i + 1, c, n + 1 =>
    if c.testBit i then sub i c (n + 1) ++ (sub i c n).map (· + 2 ^ i) else sub i c (n + 1)

def cm : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | i + 1, h, acc => cm i h (if h.testBit i then acc &&& gm i else acc)

def domain (a b : Nat) : List Row :=
  (sub 16 65535 a).flatMap fun h => (sub 16 (cm 16 h 65535) b).map (fun k => (h,k))

def free (x : Nat) (r : Row) : Bool := !(r.1.testBit x || r.2.testBit x)

def compat (i : Nat) (r : Row) (j : Nat) (s : Row) : Bool :=
  (r.1.testBit j == s.1.testBit i) &&
  (r.2.testBit j == s.2.testBit i) &&
  (popc (r.1 &&& s.2) == ((gm i).testBit j).toNat) &&
  (popc (r.2 &&& s.1) == ((gm i).testBit j).toNat) &&
  (popc (r.1 &&& gm j) == popc (s.1 &&& gm i)) &&
  (popc (r.2 &&& gm j) == popc (s.2 &&& gm i))

def reject (D : List Row) (r : Row) (j k : Nat) : Bool :=
  !free 0 r || (j < 16 && k < 16 &&
    !D.any (fun s => compat 0 r j s && free j s &&
      D.any (fun t => compat 0 r k t && free k t && compat j s k t)))

def audit (D : List Row) : List Row → List Row → Bool
  | [], _ => true
  | r :: rs, (j,k) :: js => reject D r j k && audit D rs js
  | _ :: _, [] => false

/-- `encN n f` has bit `i` equal to `f i` for `i < n`. -/
def encN : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n + 1, f => (f 0).toNat + 2 * encN n (fun i => f (i + 1))

theorem testBit_encN (n : Nat) (f : Nat → Bool) (i : Nat) :
    (encN n f).testBit i = (decide (i < n) && f i) := by
  induction n generalizing f i with
  | zero => simp [encN]
  | succ n ih =>
    cases i with
    | zero =>
      rw [Nat.testBit_zero]; cases h : f 0 <;> simp [encN, h, Nat.add_mul_mod_self_left]
    | succ i =>
      rw [Nat.testBit_succ]
      have : ((f 0).toNat + 2 * encN n (fun i => f (i + 1))) / 2 = encN n (fun i => f (i + 1)) := by
        cases f 0 <;> simp <;> omega
      simp only [encN, this, ih]
      simp

theorem encN_lt (n : Nat) (f : Nat → Bool) : encN n f < 2 ^ n := by
  induction n generalizing f with
  | zero => simp [encN]
  | succ n ih =>
    have := ih (fun i => f (i + 1)); simp only [encN, Nat.pow_succ]; cases f 0 <;> simp <;> omega

theorem testBit_255 (i : Nat) : (255 : Nat).testBit i = decide (i < 8) := by
  rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.testBit_two_pow_sub_one]

theorem sum_split (f : Nat → Nat) (n : Nat) :
    sumN f (8+n) = sumN f 8 + sumN (fun i => f (8+i)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change sumN f (8+n) + f (8+n) = sumN f 8 + (sumN (fun i => f (8+i)) n + f (8+n))
    rw [ih, Nat.add_assoc]

theorem popc_eq (m : Nat) : popc m = sumN (fun i => ind (m.testBit i)) 16 := by
  have tbl : ∀ b : Fin 256, (byteTable >>> (4 * b.val)) &&& 15 =
      sumN (fun i => ind (b.val.testBit i)) 8 := by decide +kernel
  have lo : m &&& 255 < 256 := Nat.and_lt_two_pow (n := 8) m (by decide)
  have hi : (m >>> 8) &&& 255 < 256 := Nat.and_lt_two_pow (n := 8) _ (by decide)
  unfold popc
  rw [tbl ⟨_, lo⟩, tbl ⟨_, hi⟩, show 16 = 8 + 8 from rfl, sum_split]
  congr 1
  · apply sumN_congr
    intro i h
    simp [Nat.testBit_and, testBit_255, h]
  · apply sumN_congr
    intro i h
    simp [Nat.testBit_and, testBit_255, h, Nat.testBit_shiftRight, Nat.add_comm]

theorem lt_of_false {m i : Nat} (h : m < 2 ^ (i + 1)) (hb : m.testBit i = false) :
    m < 2 ^ i := by
  apply Classical.byContradiction
  intro hc
  have h1 : m - 2 ^ i < 2 ^ i := by rw [Nat.pow_succ] at h; omega
  have h2 := Nat.testBit_two_pow_add_eq (m - 2 ^ i) i
  rw [Nat.testBit_lt_two_pow h1, show 2 ^ i + (m - 2 ^ i) = m by omega] at h2
  simp [hb] at h2

theorem zero_of_sum {m i : Nat} (h : m < 2 ^ i)
    (z : sumN (fun j => ind (m.testBit j)) i = 0) : m = 0 := by
  induction i with
  | zero => simp at h; omega
  | succ i ih =>
    rw [sumN] at z
    have e : m.testBit i = false := by cases he : m.testBit i <;> simp [he] at z ⊢
    exact ih (lt_of_false h e) (by omega)

theorem sub_complete (c : Nat) : ∀ (i n m : Nat), m < 2 ^ i → (∀ j, m.testBit j → c.testBit j) →
    sumN (fun j => ind (m.testBit j)) i = n → m ∈ sub i c n := by
  intro i
  induction i with
  | zero =>
    intro n m hm _ hn
    simp [sumN] at hm hn
    subst m; subst n; simp [sub]
  | succ i ih =>
    intro n m hm hc hn
    cases n with
    | zero =>
      have := zero_of_sum hm hn
      simp [this, sub]
    | succ n =>
      rw [sumN] at hn
      simp only [sub]
      cases hbit : m.testBit i with
      | false =>
        have hm' := lt_of_false hm hbit
        have := ih (n + 1) m hm' hc (by simpa [hbit] using hn)
        split <;> simp [this]
      | true =>
        rw [ite_eq_left (hc i hbit)]
        have hge := Nat.ge_two_pow_of_testBit hbit
        have hlt : m - 2 ^ i < 2 ^ i := by rw [Nat.pow_succ] at hm; omega
        have hbits : ∀ j < i, (m - 2 ^ i).testBit j = m.testBit j := by
          intro j hj
          have := Nat.testBit_two_pow_add_gt hj (m - 2 ^ i)
          rw [show 2 ^ i + (m - 2 ^ i) = m by omega] at this
          exact this.symm
        have hrest : m - 2 ^ i ∈ sub i c n := by
          apply ih n _ hlt
          · intro j hj
            by_cases hji : j < i
            · rw [hbits j hji] at hj; exact hc j hj
            · have hl := Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide : 0 < 2)
                (by omega : i ≤ j))
              rw [Nat.testBit_lt_two_pow hl] at hj
              contradiction
          · rw [sumN_congr (g := fun j => ind (m.testBit j)) i
              (fun j hj => congrArg ind (hbits j hj))]
            simpa [hbit] using hn
        exact List.mem_append_right _ (List.mem_map.mpr ⟨_, hrest, by omega⟩)

theorem testBit_cm : ∀ (i h acc s : Nat),
    (cm i h acc).testBit s = true ↔
      (acc.testBit s = true ∧ ∀ t < i, h.testBit t = true → (gm t).testBit s = true) := by
  intro i
  induction i with
  | zero => intro h acc s; simp [cm]
  | succ i ih =>
    intro h acc s
    rw [cm, ih]
    constructor
    · rintro ⟨h1, h2⟩
      split at h1
      · rw [Nat.testBit_and, Bool.and_eq_true] at h1
        refine ⟨h1.1, fun t ht hbt => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
        · exact h2 t ht hbt
        · exact h1.2
      · refine ⟨h1, fun t ht hbt => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
        · exact h2 t ht hbt
        · contradiction
    · rintro ⟨h1, h2⟩
      refine ⟨?_, fun t ht hbt => h2 t (by omega) hbt⟩
      split
      · rw [Nat.testBit_and, h1, h2 i (by omega) ‹_›]; rfl
      · exact h1

abbrev V := Fin 16
abbrev Graph := V → V → Bool

def mask (p : V → Bool) := encN 16 (fun i => if h : i < 16 then p ⟨i,h⟩ else false)

theorem bit_mask (p : V → Bool) (i : V) : (mask p).testBit i.val = p i := by
  simp [mask, testBit_encN, i.isLt]

theorem mask_lt (p : V → Bool) : mask p < 2 ^ 16 := encN_lt _ _

theorem bit_gm : ∀ i j : V, (gm i.val).testBit j.val = latinGraph cyc i j := by decide +kernel

theorem mask_sum (p : V → Bool) :
    sumN (fun i => ind ((mask p).testBit i)) 16 = cnt p := by
  apply sumN_congr
  intro i hi
  rw [ext_lt _ hi]
  exact congrArg ind (bit_mask p ⟨i,hi⟩)

theorem pop_and (p q : V → Bool) (m : Nat) (bits : ∀ j : V, m.testBit j.val = q j) :
    popc (mask p &&& m) = cnt (fun w => p w && q w) := by
  rw [popc_eq]
  apply sumN_congr
  intro i hi
  rw [ext_lt _ hi, Nat.testBit_and]
  have h : (mask p).testBit i = p ⟨i,hi⟩ := bit_mask p ⟨i,hi⟩
  have e : m.testBit i = q ⟨i,hi⟩ := bits ⟨i,hi⟩
  rw [h,e]

theorem in_sub {p : V → Bool} {c a : Nat} (degree : cnt p = a)
    (inc : ∀ j : V, p j = true → c.testBit j.val = true) : mask p ∈ sub 16 c a := by
  apply sub_complete _ _ _ _ (mask_lt _) _ ((mask_sum p).trans degree)
  intro j hj
  by_cases h : j < 16
  · exact inc ⟨j,h⟩ ((bit_mask p ⟨j,h⟩).symm.trans hj)
  · simp [mask, testBit_encN, h] at hj

theorem allBits : ∀ j : V, (65535 : Nat).testBit j.val = true := by decide +kernel

variable {H K G : Graph}

def rows (H K : Graph) (i : V) : Row := (mask (H i), mask (K i))

theorem in_domain (hH : Simple H) (hp : IsProd (latinGraph cyc) H K) {a b : Nat}
    (ha : ∀ i, cnt (H i) = a) (hb : ∀ i, cnt (K i) = b) (i : V) :
    rows H K i ∈ domain a b := by
  apply List.mem_flatMap.mpr
  refine ⟨_, in_sub (ha i) (fun j _ => allBits j), List.mem_map.mpr ⟨mask (K i), ?_, rfl⟩⟩
  apply in_sub (hb i)
  intro j hj
  apply (testBit_cm _ _ _ _).mpr
  refine ⟨allBits j, fun t ht hbit => ?_⟩
  have edge : H i ⟨t, ht⟩ = true := (bit_mask (H i) ⟨t, ht⟩).symm.trans hbit
  exact (bit_gm ⟨t, ht⟩ j).trans (path_adj hp ((hH.symm _ _).trans edge) hj)

/-- H commutes with G. Count H-K-H walks, using symmetry of K in the middle. -/
theorem commute (hK : Simple K) (hp : IsProd G H K) (x y : V) :
    cnt (fun t => H x t && G y t) = cnt (fun t => H y t && G x t) := by
  have expand (i j t : V) : ind (H i t && G j t) =
      fsum (fun u => ind (H i t && (H j u && K u t))) := by
    cases H i t
    · simp [fsum_const]
    · simp only [Bool.true_and]
      exact (cnt_prod hp j t).symm
  unfold cnt
  rw [fsum_congr (expand x y), fsum_congr (expand y x), fsum_comm]
  apply fsum_congr
  intro t
  apply fsum_congr
  intro u
  rw [hK.symm]
  simp only [Bool.and_left_comm]

theorem compat_rows (hG : Simple (latinGraph cyc)) (hH : Simple H) (hK : Simple K)
    (hp : IsProd (latinGraph cyc) H K) (i j : V) :
    compat i.val (rows H K i) j.val (rows H K j) = true := by
  have swap := prod_swap hG hH hK hp
  have cross {B C : Graph} (hc : Simple C) (prod : IsProd (latinGraph cyc) B C) :
      popc (mask (B i) &&& mask (C j)) = ((gm i.val).testBit j.val).toNat := by
    rw [pop_and _ _ _ (bit_mask (C j)), bit_gm]
    have e : cnt (fun w => B i w && C j w) = ind (latinGraph cyc i j) :=
      (cnt_congr (fun w => congrArg (Bool.and (B i w)) (hc.symm j w))).trans (cnt_prod prod i j)
    rw [e]
    cases latinGraph cyc i j <;> rfl
  have same {B C : Graph} (hc : Simple C) (prod : IsProd (latinGraph cyc) B C) :
      popc (mask (B i) &&& gm j.val) = popc (mask (B j) &&& gm i.val) := by
    rw [pop_and _ _ _ (bit_gm j), pop_and _ _ _ (bit_gm i), commute hc prod]
  simp only [compat, rows, Bool.and_eq_true, beq_iff_eq, bit_mask]
  exact ⟨⟨⟨⟨⟨hH.symm i j, hK.symm i j⟩, cross hK hp⟩, cross hH swap⟩, same hK hp⟩, same hH swap⟩

theorem hit_of_audit {D R J : List Row} (pass : audit D R J = true) {r} (mem : r ∈ R) :
    ∃ j k, reject D r j k = true := by
  induction R generalizing J with
  | nil => contradiction
  | cons x xs ih =>
    cases J with
    | nil => simp [audit] at pass
    | cons jk js =>
      simp only [audit, Bool.and_eq_true] at pass
      rcases List.mem_cons.mp mem with e | h
      · exact ⟨jk.1, jk.2, e.symm ▸ pass.1⟩
      · exact ih pass.2 h

theorem no_pair {a b : Nat} (hG : Simple (latinGraph cyc)) (hH : Simple H) (hK : Simple K)
    (hp : IsProd (latinGraph cyc) H K) (ha : ∀ i, cnt (H i) = a) (hb : ∀ i, cnt (K i) = b)
    {D J} (dom : domain a b = D) (test : audit D D J = true) : False := by
  have mem (i : V) : rows H K i ∈ D := dom ▸ in_domain hH hp ha hb i
  have valid (i : V) : free i.val (rows H K i) = true := by
    simp [free, rows, bit_mask, hH.irrefl, hK.irrefl]
  have ok := compat_rows hG hH hK hp
  obtain ⟨j,k,rej⟩ := hit_of_audit test (mem 0)
  have v0 : free 0 (rows H K 0) = true := valid 0
  simp only [reject, v0, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true'] at rej
  let u : V := ⟨j, rej.1.1⟩
  let v : V := ⟨k, rej.1.2⟩
  have h := rej.2
  apply Bool.false_ne_true
  rw [← h]
  exact List.any_eq_true.mpr ⟨_, mem u, (Bool.and_eq_true _ _).mpr
    ⟨(Bool.and_eq_true _ _).mpr ⟨ok 0 u, valid u⟩, List.any_eq_true.mpr ⟨_, mem v,
      (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨ok 0 v, valid v⟩, ok u v⟩⟩⟩⟩

end AutoMath.LatinSquareMPF.Four
