import AutoMath.TriangularStripNineLeftSpec

/-!
# Width-9 decoder: the right end (`RightSpec`) and T1

Mirror image of `TriangularStripNineLocal`, `...Charge`, `...LeftCol`, `...LeftE`
and `...LeftSpec` at the right end cells `(8,k)` (columns `8,7,6` for `0,1,2`,
end mask bit `256` for bit `1`).  Column `8` is even, so the mirror is exact.
Ends with `right_spec : RightSpec` and the unconditional
`t1 : 8708 ^ n ≤ 39323 * dotVec (pats n) xw (matVec (pats n) (Aof (stripLists 8 n) 8 n 0) xw)`
for `n ≥ 1`.  Init only.  See research/notes/f0e65164b56e.md.
-/

namespace AutoMath.TriangularStripNine

open AutoMath.TriangularStripChain
open AutoMath.TriangularWeightedCompletion
open AutoMath.TriangularCompletionFibre
open AutoMath.TriangularStripShift
open AutoMath.TriangularStripTransfer
open AutoMath.TriangularStripSymmetry

/-! ### Local criteria at `(8,k)` -/

/-- Occupied neighbours of `(7,k)` other than an occupied `(8,k)`. -/
theorem domR_at_k {n : Nat} {S : Cell → Bool} (hV : StripValid 8 n 0 S) {k : Nat}
    (hs : S (8, k) = true) :
    (∃ u, S u = true ∧ u ≠ (8, k) ∧ adj u (7, k)) ↔
      (S (6, k) = true ∨ (0 < k ∧ (S (7, k - 1) = true ∨ S (6, k - 1) = true))) := by
  constructor
  · rintro ⟨⟨y, m⟩, hu, hne, ha⟩
    rw [adj_cell] at ha
    have hy0 := (hV.supp _ hu).2.1
    have hy : y = 8 ∨ y = 7 ∨ y = 6 := by
      have : y ≤ 8 := hy0
      omega
    rcases hy with rfl | rfl | rfl <;>
    · have hm : m = k ∨ m = k + 1 ∨ m + 1 = k := by omega
      rcases hm with rfl | rfl | rfl <;>
      first
        | exact absurd ((adj_cell _ _ _ _).mpr (by omega)) (hV.indep _ _ hs hu)
        | exact absurd rfl hne
        | exact Or.inl hu
        | exact Or.inr ⟨by omega, Or.inl (by simpa using hu)⟩
        | exact Or.inr ⟨by omega, Or.inr (by simpa using hu)⟩
        | (exfalso; omega)
  · rintro (h | ⟨hk, h | h⟩)
    · exact ⟨(6, k), h, by simp, (adj_cell _ _ _ _).mpr (by omega)⟩
    · exact ⟨(7, k - 1), h, by simp, (adj_cell _ _ _ _).mpr (by omega)⟩
    · exact ⟨(6, k - 1), h, by simp, (adj_cell _ _ _ _).mpr (by omega)⟩

/-- Occupied neighbours of `(7,k+1)` other than an occupied `(8,k)`. -/
theorem domR_at_k1 {n : Nat} {S : Cell → Bool} (hV : StripValid 8 n 0 S) {k : Nat}
    (hs : S (8, k) = true) :
    (∃ u, S u = true ∧ u ≠ (8, k) ∧ adj u (7, k + 1)) ↔
      (S (6, k) = true ∨ S (6, k + 1) = true ∨ S (7, k + 2) = true) := by
  constructor
  · rintro ⟨⟨y, m⟩, hu, hne, ha⟩
    rw [adj_cell] at ha
    have hy0 := (hV.supp _ hu).2.1
    have hy : y = 8 ∨ y = 7 ∨ y = 6 := by
      have : y ≤ 8 := hy0
      omega
    rcases hy with rfl | rfl | rfl <;>
    · have hm : m = k ∨ m = k + 1 ∨ m = k + 2 := by omega
      rcases hm with rfl | rfl | rfl <;>
      first
        | exact absurd ((adj_cell _ _ _ _).mpr (by omega)) (hV.indep _ _ hs hu)
        | exact absurd rfl hne
        | exact Or.inl hu
        | exact Or.inr (Or.inl hu)
        | exact Or.inr (Or.inr hu)
        | (exfalso; omega)
  · rintro (h | h | h)
    · exact ⟨(6, k), h, by simp, (adj_cell _ _ _ _).mpr (by omega)⟩
    · exact ⟨(6, k + 1), h, by simp, (adj_cell _ _ _ _).mpr (by omega)⟩
    · exact ⟨(7, k + 2), h, by simp, (adj_cell _ _ _ _).mpr (by omega)⟩

/-- **Local redundancy criterion at a right end cell** (`d = 8`, `j = 0`):
`(8,k)` is redundant iff `(7,k)` and (if it exists) `(7,k+1)` keep a dominator. -/
theorem redB_right8 {n : Nat} {S : Cell → Bool} (hV : StripValid 8 n 0 S) {k : Nat}
    (hk : k < n) (hs : S (8, k) = true) :
    redB 8 n 0 S (8, k) = true ↔
      (S (6, k) = true ∨ (0 < k ∧ (S (7, k - 1) = true ∨ S (6, k - 1) = true))) ∧
      (n ≤ k + 1 ∨ S (6, k) = true ∨ S (6, k + 1) = true ∨ S (7, k + 2) = true) := by
  rw [redB_iff hV hs (Or.inr rfl)]
  constructor
  · intro h
    refine ⟨(domR_at_k hV hs).mp
      (h (7, k) (mem_interiorCells_iff.mpr ⟨(by show 0 < 7; decide), (by show 7 < 8; decide), hk⟩)
        ((adj_cell _ _ _ _).mpr (by omega))), ?_⟩
    by_cases hk1 : n ≤ k + 1
    · exact Or.inl hk1
    · exact Or.inr ((domR_at_k1 hV hs).mp
        (h (7, k + 1) (mem_interiorCells_iff.mpr ⟨(by show 0 < 7; decide), (by show 7 < 8; decide), by show k + 1 < n; omega⟩)
          ((adj_cell _ _ _ _).mpr (by omega))))
  · rintro ⟨h1, h2⟩ v hv hsv
    have hvi := mem_interiorCells_iff.mp hv
    rcases right_int_nbr hvi.2.1 hsv with rfl | rfl
    · exact (domR_at_k hV hs).mpr h1
    · rcases h2 with h2 | h2
      · exact absurd hvi.2.2 (by show ¬ (k + 1 < n); omega)
      · exact (domR_at_k1 hV hs).mpr h2

/-- **Local uncovered criterion at a right end cell** (`d = 8`, `j = 0`). -/
theorem uncovB_right8 {n : Nat} {S : Cell → Bool} (hV : StripValid 8 n 0 S) (k : Nat) :
    uncovB 8 n 0 S (8, k) = true ↔
      S (8, k) = false ∧ S (8, k + 1) = false ∧ (0 < k → S (8, k - 1) = false) ∧
        S (7, k) = false ∧ S (7, k + 1) = false := by
  rw [uncovB_iff hV]
  constructor
  · rintro ⟨h0, h⟩
    have nb : ∀ u, adj u (8, k) → S u = false := fun u hu => by
      cases e : S u
      · rfl
      · exact absurd hu (h u e)
    refine ⟨h0, nb _ ((adj_cell _ _ _ _).mpr (by omega)), fun hk => nb _
      ((adj_cell _ _ _ _).mpr (by omega)), nb _ ((adj_cell _ _ _ _).mpr (by omega)),
      nb _ ((adj_cell _ _ _ _).mpr (by omega))⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩
    refine ⟨h0, fun ⟨y, m⟩ hu ha => ?_⟩
    rw [adj_cell] at ha
    have hy8 : y ≤ 8 := (hV.supp _ hu).2.1
    have hc : (y = 8 ∧ m = k + 1) ∨ (y = 8 ∧ m + 1 = k) ∨ (y = 7 ∧ m = k) ∨
        (y = 7 ∧ m = k + 1) := by omega
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hu] at h1; exact Bool.noConfusion h1
    · have := h2 (by omega)
      simp only [Nat.add_sub_cancel] at this
      rw [hu] at this; exact Bool.noConfusion this
    · rw [hu] at h3; exact Bool.noConfusion h3
    · rw [hu] at h4; exact Bool.noConfusion h4


/-! ### Bit 8 of the state -/

theorem b256_key (x : Nat) : x &&& 256 = if x.testBit 8 = true then 256 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_two_pow]
  by_cases hi : 8 = i
  · subst hi
    cases h : x.testBit 8 <;> simp <;> decide
  · have h256 : Nat.testBit 256 i = false := by
      rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_two_pow]; simp [hi]
    cases h : x.testBit 8 <;> simp [hi, h256]

theorem b256_ne (x : Nat) : (x &&& 256 != 0) = x.testBit 8 := by
  rw [b256_key]; cases x.testBit 8 <;> decide

theorem b256_eq (x : Nat) : (x &&& 256 == 0) = !x.testBit 8 := by
  rw [b256_key]; cases x.testBit 8 <;> decide

theorem down_b8_all : ∀ r, r < 512 → (down r).testBit 8 = r.testBit 8 := by
  decide +kernel

theorem sh_b8_all : ∀ s, s < 512 → (sh s).testBit 8 = (s.testBit 8 || s.testBit 7) := by
  decide +kernel

theorem endsM_b8 : endsM.testBit 8 = true := by decide

theorem endFac_right_eq {m f h s : Nat} (hs : s < 512) :
    endFac m f h s 256 =
      if (m.testBit 8 && !s.testBit 8 && !s.testBit 7) = true then 15
      else if ((s.testBit 8 && s.testBit 6) || (f.testBit 8 && s.testBit 6) ||
          (h.testBit 8 && s.testBit 7)) = true then 8
      else 17 := by
  obtain ⟨_, _, e1, e2⟩ := endAt_bits_all s hs
  simp only [endFac, b256_ne, b256_eq, Nat.testBit_and, Nat.testBit_or, e1, e2, Bool.not_or,
    Bool.and_assoc]

theorem colW_right {s : Nat} : colW s 256 = if s.testBit 8 = true then 1 else 2 := by
  unfold colW
  rw [b256_eq]
  cases s.testBit 8 <;> rfl

theorem nM_b8 {r s : Nat} (hr : r < 512) (hs : s < 512) :
    (nM r s).testBit 8 = !(r.testBit 8 || s.testBit 8 || s.testBit 7) := by
  rw [nM_bit (by decide), down_b8_all r hr, sh_b8_all s hs, Bool.or_assoc]

theorem nF_b8 {r s : Nat} (hr : r < 512) (hs : s < 512) :
    (nF r s).testBit 8 = (s.testBit 8 && (r.testBit 7 || r.testBit 6) && !s.testBit 6) := by
  obtain ⟨_, _, e1, e2⟩ := endAt_bits_all r hr
  obtain ⟨_, _, _, e4⟩ := endAt_bits_all s hs
  simp only [nF, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, full_bit, endsM_b8, e1, e2, e4]
  cases s.testBit 8 <;> cases s.testBit 6 <;> cases r.testBit 7 <;> cases r.testBit 6 <;> decide

theorem nH_b8 {f s : Nat} (hs : s < 512) :
    (nH f s).testBit 8 = (f.testBit 8 && !s.testBit 6) := by
  obtain ⟨_, _, _, e2⟩ := endAt_bits_all s hs
  simp only [nH, Nat.testBit_and, Nat.testBit_xor, full_bit, e2]
  cases f.testBit 8 <;> cases s.testBit 6 <;> decide

def mB8 (w : List Nat) (k : Nat) : Bool := (stAt startSt w k).m.testBit 8
def fB8 (w : List Nat) (k : Nat) : Bool := (stAt startSt w k).f.testBit 8
def hB8 (w : List Nat) (k : Nat) : Bool := (stAt startSt w k).h.testBit 8
def Aq8 (w : List Nat) (k : Nat) : Bool := mB8 w k && !bb w 8 k && !bb w 7 k
def B08 (w : List Nat) (k : Nat) : Bool := bb w 8 k && bb w 6 k
def Bf8 (w : List Nat) (k : Nat) : Bool := fB8 w k && bb w 6 k
def Bh8 (w : List Nat) (k : Nat) : Bool := hB8 w k && bb w 7 k

def chR (w : List Nat) (k j : Nat) : Bool :=
  decide (k < w.length) &&
    ((Aq8 w k && decide (j + 1 = k)) || (!Aq8 w k && B08 w k && decide (j = k)) ||
      (!Aq8 w k && Bf8 w k && decide (j + 1 = k)) || (!Aq8 w k && Bh8 w k && decide (j + 2 = k)))

def ER (w : List Nat) (k : Nat) : Nat :=
  if k < w.length then
    endFac (stAt startSt w k).m (stAt startSt w k).f (stAt startSt w k).h (w.getD k 0) 256
  else 17

def FR (w : List Nat) (j : Nat) : Nat := factor 8 w.length 0 (decode w) (0 * 8 + 8, j)

def cprodR : List Nat → Nat
  | [] => 1
  | s :: w => colW s 256 * cprodR w

def eprodR : St → List Nat → Nat
  | _, [] => 1
  | q, s :: w => endFac q.m q.f q.h s 256 * eprodR (q.next s) w

theorem rprod_split : ∀ (q : St) (w : List Nat), rprod q w = cprodR w * eprodR q w
  | _, [] => rfl
  | q, s :: w => by
    show colW s 256 * endFac q.m q.f q.h s 256 * rprod (q.next s) w =
      colW s 256 * cprodR w * (endFac q.m q.f q.h s 256 * eprodR (q.next s) w)
    rw [rprod_split (q.next s) w]
    exact Nat.mul_mul_mul_comm _ _ _ _

theorem cprodR_eq : ∀ w : List Nat, cprodR w = 2 ^ numF (w.map fun s => s.testBit 8)
  | [] => rfl
  | s :: w => by
    simp only [cprodR, List.map_cons, colW_right]
    rw [cprodR_eq w]
    cases s.testBit 8
    · simp [numF, Nat.pow_succ, Nat.mul_comm]
    · simp [numF]

theorem eprodR_eq : ∀ (q : St) (w : List Nat), eprodR q w =
    prodR (fun k => if k < w.length then
      endFac (stAt q w k).m (stAt q w k).f (stAt q w k).h (w.getD k 0) 256 else 17) w.length
  | _, [] => rfl
  | q, s :: w => by
    show endFac q.m q.f q.h s 256 * eprodR (q.next s) w = _
    rw [eprodR_eq (q.next s) w, List.length_cons, prodR_succ_left]
    rw [if_pos (Nat.zero_lt_succ _)]
    congr 1
    apply prodR_congr
    intro j hj
    rw [if_pos hj, if_pos (by omega)]
    rfl

theorem rightW_eq (n : Nat) (S : Cell → Bool) :
    rightW 8 n 0 S = prodR (fun j => factor 8 n 0 S (0 * 8 + 8, j)) n := by
  unfold rightW colCells
  rw [prodOver_map, prodOver_range]

def RightESpec : Prop :=
  ∀ w : List Nat, Run startSt w → 8 * eprodR startSt w ≤ 17 * rightW 8 w.length 0 (decode w)

section
variable {w : List Nat} (hw : Run startSt w)
include hw

theorem xw_colPat_right :
    xw (colPat w.length (decode w) (0 * 8 + 8)) = cprodR w := by
  have hV := decode_valid hw
  have hnt : noTT (colPat w.length (decode w) (0 * 8 + 8)) = true := by
    apply noTT_of
    intro k h1 h2
    rw [colPat_getD, Bool.and_eq_true] at h1 h2
    exact hV.indep (8, k) (8, k + 1) h1.2 h2.2 ((adj_cell _ _ _ _).mpr (by omega))
  have hc : colPat w.length (decode w) (0 * 8 + 8) = w.map fun s => s.testBit 8 := by
    unfold colPat
    rw [← range_map_getD (fun s => s.testBit 8) w]
    apply List.map_congr_left
    intro k _
    exact decode_eq hw 8 k
  unfold xw
  rw [if_pos hnt, cprodR_eq, hc]

theorem mB8_succ {i : Nat} (hi : i < w.length) :
    mB8 w (i + 1) = !(pb w i 8 || bb w 8 i || bb w 7 i) := by
  unfold mB8 pb bb
  rw [M_succ hi, nM_b8 (P_lt hw i (by omega)) (row_lt hw i)]

theorem fB8_succ {i : Nat} (hi : i < w.length) :
    fB8 w (i + 1) = (bb w 8 i && (pb w i 7 || pb w i 6) && !bb w 6 i) := by
  have e : (stAt startSt w (i + 1)).f = nF (stAt startSt w i).r (w.getD i 0) := by
    rw [stAt_succ _ _ _ hi]; rfl
  unfold fB8 pb bb
  rw [e, nF_b8 (P_lt hw i (by omega)) (row_lt hw i)]

theorem hB8_succ {i : Nat} (hi : i < w.length) : hB8 w (i + 1) = (fB8 w i && !bb w 6 i) := by
  have e : (stAt startSt w (i + 1)).h = nH (stAt startSt w i).f (w.getD i 0) := by
    rw [stAt_succ _ _ _ hi]; rfl
  unfold hB8 fB8 bb
  rw [e, nH_b8 (row_lt hw i)]

omit hw in
theorem mfh8_zero : mB8 w 0 = false ∧ fB8 w 0 = false ∧ hB8 w 0 = false := by
  unfold mB8 fB8 hB8
  rw [stAt_zero]; decide

theorem EL8_walk {k : Nat} (hk : k < w.length) :
    ER w k = if Aq8 w k = true then 15 else
      if (B08 w k || Bf8 w k || Bh8 w k) = true then 8 else 17 := by
  unfold ER
  rw [if_pos hk, endFac_right_eq (row_lt hw k)]
  rfl

theorem nvert8 {k : Nat} (h1 : bb w 8 k = true) (h2 : bb w 8 (k + 1) = true) : False := by
  apply (decode_valid hw).indep (8, k) (8, k + 1)
  · rw [dq hw]; exact h1
  · rw [dq hw]; exact h2
  · exact (adj_cell _ _ _ _).mpr (by omega)

end

section
variable {w : List Nat} (hw : Run startSt w)
include hw

theorem fB8_spec {k : Nat} (hk : k < w.length) (h : fB8 w k = true) :
    ∃ i, k = i + 2 ∧ bb w 8 (i + 1) = true ∧ (bb w 7 i = true ∨ bb w 6 i = true) ∧
      bb w 6 (i + 1) = false := by
  cases k with
  | zero => rw [(mfh8_zero (w := w)).2.1] at h; cases h
  | succ j =>
    rw [fB8_succ hw (by omega)] at h
    cases j with
    | zero => simp [pb_zero] at h
    | succ i =>
      rw [pb_succ (by omega), pb_succ (by omega)] at h
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
      exact ⟨i, rfl, h.1.1, h.1.2, h.2⟩

theorem hB8_spec {k : Nat} (hk : k < w.length) (h : hB8 w k = true) :
    ∃ i, k = i + 3 ∧ bb w 8 (i + 1) = true ∧ (bb w 7 i = true ∨ bb w 6 i = true) ∧
      bb w 6 (i + 1) = false ∧ bb w 6 (i + 2) = false := by
  cases k with
  | zero => rw [(mfh8_zero (w := w)).2.2] at h; cases h
  | succ j =>
    rw [hB8_succ hw (by omega)] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨i, rfl, a, b, c⟩ := fB8_spec hw (by omega) h.1
    exact ⟨i, rfl, a, b, c, h.2⟩

theorem mB8_spec {k : Nat} (hk : k < w.length) (h : mB8 w k = true) :
    ∃ i, k = i + 1 ∧ bb w 8 i = false ∧ bb w 7 i = false ∧
      (∀ i', i = i' + 1 → bb w 8 i' = false) := by
  cases k with
  | zero => rw [(mfh8_zero (w := w)).1] at h; cases h
  | succ j =>
    rw [mB8_succ hw (by omega)] at h
    simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at h
    refine ⟨j, rfl, h.1.2, h.2, fun i' hi' => ?_⟩
    subst hi'
    rw [pb_succ (by omega)] at h
    exact h.1.1

theorem chR_cases {k j : Nat} (h : chR w k j = true) : k < w.length ∧
    ((Aq8 w k = true ∧ j + 1 = k) ∨ (Aq8 w k = false ∧ B08 w k = true ∧ j = k) ∨
      (Aq8 w k = false ∧ Bf8 w k = true ∧ j + 1 = k) ∨
      (Aq8 w k = false ∧ Bh8 w k = true ∧ j + 2 = k)) := by
  unfold chR at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', or_assoc,
    and_assoc] at h
  exact h

/-- Cell facts behind a charge. -/
theorem chR_facts {k j : Nat} (h : chR w k j = true) : k < w.length ∧
    ((k = j ∧ bb w 8 j = true ∧ bb w 6 j = true) ∨ (k = j + 1 ∧ bb w 8 j = false) ∨
      (k = j + 1 ∧ bb w 8 j = true ∧ bb w 6 j = false ∧ bb w 6 (j + 1) = true) ∨
      (k = j + 2 ∧ bb w 8 j = true ∧ bb w 6 j = false ∧ bb w 6 (j + 1) = false)) := by
  obtain ⟨hk, hc⟩ := chR_cases hw h
  refine ⟨hk, ?_⟩
  rcases hc with ⟨hA, hj⟩ | ⟨_, hB8, hj⟩ | ⟨_, hB8, hj⟩ | ⟨_, hB8, hj⟩
  · unfold Aq8 at hA
    simp only [Bool.and_eq_true] at hA
    obtain ⟨i, rfl, h0, _, _⟩ := mB8_spec hw hk hA.1.1
    have : j = i := by omega
    subst this
    exact Or.inr (Or.inl ⟨rfl, h0⟩)
  · unfold B08 at hB8
    simp only [Bool.and_eq_true] at hB8
    subst hj
    exact Or.inl ⟨rfl, hB8.1, hB8.2⟩
  · unfold Bf8 at hB8
    simp only [Bool.and_eq_true] at hB8
    obtain ⟨i, rfl, a, _, c⟩ := fB8_spec hw hk hB8.1
    have : j = i + 1 := by omega
    subst this
    exact Or.inr (Or.inr (Or.inl ⟨rfl, a, c, hB8.2⟩))
  · unfold Bh8 at hB8
    simp only [Bool.and_eq_true] at hB8
    obtain ⟨i, rfl, a, _, c, d⟩ := hB8_spec hw hk hB8.1
    have : j = i + 1 := by omega
    subst this
    exact Or.inr (Or.inr (Or.inr ⟨rfl, a, c, d⟩))

theorem FR_cases (j : Nat) : FR w j = 15 ∨ FR w j = 8 ∨ FR w j = 17 := by
  unfold FR factor
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

theorem FR_eight {j : Nat} (hj : j < w.length) (hs : bb w 8 j = true)
    (h1 : bb w 6 j = true ∨ (0 < j ∧ (bb w 7 (j - 1) = true ∨ bb w 6 (j - 1) = true)))
    (h2 : w.length ≤ j + 1 ∨ bb w 6 j = true ∨ bb w 6 (j + 1) = true ∨ bb w 7 (j + 2) = true) :
    FR w j = 8 := by
  have hS : decode w (0 * 8 + 8, j) = true := by rw [dq hw]; exact hs
  have hred : redB 8 w.length 0 (decode w) (0 * 8 + 8, j) = true := by
    rw [redB_right8 (decode_valid hw) hj hS]
    simp only [dq hw]
    exact ⟨h1, h2⟩
  have hu : uncovB 8 w.length 0 (decode w) (0 * 8 + 8, j) = false := by
    unfold uncovB; rw [hS]; rfl
  unfold FR factor
  rw [hu, hS, hred]
  rfl

theorem FR_fifteen {j : Nat} (h0 : bb w 8 j = false) (h1 : bb w 8 (j + 1) = false)
    (h2 : 0 < j → bb w 8 (j - 1) = false) (h3 : bb w 7 j = false) (h4 : bb w 7 (j + 1) = false) :
    FR w j = 15 := by
  have hu : uncovB 8 w.length 0 (decode w) (0 * 8 + 8, j) = true := by
    rw [uncovB_right8 (decode_valid hw)]
    simp only [dq hw]
    exact ⟨h0, h1, h2, h3, h4⟩
  unfold FR factor
  rw [if_pos hu]


theorem chR_back {k j : Nat} (h : chR w k j = true) : j ≤ k := by
  obtain ⟨_, hc⟩ := chR_facts hw h
  rcases hc with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

theorem chR_inj {k k' j : Nat} (h : chR w k j = true) (h' : chR w k' j = true) : k = k' := by
  obtain ⟨_, hc⟩ := chR_facts hw h
  obtain ⟨_, hc'⟩ := chR_facts hw h'
  rcases hc with ⟨e, a1, a2⟩ | ⟨e, a1⟩ | ⟨e, a1, a2, a3⟩ | ⟨e, a1, a2, a3⟩ <;>
  rcases hc' with ⟨e', b1, b2⟩ | ⟨e', b1⟩ | ⟨e', b1, b2, b3⟩ | ⟨e', b1, b2, b3⟩ <;>
  first
    | omega
    | (rw [a1] at b1; cases b1; done)
    | (rw [a2] at b2; cases b2; done)
    | (rw [a3] at b3; cases b3; done)

theorem chR_uniq {k j j' : Nat} (h : chR w k j = true) (h' : chR w k j' = true) : j = j' := by
  obtain ⟨hk, hc⟩ := chR_cases hw h
  obtain ⟨_, hc'⟩ := chR_cases hw h'
  have x01 : B08 w k = true → Bf8 w k = true → False := fun h0 hf => by
    unfold B08 at h0
    unfold Bf8 at hf
    simp only [Bool.and_eq_true] at h0 hf
    obtain ⟨i, rfl, a, _, _⟩ := fB8_spec hw hk hf.1
    exact nvert8 hw a h0.1
  have x02 : B08 w k = true → Bh8 w k = true → False := fun h0 hh => by
    unfold B08 at h0
    unfold Bh8 at hh
    simp only [Bool.and_eq_true] at h0 hh
    exact nsame hw h0.2 hh.2
  have x12 : Bf8 w k = true → Bh8 w k = true → False := fun hf hh => by
    unfold Bf8 at hf
    unfold Bh8 at hh
    simp only [Bool.and_eq_true] at hf hh
    exact nsame hw hf.2 hh.2
  rcases hc with ⟨a, e⟩ | ⟨a, b, e⟩ | ⟨a, b, e⟩ | ⟨a, b, e⟩ <;>
  rcases hc' with ⟨a', e'⟩ | ⟨a', b', e'⟩ | ⟨a', b', e'⟩ | ⟨a', b', e'⟩ <;>
  first
    | omega
    | (rw [a] at a'; cases a'; done)
    | exact (x01 b b').elim
    | exact (x01 b' b).elim
    | exact (x02 b b').elim
    | exact (x02 b' b).elim
    | exact (x12 b b').elim
    | exact (x12 b' b).elim

theorem ER_none {k : Nat} (h : ∀ j, chR w k j = false) : ER w k = 17 := by
  by_cases hk : k < w.length
  · rw [EL8_walk hw hk]
    have hA : Aq8 w k = false := by
      cases hA : Aq8 w k
      · rfl
      · exfalso
        have hm : mB8 w k = true := by
          unfold Aq8 at hA; simp only [Bool.and_eq_true] at hA; exact hA.1.1
        obtain ⟨i, rfl, _⟩ := mB8_spec hw hk hm
        have := h i
        unfold chR at this
        simp [hk, hA] at this
    have h0 : B08 w k = false := by
      cases hb : B08 w k
      · rfl
      · exfalso
        have := h k
        unfold chR at this
        simp [hk, hA, hb] at this
    have hf : Bf8 w k = false := by
      cases hb : Bf8 w k
      · rfl
      · exfalso
        have hfb : fB8 w k = true := by
          unfold Bf8 at hb; simp only [Bool.and_eq_true] at hb; exact hb.1
        obtain ⟨i, rfl, _⟩ := fB8_spec hw hk hfb
        have := h (i + 1)
        unfold chR at this
        simp [hk, hA, hb] at this
    have hh : Bh8 w k = false := by
      cases hb : Bh8 w k
      · rfl
      · exfalso
        have hhb : hB8 w k = true := by
          unfold Bh8 at hb; simp only [Bool.and_eq_true] at hb; exact hb.1
        obtain ⟨i, rfl, _⟩ := hB8_spec hw hk hhb
        have := h (i + 1)
        unfold chR at this
        simp [hk, hA, hb] at this
    simp [hA, h0, hf, hh]
  · unfold ER
    rw [if_neg hk]

theorem ER_val {k j : Nat} (h : chR w k j = true) : ER w k = FR w j := by
  obtain ⟨hk, hc⟩ := chR_cases hw h
  rw [EL8_walk hw hk]
  rcases hc with ⟨hA, e⟩ | ⟨hA, hb, e⟩ | ⟨hA, hb, e⟩ | ⟨hA, hb, e⟩
  · rw [if_pos hA]
    have hA' := hA
    unfold Aq8 at hA'
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hA'
    obtain ⟨i, rfl, a0, a1, a2⟩ := mB8_spec hw hk hA'.1.1
    have : j = i := by omega
    subst this
    exact (FR_fifteen hw a0 hA'.1.2 (fun _ => a2 (j - 1) (by omega)) a1 hA'.2).symm
  · rw [if_neg (by rw [hA]; decide), if_pos (by rw [hb]; rfl)]
    subst e
    unfold B08 at hb
    simp only [Bool.and_eq_true] at hb
    exact (FR_eight hw hk hb.1 (Or.inl hb.2) (Or.inr (Or.inl hb.2))).symm
  · rw [if_neg (by rw [hA]; decide), if_pos (by rw [hb]; simp)]
    unfold Bf8 at hb
    simp only [Bool.and_eq_true] at hb
    obtain ⟨i, rfl, a, b, _⟩ := fB8_spec hw hk hb.1
    have : j = i + 1 := by omega
    subst this
    exact (FR_eight hw (by omega) a (Or.inr ⟨by omega, by simpa using b⟩)
      (Or.inr (Or.inr (Or.inl hb.2)))).symm
  · rw [if_neg (by rw [hA]; decide), if_pos (by rw [hb]; simp)]
    unfold Bh8 at hb
    simp only [Bool.and_eq_true] at hb
    obtain ⟨i, rfl, a, b, _, _⟩ := hB8_spec hw hk hb.1
    have : j = i + 1 := by omega
    subst this
    exact (FR_eight hw (by omega) a (Or.inr ⟨by omega, by simpa using b⟩)
      (Or.inr (Or.inr (Or.inr hb.2)))).symm

theorem chR_comp {j : Nat} (hj : j + 1 < w.length) (hF : FR w j ≠ 17) :
    ∃ k, k < w.length ∧ chR w k j = true := by
  have hV := decode_valid hw
  have hj0 : j < w.length := by omega
  unfold FR factor at hF
  by_cases hu : uncovB 8 w.length 0 (decode w) (0 * 8 + 8, j) = true
  · obtain ⟨h0, h1, h2, h3, h4⟩ := (uncovB_right8 hV j).mp hu
    simp only [dq hw] at h0 h1 h2 h3 h4
    refine ⟨j + 1, hj, ?_⟩
    have hm : mB8 w (j + 1) = true := by
      rw [mB8_succ hw hj0]
      cases j with
      | zero => simp [pb_zero, h0, h3]
      | succ i =>
        rw [pb_succ (by omega)]
        have := h2 (by omega)
        simp only [Nat.add_sub_cancel] at this
        simp [this, h0, h3]
    have hA : Aq8 w (j + 1) = true := by unfold Aq8; simp [hm, h1, h4]
    unfold chR
    simp [hj, hA]
  · rw [if_neg hu] at hF
    by_cases hr : (decode w (0 * 8 + 8, j) && redB 8 w.length 0 (decode w) (0 * 8 + 8, j)) = true
    · rw [Bool.and_eq_true] at hr
      obtain ⟨hs, hred⟩ := hr
      have hc := (redB_right8 hV hj0 hs).mp hred
      rw [dq hw] at hs
      simp only [dq hw] at hc
      obtain ⟨c1, c2⟩ := hc
      have hAj : Aq8 w j = false := by unfold Aq8; simp [hs]
      cases h2j : bb w 6 j
      · -- `(2,j)` vacant: the test is pending at `j+1`
        rcases c1 with c1 | ⟨hjpos, c1⟩
        · rw [h2j] at c1; cases c1
        obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        simp only [Nat.add_sub_cancel] at c1
        have hfB : fB8 w (i + 1 + 1) = true := by
          rw [fB8_succ hw hj0, pb_succ (by omega), pb_succ (by omega)]
          rcases c1 with c1 | c1 <;> simp [hs, h2j, c1]
        have hA1 : Aq8 w (i + 1 + 1) = false := by
          unfold Aq8; rw [mB8_succ hw hj0]; simp [hs]
        cases h2j1 : bb w 6 (i + 1 + 1)
        · rcases c2 with c2 | c2 | c2 | c2
          · omega
          · rw [h2j] at c2; cases c2
          · rw [h2j1] at c2; cases c2
          · have hk2 : i + 1 + 2 < w.length := bb_idx hw c2
            have hhB : hB8 w (i + 1 + 2) = true := by
              rw [hB8_succ hw (by omega)]; simp [hfB, h2j1]
            have hA2 : Aq8 w (i + 1 + 2) = false := by unfold Aq8; simp [c2]
            have hBh : Bh8 w (i + 1 + 2) = true := by unfold Bh8; simp [hhB, c2]
            refine ⟨i + 1 + 2, hk2, ?_⟩
            unfold chR
            simp [hk2, hA2, hBh]
        · have hBf : Bf8 w (i + 1 + 1) = true := by unfold Bf8; simp [hfB, h2j1]
          refine ⟨i + 1 + 1, hj, ?_⟩
          unfold chR
          simp [hj, hA1, hBf]
      · have hb : B08 w j = true := by unfold B08; simp [hs, h2j]
        refine ⟨j, hj0, ?_⟩
        unfold chR
        simp [hj0, hAj, hb]
    · rw [if_neg hr] at hF
      exact absurd rfl hF

theorem FR_bounds (j : Nat) : 8 ≤ FR w j ∧ FR w j ≤ 17 := by
  rcases FR_cases hw j with h | h | h <;> omega

theorem rightE_of_run : 8 * eprodR startSt w ≤ 17 * rightW 8 w.length 0 (decode w) := by
  rw [eprodR_eq, rightW_eq]
  by_cases hn : 1 ≤ w.length
  · exact charge_bound (ER w) (FR w) (chR w) (fun _ _ h => chR_back hw h)
      (fun _ h => ER_none hw h) (fun _ _ h => ER_val hw h) (fun _ _ _ h h' => chR_inj hw h h')
      (fun _ _ _ h h' => chR_uniq hw h h') w.length hn (fun _ hj hF => chR_comp hw hj hF)
      (fun j => FR_bounds hw j)
  · have h0 : w.length = 0 := by omega
    rw [h0]
    exact (by decide : 8 * 1 ≤ 17 * 1)

end

theorem rightE_spec : RightESpec := fun _ hw => rightE_of_run hw

theorem rightSpec_of_E (h : RightESpec) : RightSpec := by
  intro w hw
  rw [rprod_split, xw_colPat_right hw, Nat.mul_left_comm, Nat.mul_left_comm 17]
  exact Nat.mul_le_mul_left _ (h w hw)

/-- **Right half of the weight inequality.** -/
theorem right_spec : RightSpec := rightSpec_of_E rightE_spec

/-- **T1** (width 9, `d = 8`), unconditionally: for all `n ≥ 1`,
`8708 ^ n ≤ 39323 · xᵀ A₀ x` with `x σ = 2^(#false σ)` on patterns without two
consecutive `true`. -/
theorem t1 (n : Nat) (hn : 1 ≤ n) :
    8708 ^ n ≤ 39323 * dotVec (pats n) xw (matVec (pats n) (Aof (stripLists 8 n) 8 n 0) xw) :=
  t1_of_sides left_spec right_spec n hn

end AutoMath.TriangularStripNine
