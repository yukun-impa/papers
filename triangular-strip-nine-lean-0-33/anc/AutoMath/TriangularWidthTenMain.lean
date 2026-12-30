import AutoMath.TriangularWidthTenPack
import AutoMath.TriangularWidthTenCheck

/-!
# A Lean lower bound `H₀ ≥ 0.3234` for the triangular maximal hard-core model

`main` : for every `N ≥ 200000` there are at least `K` pairwise distinct `N × N`
coordinate patterns that extend to an independent dominating set of the whole
lattice (edge differences `±(1,0), ±(0,1), ±(1,1)`, as in PROBLEM.md), with
`2 ^ (3234 * N ^ 2) ≤ K ^ 10000`.  Hence `P(N) ^ 10000 ≥ 2 ^ (3234 N²)` for all
`N ≥ 200000`, i.e. `H₀ ≥ 0.3234` bits per site.

Construction: free strips of width 10 and height `25 j + 1`, one empty column
between strips, counted by the kernel-checked trial vector (`10 A v ≥ 119 v`), and
a greedy completion.  Init only; see research/notes/c41d75e96b7e.md.
-/

namespace AutoMath.TriangularWidthTen

/-- An `N × N` pattern `p` (entry `(p.getD x []).getD y false` at site `(x, y)`)
is the restriction of an independent dominating set of the whole lattice. -/
def Extends (N : Nat) (p : List (List Bool)) : Prop :=
  p.length = N ∧ (∀ row ∈ p, row.length = N) ∧
    ∃ f : Int → Int → Prop, IsMIS f ∧
      ∀ i j : Nat, i < N → j < N → (f i j ↔ (p.getD i []).getD j false = true)

/-! ## Lists -/

def tuples (l : List (List Nat)) : Nat → List (List (List Nat))
  | 0 => [[]]
  | m + 1 => l.flatMap (fun a => (tuples l m).map (a :: ·))

theorem length_flatMap_const {α β : Type} (f : α → List β) (k : Nat) (hf : ∀ a, (f a).length = k) :
    ∀ l : List α, (l.flatMap f).length = l.length * k
  | [] => by simp
  | a :: l => by
    rw [List.flatMap_cons, List.length_append, hf, length_flatMap_const f k hf l, List.length_cons,
      Nat.succ_mul, Nat.add_comm]

theorem tuples_length (l : List (List Nat)) : ∀ m, (tuples l m).length = l.length ^ m
  | 0 => rfl
  | m + 1 => by
    rw [tuples, length_flatMap_const _ (l.length ^ m) (fun a => by simp [tuples_length l m]),
      Nat.pow_succ, Nat.mul_comm]

theorem tuples_mem (l : List (List Nat)) : ∀ m T, T ∈ tuples l m → T.length = m ∧ ∀ L ∈ T, L ∈ l
  | 0, T, h => by simp [tuples] at h; subst h; simp
  | m + 1, T, h => by
    simp only [tuples, List.mem_flatMap, List.mem_map] at h
    obtain ⟨a, ha, T', hT', rfl⟩ := h
    have ih := tuples_mem l m T' hT'
    refine ⟨by simp [ih.1], ?_⟩
    intro L hL
    rcases List.mem_cons.mp hL with rfl | hL
    · exact ha
    · exact ih.2 L hL

theorem tuples_nodup (l : List (List Nat)) (hl : l.Nodup) : ∀ m, (tuples l m).Nodup
  | 0 => by simp [tuples]
  | m + 1 => by
    unfold List.Nodup
    rw [tuples, List.pairwise_flatMap]
    refine ⟨fun a _ => ?_, ?_⟩
    · rw [List.pairwise_map]
      exact (tuples_nodup l hl m).imp (fun h e => h (List.cons.inj e).2)
    · refine List.Pairwise.imp ?_ hl
      intro a b hab x hx y hy e
      simp only [List.mem_map] at hx hy
      obtain ⟨_, _, rfl⟩ := hx
      obtain ⟨_, _, rfl⟩ := hy
      exact hab (List.cons.inj e).1

theorem nodup_map_on {α β : Type} (f : α → β) (P : α → Prop)
    (inj : ∀ a b, P a → P b → f a = f b → a = b) :
    ∀ l : List α, (∀ a ∈ l, P a) → l.Nodup → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, hP, hn => by
    rw [List.map_cons, List.nodup_cons]
    rw [List.nodup_cons] at hn
    refine ⟨?_, nodup_map_on f P inj l (fun b hb => hP b (List.mem_cons_of_mem _ hb)) hn.2⟩
    intro hm
    obtain ⟨b, hb, e⟩ := List.mem_map.mp hm
    have := inj a b (hP a (List.mem_cons_self ..)) (hP b (List.mem_cons_of_mem _ hb)) e.symm
    subst this
    exact hn.1 hb

theorem ext_getD {α : Type} {L L' : List α} (d : α) (hl : L.length = L'.length)
    (h : ∀ j, j < L.length → L.getD j d = L'.getD j d) : L = L' := by
  apply List.ext_getElem hl
  intro j h1 h2
  have := h j h1
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2] at this
  simpa using this

/-! ## Patterns -/

noncomputable def pat (T : List (List Nat)) (m h N : Nat) : List (List Bool) :=
  (List.range N).map (fun (i : Nat) => (List.range N).map (fun (j : Nat) =>
    @decide (O2 (Bt T) (Blk m h) (i : Int) (j : Int)) (Classical.propDecidable _)))

theorem pat_entry (T : List (List Nat)) (m h N : Nat) {i j : Nat} (hi : i < N) (hj : j < N) :
    ((pat T m h N).getD i []).getD j false =
      @decide (O2 (Bt T) (Blk m h) (i : Int) (j : Int)) (Classical.propDecidable _) := by
  simp [pat, List.getD_eq_getElem?_getD, hi, hj]

/-- Admissible tuples of strips. -/
structure Adm (T : List (List Nat)) (m h : Nat) : Prop where
  run : ∀ s, Run 0 0 (T.getD s [])
  len : T.length = m
  slen : ∀ L ∈ T, L.length = h

theorem pat_extends {T : List (List Nat)} {m h N : Nat} (hA : Adm T m h) : Extends N (pat T m h N) := by
  refine ⟨by simp [pat], ?_, O2 (Bt T) (Blk m h), strips_mis hA.run hA.len hA.slen, ?_⟩
  · intro row hr
    simp only [pat, List.mem_map] at hr
    obtain ⟨_, _, rfl⟩ := hr
    simp
  · intro i j hi hj
    rw [pat_entry T m h N hi hj, @decide_eq_true_iff _ (Classical.propDecidable _)]

theorem Bt_iff {T : List (List Nat)} {s i b : Nat} (hi : i < 10) :
    Bt T ((11 * s + i : Nat) : Int) (b : Int) ↔ g (T.getD s []) i b = true := by
  have e1 : (11 * s + i) / 11 = s := by omega
  have e2 : (11 * s + i) % 11 = i := by omega
  simp only [Bt, BN, Int.toNat_natCast, e1, e2]
  constructor
  · intro h; exact h.2.2.2
  · intro h; exact ⟨by omega, by omega, hi, h⟩

theorem pat_inj {T T' : List (List Nat)} {m h N : Nat} (hA : Adm T m h) (hA' : Adm T' m h)
    (hm : 11 * m ≤ N + 1) (hh : h ≤ N) (e : pat T m h N = pat T' m h N) : T = T' := by
  have key : ∀ s i b, s < m → i < 10 → b < h → g (T.getD s []) i b = g (T'.getD s []) i b := by
    intro s i b hs hi hb
    have hx : 11 * s + i < N := by omega
    have e' := congrArg (fun p => (p.getD (11 * s + i) []).getD b false) e
    rw [pat_entry T m h N hx (by omega), pat_entry T' m h N hx (by omega)] at e'
    have hblk : Blk m h ((11 * s + i : Nat) : Int) (b : Int) := by
      simp only [Blk, Int.toNat_natCast]; omega
    have iff : Bt T ((11 * s + i : Nat) : Int) (b : Int) ↔ Bt T' ((11 * s + i : Nat) : Int) (b : Int) := by
      rw [← greedy_eq (B := Bt T) hblk, ← greedy_eq (B := Bt T') hblk]
      constructor
      · intro h1
        have := (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr h1
        rw [e'] at this
        exact (@decide_eq_true_iff _ (Classical.propDecidable _)).mp this
      · intro h1
        have := (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr h1
        rw [← e'] at this
        exact (@decide_eq_true_iff _ (Classical.propDecidable _)).mp this
    rw [Bt_iff hi, Bt_iff hi] at iff
    cases h1 : g (T.getD s []) i b <;> cases h2 : g (T'.getD s []) i b <;> simp_all
  have rows : ∀ s b, s < m → b < h → (T.getD s []).getD b 0 = (T'.getD s []).getD b 0 := by
    intro s b hs hb
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 10
    · exact key s i b hs hi hb
    · rw [bit_hi (strip_row_lt (hA.run s) b) (by omega), bit_hi (strip_row_lt (hA'.run s) b) (by omega)]
  have lenS : ∀ {U : List (List Nat)}, Adm U m h → ∀ s, s < m → (U.getD s []).length = h := by
    intro U hU s hs
    rw [getD_len hU.len hU.slen, if_pos hs]
  apply ext_getD [] (by rw [hA.len, hA'.len])
  intro s hs
  rw [hA.len] at hs
  apply ext_getD 0 (by rw [lenS hA s hs, lenS hA' s hs])
  intro b hb
  rw [lenS hA s hs] at hb
  exact rows s b hs hb

/-! ## Arithmetic -/

theorem key_ineq (N j m : Nat) (hN : 200000 ≤ N) (hj : N ≤ 25 * j + 25) (hm : N ≤ 11 * m + 9) :
    3234 * N ^ 2 + 200000 * m ≤ 890000 * (j * m) := by
  have hj1 : 7999 ≤ j := by omega
  have hm1 : 18181 ≤ m := by omega
  have h1 : 7999 * m ≤ j * m := Nat.mul_le_mul_right m hj1
  have h2 : 18181 * j ≤ j * m := by rw [Nat.mul_comm j m]; exact Nat.mul_le_mul_right j hm1
  have h3 : N * N ≤ (11 * m + 9) * (25 * j + 25) := Nat.mul_le_mul hm hj
  have h4 : (11 * m + 9) * (25 * j + 25) = 275 * (j * m) + 275 * m + 225 * j + 225 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm m j, Nat.mul_left_comm m]
    omega
  rw [Nat.pow_two]
  omega

theorem final_arith (N j m W : Nat) (hN : 200000 ≤ N) (hj : N ≤ 25 * j + 25) (hm : N ≤ 11 * m + 9)
    (hW : 2 ^ (89 * j) ≤ 2 ^ 20 * W) : 2 ^ (3234 * N ^ 2) ≤ (W ^ m) ^ 10000 := by
  have k := key_ineq N j m hN hj hm
  have e1 : (2 ^ (89 * j)) ^ (10000 * m) = 2 ^ (890000 * (j * m)) := by
    rw [← Nat.pow_mul]; congr 1
    rw [Nat.mul_mul_mul_comm]
  have e2 : (2 ^ 20 * W) ^ (10000 * m) = 2 ^ (200000 * m) * W ^ (10000 * m) := by
    rw [Nat.mul_pow, ← Nat.pow_mul]; congr 2; omega
  have e3 : (W ^ m) ^ 10000 = W ^ (10000 * m) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have mono : (2 ^ (89 * j)) ^ (10000 * m) ≤ (2 ^ 20 * W) ^ (10000 * m) := Nat.pow_le_pow_left hW _
  rw [e1, e2] at mono
  have big : 2 ^ (200000 * m) * 2 ^ (3234 * N ^ 2) ≤ 2 ^ (890000 * (j * m)) := by
    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [e3]
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans big mono) (Nat.two_pow_pos _)

/-! ## The count of strips -/

theorem pow_ratio : 2 ^ 89 * qq ^ 25 ≤ pp ^ 25 := by decide

theorem strips_count (j : Nat) : 2 ^ (89 * j) ≤ 2 ^ 20 * (cwalks data (25 * j) 0 0).length := by
  obtain ⟨v, comp, cs, hf, F⟩ := facts_of_inTree data_ok start_in
  have c := cwalks_length_le data_ok (25 * j) start_in
  simp only [vOf, hf] at c
  have c1 : pp ^ (25 * j) ≤ qq ^ (25 * j) * vmax * (cwalks data (25 * j) 0 0).length :=
    Nat.le_trans (Nat.le_mul_of_pos_right _ F.pos) c
  have c2 : 2 ^ (89 * j) * qq ^ (25 * j) ≤ pp ^ (25 * j) := by
    rw [Nat.pow_mul, Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left pow_ratio j
  have c3 : qq ^ (25 * j) * 2 ^ (89 * j) ≤ qq ^ (25 * j) * (vmax * (cwalks data (25 * j) 0 0).length) := by
    rw [Nat.mul_comm, ← Nat.mul_assoc]; exact Nat.le_trans c2 c1
  have c4 := Nat.le_of_mul_le_mul_left c3 (Nat.pow_pos (by decide : 0 < qq))
  exact Nat.le_trans c4 (Nat.mul_le_mul_right _ (by decide : vmax ≤ 2 ^ 20))

/-! ## Main theorem -/

theorem main : ∃ N0 : Nat, ∀ N, N0 ≤ N → ∃ L : List (List (List Bool)),
    L.Nodup ∧ (∀ p ∈ L, Extends N p) ∧ 2 ^ (3234 * N ^ 2) ≤ L.length ^ 10000 := by
  refine ⟨200000, fun N hN => ?_⟩
  let j := (N - 1) / 25
  let m := (N + 1) / 11
  let h := 25 * j + 1
  let S := cwalks data (25 * j) 0 0
  have hS : ∀ L ∈ S, Run 0 0 L ∧ L.length = h := fun L hL =>
    ⟨cwalks_run data_ok (25 * j) start_in L hL, cwalks_length (25 * j) L hL⟩
  have adm : ∀ T ∈ tuples S m, Adm T m h := by
    intro T hT
    obtain ⟨hl, hmem⟩ := tuples_mem S m T hT
    refine ⟨fun s => ?_, hl, fun L hL => (hS L (hmem L hL)).2⟩
    rw [List.getD_eq_getElem?_getD]
    by_cases hs : s < T.length
    · rw [List.getElem?_eq_getElem hs]
      exact (hS _ (hmem _ (List.getElem_mem hs))).1
    · rw [List.getElem?_eq_none (by omega)]
      show (0 : Nat) = 0
      rfl
  refine ⟨(tuples S m).map (fun T => pat T m h N), ?_, ?_, ?_⟩
  · exact nodup_map_on _ (fun T => Adm T m h)
      (fun a b ha hb e => pat_inj ha hb (by omega) (by omega) e) _ adm
      (tuples_nodup S (cwalks_nodup data_ok _ _ _) m)
  · intro p hp
    obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hp
    exact pat_extends (adm T hT)
  · rw [List.length_map, tuples_length]
    exact final_arith N j m S.length hN (by omega) (by omega) (strips_count j)

end AutoMath.TriangularWidthTen
