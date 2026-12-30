import AutoMath.TriangularStripTransfer

/-!
Column-shift invariance of the weighted strip transfer matrix `A_j` for even
period `d`.

In `AutoMath.TriangularStripChain`, cell `(x, k)` is mapped to the doubled-row
site `toSite (x, k) = (x, 2k - (x mod 2))`. An even column shift `s` preserves
column parity `(x + s) mod 2 = x mod 2`, so `toSite (x + s, k) = toSite (x, k) + (s, 0)`.
By `AutoMath.TriangularWeightedCompletion.adjacent_translate`, adjacency is
invariant under even column shifts.

For `d % 2 = 0`, shifting by `s = j * d` (via `shiftStrip (j * d)` with inverse
`unshiftStrip (j * d)`) gives an explicit bijection between valid strips of
index `0` with end patterns `(σ, τ)` and valid strips of index `j` with end
patterns `(σ, τ)`. The shift transports `StripValid`, the interior window
`interiorCells`, `uncovB`, `redB`, `factor`, `leftW`, `rightW`, `stripWeight`,
and both end patterns `colPat`. Consequently, for every even `d`, every `j`,
every `n`, and all `σ, τ`:

  Aof (stripLists d n) d n j σ τ = Aof (stripLists d n) d n 0 σ τ,

and the same holds for any family `L` satisfying the hypotheses of
`chain_transfer`.

The even hypothesis is necessary: at `d = 3`, `n = 2`, `(σ, τ) = ([false, true],
[true, false])`, strip `0` has weight `18496` while strip `1` has weight `83521`.

Init-only. No reflection symmetry, no Blakley–Roy step, no entropy bound.
-/

namespace AutoMath.TriangularStripShift

open AutoMath.TriangularWeightedCompletion
open AutoMath.TriangularCompletionFibre
open AutoMath.TriangularStripChain
open AutoMath.TriangularStripTransfer

/-! ### Even column shifts on cells and adjacency -/

def shiftCell (s : Nat) (p : Cell) : Cell := (p.1 + s, p.2)

theorem shiftCell_inj (s : Nat) : ∀ {p q : Cell}, shiftCell s p = shiftCell s q → p = q := by
  intro ⟨px, pk⟩ ⟨qx, qk⟩ h
  simp only [shiftCell, Prod.mk.injEq] at h
  exact Prod.ext (by omega) h.2

theorem mul_even_of_even (j : Nat) {d : Nat} (hd : d % 2 = 0) : (j * d) % 2 = 0 := by
  rw [Nat.mul_mod, hd]
  simp

theorem toSite_shift {s : Nat} (hs : s % 2 = 0) (p : Cell) :
    toSite (shiftCell s p) = ((toSite p).1 + (s : Int), (toSite p).2) := by
  rcases p with ⟨x, k⟩
  simp only [toSite, shiftCell]
  have hmod : (x + s) % 2 = x % 2 := by omega
  rw [hmod]
  exact Prod.ext (by omega) rfl

theorem adj_shift {s : Nat} (hs : s % 2 = 0) (p q : Cell) :
    adj (shiftCell s p) (shiftCell s q) ↔ adj p q := by
  unfold adj
  rw [toSite_shift hs p, toSite_shift hs q]
  exact adjacent_translate (s : Int) (toSite p) (toSite q)

theorem adj_shift_left {s : Nat} (hs : s % 2 = 0) {p q : Cell}
    (hp : s ≤ p.1) (hq : s ≤ q.1) :
    adj (p.1 - s, p.2) (q.1 - s, q.2) ↔ adj p q := by
  have e1 : shiftCell s (p.1 - s, p.2) = p := Prod.ext (Nat.sub_add_cancel hp) rfl
  have e2 : shiftCell s (q.1 - s, q.2) = q := Prod.ext (Nat.sub_add_cancel hq) rfl
  rw [← adj_shift hs (p.1 - s, p.2) (q.1 - s, q.2), e1, e2]

/-! ### Shift maps on strip functions -/

/-- Shift a strip `S` right by `s` columns, filling columns `< s` with `false`. -/
def shiftStrip (s : Nat) (S : Cell → Bool) : Cell → Bool :=
  fun p => if s ≤ p.1 then S (p.1 - s, p.2) else false

/-- Shift a strip `T` left by `s` columns. -/
def unshiftStrip (s : Nat) (T : Cell → Bool) : Cell → Bool :=
  fun p => T (p.1 + s, p.2)

theorem shiftStrip_apply (s : Nat) (S : Cell → Bool) (p : Cell) :
    shiftStrip s S (shiftCell s p) = S p := by
  simp [shiftStrip, shiftCell]

theorem unshift_shift (s : Nat) (S : Cell → Bool) :
    unshiftStrip s (shiftStrip s S) = S := by
  funext p
  exact shiftStrip_apply s S p

theorem shift_unshift_of_supp {s : Nat} {T : Cell → Bool}
    (hsupp : ∀ p, T p = true → s ≤ p.1) :
    shiftStrip s (unshiftStrip s T) = T := by
  funext p
  rcases p with ⟨x, k⟩
  unfold shiftStrip unshiftStrip
  by_cases hx : s ≤ x
  · simp [hx, Nat.sub_add_cancel hx]
  · simp only [ifNeg hx]
    cases e : T (x, k)
    · rfl
    · exact absurd (hsupp (x, k) e) hx

theorem shiftStrip_inj (s : Nat) :
    ∀ {S S' : Cell → Bool}, shiftStrip s S = shiftStrip s S' → S = S' := by
  intro S S' h
  rw [← unshift_shift s S, ← unshift_shift s S', h]

/-! ### Transport of patterns and StripValid -/

theorem colPat_shift (n x s : Nat) (S : Cell → Bool) :
    colPat n (shiftStrip s S) (x + s) = colPat n S x := by
  unfold colPat
  apply List.map_congr_left
  intro k _
  exact shiftStrip_apply s S (x, k)

theorem colPat_shift_left (d n j : Nat) (S : Cell → Bool) :
    colPat n (shiftStrip (j * d) S) (j * d) = colPat n S 0 := by
  simpa [Nat.zero_add] using colPat_shift n 0 (j * d) S

theorem colPat_shift_right (d n j : Nat) (S : Cell → Bool) :
    colPat n (shiftStrip (j * d) S) (j * d + d) = colPat n S d := by
  have h := colPat_shift n d (j * d) S
  rwa [Nat.add_comm d (j * d)] at h

theorem colPat_unshift_left (d n j : Nat) (T : Cell → Bool) :
    colPat n (unshiftStrip (j * d) T) 0 = colPat n T (j * d) := by
  unfold colPat unshiftStrip
  apply List.map_congr_left
  intro k _
  simp

theorem colPat_unshift_right (d n j : Nat) (T : Cell → Bool) :
    colPat n (unshiftStrip (j * d) T) d = colPat n T (j * d + d) := by
  unfold colPat unshiftStrip
  apply List.map_congr_left
  intro k _
  rw [Nat.add_comm d (j * d)]

theorem stripValid_shift {d n j : Nat} (hd : d % 2 = 0) {S : Cell → Bool}
    (hS : StripValid d n 0 S) : StripValid d n j (shiftStrip (j * d) S) := by
  have hs : (j * d) % 2 = 0 := mul_even_of_even j hd
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    unfold shiftStrip at hp
    by_cases hle : j * d ≤ p.1
    · rw [ifPos hle] at hp
      have hsp := hS.supp _ hp
      simp only [Nat.zero_mul] at hsp
      omega
    · rw [ifNeg hle] at hp
      cases hp
  · intro p q hp hq
    unfold shiftStrip at hp hq
    by_cases hlp : j * d ≤ p.1 <;> by_cases hlq : j * d ≤ q.1
    · rw [ifPos hlp] at hp
      rw [ifPos hlq] at hq
      have hind := hS.indep _ _ hp hq
      rwa [← adj_shift_left hs hlp hlq]
    · rw [ifNeg hlq] at hq; cases hq
    · rw [ifNeg hlp] at hp; cases hp
    · rw [ifNeg hlp] at hp; cases hp
  · intro v hv1 hv2 hv3
    let v' : Cell := (v.1 - j * d, v.2)
    have hv' : 0 * d < v'.1 ∧ v'.1 < 0 * d + d ∧ v'.2 < n := by
      simp only [v', Nat.zero_mul, Nat.zero_add]
      omega
    rcases hS.dom v' hv'.1 hv'.2.1 hv'.2.2 with hocc | ⟨u', hu', hadj⟩
    · left
      unfold shiftStrip
      rw [ifPos (by omega)]
      exact hocc
    · right
      refine ⟨shiftCell (j * d) u', shiftStrip_apply (j * d) S u' ▸ hu', ?_⟩
      have ev : shiftCell (j * d) v' = v := Prod.ext (Nat.sub_add_cancel (by omega)) rfl
      rw [← ev]
      exact (adj_shift hs u' v').mpr hadj

theorem stripValid_unshift {d n j : Nat} (hd : d % 2 = 0) {T : Cell → Bool}
    (hT : StripValid d n j T) : StripValid d n 0 (unshiftStrip (j * d) T) := by
  have hs : (j * d) % 2 = 0 := mul_even_of_even j hd
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    have htp := hT.supp (shiftCell (j * d) p) hp
    simp only [shiftCell] at htp
    simp only [Nat.zero_mul, Nat.zero_add]
    omega
  · intro p q hp hq
    have hind := hT.indep (shiftCell (j * d) p) (shiftCell (j * d) q) hp hq
    rwa [adj_shift hs p q] at hind
  · intro v hv1 hv2 hv3
    simp only [Nat.zero_mul, Nat.zero_add] at hv1 hv2
    rcases hT.dom (shiftCell (j * d) v) (by simp [shiftCell]; omega)
        (by simp [shiftCell]; omega) hv3 with hocc | ⟨u, hu, hadj⟩
    · exact Or.inl hocc
    · right
      have hsu := hT.supp u hu
      refine ⟨(u.1 - j * d, u.2), ?_, ?_⟩
      · unfold unshiftStrip
        rwa [Nat.sub_add_cancel hsu.1]
      · have eu : shiftCell (j * d) (u.1 - j * d, u.2) = u :=
          Prod.ext (Nat.sub_add_cancel hsu.1) rfl
        rw [← eu] at hadj
        exact (adj_shift hs _ _).mp hadj

theorem stripValid_shift_iff {d n j : Nat} (hd : d % 2 = 0) (S : Cell → Bool) :
    StripValid d n j (shiftStrip (j * d) S) ↔ StripValid d n 0 S := by
  constructor
  · intro h
    simpa [unshift_shift] using stripValid_unshift hd h
  · exact stripValid_shift hd

/-! ### Transport of cell lists, factors and stripWeight -/

theorem colCells_shift (n x s : Nat) :
    colCells n (x + s) = (colCells n x).map (shiftCell s) := by
  unfold colCells shiftCell
  rw [List.map_map]
  rfl

theorem stripCells_shift (d n j : Nat) :
    stripCells d n j = (stripCells d n 0).map (shiftCell (j * d)) := by
  unfold stripCells
  rw [List.map_flatMap]
  congr 1
  funext i
  simp only [Nat.zero_mul, Nat.zero_add, ← colCells_shift]
  rw [Nat.add_comm i (j * d)]

theorem interiorCells_shift (d n j : Nat) :
    interiorCells d n j = (interiorCells d n 0).map (shiftCell (j * d)) := by
  unfold interiorCells
  rw [List.map_flatMap]
  congr 1
  funext i
  simp only [Nat.zero_mul, Nat.zero_add, ← colCells_shift]
  have e : 1 + i + j * d = j * d + 1 + i := by omega
  rw [e]

theorem list_all_map {α β : Type} (l : List α) (f : α → β) (p : β → Bool) :
    (l.map f).all p = l.all (fun x => p (f x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem list_any_map {α β : Type} (l : List α) (f : α → β) (p : β → Bool) :
    (l.map f).any p = l.any (fun x => p (f x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem prodOver_map {α β : Type} (f : β → Nat) (g : α → β) :
    ∀ (l : List α), prodOver f (l.map g) = prodOver (fun x => f (g x)) l
  | [] => rfl
  | x :: xs => by simp only [List.map_cons, prodOver, prodOver_map f g xs]

theorem decide_adj_shift {s : Nat} (hs : s % 2 = 0) (p q : Cell) :
    decide (adj (shiftCell s p) (shiftCell s q)) = decide (adj p q) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact adj_shift hs p q

theorem decide_ne_shift (s : Nat) (p q : Cell) :
    decide (shiftCell s p ≠ shiftCell s q) = decide (p ≠ q) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, ne_eq]
  exact ⟨fun h heq => h (heq ▸ rfl), fun h heq => h (shiftCell_inj s heq)⟩

private theorem list_all_congr {α : Type} (l : List α) {p q : α → Bool}
    (h : ∀ x, x ∈ l → p x = q x) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.all_cons, h x List.mem_cons_self,
        ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

private theorem list_any_congr {α : Type} (l : List α) {p q : α → Bool}
    (h : ∀ x, x ∈ l → p x = q x) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.any_cons, h x List.mem_cons_self,
        ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem uncovB_shift {d n j : Nat} (hd : d % 2 = 0) (S : Cell → Bool) (p : Cell) :
    uncovB d n j (shiftStrip (j * d) S) (shiftCell (j * d) p) = uncovB d n 0 S p := by
  have hs : (j * d) % 2 = 0 := mul_even_of_even j hd
  unfold uncovB
  rw [shiftStrip_apply, stripCells_shift, list_all_map]
  congr 1
  exact list_all_congr _ fun u _ => by rw [shiftStrip_apply, decide_adj_shift hs]

theorem redB_shift {d n j : Nat} (hd : d % 2 = 0) (S : Cell → Bool) (p : Cell) :
    redB d n j (shiftStrip (j * d) S) (shiftCell (j * d) p) = redB d n 0 S p := by
  have hs : (j * d) % 2 = 0 := mul_even_of_even j hd
  unfold redB
  rw [interiorCells_shift, list_all_map]
  refine list_all_congr _ fun v _ => ?_
  rw [shiftStrip_apply, decide_ne_shift, stripCells_shift, list_any_map]
  congr 1
  exact list_any_congr _ fun u _ => by rw [shiftStrip_apply, decide_ne_shift, decide_adj_shift hs]

theorem factor_shift {d n j : Nat} (hd : d % 2 = 0) (S : Cell → Bool) (p : Cell) :
    factor d n j (shiftStrip (j * d) S) (shiftCell (j * d) p) = factor d n 0 S p := by
  unfold factor
  rw [uncovB_shift hd, shiftStrip_apply, redB_shift hd]

theorem leftW_shift {d n j : Nat} (hd : d % 2 = 0) (S : Cell → Bool) :
    leftW d n j (shiftStrip (j * d) S) = leftW d n 0 S := by
  unfold leftW
  have hcol : colCells n (j * d) = (colCells n 0).map (shiftCell (j * d)) := by
    simpa [Nat.zero_add] using colCells_shift n 0 (j * d)
  rw [hcol, prodOver_map]
  simp only [Nat.zero_mul]
  exact prodOver_congr _ fun p _ => factor_shift hd S p

theorem rightW_shift {d n j : Nat} (hd : d % 2 = 0) (S : Cell → Bool) :
    rightW d n j (shiftStrip (j * d) S) = rightW d n 0 S := by
  unfold rightW
  have hcol : colCells n (j * d + d) = (colCells n (0 * d + d)).map (shiftCell (j * d)) := by
    have h := colCells_shift n d (j * d)
    simpa [Nat.zero_mul, Nat.zero_add, Nat.add_comm d (j * d)] using h
  rw [hcol, prodOver_map]
  exact prodOver_congr _ fun p _ => factor_shift hd S p

theorem stripWeight_shift {d n j : Nat} (hd : d % 2 = 0) (S : Cell → Bool) :
    stripWeight d n j (shiftStrip (j * d) S) = stripWeight d n 0 S := by
  unfold stripWeight
  rw [leftW_shift hd, rightW_shift hd]

/-! ### Bijection of valid strips and matrix invariance -/

/-- Explicit bijection between valid strips of index `0` with boundary `(σ, τ)`
and valid strips of index `j` with boundary `(σ, τ)` for even `d`. -/
theorem valid_strip_bijection {d n j : Nat} (hd : d % 2 = 0) (σ τ : Pat) :
    (∀ S, (StripValid d n 0 S ∧ colPat n S 0 = σ ∧ colPat n S d = τ) →
      (StripValid d n j (shiftStrip (j * d) S) ∧
        colPat n (shiftStrip (j * d) S) (j * d) = σ ∧
        colPat n (shiftStrip (j * d) S) (j * d + d) = τ)) ∧
    (∀ T, (StripValid d n j T ∧ colPat n T (j * d) = σ ∧ colPat n T (j * d + d) = τ) →
      (StripValid d n 0 (unshiftStrip (j * d) T) ∧
        colPat n (unshiftStrip (j * d) T) 0 = σ ∧
        colPat n (unshiftStrip (j * d) T) d = τ)) ∧
    (∀ S, unshiftStrip (j * d) (shiftStrip (j * d) S) = S) ∧
    (∀ T, StripValid d n j T → shiftStrip (j * d) (unshiftStrip (j * d) T) = T) ∧
    (∀ S, stripWeight d n j (shiftStrip (j * d) S) = stripWeight d n 0 S) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro S ⟨hS, h0, hdPat⟩
    refine ⟨stripValid_shift hd hS, ?_, ?_⟩
    · rw [colPat_shift_left, h0]
    · rw [colPat_shift_right, hdPat]
  · rintro T ⟨hT, hL, hR⟩
    refine ⟨stripValid_unshift hd hT, ?_, ?_⟩
    · rw [colPat_unshift_left, hL]
    · rw [colPat_unshift_right, hR]
  · intro S; exact unshift_shift (j * d) S
  · intro T hT; exact shift_unshift_of_supp (fun p hp => (hT.supp p hp).1)
  · intro S; exact stripWeight_shift hd S

theorem mem_map_stripLists {d n j : Nat} (hd : d % 2 = 0) (σ τ : Pat) (T : Cell → Bool) :
    T ∈ (stripLists d n 0 σ τ).map (shiftStrip (j * d)) ↔ T ∈ stripLists d n j σ τ := by
  rw [List.mem_map, mem_stripLists]
  constructor
  · rintro ⟨S, hS, rfl⟩
    rw [mem_stripLists, Nat.zero_mul, Nat.zero_add] at hS
    refine ⟨stripValid_shift hd hS.1, ?_, ?_⟩
    · rw [colPat_shift_left, hS.2.1]
    · rw [colPat_shift_right, hS.2.2]
  · rintro ⟨hT, hL, hR⟩
    refine ⟨unshiftStrip (j * d) T, ?_, shift_unshift_of_supp (fun p hp => (hT.supp p hp).1)⟩
    rw [mem_stripLists, Nat.zero_mul, Nat.zero_add]
    refine ⟨stripValid_unshift hd hT, ?_, ?_⟩
    · rw [colPat_unshift_left, hL]
    · rw [colPat_unshift_right, hR]

theorem stripLists_map_perm {d n j : Nat} (hd : d % 2 = 0) (σ τ : Pat) :
    ((stripLists d n 0 σ τ).map (shiftStrip (j * d))).Perm (stripLists d n j σ τ) := by
  have hnd1 : ((stripLists d n 0 σ τ).map (shiftStrip (j * d))).Nodup :=
    map_nodup_of_injOn _ _ (stripLists_nodup d n 0 σ τ)
      fun _ _ _ _ h => shiftStrip_inj (j * d) h
  have hnd2 := stripLists_nodup d n j σ τ
  exact (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr (mem_map_stripLists hd σ τ)

theorem stripLists_length_eq {d n j : Nat} (hd : d % 2 = 0) (σ τ : Pat) :
    (stripLists d n j σ τ).length = (stripLists d n 0 σ τ).length := by
  simpa using (stripLists_map_perm hd σ τ).symm.length_eq

/-- **Main theorem (canonical strip lists).** For every even `d`, every strip
index `j`, every height `n` and every pair of end patterns `σ, τ`, the
weighted strip matrix at `j` equals the matrix at `0`. -/
theorem Aof_stripLists_shift {d : Nat} (hd : d % 2 = 0) (j n : Nat) (σ τ : Pat) :
    Aof (stripLists d n) d n j σ τ = Aof (stripLists d n) d n 0 σ τ := by
  unfold Aof
  rw [← sumOver_perm (stripWeight d n j) (stripLists_map_perm hd σ τ), sumOver_map]
  exact sumOver_congr _ fun S _ => stripWeight_shift hd S

/-- **Main theorem (generic strip lists).** For any duplicate-free family `L`
holding the valid strips of each index `j` and end patterns `(σ, τ)`,
`Aof L d n j σ τ = Aof L d n 0 σ τ` whenever `d` is even. -/
theorem Aof_shift {d n j : Nat} (hd : d % 2 = 0)
    (L : Nat → Pat → Pat → List (Cell → Bool))
    (hLnd : ∀ j σ τ, (L j σ τ).Nodup)
    (hL : ∀ j σ τ S, S ∈ L j σ τ ↔
      StripValid d n j S ∧ colPat n S (j * d) = σ ∧ colPat n S (j * d + d) = τ)
    (σ τ : Pat) :
    Aof L d n j σ τ = Aof L d n 0 σ τ := by
  rw [Aof_eq hLnd (stripLists_nodup d n)
        (fun j' σ' τ' S => (hL j' σ' τ' S).trans (mem_stripLists d n j' σ' τ' S).symm) j σ τ,
      Aof_eq hLnd (stripLists_nodup d n)
        (fun j' σ' τ' S => (hL j' σ' τ' S).trans (mem_stripLists d n j' σ' τ' S).symm) 0 σ τ]
  exact Aof_stripLists_shift hd j n σ τ

/-- Corollary of `chain_transfer`: for even `d` and `m ≥ 1`, every factor in the
path product uses the strip-`0` matrix `Aof L d n 0`. -/
theorem chain_transfer_even {d n m : Nat} (hd : d % 2 = 0) (hm : 1 ≤ m)
    (L : Nat → Pat → Pat → List (Cell → Bool))
    (hLnd : ∀ j σ τ, (L j σ τ).Nodup)
    (hL : ∀ j σ τ S, S ∈ L j σ τ ↔
      StripValid d n j S ∧ colPat n S (j * d) = σ ∧ colPat n S (j * d + d) = τ)
    (chains : List Chain) (hnd : chains.Nodup)
    (hmem : ∀ c, c ∈ chains ↔ ChainValid d n m c) :
    sumOver (chainWeight d n m) chains =
      sumOver (pathProd (fun _ => Aof L d n 0)) (tuples n (m + 1)) := by
  rw [chain_transfer hm L hLnd hL chains hnd hmem]
  apply sumOver_congr
  intro t _
  unfold pathProd
  apply prodOver_congr
  intro j _
  exact Aof_shift hd L hLnd hL (t.getD j []) (t.getD (j + 1) [])

/-! ### Odd-`d` necessity counterexample (`d = 3, n = 2`) -/

/-- An odd column shift does not preserve `adj`: `(0,0) ~ (1,1)` while `(1,0) ≁ (2,1)`. -/
theorem odd_shift_adj_breaks :
    adj (0, 0) (1, 1) ∧ ¬ adj (shiftCell 1 (0, 0)) (shiftCell 1 (1, 1)) := by
  decide

private def cexS0 : Cell → Bool :=
  fun p => decide (p = (0, 1) ∨ p = (1, 0) ∨ p = (2, 1) ∨ p = (3, 0))

private def cexS1 : Cell → Bool :=
  fun p => decide (p = (3, 1) ∨ p = (6, 0))

private theorem cexS0_valid :
    StripValid 3 2 0 cexS0 ∧ colPat 2 cexS0 0 = [false, true] ∧ colPat 2 cexS0 3 = [true, false] := by
  refine ⟨⟨?_, ?_, ?_⟩, by decide, by decide⟩
  · intro p hp
    simp only [cexS0, decide_eq_true_eq] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> omega
  · intro p q hp hq
    simp only [cexS0, decide_eq_true_eq] at hp hq
    rcases hp with rfl | rfl | rfl | rfl <;>
      rcases hq with rfl | rfl | rfl | rfl <;> decide
  · intro v hv1 hv2 hv3
    rcases v with ⟨vx, vk⟩
    simp only at hv1 hv2 hv3
    have hvx : vx = 1 ∨ vx = 2 := by omega
    have hvk : vk = 0 ∨ vk = 1 := by omega
    rcases hvx with rfl | rfl <;> rcases hvk with rfl | rfl
    · exact Or.inl (by decide)
    · exact Or.inr ⟨(0, 1), by decide, by decide⟩
    · exact Or.inr ⟨(3, 0), by decide, by decide⟩
    · exact Or.inl (by decide)

private theorem cexS0_unique {S : Cell → Bool}
    (hS : StripValid 3 2 0 S) (h0 : colPat 2 S 0 = [false, true])
    (h3 : colPat 2 S 3 = [true, false]) : S = cexS0 := by
  have h00 : S (0, 0) = false := by simpa [colPat] using congrArg (fun l => l.getD 0 false) h0
  have h01 : S (0, 1) = true := by simpa [colPat] using congrArg (fun l => l.getD 1 false) h0
  have h30 : S (3, 0) = true := by simpa [colPat] using congrArg (fun l => l.getD 0 false) h3
  have h31 : S (3, 1) = false := by simpa [colPat] using congrArg (fun l => l.getD 1 false) h3
  have h11 : S (1, 1) = false := by
    cases e : S (1, 1)
    · rfl
    · exact absurd (by decide : adj (0, 1) (1, 1)) (hS.indep _ _ h01 e)
  have h20 : S (2, 0) = false := by
    cases e : S (2, 0)
    · rfl
    · exact absurd (by decide : adj (3, 0) (2, 0)) (hS.indep _ _ h30 e)
  have h10 : S (1, 0) = true := by
    rcases hS.dom (1, 0) (by omega) (by omega) (by omega) with h | ⟨u, hu, hadj⟩
    · exact h
    · have hsu := hS.supp u hu
      rcases u with ⟨ux, uk⟩
      simp only [Nat.zero_mul, Nat.zero_add] at hsu
      have hux : ux = 0 ∨ ux = 1 ∨ ux = 2 ∨ ux = 3 := by omega
      have huk : uk = 0 ∨ uk = 1 := by omega
      rcases hux with rfl | rfl | rfl | rfl <;> rcases huk with rfl | rfl
      · simp [h00] at hu
      · exact absurd hadj (by decide)
      · exact hu
      · simp [h11] at hu
      · simp [h20] at hu
      · exact absurd hadj (by decide)
      · exact absurd hadj (by decide)
      · simp [h31] at hu
  have h21 : S (2, 1) = true := by
    rcases hS.dom (2, 1) (by omega) (by omega) (by omega) with h | ⟨u, hu, hadj⟩
    · exact h
    · have hsu := hS.supp u hu
      rcases u with ⟨ux, uk⟩
      simp only [Nat.zero_mul, Nat.zero_add] at hsu
      have hux : ux = 0 ∨ ux = 1 ∨ ux = 2 ∨ ux = 3 := by omega
      have huk : uk = 0 ∨ uk = 1 := by omega
      rcases hux with rfl | rfl | rfl | rfl <;> rcases huk with rfl | rfl
      · simp [h00] at hu
      · exact absurd hadj (by decide)
      · exact absurd hadj (by decide)
      · simp [h11] at hu
      · simp [h20] at hu
      · exact hu
      · exact absurd hadj (by decide)
      · simp [h31] at hu
  funext ⟨x, k⟩
  by_cases hbox : x ≤ 3 ∧ k < 2
  · have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
    have hk : k = 0 ∨ k = 1 := by omega
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hk with rfl | rfl
    · simp [h00, cexS0]
    · simp [h01, cexS0]
    · simp [h10, cexS0]
    · simp [h11, cexS0]
    · simp [h20, cexS0]
    · simp [h21, cexS0]
    · simp [h30, cexS0]
    · simp [h31, cexS0]
  · have hSf : S (x, k) = false := by
      cases e : S (x, k)
      · rfl
      · have hs := hS.supp _ e
        simp only [Nat.zero_mul, Nat.zero_add] at hs
        omega
    have hCf : cexS0 (x, k) = false := by
      unfold cexS0
      rw [decide_eq_false_iff_not]
      simp only [Prod.mk.injEq]
      omega
    rw [hSf, hCf]

private theorem cexS1_valid :
    StripValid 3 2 1 cexS1 ∧ colPat 2 cexS1 3 = [false, true] ∧ colPat 2 cexS1 6 = [true, false] := by
  refine ⟨⟨?_, ?_, ?_⟩, by decide, by decide⟩
  · intro p hp
    simp only [cexS1, decide_eq_true_eq] at hp
    rcases hp with rfl | rfl <;> omega
  · intro p q hp hq
    simp only [cexS1, decide_eq_true_eq] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> decide
  · intro v hv1 hv2 hv3
    rcases v with ⟨vx, vk⟩
    simp only at hv1 hv2 hv3
    have hvx : vx = 4 ∨ vx = 5 := by omega
    have hvk : vk = 0 ∨ vk = 1 := by omega
    rcases hvx with rfl | rfl <;> rcases hvk with rfl | rfl
    · exact Or.inr ⟨(3, 1), by decide, by decide⟩
    · exact Or.inr ⟨(3, 1), by decide, by decide⟩
    · exact Or.inr ⟨(6, 0), by decide, by decide⟩
    · exact Or.inr ⟨(6, 0), by decide, by decide⟩

private theorem cexS1_unique {S : Cell → Bool}
    (hS : StripValid 3 2 1 S) (h3 : colPat 2 S 3 = [false, true])
    (h6 : colPat 2 S 6 = [true, false]) : S = cexS1 := by
  have h30 : S (3, 0) = false := by simpa [colPat] using congrArg (fun l => l.getD 0 false) h3
  have h31 : S (3, 1) = true := by simpa [colPat] using congrArg (fun l => l.getD 1 false) h3
  have h60 : S (6, 0) = true := by simpa [colPat] using congrArg (fun l => l.getD 0 false) h6
  have h61 : S (6, 1) = false := by simpa [colPat] using congrArg (fun l => l.getD 1 false) h6
  have h40 : S (4, 0) = false := by
    cases e : S (4, 0)
    · rfl
    · exact absurd (by decide : adj (3, 1) (4, 0)) (hS.indep _ _ h31 e)
  have h41 : S (4, 1) = false := by
    cases e : S (4, 1)
    · rfl
    · exact absurd (by decide : adj (3, 1) (4, 1)) (hS.indep _ _ h31 e)
  have h50 : S (5, 0) = false := by
    cases e : S (5, 0)
    · rfl
    · exact absurd (by decide : adj (6, 0) (5, 0)) (hS.indep _ _ h60 e)
  have h51 : S (5, 1) = false := by
    cases e : S (5, 1)
    · rfl
    · exact absurd (by decide : adj (6, 0) (5, 1)) (hS.indep _ _ h60 e)
  funext ⟨x, k⟩
  by_cases hbox : 3 ≤ x ∧ x ≤ 6 ∧ k < 2
  · have hx : x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by omega
    have hk : k = 0 ∨ k = 1 := by omega
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hk with rfl | rfl
    · simp [h30, cexS1]
    · simp [h31, cexS1]
    · simp [h40, cexS1]
    · simp [h41, cexS1]
    · simp [h50, cexS1]
    · simp [h51, cexS1]
    · simp [h60, cexS1]
    · simp [h61, cexS1]
  · have hSf : S (x, k) = false := by
      cases e : S (x, k)
      · rfl
      · have hs := hS.supp _ e
        omega
    have hCf : cexS1 (x, k) = false := by
      unfold cexS1
      rw [decide_eq_false_iff_not]
      simp only [Prod.mk.injEq]
      omega
    rw [hSf, hCf]

/-- Exact values on `d = 3, n = 2`, `(σ, τ) = ([false, true], [true, false])`:
strip `0` has matrix entry `18496` while strip `1` has matrix entry `83521`. -/
theorem odd_d_counterexample_values :
    Aof (stripLists 3 2) 3 2 0 [false, true] [true, false] = 18496 ∧
    Aof (stripLists 3 2) 3 2 1 [false, true] [true, false] = 83521 := by
  constructor
  · unfold Aof
    have hmem : ∀ S, S ∈ stripLists 3 2 0 [false, true] [true, false] ↔ S ∈ [cexS0] := by
      intro S
      rw [mem_stripLists, List.mem_singleton]
      exact ⟨fun ⟨h1, h2, h3⟩ => cexS0_unique h1 h2 h3, fun h => h ▸ cexS0_valid⟩
    rw [sumOver_eq_of_mem_iff _ (stripLists_nodup 3 2 0 _ _) (by simp) hmem]
    simp only [sumOver, Nat.add_zero]
    decide
  · unfold Aof
    have hmem : ∀ S, S ∈ stripLists 3 2 1 [false, true] [true, false] ↔ S ∈ [cexS1] := by
      intro S
      rw [mem_stripLists, List.mem_singleton]
      exact ⟨fun ⟨h1, h2, h3⟩ => cexS1_unique h1 h2 h3, fun h => h ▸ cexS1_valid⟩
    rw [sumOver_eq_of_mem_iff _ (stripLists_nodup 3 2 1 _ _) (by simp) hmem]
    simp only [sumOver, Nat.add_zero]
    decide

/-- **Necessity of the even hypothesis.** At odd period `d = 3` and height `n = 2`,
the strip-`1` matrix differs from the strip-`0` matrix. -/
theorem odd_d_counterexample :
    Aof (stripLists 3 2) 3 2 1 [false, true] [true, false] ≠
      Aof (stripLists 3 2) 3 2 0 [false, true] [true, false] := by
  have ⟨h0, h1⟩ := odd_d_counterexample_values
  rw [h0, h1]
  decide

end AutoMath.TriangularStripShift
