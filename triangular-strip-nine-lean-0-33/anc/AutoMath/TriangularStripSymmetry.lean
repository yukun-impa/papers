import AutoMath.TriangularStripShift

/-!
Even-period reflection symmetry of `A_0` and a `Nat` power-of-two Blakley–Roy
lower bound for the triangular maximal hard-core strip transfer matrix.

Part (a): for even column period `d` (`d % 2 = 0`), horizontal reflection
`reflectCell d (x, k) = (d - x, k)` satisfies `(d - x) % 2 = x % 2` for `x ≤ d`,
hence preserves doubled-row adjacency `adj` on columns `0..d`. Consequently,
`reflectStrip d S p = if p.1 ≤ d then S (d - p.1, p.2) else false` is an
involution on `StripValid d n 0` that swaps `colPat n S 0` with `colPat n S d`,
preserves `interiorCells d n 0` and `stripCells d n 0` membership, transports
`uncovB`, `redB`, and `factor` equivariantly, swaps `leftW d n 0` with
`rightW d n 0`, and preserves `stripWeight d n 0`. Therefore
`A_0 σ τ = A_0 τ σ` for both `stripLists d n` and any generic valid-strip
list family `L`. At odd period `d = 3`, `n = 2`, symmetry breaks:
`A_0 [false, true] [true, false] = 18496 ≠ 83521 = A_0 [true, false] [false, true]`.

Part (b): in `Nat` without real eigenvalues or subtraction, we prove finite
Cauchy–Schwarz `(dotVec ps u v)^2 ≤ dotVec ps u u * dotVec ps v v`,
self-adjointness of `matVec ps A` for symmetric `A`, the iterative bound
`(dotVec ps x (matVec ps A x))^(2^r) ≤ (dotVec ps x x)^(2^r - 1) * dotVec ps x (powVec ps A (2^r) x)`,
the path-sum identity linking `dotVec (pats n) x (powVec (pats n) A k x)` to
`tuples n (k + 1)`, and combine with `chain_transfer_even` at `m = 2^r` to
bound `(xᵀ A_0 x)^(2^r)` in terms of `xᵀ x` and `sumOver (chainWeight d n (2^r))`.

Init-only. No Mathlib, standard axioms only.
-/

namespace AutoMath.TriangularStripSymmetry

open AutoMath.TriangularWeightedCompletion
open AutoMath.TriangularCompletionFibre
open AutoMath.TriangularStripChain
open AutoMath.TriangularStripTransfer
open AutoMath.TriangularStripShift

/-! ### Part (a): Reflection on cells, adjacency, and strips -/

def reflectCell (d : Nat) (p : Cell) : Cell := (d - p.1, p.2)

def reflectStrip (d : Nat) (S : Cell → Bool) (p : Cell) : Bool :=
  if p.1 ≤ d then S (d - p.1, p.2) else false

theorem reflectCell_invol {d : Nat} {p : Cell} (hp : p.1 ≤ d) :
    reflectCell d (reflectCell d p) = p := by
  rcases p with ⟨x, k⟩
  simp only [reflectCell] at hp ⊢
  exact Prod.ext (by omega) rfl

theorem reflectCell_inj {d : Nat} {p q : Cell} (hp : p.1 ≤ d) (hq : q.1 ≤ d)
    (h : reflectCell d p = reflectCell d q) : p = q := by
  have := congrArg (reflectCell d) h
  rwa [reflectCell_invol hp, reflectCell_invol hq] at this

theorem sub_mod_two {d x : Nat} (hd : d % 2 = 0) (hx : x ≤ d) : (d - x) % 2 = x % 2 := by
  omega

theorem toSite_reflect {d : Nat} (hd : d % 2 = 0) {p : Cell} (hp : p.1 ≤ d) :
    toSite (reflectCell d p) = ((d : Int) - (toSite p).1, (toSite p).2) := by
  rcases p with ⟨x, k⟩
  simp only [toSite, reflectCell] at hp ⊢
  rw [sub_mod_two hd hp]
  exact Prod.ext (by omega) rfl

theorem adjacent_reflect (d : Int) (p q : Site) :
    adjacent (d - p.1, p.2) (d - q.1, q.2) ↔ adjacent p q := by
  constructor
  · intro h
    rcases h with ⟨_, _ | _⟩ | ⟨_ | _, _ | _⟩
    · refine Or.inl ⟨?_, Or.inl ?_⟩ <;> omega
    · refine Or.inl ⟨?_, Or.inr ?_⟩ <;> omega
    · refine Or.inr ⟨Or.inr ?_, Or.inl ?_⟩ <;> omega
    · refine Or.inr ⟨Or.inr ?_, Or.inr ?_⟩ <;> omega
    · refine Or.inr ⟨Or.inl ?_, Or.inl ?_⟩ <;> omega
    · refine Or.inr ⟨Or.inl ?_, Or.inr ?_⟩ <;> omega
  · intro h
    rcases h with ⟨_, _ | _⟩ | ⟨_ | _, _ | _⟩
    · refine Or.inl ⟨?_, Or.inl ?_⟩ <;> omega
    · refine Or.inl ⟨?_, Or.inr ?_⟩ <;> omega
    · refine Or.inr ⟨Or.inr ?_, Or.inl ?_⟩ <;> omega
    · refine Or.inr ⟨Or.inr ?_, Or.inr ?_⟩ <;> omega
    · refine Or.inr ⟨Or.inl ?_, Or.inl ?_⟩ <;> omega
    · refine Or.inr ⟨Or.inl ?_, Or.inr ?_⟩ <;> omega

theorem adj_reflect {d : Nat} (hd : d % 2 = 0) {p q : Cell}
    (hp : p.1 ≤ d) (hq : q.1 ≤ d) :
    adj (reflectCell d p) (reflectCell d q) ↔ adj p q := by
  unfold adj
  rw [toSite_reflect hd hp, toSite_reflect hd hq]
  exact adjacent_reflect (d : Int) (toSite p) (toSite q)

theorem reflectStrip_apply {d : Nat} (S : Cell → Bool) {p : Cell} (hp : p.1 ≤ d) :
    reflectStrip d S (reflectCell d p) = S p := by
  rcases p with ⟨x, k⟩
  have hle : d - x ≤ d := Nat.sub_le d x
  simp only [reflectStrip, reflectCell, hle, ↓reduceIte]
  have e : d - (d - x) = x := by omega
  rw [e]

theorem reflectStrip_invol {d : Nat} {S : Cell → Bool} (hsupp : ∀ p, S p = true → p.1 ≤ d) :
    reflectStrip d (reflectStrip d S) = S := by
  funext ⟨x, k⟩
  unfold reflectStrip
  by_cases hx : x ≤ d
  · rw [ifPos hx, ifPos (by omega)]
    have e : d - (d - x) = x := by omega
    rw [e]
  · rw [ifNeg hx]
    cases e : S (x, k)
    · rfl
    · exact absurd (hsupp (x, k) e) hx

theorem reflectStrip_inj {d : Nat} {S S' : Cell → Bool}
    (hS : ∀ p, S p = true → p.1 ≤ d) (hS' : ∀ p, S' p = true → p.1 ≤ d)
    (h : reflectStrip d S = reflectStrip d S') : S = S' := by
  rw [← reflectStrip_invol hS, ← reflectStrip_invol hS', h]

/-! ### Transport of patterns, StripValid, cell lists, factors, and weights -/

theorem colPat_reflect_left (d n : Nat) (S : Cell → Bool) :
    colPat n (reflectStrip d S) 0 = colPat n S d := by
  unfold colPat
  apply List.map_congr_left
  intro k _
  simp [reflectStrip]

theorem colPat_reflect_right (d n : Nat) (S : Cell → Bool) :
    colPat n (reflectStrip d S) d = colPat n S 0 := by
  unfold colPat
  apply List.map_congr_left
  intro k _
  simp [reflectStrip]

theorem stripValid_reflect {d n : Nat} (hd : d % 2 = 0) {S : Cell → Bool}
    (hS : StripValid d n 0 S) : StripValid d n 0 (reflectStrip d S) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    unfold reflectStrip at hp
    by_cases hle : p.1 ≤ d
    · rw [ifPos hle] at hp
      have hsp := hS.supp _ hp
      simp only [Nat.zero_mul, Nat.zero_add] at hsp ⊢
      exact ⟨Nat.zero_le _, hle, hsp.2.2⟩
    · rw [ifNeg hle] at hp
      cases hp
  · intro p q hp hq
    unfold reflectStrip at hp hq
    by_cases hlp : p.1 ≤ d <;> by_cases hlq : q.1 ≤ d
    · rw [ifPos hlp] at hp
      rw [ifPos hlq] at hq
      have hind := hS.indep _ _ hp hq
      rw [← adj_reflect hd hlp hlq]
      exact hind
    · rw [ifNeg hlq] at hq; cases hq
    · rw [ifNeg hlp] at hp; cases hp
    · rw [ifNeg hlp] at hp; cases hp
  · intro v hv1 hv2 hv3
    simp only [Nat.zero_mul, Nat.zero_add] at hv1 hv2
    let v' : Cell := reflectCell d v
    have hv' : 0 * d < v'.1 ∧ v'.1 < 0 * d + d ∧ v'.2 < n := by
      simp only [v', reflectCell, Nat.zero_mul, Nat.zero_add]
      omega
    rcases hS.dom v' hv'.1 hv'.2.1 hv'.2.2 with hocc | ⟨u', hu', hadj⟩
    · left
      unfold reflectStrip
      rw [ifPos (by omega)]
      exact hocc
    · right
      have hsu := hS.supp u' hu'
      simp only [Nat.zero_mul, Nat.zero_add] at hsu
      refine ⟨reflectCell d u', reflectStrip_apply S hsu.2.1 ▸ hu', ?_⟩
      have ev : reflectCell d v' = v := reflectCell_invol (by omega)
      rw [← ev]
      exact (adj_reflect hd hsu.2.1 (by omega)).mpr hadj

theorem stripValid_reflect_iff {d n : Nat} (hd : d % 2 = 0) {S : Cell → Bool}
    (hsupp : ∀ p, S p = true → p.1 ≤ d) :
    StripValid d n 0 (reflectStrip d S) ↔ StripValid d n 0 S := by
  constructor
  · intro h
    simpa [reflectStrip_invol hsupp] using stripValid_reflect hd h
  · exact stripValid_reflect hd

theorem mem_interiorCells_iff {d n : Nat} {v : Cell} :
    v ∈ interiorCells d n 0 ↔ 0 < v.1 ∧ v.1 < d ∧ v.2 < n := by
  constructor
  · intro h
    have hm := mem_interiorCells h
    simp only [Nat.zero_mul, Nat.zero_add] at hm
    exact hm
  · rintro ⟨h1, h2, h3⟩
    unfold interiorCells
    rw [List.mem_flatMap]
    refine ⟨v.1 - 1, List.mem_range.mpr (by omega), mem_colCells.mpr ⟨by omega, h3⟩⟩

theorem mem_interiorCells_reflect {d n : Nat} {v : Cell} :
    reflectCell d v ∈ interiorCells d n 0 ↔ v ∈ interiorCells d n 0 := by
  rw [mem_interiorCells_iff, mem_interiorCells_iff]
  simp only [reflectCell]
  omega

theorem mem_stripCells_reflect {d n : Nat} {p : Cell} (hp : p.1 ≤ d) :
    reflectCell d p ∈ stripCells d n 0 ↔ p ∈ stripCells d n 0 := by
  rw [mem_stripCells, mem_stripCells]
  simp only [reflectCell, Nat.zero_mul, Nat.zero_add]
  omega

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

private theorem list_all_eq_of_mem_iff {α : Type} {l₁ l₂ : List α}
    (h : ∀ x, x ∈ l₁ ↔ x ∈ l₂) (p : α → Bool) : l₁.all p = l₂.all p := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  exact ⟨fun h1 x hx => h1 x ((h x).mpr hx), fun h2 x hx => h2 x ((h x).mp hx)⟩

private theorem list_any_eq_of_mem_iff {α : Type} {l₁ l₂ : List α}
    (h : ∀ x, x ∈ l₁ ↔ x ∈ l₂) (p : α → Bool) : l₁.any p = l₂.any p := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  exact ⟨fun ⟨x, hx, hp⟩ => ⟨x, (h x).mp hx, hp⟩, fun ⟨x, hx, hp⟩ => ⟨x, (h x).mpr hx, hp⟩⟩

private theorem stripCells_mem_map_reflect (d n : Nat) (u : Cell) :
    u ∈ stripCells d n 0 ↔ u ∈ (stripCells d n 0).map (reflectCell d) := by
  rw [List.mem_map]
  constructor
  · intro hu
    have hbox := mem_stripCells.mp hu
    simp only [Nat.zero_mul, Nat.zero_add] at hbox
    refine ⟨reflectCell d u, (mem_stripCells_reflect hbox.2.1).mpr hu, reflectCell_invol hbox.2.1⟩
  · rintro ⟨v, hv, rfl⟩
    have hbox := mem_stripCells.mp hv
    simp only [Nat.zero_mul, Nat.zero_add] at hbox
    exact (mem_stripCells_reflect hbox.2.1).mpr hv

private theorem interiorCells_mem_map_reflect (d n : Nat) (v : Cell) :
    v ∈ interiorCells d n 0 ↔ v ∈ (interiorCells d n 0).map (reflectCell d) := by
  rw [List.mem_map]
  constructor
  · intro hv
    have hbox := mem_interiorCells_iff.mp hv
    refine ⟨reflectCell d v, mem_interiorCells_reflect.mpr hv, reflectCell_invol (by omega)⟩
  · rintro ⟨w, hw, rfl⟩
    exact mem_interiorCells_reflect.mpr hw

theorem decide_adj_reflect {d : Nat} (hd : d % 2 = 0) {p q : Cell}
    (hp : p.1 ≤ d) (hq : q.1 ≤ d) :
    decide (adj (reflectCell d p) (reflectCell d q)) = decide (adj p q) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact adj_reflect hd hp hq

theorem decide_ne_reflect {d : Nat} {p q : Cell} (hp : p.1 ≤ d) (hq : q.1 ≤ d) :
    decide (reflectCell d p ≠ reflectCell d q) = decide (p ≠ q) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, ne_eq]
  exact ⟨fun h heq => h (heq ▸ rfl), fun h heq => h (reflectCell_inj hp hq heq)⟩

theorem uncovB_reflect {d n : Nat} (hd : d % 2 = 0) (S : Cell → Bool) {p : Cell}
    (hp : p.1 ≤ d) :
    uncovB d n 0 (reflectStrip d S) (reflectCell d p) = uncovB d n 0 S p := by
  unfold uncovB
  rw [reflectStrip_apply S hp]
  congr 1
  rw [list_all_eq_of_mem_iff (stripCells_mem_map_reflect d n), list_all_map]
  refine list_all_congr _ fun u hu => ?_
  have hbox := mem_stripCells.mp hu
  simp only [Nat.zero_mul, Nat.zero_add] at hbox
  rw [reflectStrip_apply S hbox.2.1, decide_adj_reflect hd hbox.2.1 hp]

theorem redB_reflect {d n : Nat} (hd : d % 2 = 0) (S : Cell → Bool) {p : Cell}
    (hp : p.1 ≤ d) :
    redB d n 0 (reflectStrip d S) (reflectCell d p) = redB d n 0 S p := by
  unfold redB
  rw [list_all_eq_of_mem_iff (interiorCells_mem_map_reflect d n), list_all_map]
  refine list_all_congr _ fun v hv => ?_
  have hvbox := mem_interiorCells_iff.mp hv
  have hvle : v.1 ≤ d := by omega
  rw [reflectStrip_apply S hvle, decide_ne_reflect hvle hp]
  congr 1
  rw [list_any_eq_of_mem_iff (stripCells_mem_map_reflect d n), list_any_map]
  refine list_any_congr _ fun u hu => ?_
  have hubox := mem_stripCells.mp hu
  simp only [Nat.zero_mul, Nat.zero_add] at hubox
  rw [reflectStrip_apply S hubox.2.1, decide_ne_reflect hubox.2.1 hp,
    decide_adj_reflect hd hubox.2.1 hvle]

theorem factor_reflect {d n : Nat} (hd : d % 2 = 0) (S : Cell → Bool) {p : Cell}
    (hp : p.1 ≤ d) :
    factor d n 0 (reflectStrip d S) (reflectCell d p) = factor d n 0 S p := by
  unfold factor
  rw [uncovB_reflect hd S hp, reflectStrip_apply S hp, redB_reflect hd S hp]

theorem colCells_reflect_left (d n : Nat) :
    (colCells n d).map (reflectCell d) = colCells n 0 := by
  unfold colCells reflectCell
  rw [List.map_map]
  apply List.map_congr_left
  intro k _
  simp

theorem colCells_reflect_right (d n : Nat) :
    (colCells n 0).map (reflectCell d) = colCells n d := by
  unfold colCells reflectCell
  rw [List.map_map]
  apply List.map_congr_left
  intro k _
  simp

theorem leftW_reflect {d n : Nat} (hd : d % 2 = 0) (S : Cell → Bool) :
    leftW d n 0 (reflectStrip d S) = rightW d n 0 S := by
  unfold leftW rightW
  simp only [Nat.zero_mul, Nat.zero_add]
  rw [← colCells_reflect_left d n, prodOver_map]
  refine prodOver_congr _ fun p hp => ?_
  have hpcol := (mem_colCells.mp hp).1
  exact factor_reflect hd S (by omega)

theorem rightW_reflect {d n : Nat} (hd : d % 2 = 0) (S : Cell → Bool) :
    rightW d n 0 (reflectStrip d S) = leftW d n 0 S := by
  unfold leftW rightW
  simp only [Nat.zero_mul, Nat.zero_add]
  rw [← colCells_reflect_right d n, prodOver_map]
  refine prodOver_congr _ fun p hp => ?_
  have hpcol := (mem_colCells.mp hp).1
  exact factor_reflect hd S (by omega)

theorem stripWeight_reflect {d n : Nat} (hd : d % 2 = 0) (S : Cell → Bool) :
    stripWeight d n 0 (reflectStrip d S) = stripWeight d n 0 S := by
  unfold stripWeight
  rw [leftW_reflect hd S, rightW_reflect hd S, Nat.mul_comm]

/-! ### Reflection symmetry of `A_0` -/

theorem valid_strip_reflect_bijection {d n : Nat} (hd : d % 2 = 0) (σ τ : Pat) :
    (∀ S, (StripValid d n 0 S ∧ colPat n S 0 = σ ∧ colPat n S d = τ) →
      (StripValid d n 0 (reflectStrip d S) ∧
        colPat n (reflectStrip d S) 0 = τ ∧
        colPat n (reflectStrip d S) d = σ)) ∧
    (∀ S, StripValid d n 0 S → reflectStrip d (reflectStrip d S) = S) ∧
    (∀ S, stripWeight d n 0 (reflectStrip d S) = stripWeight d n 0 S) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro S ⟨hS, h0, hdPat⟩
    refine ⟨stripValid_reflect hd hS, ?_, ?_⟩
    · rw [colPat_reflect_left, hdPat]
    · rw [colPat_reflect_right, h0]
  · intro S hS
    exact reflectStrip_invol fun p hp => by
      have := hS.supp p hp
      simp only [Nat.zero_mul, Nat.zero_add] at this
      exact this.2.1
  · intro S
    exact stripWeight_reflect hd S

theorem mem_map_stripLists_reflect {d n : Nat} (hd : d % 2 = 0) (σ τ : Pat) (T : Cell → Bool) :
    T ∈ (stripLists d n 0 σ τ).map (reflectStrip d) ↔ T ∈ stripLists d n 0 τ σ := by
  rw [List.mem_map, mem_stripLists]
  simp only [Nat.zero_mul, Nat.zero_add]
  constructor
  · rintro ⟨S, hS, rfl⟩
    rw [mem_stripLists, Nat.zero_mul, Nat.zero_add] at hS
    refine ⟨stripValid_reflect hd hS.1, ?_, ?_⟩
    · rw [colPat_reflect_left, hS.2.2]
    · rw [colPat_reflect_right, hS.2.1]
  · rintro ⟨hT, h0, hdPat⟩
    have hsupp : ∀ p, T p = true → p.1 ≤ d := fun p hp => by
      have := hT.supp p hp
      simp only [Nat.zero_mul, Nat.zero_add] at this
      exact this.2.1
    refine ⟨reflectStrip d T, ?_, reflectStrip_invol hsupp⟩
    rw [mem_stripLists, Nat.zero_mul, Nat.zero_add]
    refine ⟨stripValid_reflect hd hT, ?_, ?_⟩
    · rw [colPat_reflect_left, hdPat]
    · rw [colPat_reflect_right, h0]

theorem stripLists_reflect_perm {d n : Nat} (hd : d % 2 = 0) (σ τ : Pat) :
    ((stripLists d n 0 σ τ).map (reflectStrip d)).Perm (stripLists d n 0 τ σ) := by
  have hnd1 : ((stripLists d n 0 σ τ).map (reflectStrip d)).Nodup := by
    refine map_nodup_of_injOn _ _ (stripLists_nodup d n 0 σ τ) ?_
    intro S hS S' hS' h
    have hSv := ((mem_stripLists d n 0 σ τ S).mp hS).1
    have hS'v := ((mem_stripLists d n 0 σ τ S').mp hS').1
    exact reflectStrip_inj
      (fun p hp => by simpa [Nat.zero_mul, Nat.zero_add] using (hSv.supp p hp).2.1)
      (fun p hp => by simpa [Nat.zero_mul, Nat.zero_add] using (hS'v.supp p hp).2.1) h
  exact (List.perm_ext_iff_of_nodup hnd1 (stripLists_nodup d n 0 τ σ)).mpr
    (mem_map_stripLists_reflect hd σ τ)

/-- **Symmetry of `A_0` (canonical strip lists).** For every even `d`, height `n`,
and end patterns `σ, τ`, `A_0 σ τ = A_0 τ σ`. -/
theorem Aof_stripLists_symm {d : Nat} (hd : d % 2 = 0) (n : Nat) (σ τ : Pat) :
    Aof (stripLists d n) d n 0 σ τ = Aof (stripLists d n) d n 0 τ σ := by
  unfold Aof
  rw [← sumOver_perm (stripWeight d n 0) (stripLists_reflect_perm hd τ σ), sumOver_map]
  exact sumOver_congr _ fun S _ => stripWeight_reflect hd S

/-- **Symmetry of `A_0` (generic strip lists).** For any duplicate-free family `L`
holding the valid strips of each index `j` and end patterns `(σ, τ)`,
`Aof L d n 0 σ τ = Aof L d n 0 τ σ` whenever `d` is even. -/
theorem Aof_symm {d n : Nat} (hd : d % 2 = 0)
    (L : Nat → Pat → Pat → List (Cell → Bool))
    (hLnd : ∀ j σ τ, (L j σ τ).Nodup)
    (hL : ∀ j σ τ S, S ∈ L j σ τ ↔
      StripValid d n j S ∧ colPat n S (j * d) = σ ∧ colPat n S (j * d + d) = τ)
    (σ τ : Pat) :
    Aof L d n 0 σ τ = Aof L d n 0 τ σ := by
  rw [Aof_eq hLnd (stripLists_nodup d n)
        (fun j' σ' τ' S => (hL j' σ' τ' S).trans (mem_stripLists d n j' σ' τ' S).symm) 0 σ τ,
      Aof_eq hLnd (stripLists_nodup d n)
        (fun j' σ' τ' S => (hL j' σ' τ' S).trans (mem_stripLists d n j' σ' τ' S).symm) 0 τ σ]
  exact Aof_stripLists_symm hd n σ τ

/-! ### Odd-`d` symmetry-breaking counterexample (`d = 3, n = 2`) -/

/-- Odd-period reflection does not preserve `adj`: `(0,0) ~ (1,1)` while
`reflectCell 3 (0,0) = (3,0) ≁ (2,1) = reflectCell 3 (1,1)`. -/
theorem odd_reflect_adj_breaks :
    adj (0, 0) (1, 1) ∧ ¬ adj (reflectCell 3 (0, 0)) (reflectCell 3 (1, 1)) := by
  decide

private def cexSymB : Cell → Bool :=
  fun p => decide (p = (0, 0) ∨ p = (3, 1))

private theorem cexSymB_valid :
    StripValid 3 2 0 cexSymB ∧ colPat 2 cexSymB 0 = [true, false] ∧ colPat 2 cexSymB 3 = [false, true] := by
  refine ⟨⟨?_, ?_, ?_⟩, by decide, by decide⟩
  · intro p hp
    simp only [cexSymB, decide_eq_true_eq] at hp
    rcases hp with rfl | rfl <;> omega
  · intro p q hp hq
    simp only [cexSymB, decide_eq_true_eq] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> decide
  · intro v hv1 hv2 hv3
    rcases v with ⟨vx, vk⟩
    simp only at hv1 hv2 hv3
    have hvx : vx = 1 ∨ vx = 2 := by omega
    have hvk : vk = 0 ∨ vk = 1 := by omega
    rcases hvx with rfl | rfl <;> rcases hvk with rfl | rfl
    · exact Or.inr ⟨(0, 0), by decide, by decide⟩
    · exact Or.inr ⟨(0, 0), by decide, by decide⟩
    · exact Or.inr ⟨(3, 1), by decide, by decide⟩
    · exact Or.inr ⟨(3, 1), by decide, by decide⟩

private theorem cexSymB_unique {S : Cell → Bool}
    (hS : StripValid 3 2 0 S) (h0 : colPat 2 S 0 = [true, false])
    (h3 : colPat 2 S 3 = [false, true]) : S = cexSymB := by
  have h00 : S (0, 0) = true := by simpa [colPat] using congrArg (fun l => l.getD 0 false) h0
  have h01 : S (0, 1) = false := by simpa [colPat] using congrArg (fun l => l.getD 1 false) h0
  have h30 : S (3, 0) = false := by simpa [colPat] using congrArg (fun l => l.getD 0 false) h3
  have h31 : S (3, 1) = true := by simpa [colPat] using congrArg (fun l => l.getD 1 false) h3
  have h10 : S (1, 0) = false := by
    cases e : S (1, 0)
    · rfl
    · exact absurd (by decide : adj (0, 0) (1, 0)) (hS.indep _ _ h00 e)
  have h11 : S (1, 1) = false := by
    cases e : S (1, 1)
    · rfl
    · exact absurd (by decide : adj (0, 0) (1, 1)) (hS.indep _ _ h00 e)
  have h20 : S (2, 0) = false := by
    cases e : S (2, 0)
    · rfl
    · exact absurd (by decide : adj (3, 1) (2, 0)) (hS.indep _ _ h31 e)
  have h21 : S (2, 1) = false := by
    cases e : S (2, 1)
    · rfl
    · exact absurd (by decide : adj (3, 1) (2, 1)) (hS.indep _ _ h31 e)
  funext ⟨x, k⟩
  by_cases hbox : x ≤ 3 ∧ k < 2
  · have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
    have hk : k = 0 ∨ k = 1 := by omega
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hk with rfl | rfl
    · simp [h00, cexSymB]
    · simp [h01, cexSymB]
    · simp [h10, cexSymB]
    · simp [h11, cexSymB]
    · simp [h20, cexSymB]
    · simp [h21, cexSymB]
    · simp [h30, cexSymB]
    · simp [h31, cexSymB]
  · have hSf : S (x, k) = false := by
      cases e : S (x, k)
      · rfl
      · have hs := hS.supp _ e
        simp only [Nat.zero_mul, Nat.zero_add] at hs
        omega
    have hCf : cexSymB (x, k) = false := by
      unfold cexSymB
      rw [decide_eq_false_iff_not]
      simp only [Prod.mk.injEq]
      omega
    rw [hSf, hCf]

/-- Exact `A_0` entries at `d = 3, n = 2`: `18496` vs `83521`. -/
theorem odd_d_symm_counterexample_values :
    Aof (stripLists 3 2) 3 2 0 [false, true] [true, false] = 18496 ∧
    Aof (stripLists 3 2) 3 2 0 [true, false] [false, true] = 83521 := by
  refine ⟨odd_d_counterexample_values.1, ?_⟩
  unfold Aof
  have hmem : ∀ S, S ∈ stripLists 3 2 0 [true, false] [false, true] ↔ S ∈ [cexSymB] := by
    intro S
    rw [mem_stripLists, List.mem_singleton]
    exact ⟨fun ⟨h1, h2, h3⟩ => cexSymB_unique h1 h2 h3, fun h => h ▸ cexSymB_valid⟩
  rw [sumOver_eq_of_mem_iff _ (stripLists_nodup 3 2 0 _ _) (by simp) hmem]
  simp only [sumOver, Nat.add_zero]
  decide

/-- **Necessity of even `d` for `A_0` symmetry.** At `d = 3, n = 2`, `A_0` is not symmetric. -/
theorem odd_d_symm_counterexample :
    Aof (stripLists 3 2) 3 2 0 [false, true] [true, false] ≠
      Aof (stripLists 3 2) 3 2 0 [true, false] [false, true] := by
  have ⟨h1, h2⟩ := odd_d_symm_counterexample_values
  rw [h1, h2]
  decide

/-! ### Part (b): `Nat` Cauchy–Schwarz and power-of-two Blakley–Roy -/

def dotVec (ps : List Pat) (u v : Pat → Nat) : Nat :=
  sumOver (fun s => u s * v s) ps

def matVec (ps : List Pat) (A : Pat → Pat → Nat) (x : Pat → Nat) (σ : Pat) : Nat :=
  sumOver (fun τ => A σ τ * x τ) ps

def powVec (ps : List Pat) (A : Pat → Pat → Nat) : Nat → (Pat → Nat) → (Pat → Nat)
  | 0, x => x
  | k + 1, x => matVec ps A (powVec ps A k x)

theorem powVec_succ_right (ps : List Pat) (A : Pat → Pat → Nat) :
    ∀ (k : Nat) (x : Pat → Nat), powVec ps A (k + 1) x = powVec ps A k (matVec ps A x)
  | 0, _ => rfl
  | k + 1, x => by
      simp only [powVec]
      exact congrArg (matVec ps A) (powVec_succ_right ps A k x)

private theorem two_mul_le_sq_add_sq (x y : Nat) : 2 * x * y ≤ x * x + y * y := by
  have aux : ∀ a b : Nat, a ≤ b → 2 * a * b ≤ a * a + b * b := by
    intro a b hab
    let d := b - a
    have hd : a + d = b := Nat.add_sub_of_le hab
    have h1 : a * b = a * a + a * d := by rw [← hd, Nat.mul_add]
    have h2 : b * b = b * a + b * d := by rw [← hd, Nat.mul_add]
    have h3 : a * d ≤ b * d := Nat.mul_le_mul_right d hab
    have h4 : 2 * a * b = a * b + a * b := by
      rw [Nat.succ_mul, Nat.one_mul, Nat.add_mul]
    rw [h4, h1, h2]
    have hba : b * a = a * b := Nat.mul_comm b a
    omega
  by_cases h : x ≤ y
  · exact aux x y h
  · have hyx : y ≤ x := by omega
    have h' := aux y x hyx
    have e1 : 2 * x * y = 2 * y * x := by
      rw [Nat.mul_assoc, Nat.mul_comm x y, ← Nat.mul_assoc]
    have e2 : x * x + y * y = y * y + x * x := Nat.add_comm _ _
    rw [e1, e2]
    exact h'

private theorem sumOver_mul_sumOver {α β : Type} (f : α → Nat) (g : β → Nat)
    (l₁ : List α) (l₂ : List β) :
    sumOver f l₁ * sumOver g l₂ = sumOver (fun a => sumOver (fun b => f a * g b) l₂) l₁ := by
  rw [← sumOver_mul_const]
  refine sumOver_congr l₁ fun a _ => ?_
  rw [sumOver_const_mul]

/-- Finite Cauchy–Schwarz in `Nat` without subtraction. -/
theorem cauchy_schwarz (ps : List Pat) (u v : Pat → Nat) :
    (dotVec ps u v) ^ 2 ≤ dotVec ps u u * dotVec ps v v := by
  rw [Nat.pow_two]
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 2)
  unfold dotVec
  have hLHS : 2 * (sumOver (fun s => u s * v s) ps * sumOver (fun s => u s * v s) ps) =
      sumOver (fun a => sumOver (fun b => 2 * (u a * v b) * (u b * v a)) ps) ps := by
    rw [sumOver_mul_sumOver, ← sumOver_const_mul]
    refine sumOver_congr ps fun a _ => ?_
    rw [← sumOver_const_mul]
    refine sumOver_congr ps fun b _ => ?_
    have e1 : u a * v a * (u b * v b) = (u a * v b) * (u b * v a) := by
      rw [Nat.mul_assoc, Nat.mul_comm (u b) (v b), Nat.mul_left_comm (v a) (v b) (u b),
        Nat.mul_comm (v a) (u b), ← Nat.mul_assoc]
    rw [e1, ← Nat.mul_assoc 2 (u a * v b) (u b * v a)]
  have hRHS : 2 * (sumOver (fun s => u s * u s) ps * sumOver (fun s => v s * v s) ps) =
      sumOver (fun a => sumOver (fun b =>
        (u a * v b) * (u a * v b) + (u b * v a) * (u b * v a)) ps) ps := by
    let S := sumOver (fun a => sumOver (fun b => (u a * u a) * (v b * v b)) ps) ps
    have hdouble : 2 * S = S + S := by omega
    have hprod : sumOver (fun s => u s * u s) ps * sumOver (fun s => v s * v s) ps = S :=
      sumOver_mul_sumOver _ _ ps ps
    have hswap : S = sumOver (fun a => sumOver (fun b => (u b * u b) * (v a * v a)) ps) ps :=
      sumOver_comm (fun a b => (u a * u a) * (v b * v b)) ps ps
    rw [hprod, hdouble]
    calc
      S + S = S + sumOver (fun a => sumOver (fun b => (u b * u b) * (v a * v a)) ps) ps :=
        congrArg (S + ·) hswap
      _ = sumOver (fun a => sumOver (fun b => (u a * u a) * (v b * v b)) ps +
            sumOver (fun b => (u b * u b) * (v a * v a)) ps) ps := (sumOver_add' _ _ ps).symm
      _ = _ := by
        refine sumOver_congr ps fun a _ => ?_
        rw [← sumOver_add']
        refine sumOver_congr ps fun b _ => ?_
        have e1 : u a * u a * (v b * v b) = (u a * v b) * (u a * v b) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm (u a) (v b) (v b), ← Nat.mul_assoc]
        have e2 : u b * u b * (v a * v a) = (u b * v a) * (u b * v a) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm (u b) (v a) (v a), ← Nat.mul_assoc]
        rw [e1, e2]
  rw [hLHS, hRHS]
  refine sumOver_le ps fun a _ => ?_
  refine sumOver_le ps fun b _ => ?_
  exact two_mul_le_sq_add_sq (u a * v b) (u b * v a)

/-- Self-adjointness of `matVec` for matrices symmetric on `ps`. -/
theorem dotVec_matVec_symm {ps : List Pat} {A : Pat → Pat → Nat}
    (hA : ∀ σ, σ ∈ ps → ∀ τ, τ ∈ ps → A σ τ = A τ σ) (u v : Pat → Nat) :
    dotVec ps u (matVec ps A v) = dotVec ps (matVec ps A u) v := by
  unfold dotVec matVec
  have h1 : sumOver (fun σ => u σ * sumOver (fun τ => A σ τ * v τ) ps) ps =
      sumOver (fun σ => sumOver (fun τ => u σ * (A σ τ * v τ)) ps) ps := by
    refine sumOver_congr ps fun σ _ => (sumOver_const_mul (u σ) _ ps).symm
  have h2 : sumOver (fun τ => sumOver (fun σ => A τ σ * u σ) ps * v τ) ps =
      sumOver (fun τ => sumOver (fun σ => (A τ σ * u σ) * v τ) ps) ps := by
    refine sumOver_congr ps fun τ _ => (sumOver_mul_const (v τ) _ ps).symm
  rw [h1, h2, sumOver_comm]
  refine sumOver_congr ps fun τ hτ => sumOver_congr ps fun σ hσ => ?_
  rw [hA σ hσ τ hτ, Nat.mul_left_comm, Nat.mul_assoc]

theorem dotVec_powVec_add {ps : List Pat} {A : Pat → Pat → Nat}
    (hA : ∀ σ, σ ∈ ps → ∀ τ, τ ∈ ps → A σ τ = A τ σ) :
    ∀ (a b : Nat) (u v : Pat → Nat),
      dotVec ps (powVec ps A a u) (powVec ps A b v) = dotVec ps u (powVec ps A (a + b) v)
  | 0, b, u, v => by simp [powVec]
  | a + 1, b, u, v => by
      simp only [powVec]
      rw [← dotVec_matVec_symm hA (powVec ps A a u) (powVec ps A b v)]
      change dotVec ps (powVec ps A a u) (powVec ps A (b + 1) v) = _
      rw [dotVec_powVec_add hA a (b + 1) u v]
      have e : a + (b + 1) = a + 1 + b := by omega
      rw [e]

theorem blakley_roy_step {ps : List Pat} {A : Pat → Pat → Nat}
    (hA : ∀ σ, σ ∈ ps → ∀ τ, τ ∈ ps → A σ τ = A τ σ) (x : Pat → Nat) (t : Nat) :
    (dotVec ps x (powVec ps A t x)) ^ 2 ≤
      dotVec ps x x * dotVec ps x (powVec ps A (2 * t) x) := by
  have hcs := cauchy_schwarz ps x (powVec ps A t x)
  have hpow := dotVec_powVec_add hA t t x x
  have e : t + t = 2 * t := by omega
  rw [hpow, e] at hcs
  exact hcs

/-- **Power-of-two Blakley–Roy inequality in `Nat`** for any symmetric matrix on `ps`. -/
theorem blakley_roy_pow2 {ps : List Pat} {A : Pat → Pat → Nat}
    (hA : ∀ σ, σ ∈ ps → ∀ τ, τ ∈ ps → A σ τ = A τ σ) (x : Pat → Nat) :
    ∀ r : Nat,
      (dotVec ps x (matVec ps A x)) ^ (2 ^ r) ≤
        (dotVec ps x x) ^ (2 ^ r - 1) * dotVec ps x (powVec ps A (2 ^ r) x)
  | 0 => by simp [powVec]
  | r + 1 => by
      have ih := blakley_roy_pow2 hA x r
      have hsq : ((dotVec ps x (matVec ps A x)) ^ (2 ^ r)) ^ 2 ≤
          ((dotVec ps x x) ^ (2 ^ r - 1) * dotVec ps x (powVec ps A (2 ^ r) x)) ^ 2 :=
        Nat.pow_le_pow_left ih 2
      have hpow_exp : (dotVec ps x (matVec ps A x)) ^ (2 ^ (r + 1)) =
          ((dotVec ps x (matVec ps A x)) ^ (2 ^ r)) ^ 2 := by
        rw [Nat.pow_succ, Nat.pow_mul]
      have hstep := blakley_roy_step hA x (2 ^ r)
      have hmul_sq : ((dotVec ps x x) ^ (2 ^ r - 1) * dotVec ps x (powVec ps A (2 ^ r) x)) ^ 2 =
          (dotVec ps x x) ^ (2 * (2 ^ r - 1)) * (dotVec ps x (powVec ps A (2 ^ r) x)) ^ 2 := by
        rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (2 ^ r - 1) 2]
      have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      have hexp : (2 * (2 ^ r - 1)).succ = 2 ^ (r + 1) - 1 := by
        rw [Nat.pow_succ]
        omega
      have h2t : 2 * (2 ^ r) = 2 ^ (r + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow_exp]
      refine Nat.le_trans hsq ?_
      rw [hmul_sq]
      refine Nat.le_trans (Nat.mul_le_mul_left _ hstep) ?_
      rw [← Nat.mul_assoc, ← Nat.pow_succ, hexp, h2t]
      exact Nat.le_refl _

/-! ### Link to tuple path sums and `chainWeight` -/

private theorem pathProd_append_singleton (A : Nat → Pat → Pat → Nat)
    {u : List Pat} (hu : 0 < u.length) (τ : Pat) :
    pathProd A (u ++ [τ]) = pathProd A u * A (u.length - 1) (u.getD (u.length - 1) []) τ := by
  unfold pathProd
  have h1 : (u ++ [τ]).length - 1 = (u.length - 1) + 1 := by simp; omega
  rw [h1, List.range_succ, TriangularStripTransfer.prodOver_append]
  congr 1
  · apply prodOver_congr
    intro j hj
    have hj := List.mem_range.mp hj
    rw [getD_append_left (l := u) (l' := [τ]) (j := j) (by omega),
      getD_append_left (l := u) (l' := [τ]) (j := j + 1) (by omega)]
  · have e1 : (u ++ [τ]).getD (u.length - 1) [] = u.getD (u.length - 1) [] :=
      getD_append_left (by omega)
    have e2 : (u ++ [τ]).getD ((u.length - 1) + 1) [] = τ := by
      have hidx : (u.length - 1) + 1 = u.length := by omega
      rw [hidx]
      simp [List.getD_eq_getElem?_getD]
    simp only [prodOver, e1, e2, Nat.mul_one]

theorem dotVec_powVec_eq_tuples_gen (n : Nat) (A : Pat → Pat → Nat) :
    ∀ (k : Nat) (x y : Pat → Nat),
      dotVec (pats n) x (powVec (pats n) A k y) =
        sumOver (fun t => x (t.getD 0 []) * pathProd (fun _ => A) t * y (t.getD k []))
          (tuples n (k + 1))
  | 0, x, y => by
      simp only [powVec, dotVec, tuples, sumOver_flatMap, sumOver_map, sumOver, Nat.add_zero,
        List.nil_append]
      refine sumOver_congr (pats n) fun σ _ => ?_
      have e0 : ([σ] : List Pat).getD 0 [] = σ := rfl
      have ep : pathProd (fun _ => A) [σ] = 1 := by simp [pathProd, prodOver]
      rw [e0, ep, Nat.mul_one]
  | k + 1, x, y => by
      rw [powVec_succ_right, dotVec_powVec_eq_tuples_gen n A k x (matVec (pats n) A y)]
      have htups : tuples n (k + 2) =
          (tuples n (k + 1)).flatMap fun u => (pats n).map fun τ => u ++ [τ] := rfl
      rw [htups, sumOver_flatMap]
      refine sumOver_congr (tuples n (k + 1)) fun u hu => ?_
      have hulen : u.length = k + 1 := ((mem_tuples n (k + 1) u).mp hu).1
      rw [sumOver_map]
      unfold matVec
      rw [← sumOver_const_mul]
      refine sumOver_congr (pats n) fun τ _ => ?_
      have e0 : (u ++ [τ]).getD 0 [] = u.getD 0 [] := getD_append_left (by omega)
      have eend : (u ++ [τ]).getD (k + 1) [] = τ := by
        rw [← hulen]
        simp [List.getD_eq_getElem?_getD]
      have epath : pathProd (fun _ => A) (u ++ [τ]) =
          pathProd (fun _ => A) u * A (u.getD k []) τ := by
        have hp := pathProd_append_singleton (fun _ => A) (u := u) (by omega) τ
        rwa [hulen, Nat.add_sub_cancel] at hp
      rw [e0, eend, epath]
      simp only [Nat.mul_assoc]

theorem dotVec_powVec_eq_tuples (n : Nat) (A : Pat → Pat → Nat) (k : Nat) (x : Pat → Nat) :
    dotVec (pats n) x (powVec (pats n) A k x) =
      sumOver (fun t => x (t.getD 0 []) * pathProd (fun _ => A) t * x (t.getD k []))
        (tuples n (k + 1)) :=
  dotVec_powVec_eq_tuples_gen n A k x x

private theorem getD_mem_of_lt {α : Type} :
    ∀ {l : List α} {i : Nat}, i < l.length → ∀ d : α, l.getD i d ∈ l
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | a :: _, 0, _, _ => List.mem_cons_self
  | _ :: xs, i + 1, hi, d => List.mem_cons_of_mem _ (getD_mem_of_lt (by simpa using hi) d)

theorem dotVec_powVec_le_tuples_sum (n : Nat) (A : Pat → Pat → Nat) (k : Nat)
    {x : Pat → Nat} {M : Nat} (hx : ∀ s, s ∈ pats n → x s ≤ M) :
    dotVec (pats n) x (powVec (pats n) A k x) ≤
      M * M * sumOver (pathProd (fun _ => A)) (tuples n (k + 1)) := by
  rw [dotVec_powVec_eq_tuples, ← sumOver_const_mul]
  refine sumOver_le (tuples n (k + 1)) fun t ht => ?_
  have htinfo := (mem_tuples n (k + 1) t).mp ht
  have h0mem : t.getD 0 [] ∈ pats n :=
    (mem_pats n _).mpr (htinfo.2 _ (getD_mem_of_lt (by omega) []))
  have hkmem : t.getD k [] ∈ pats n :=
    (mem_pats n _).mpr (htinfo.2 _ (getD_mem_of_lt (by omega) []))
  have h0 : x (t.getD 0 []) ≤ M := hx _ h0mem
  have hk : x (t.getD k []) ≤ M := hx _ hkmem
  have h1 : x (t.getD 0 []) * pathProd (fun _ => A) t * x (t.getD k []) ≤
      M * pathProd (fun _ => A) t * M :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ h0) hk
  have e : M * pathProd (fun _ => A) t * M = M * M * pathProd (fun _ => A) t := by
    rw [Nat.mul_comm M (pathProd _ t), Nat.mul_assoc, Nat.mul_comm (pathProd _ t) (M * M)]
  exact e ▸ h1

/-- **Combined Blakley–Roy and strip-chain weight bound (generic strip lists).** -/
theorem blakley_roy_chainWeight {d n r : Nat} (hd : d % 2 = 0)
    (L : Nat → Pat → Pat → List (Cell → Bool))
    (hLnd : ∀ j σ τ, (L j σ τ).Nodup)
    (hL : ∀ j σ τ S, S ∈ L j σ τ ↔
      StripValid d n j S ∧ colPat n S (j * d) = σ ∧ colPat n S (j * d + d) = τ)
    (chains : List Chain) (hnd : chains.Nodup)
    (hmem : ∀ c, c ∈ chains ↔ ChainValid d n (2 ^ r) c)
    {x : Pat → Nat} {M : Nat} (hx : ∀ s, s ∈ pats n → x s ≤ M) :
    (dotVec (pats n) x (matVec (pats n) (Aof L d n 0) x)) ^ (2 ^ r) ≤
      (dotVec (pats n) x x) ^ (2 ^ r - 1) *
        (M * M * sumOver (chainWeight d n (2 ^ r)) chains) := by
  have hsym : ∀ σ, σ ∈ pats n → ∀ τ, τ ∈ pats n → Aof L d n 0 σ τ = Aof L d n 0 τ σ :=
    fun σ _ τ _ => Aof_symm hd L hLnd hL σ τ
  have hbr := blakley_roy_pow2 hsym x r
  have hpow := dotVec_powVec_le_tuples_sum n (Aof L d n 0) (2 ^ r) hx
  have htr := chain_transfer_even hd (Nat.one_le_two_pow (n := r)) L hLnd hL chains hnd hmem
  rw [← htr] at hpow
  exact Nat.le_trans hbr (Nat.mul_le_mul_left _ hpow)

/-- **Combined Blakley–Roy and strip-chain weight bound (canonical `stripLists`).** -/
theorem blakley_roy_chainWeight_concrete {d n r : Nat} (hd : d % 2 = 0)
    {x : Pat → Nat} {M : Nat} (hx : ∀ s, s ∈ pats n → x s ≤ M) :
    (dotVec (pats n) x (matVec (pats n) (Aof (stripLists d n) d n 0) x)) ^ (2 ^ r) ≤
      (dotVec (pats n) x x) ^ (2 ^ r - 1) *
        (M * M * sumOver (chainWeight d n (2 ^ r)) (allChains (n := n) (stripLists d n) (2 ^ r))) := by
  obtain ⟨k, hk⟩ : ∃ k, 2 ^ r = k + 1 := ⟨2 ^ r - 1, by have := Nat.one_le_two_pow (n := r); omega⟩
  have hnd : (allChains (n := n) (stripLists d n) (2 ^ r)).Nodup := by
    rw [hk]
    exact allChains_nodup (mem_stripLists d n) (stripLists_nodup d n) k
  have hmem : ∀ c, c ∈ allChains (n := n) (stripLists d n) (2 ^ r) ↔
      ChainValid d n (2 ^ r) c := by
    rw [hk]
    exact mem_allChains (mem_stripLists d n) k
  exact blakley_roy_chainWeight hd (stripLists d n) (stripLists_nodup d n)
    (mem_stripLists d n) (allChains (n := n) (stripLists d n) (2 ^ r)) hnd hmem hx

end AutoMath.TriangularStripSymmetry
