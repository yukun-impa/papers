import Init

/-!
Finite weighted completion for the triangular maximal hard-core model.

An input dominates the interior. Completion adds only internal seam sites, and
the output stays independent. If every interior vertex has a clique of
neighbours in the seam, then for a fixed independent output:

* every inserted site lies in `R`, the occupied seam sites redundant for
  interior domination in the output;
* every retained site of `R` was already redundant in the input.

Encode subsets of an `n`-element `R` by boolean vectors of length `n`, with
`true` for an inserted site. Any selection of those vectors has cleared mass
at most `289 ^ n`, and the full powerset sums to exactly `289 ^ n`, because
`64 + 225 = 289`.

On the triangular lattice in doubled-row coordinates, odd strip width `w ≥ 5`
gives column gap `d = w - 1 ≥ 4`. Seam columns at least 3 apart make the
clique hypothesis true, each interior vertex meets only its own block, and two
side factors are enough: `8² + 15² = 17²`. One side factor is not:
`8 + 15 = 23 > 17`.

This file uses only Init. It stops at the finite lemma and does not claim a
bound on the entropy.
-/

namespace AutoMath.TriangularWeightedCompletion

/-! ### Abstract completion -/

def dominates {V : Type} (adj : V → V → Prop) (interior occupied : V → Prop) : Prop :=
  ∀ v, interior v → occupied v ∨ ∃ u, occupied u ∧ adj u v

def independent {V : Type} (adj : V → V → Prop) (occupied : V → Prop) : Prop :=
  ∀ a b, occupied a → occupied b → ¬ adj a b

/-- Seam neighbours of each interior vertex form a clique. -/
def seamClique {V : Type} (adj : V → V → Prop) (interior seam : V → Prop) : Prop :=
  ∀ v a b, interior v → seam a → seam b → adj a v → adj b v → a ≠ b → adj a b

/-- Deleting `r` still dominates the interior. -/
def redundant {V : Type} (adj : V → V → Prop) (interior occupied : V → Prop) (r : V) : Prop :=
  dominates adj interior (fun v => occupied v ∧ v ≠ r)

/-- Occupied seam site whose deletion still dominates the interior. -/
def redundantSeam {V : Type} (adj : V → V → Prop) (interior seam occupied : V → Prop) (r : V) :
    Prop :=
  occupied r ∧ seam r ∧ redundant adj interior occupied r

/-- Inserted seam sites are redundant in the output. The clique hypothesis is not used. -/
theorem inserted_redundant
    {V : Type} (adj : V → V → Prop)
    (interior seam input inserted : V → Prop)
    (hS : ∀ s, inserted s → seam s)
    (hAS : ∀ v, input v → ¬ inserted v)
    (hdom : dominates adj interior input)
    {s : V} (hs : inserted s) :
    redundantSeam adj interior seam (fun v => input v ∨ inserted v) s := by
  refine ⟨Or.inr hs, hS s hs, ?_⟩
  intro v hv
  rcases hdom v hv with hvA | ⟨u, hu, hadj⟩
  · have hvs : v ≠ s := by
      intro eq
      exact hAS v hvA (eq ▸ hs)
    exact Or.inl ⟨Or.inl hvA, hvs⟩
  · have hus : u ≠ s := by
      intro eq
      exact hAS u hu (eq ▸ hs)
    exact Or.inr ⟨u, ⟨Or.inl hu, hus⟩, hadj⟩

/-- Retained sites of `R` were already redundant in the input.

An insertion that dominated an interior neighbour of a retained seam site would
be a second seam neighbour of that vertex, hence adjacent to the retained site,
contradicting independence of the output. -/
theorem retained_already_redundant
    {V : Type} [DecidableEq V] (adj : V → V → Prop)
    (symm : ∀ a b, adj a b → adj b a)
    (interior seam input inserted : V → Prop)
    (hS : ∀ s, inserted s → seam s)
    (hind : independent adj (fun v => input v ∨ inserted v))
    (hdom : dominates adj interior input)
    (hclique : seamClique adj interior seam)
    {r : V} (hr : redundantSeam adj interior seam (fun v => input v ∨ inserted v) r)
    (hrS : ¬ inserted r) :
    redundant adj interior input r := by
  rcases hr with ⟨hrF, hrSeam, hrRed⟩
  have hrA : input r := by
    rcases hrF with hrA | hrIns
    · exact hrA
    · exact (hrS hrIns).elim
  intro v hv
  rcases hdom v hv with hvA | ⟨u, hu, hadj⟩
  · by_cases hvr : v = r
    · rcases hrRed v hv with hvE | ⟨w, hwE, hwv⟩
      · exact (hvE.2 hvr).elim
      · rcases hwE with ⟨hwF, hwr⟩
        rcases hwF with hwA | hwIns
        · exact Or.inr ⟨w, ⟨hwA, hwr⟩, hwv⟩
        · have hwv' : adj w r := hvr ▸ hwv
          exact (hind r w (Or.inl hrA) (Or.inr hwIns) (symm w r hwv')).elim
    · exact Or.inl ⟨hvA, hvr⟩
  · by_cases hur : u = r
    · rcases hrRed v hv with hvE | ⟨w, hwE, hwv⟩
      · rcases hvE with ⟨hvF, hvr⟩
        rcases hvF with hvA | hvIns
        · exact Or.inl ⟨hvA, hvr⟩
        · have hadj' : adj r v := hur ▸ hadj
          exact (hind r v (Or.inl hrA) (Or.inr hvIns) hadj').elim
      · rcases hwE with ⟨hwF, hwr⟩
        rcases hwF with hwA | hwIns
        · exact Or.inr ⟨w, ⟨hwA, hwr⟩, hwv⟩
        · have hadj' : adj r v := hur ▸ hadj
          have hrw : adj r w :=
            hclique v r w hv hrSeam (hS w hwIns) hadj' hwv hwr.symm
          exact (hind r w (Or.inl hrA) (Or.inr hwIns) hrw).elim
    · exact Or.inr ⟨u, ⟨hu, hur⟩, hadj⟩

/-! ### Preimage mass

A boolean vector of length `n` is a subset of an `n`-element redundant seam.
`true` marks an inserted site and contributes `225 = 15²`; `false` marks a
retained site and contributes `64 = 8²`. -/

def selectedMass : Nat → (List Bool → Bool) → Nat
  | 0, inc => if inc [] then 1 else 0
  | n + 1, inc =>
      64 * selectedMass n (fun v => inc (false :: v)) +
        225 * selectedMass n (fun v => inc (true :: v))

theorem powerset_mass (n : Nat) : selectedMass n (fun _ => true) = 289 ^ n := by
  induction n with
  | zero =>
      simp [selectedMass, Nat.pow_zero]
  | succ n ih =>
      simp only [selectedMass, ih, Nat.pow_succ]
      have hconst : 64 + 225 = 289 := by decide
      calc
        64 * 289 ^ n + 225 * 289 ^ n = (64 + 225) * 289 ^ n := by rw [← Nat.add_mul]
        _ = 289 * 289 ^ n := by rw [hconst]
        _ = 289 ^ n * 289 := by rw [Nat.mul_comm]
        _ = 289 ^ (n + 1) := by rw [← Nat.pow_succ]

/-- Any set of distinct insertion vectors has total mass at most `289 ^ |R|`. -/
theorem preimage_mass_bound (n : Nat) (inc : List Bool → Bool) :
    selectedMass n inc ≤ 289 ^ n := by
  induction n generalizing inc with
  | zero =>
      rw [selectedMass, Nat.pow_zero]
      split <;> decide
  | succ n ih =>
      rw [selectedMass, Nat.pow_succ]
      have hleft :
          64 * selectedMass n (fun v => inc (false :: v)) ≤ 64 * 289 ^ n :=
        Nat.mul_le_mul_left 64 (ih _)
      have hright :
          225 * selectedMass n (fun v => inc (true :: v)) ≤ 225 * 289 ^ n :=
        Nat.mul_le_mul_left 225 (ih _)
      have hconst : 64 + 225 = 289 := by decide
      calc
        64 * selectedMass n (fun v => inc (false :: v)) +
              225 * selectedMass n (fun v => inc (true :: v))
            ≤ 64 * 289 ^ n + 225 * 289 ^ n := Nat.add_le_add hleft hright
        _ = (64 + 225) * 289 ^ n := by rw [← Nat.add_mul]
        _ = 289 * 289 ^ n := by rw [hconst]
        _ = 289 ^ n * 289 := by rw [Nat.mul_comm]
        _ = 289 ^ (n + 1) := by rw [← Nat.pow_succ]

/-- Distinct subsets supported on a duplicate-free enumeration have distinct masks. -/
theorem mask_agrees_on_support
    {V : Type} [DecidableEq V] {R : List V} (hR : R.Nodup)
    {S T : V → Bool} (hmap : R.map S = R.map T) {v : V} (hv : v ∈ R) :
    S v = T v := by
  induction R generalizing v with
  | nil =>
      cases hv
  | cons r R ih =>
      have hpair := List.pairwise_cons.mp hR
      simp only [List.map_cons, List.cons.injEq] at hmap
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hmap.1
      · exact ih hpair.2 hmap.2 hv

theorem supported_masks_unique
    {V : Type} [DecidableEq V] {R : List V} (hR : R.Nodup)
    {S T : V → Bool}
    (hS : ∀ v, S v = true → v ∈ R)
    (hT : ∀ v, T v = true → v ∈ R)
    (hmap : R.map S = R.map T) (v : V) :
    S v = T v := by
  classical
  by_cases hv : v ∈ R
  · exact mask_agrees_on_support hR hmap hv
  · have hSf : S v = false := by
      cases hSv : S v with
      | false => rfl
      | true => exact (hv (hS v hSv)).elim
    have hTf : T v = false := by
      cases hTv : T v with
      | false => rfl
      | true => exact (hv (hT v hTv)).elim
    rw [hSf, hTf]

/-- The two cleared half-weights sum to the denominator, and one half-weight does not. -/
theorem two_half_weights_cancel : 8 * 8 + 15 * 15 = 17 * 17 := by decide

theorem one_half_weight_exceeds : 17 < 8 + 15 := by decide

theorem odd_width_at_least_five {w : Nat} (hodd : w % 2 = 1) (hw : 5 ≤ w) :
    4 ≤ w - 1 ∧ (w - 1) % 2 = 0 ∧ 3 ≤ w - 1 := by
  omega

/-! ### Triangular strip -/

/-- Doubled-row site `(i, r)` with `r = 2y - i`. -/
abbrev Site := Int × Int

/-- The six triangular-lattice steps in doubled-row coordinates. -/
def adjacent (p q : Site) : Prop :=
  (q.1 - p.1 = 0 ∧ (q.2 - p.2 = 2 ∨ q.2 - p.2 = -2)) ∨
    ((q.1 - p.1 = 1 ∨ q.1 - p.1 = -1) ∧ (q.2 - p.2 = 1 ∨ q.2 - p.2 = -1))

theorem adjacent_comm {p q : Site} (h : adjacent p q) : adjacent q p := by
  rcases h with ⟨_, _ | _⟩ | ⟨_ | _, _ | _⟩
  · refine Or.inl ⟨?_, Or.inr ?_⟩ <;> omega
  · refine Or.inl ⟨?_, Or.inl ?_⟩ <;> omega
  · refine Or.inr ⟨Or.inr ?_, Or.inr ?_⟩ <;> omega
  · refine Or.inr ⟨Or.inr ?_, Or.inl ?_⟩ <;> omega
  · refine Or.inr ⟨Or.inl ?_, Or.inr ?_⟩ <;> omega
  · refine Or.inr ⟨Or.inl ?_, Or.inl ?_⟩ <;> omega

theorem adjacent_irrefl (p : Site) : ¬ adjacent p p := by
  intro h
  rcases h with ⟨_, _ | _⟩ | ⟨_ | _, _⟩ <;> omega

theorem adjacent_translate (t : Int) (p q : Site) :
    adjacent (p.1 + t, p.2) (q.1 + t, q.2) ↔ adjacent p q := by
  constructor
  · intro h
    rcases h with ⟨_, _ | _⟩ | ⟨_ | _, _ | _⟩
    · refine Or.inl ⟨?_, Or.inl ?_⟩ <;> omega
    · refine Or.inl ⟨?_, Or.inr ?_⟩ <;> omega
    · refine Or.inr ⟨Or.inl ?_, Or.inl ?_⟩ <;> omega
    · refine Or.inr ⟨Or.inl ?_, Or.inr ?_⟩ <;> omega
    · refine Or.inr ⟨Or.inr ?_, Or.inl ?_⟩ <;> omega
    · refine Or.inr ⟨Or.inr ?_, Or.inr ?_⟩ <;> omega
  · intro h
    rcases h with ⟨_, _ | _⟩ | ⟨_ | _, _ | _⟩
    · refine Or.inl ⟨?_, Or.inl ?_⟩ <;> omega
    · refine Or.inl ⟨?_, Or.inr ?_⟩ <;> omega
    · refine Or.inr ⟨Or.inl ?_, Or.inl ?_⟩ <;> omega
    · refine Or.inr ⟨Or.inl ?_, Or.inr ?_⟩ <;> omega
    · refine Or.inr ⟨Or.inr ?_, Or.inl ?_⟩ <;> omega
    · refine Or.inr ⟨Or.inr ?_, Or.inr ?_⟩ <;> omega

theorem col_shift {p q : Site} (h : adjacent p q) :
    q.1 - p.1 = 0 ∨ q.1 - p.1 = 1 ∨ q.1 - p.1 = -1 := by
  rcases h with ⟨hcol, _⟩ | ⟨hcol | hcol, _⟩
  · left; omega
  · right; left; omega
  · right; right; omega

theorem row_of_shift {p q : Site} (h : adjacent p q) (hne : q.1 ≠ p.1) :
    q.2 = p.2 + 1 ∨ q.2 = p.2 - 1 := by
  rcases h with ⟨hcol, _⟩ | ⟨_, hrow | hrow⟩
  · exact (hne (by omega)).elim
  · left; omega
  · right; omega

/-- An interior site of a closed strip meets only columns of that strip. -/
theorem neighbor_in_closed_strip {d : Int} (_hd : 1 ≤ d) {v u : Site}
    (hv : 1 ≤ v.1 ∧ v.1 ≤ d - 1) (h : adjacent v u) :
    0 ≤ u.1 ∧ u.1 ≤ d := by
  rcases col_shift h with _ | _ | _
  · omega
  · omega
  · omega

/-- The same enclosure in block `k` of a chain of strips of column gap `d`. -/
theorem neighbor_in_block {d k : Int} (_hd : 1 ≤ d) {v u : Site}
    (hv : k * d + 1 ≤ v.1 ∧ v.1 ≤ (k + 1) * d - 1) (h : adjacent v u) :
    k * d ≤ u.1 ∧ u.1 ≤ (k + 1) * d := by
  rcases col_shift h with _ | _ | _
  · omega
  · omega
  · omega

theorem endpoint_columns_far {d : Int} (hd : 3 ≤ d) :
    ∀ a b : Int, (a = 0 ∨ a = d) → (b = 0 ∨ b = d) → a ≠ b →
      3 ≤ a - b ∨ 3 ≤ b - a := by
  intro a b ha hb hne
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (hne rfl).elim
  · right; omega
  · left; omega
  · exact (hne rfl).elim

/-- Seam neighbours in columns at least 3 apart form a clique. -/
theorem far_seam_neighbors_adjacent
    {cols : Int → Prop}
    (hfar : ∀ a b : Int, cols a → cols b → a ≠ b → 3 ≤ a - b ∨ 3 ≤ b - a)
    {v p q : Site}
    (hv : ¬ cols v.1)
    (hp : adjacent v p) (hpc : cols p.1)
    (hq : adjacent v q) (hqc : cols q.1)
    (hne : p ≠ q) :
    adjacent p q := by
  have hpv : p.1 ≠ v.1 := by
    intro h
    exact hv (h ▸ hpc)
  have hqv : q.1 ≠ v.1 := by
    intro h
    exact hv (h ▸ hqc)
  have hsame : p.1 = q.1 := by
    rcases col_shift hp with _ | _ | _
    · exact (hpv (by omega)).elim
    · rcases col_shift hq with _ | _ | _
      · exact (hqv (by omega)).elim
      · omega
      · have hne1 : p.1 ≠ q.1 := by omega
        have hdist := hfar p.1 q.1 hpc hqc hne1
        omega
    · rcases col_shift hq with _ | _ | _
      · exact (hqv (by omega)).elim
      · have hne1 : p.1 ≠ q.1 := by omega
        have hdist := hfar p.1 q.1 hpc hqc hne1
        omega
      · omega
  have hprow : p.2 = v.2 + 1 ∨ p.2 = v.2 - 1 := row_of_shift hp hpv
  have hqrow : q.2 = v.2 + 1 ∨ q.2 = v.2 - 1 := row_of_shift hq hqv
  have hrowne : p.2 ≠ q.2 := by
    intro hrow
    apply hne
    apply Prod.ext
    · exact hsame
    · exact hrow
  have hcol : q.1 - p.1 = 0 := by omega
  rcases hprow with _ | _ <;> rcases hqrow with _ | _
  · exact (hrowne (by omega)).elim
  · refine Or.inl ⟨hcol, Or.inr ?_⟩
    omega
  · refine Or.inl ⟨hcol, Or.inl ?_⟩
    omega
  · exact (hrowne (by omega)).elim

theorem strip_columns_separated {d : Int} {p : Site}
    (hp : 1 ≤ p.1 ∧ p.1 ≤ d - 1) (hseam : p.1 = 0 ∨ p.1 = d) : False := by
  rcases hseam with _ | _ <;> omega

/-- On one strip of column gap `d ≥ 3`, seam neighbours of every interior site form a clique. -/
theorem strip_seamClique {d : Int} (hd : 3 ≤ d)
    (interior seam : Site → Prop)
    (hinter : ∀ p, interior p → 1 ≤ p.1 ∧ p.1 ≤ d - 1)
    (hseam : ∀ p, seam p → p.1 = 0 ∨ p.1 = d) :
    seamClique adjacent interior seam := by
  intro v a b hv ha hb hav hbv hne
  have hvnot : ¬ (v.1 = 0 ∨ v.1 = d) := fun h => strip_columns_separated (hinter v hv) h
  exact far_seam_neighbors_adjacent (endpoint_columns_far hd) hvnot
    (adjacent_comm hav) (hseam a ha) (adjacent_comm hbv) (hseam b hb) hne

/-- Shift a block column by `-(k * d)` into the model strip. -/
theorem block_column_to_strip {d k t c : Int} (ht : t = -(k * d))
    (hc : k * d + 1 ≤ c ∧ c ≤ (k + 1) * d - 1) :
    1 ≤ c + t ∧ c + t ≤ d - 1 := by
  have hspan : (k + 1) * d = k * d + d := by rw [Int.add_mul, Int.one_mul]
  rw [hspan] at hc
  generalize hk : k * d = s at ht hc ⊢
  omega

/-- The two seam columns of block `k` land on `0` and `d`. -/
theorem block_seam_column_to_strip {d k t c : Int} (ht : t = -(k * d))
    (hc : c = k * d ∨ c = (k + 1) * d) :
    c + t = 0 ∨ c + t = d := by
  have hspan : (k + 1) * d = k * d + d := by rw [Int.add_mul, Int.one_mul]
  rcases hc with rfl | rfl
  · left
    generalize hk : k * d = s at ht ⊢
    omega
  · right
    rw [hspan]
    generalize hk : k * d = s at ht ⊢
    omega

/-- The same clique property in block `k` of a chain, by translation to one strip. -/
theorem block_seamClique {d k : Int} (hd : 3 ≤ d)
    (interior seam : Site → Prop)
    (hinter : ∀ p, interior p → k * d + 1 ≤ p.1 ∧ p.1 ≤ (k + 1) * d - 1)
    (hseam : ∀ p, seam p → p.1 = k * d ∨ p.1 = (k + 1) * d) :
    seamClique adjacent interior seam := by
  intro v a b hv ha hb hav hbv hne
  let t : Int := -(k * d)
  have ht : t = -(k * d) := rfl
  let cols : Int → Prop := fun c => c = 0 ∨ c = d
  have hinterShift : 1 ≤ v.1 + t ∧ v.1 + t ≤ d - 1 :=
    block_column_to_strip ht (hinter v hv)
  have hvnot : ¬ cols (v.1 + t) :=
    fun h => strip_columns_separated (p := (v.1 + t, v.2)) hinterShift h
  have hp : adjacent (v.1 + t, v.2) (a.1 + t, a.2) :=
    (adjacent_translate t v a).mpr (adjacent_comm hav)
  have hq : adjacent (v.1 + t, v.2) (b.1 + t, b.2) :=
    (adjacent_translate t v b).mpr (adjacent_comm hbv)
  have hpc : cols (a.1 + t) := block_seam_column_to_strip ht (hseam a ha)
  have hqc : cols (b.1 + t) := block_seam_column_to_strip ht (hseam b hb)
  have hne' : ((a.1 + t, a.2) : Site) ≠ (b.1 + t, b.2) := by
    intro hEq
    have hFst := congrArg Prod.fst hEq
    have hSnd := congrArg Prod.snd hEq
    have h1 : a.1 = b.1 := by omega
    have h2 : a.2 = b.2 := hSnd
    apply hne
    cases a
    cases b
    cases h1
    cases h2
    rfl
  have hadj := far_seam_neighbors_adjacent (endpoint_columns_far hd) hvnot hp hpc hq hqc hne'
  exact (adjacent_translate t a b).mp hadj

/-- Odd width `w ≥ 5` puts the strip in the clique regime `d ≥ 3`, with `d` even. -/
theorem odd_strip_seamClique {w : Nat} (hodd : w % 2 = 1) (hw : 5 ≤ w)
    (interior seam : Site → Prop)
    (hinter : ∀ p, interior p → 1 ≤ p.1 ∧ p.1 ≤ (w : Int) - 1 - 1)
    (hseam : ∀ p, seam p → p.1 = 0 ∨ p.1 = (w : Int) - 1) :
    seamClique adjacent interior seam := by
  have hgap : 4 ≤ w - 1 ∧ (w - 1) % 2 = 0 ∧ 3 ≤ w - 1 := odd_width_at_least_five hodd hw
  have hd : (3 : Int) ≤ (w : Int) - 1 := by
    have hthree : 3 ≤ w - 1 := hgap.2.2
    omega
  exact strip_seamClique hd interior seam hinter hseam

/-- Width 3, column gap 2: the interior column meets both seams in a non-clique. -/
theorem width_three_not_clique :
    adjacent (1, 1) (0, 2) ∧ adjacent (1, 1) (2, 2) ∧ ¬ adjacent (0, 2) (2, 2) := by
  refine ⟨?_, ?_, ?_⟩
  · refine Or.inr ⟨Or.inr ?_, Or.inl ?_⟩ <;> omega
  · refine Or.inr ⟨Or.inl ?_, Or.inl ?_⟩ <;> omega
  · intro h
    rcases h with ⟨_, _⟩ | ⟨_ | _, _⟩ <;> omega

theorem width_three_same_seam_edge : adjacent (0, 2) (0, 0) := by
  refine Or.inl ⟨?_, Or.inr ?_⟩ <;> omega

/-! ### Control graph: the clique hypothesis is necessary -/

inductive V3
  | interior
  | a
  | b
  deriving DecidableEq

namespace Control

def edge : V3 → V3 → Bool
  | .interior, .a => true
  | .a, .interior => true
  | .interior, .b => true
  | .b, .interior => true
  | _, _ => false

def adj (x y : V3) : Prop := edge x y = true

def interior : V3 → Prop
  | .interior => True
  | _ => False

def seam : V3 → Prop
  | .a => True
  | .b => True
  | _ => False

def inputA : V3 → Prop
  | .a => True
  | _ => False

def inserted : V3 → Prop
  | .b => True
  | _ => False

def outputF : V3 → Prop
  | .a => True
  | .b => True
  | _ => False

theorem adj_symm {x y : V3} (h : adj x y) : adj y x := by
  cases x <;> cases y <;> simp [adj, edge] at h ⊢

theorem adj_loopless (x : V3) : ¬ adj x x := by
  cases x <;> simp [adj, edge]

theorem seam_not_clique : ¬ seamClique adj interior seam := by
  intro h
  have hfalse : adj V3.a V3.b :=
    h V3.interior V3.a V3.b (by simp [interior]) (by simp [seam]) (by simp [seam])
      (by simp [adj, edge]) (by simp [adj, edge]) (by decide)
  simp [adj, edge] at hfalse

theorem input_dominates : dominates adj interior inputA := by
  intro v hv
  cases v with
  | interior =>
      refine Or.inr ⟨V3.a, ?_, ?_⟩
      · simp [inputA]
      · simp [adj, edge]
  | a => simp [interior] at hv
  | b => simp [interior] at hv

theorem output_independent : independent adj outputF := by
  intro x y hx hy hxy
  cases x <;> cases y <;> simp [outputF, adj, edge] at hx hy hxy

theorem sets_disjoint : ∀ v, inputA v → ¬ inserted v := by
  intro v hv h
  cases v <;> simp [inputA, inserted] at hv h

theorem inserted_subset : ∀ s, inserted s → seam s := by
  intro s hs
  cases s <;> simp [inserted, seam] at hs ⊢

theorem union_is_output : ∀ v, (inputA v ∨ inserted v) ↔ outputF v := by
  intro v
  cases v <;> simp [inputA, inserted, outputF]

theorem inserted_b_is_redundant : redundantSeam adj interior seam outputF V3.b := by
  have h := inserted_redundant adj interior seam inputA inserted inserted_subset sets_disjoint
    input_dominates (s := V3.b) (by simp [inserted])
  simpa [redundantSeam, redundant, dominates, union_is_output] using h

theorem retained_a_in_output_R : redundantSeam adj interior seam outputF V3.a := by
  refine ⟨by simp [outputF], by simp [seam], ?_⟩
  intro v hv
  cases v <;> simp [interior] at hv
  exact Or.inr ⟨V3.b, ⟨by simp [outputF], by decide⟩, by simp [adj, edge]⟩

theorem retained_a_not_redundant_in_input : ¬ redundant adj interior inputA V3.a := by
  intro h
  have hdom := h V3.interior (by simp [interior])
  rcases hdom with ⟨hocc, _hne⟩ | ⟨u, ⟨hocc, hne⟩, _hadj⟩
  · simp [inputA] at hocc
  · cases u <;> simp [inputA] at hocc hne

/-- Charging `64` for the non-redundant retained site understates the mass.
The three preimages are `S = {b}`, `S = {a}`, and `S = ∅`, and `R = {a, b}`. -/
theorem control_mass_exceeds :
    225 * 64 + 225 * 64 + 64 * 64 ≤ 289 ^ 2 ∧
      289 ^ 2 < 225 * 289 + 225 * 289 + 64 * 64 := by
  decide

end Control

end AutoMath.TriangularWeightedCompletion
