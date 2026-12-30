import AutoMath.TriangularWeightedCompletion

/-!
Fibre mass of greedy seam completion.

On a simple graph (symmetric, irreflexive adjacency) with an `interior` and a
`seam` whose seam neighbours of every interior vertex form a clique, scan a
duplicate-free list `sites` of `m` seam sites. Starting from an independent
input `P` that dominates the interior, add each scanned site that is
undominated at that moment. Call the result `greedy adj sites P`.

Each input carries the product, over the scanned sites, of the numerators

* `225` if the site is uncovered by `P` (vacant with no occupied neighbour);
* `64` if the site is occupied by `P` and `P` minus the site still dominates
  the whole interior;
* `289` otherwise.

Main theorem `fibre_mass_le`: for a fixed output `F`, any duplicate-free list
of inputs whose completion is `F` has total weight at most `289 ^ m`.

The proof injects the fibre into boolean masks on `R(F)`, the scanned sites
occupied in `F` and redundant for the interior in `F`. The mask of `P` marks the
sites of `R(F)` that `P` leaves vacant. Inserted sites were uncovered at input
(numerator `225`), retained sites of `R(F)` were already redundant at input by
`retained_already_redundant` (numerator `64`), and the rest are charged `289`.
The masks are then summed by `selectedMass`.

`ControlFibre` runs the same definitions on the three-vertex non-clique control
of `TriangularWeightedCompletion`: there the fibre of `{a, b}` has mass
`134146 > 289 ^ 2`, so the clique hypothesis cannot be dropped.

This file uses only Init and the Init-only `TriangularWeightedCompletion`. It
does not treat the cylinder geometry, the transfer comparison or any entropy
bound.
-/

namespace AutoMath.TriangularCompletionFibre

open AutoMath.TriangularWeightedCompletion
open Classical

theorem ifPos {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  cases ‹Decidable c› with
  | isTrue _ => rfl
  | isFalse hn => exact (hn h).elim

theorem ifNeg {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  cases ‹Decidable c› with
  | isTrue hc => exact (h hc).elim
  | isFalse _ => rfl

/-! ### Greedy completion -/

section Greedy

variable {V : Type} (adj : V → V → Prop)

/-- `s` is vacant and has no occupied neighbour. -/
def uncovered (occ : V → Prop) (s : V) : Prop :=
  ¬ occ s ∧ ∀ u, occ u → ¬ adj u s

/-- One greedy step: occupy `s` exactly when it is uncovered. -/
noncomputable def step (occ : V → Prop) (s : V) : V → Prop :=
  if uncovered adj occ s then (fun v => occ v ∨ v = s) else occ

/-- Scan the sites in order. -/
noncomputable def greedy : List V → (V → Prop) → (V → Prop)
  | [], occ => occ
  | s :: ss, occ => greedy ss (step adj occ s)

variable {adj}

theorem step_of_uncovered {occ : V → Prop} {s : V} (h : uncovered adj occ s) :
    step adj occ s = fun v => occ v ∨ v = s := by
  rw [step, ifPos h]

theorem step_of_covered {occ : V → Prop} {s : V} (h : ¬ uncovered adj occ s) :
    step adj occ s = occ := by
  rw [step, ifNeg h]

theorem step_mono {occ : V → Prop} {s v : V} (h : occ v) : step adj occ s v := by
  by_cases hu : uncovered adj occ s
  · rw [step_of_uncovered hu]; exact Or.inl h
  · rw [step_of_covered hu]; exact h

theorem step_new {occ : V → Prop} {s v : V} (h : step adj occ s v) :
    occ v ∨ (v = s ∧ uncovered adj occ s) := by
  by_cases hu : uncovered adj occ s
  · rw [step_of_uncovered hu] at h
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hu⟩
  · rw [step_of_covered hu] at h; exact Or.inl h

theorem uncovered_anti {occ occ' : V → Prop} (hmono : ∀ x, occ x → occ' x) {v : V}
    (h : uncovered adj occ' v) : uncovered adj occ v :=
  ⟨fun hv => h.1 (hmono v hv), fun u hu => h.2 u (hmono u hu)⟩

theorem greedy_mono (ss : List V) {occ : V → Prop} {v : V} (h : occ v) :
    greedy adj ss occ v := by
  induction ss generalizing occ with
  | nil => exact h
  | cons s ss ih => exact ih (step_mono h)

/-- A site occupied by the output and not by the input was scanned, and was
uncovered by the input. -/
theorem greedy_new (ss : List V) {occ : V → Prop} {v : V} (h : greedy adj ss occ v) :
    occ v ∨ (v ∈ ss ∧ uncovered adj occ v) := by
  induction ss generalizing occ with
  | nil => exact Or.inl h
  | cons s ss ih =>
      rcases ih h with h1 | ⟨hmem, hunc⟩
      · rcases step_new h1 with h2 | ⟨rfl, hu⟩
        · exact Or.inl h2
        · exact Or.inr ⟨List.mem_cons_self, hu⟩
      · exact Or.inr ⟨List.mem_cons_of_mem _ hmem,
          uncovered_anti (fun x hx => step_mono hx) hunc⟩

theorem step_independent (symm : ∀ a b, adj a b → adj b a) (irrefl : ∀ a, ¬ adj a a)
    {occ : V → Prop} (hind : independent adj occ) (s : V) :
    independent adj (step adj occ s) := by
  by_cases hu : uncovered adj occ s
  · rw [step_of_uncovered hu]
    intro a b ha hb hab
    rcases ha with ha | rfl <;> rcases hb with hb | rfl
    · exact hind a b ha hb hab
    · exact hu.2 a ha hab
    · exact hu.2 b hb (symm _ _ hab)
    · exact irrefl _ hab
  · rw [step_of_covered hu]; exact hind

/-- Greedy completion keeps the input independent. -/
theorem greedy_independent (symm : ∀ a b, adj a b → adj b a) (irrefl : ∀ a, ¬ adj a a)
    (ss : List V) {occ : V → Prop} (hind : independent adj occ) :
    independent adj (greedy adj ss occ) := by
  induction ss generalizing occ with
  | nil => exact hind
  | cons s ss ih => exact ih (step_independent symm irrefl hind s)

/-- Greedy completion keeps the interior dominated. -/
theorem greedy_dominates (interior : V → Prop) (ss : List V) {occ : V → Prop}
    (hdom : dominates adj interior occ) : dominates adj interior (greedy adj ss occ) := by
  intro v hv
  rcases hdom v hv with h | ⟨u, hu, hadj⟩
  · exact Or.inl (greedy_mono ss h)
  · exact Or.inr ⟨u, greedy_mono ss hu, hadj⟩

theorem step_dominates_site (occ : V → Prop) (s : V) :
    step adj occ s s ∨ ∃ u, step adj occ s u ∧ adj u s := by
  by_cases hu : uncovered adj occ s
  · left; rw [step_of_uncovered hu]; exact Or.inr rfl
  · rw [step_of_covered hu]
    by_cases hs : occ s
    · exact Or.inl hs
    · right
      exact Classical.byContradiction fun hne =>
        hu ⟨hs, fun u hu' hadj => hne ⟨u, hu', hadj⟩⟩

/-- Every scanned site is dominated by the output. -/
theorem greedy_dominates_sites (ss : List V) (occ : V → Prop) :
    ∀ s, s ∈ ss → greedy adj ss occ s ∨ ∃ u, greedy adj ss occ u ∧ adj u s := by
  induction ss generalizing occ with
  | nil => intro s hs; cases hs
  | cons t ss ih =>
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · rcases step_dominates_site occ s with h | ⟨u, hu, hadj⟩
        · exact Or.inl (greedy_mono ss h)
        · exact Or.inr ⟨u, greedy_mono ss hu, hadj⟩
      · exact ih (step adj occ t) s hs

end Greedy

/-! ### Products, sums and masks -/

def prodOver {α : Type} (f : α → Nat) : List α → Nat
  | [] => 1
  | x :: xs => f x * prodOver f xs

def sumOver {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + sumOver f xs

/-- Mass of an insertion mask: `225` per inserted site, `64` per retained one. -/
def vecMass : List Bool → Nat
  | [] => 1
  | true :: v => 225 * vecMass v
  | false :: v => 64 * vecMass v

theorem prodOver_le {α : Type} {f g : α → Nat} :
    ∀ (l : List α), (∀ x, x ∈ l → f x ≤ g x) → prodOver f l ≤ prodOver g l
  | [], _ => Nat.le_refl _
  | x :: xs, h =>
      Nat.mul_le_mul (h x List.mem_cons_self)
        (prodOver_le xs fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem sumOver_le {α : Type} {f g : α → Nat} :
    ∀ (l : List α), (∀ x, x ∈ l → f x ≤ g x) → sumOver f l ≤ sumOver g l
  | [], _ => Nat.le_refl _
  | x :: xs, h =>
      Nat.add_le_add (h x List.mem_cons_self)
        (sumOver_le xs fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem sumOver_const_mul {α : Type} (c : Nat) (f : α → Nat) :
    ∀ (l : List α), sumOver (fun x => c * f x) l = c * sumOver f l
  | [] => by simp [sumOver]
  | x :: xs => by
      simp only [sumOver, sumOver_const_mul c f xs, Nat.mul_add]

theorem sumOver_map {α β : Type} (f : β → Nat) (g : α → β) :
    ∀ (l : List α), sumOver f (l.map g) = sumOver (fun x => f (g x)) l
  | [] => rfl
  | x :: xs => by simp only [List.map_cons, sumOver, sumOver_map f g xs]

/-- Tails of the vectors in `L` that start with `h`. -/
def tailsWith (h : Bool) : List (List Bool) → List (List Bool)
  | [] => []
  | [] :: L => tailsWith h L
  | (b :: t) :: L => if b = h then t :: tailsWith h L else tailsWith h L

theorem mem_tailsWith (h : Bool) :
    ∀ (L : List (List Bool)) {t : List Bool}, t ∈ tailsWith h L → (h :: t) ∈ L
  | [], _, ht => by cases ht
  | [] :: L, t, ht => by
      simp only [tailsWith] at ht
      exact List.mem_cons_of_mem _ (mem_tailsWith h L ht)
  | (b :: t') :: L, t, ht => by
      by_cases hb : b = h
      · simp only [tailsWith, ifPos hb] at ht
        rcases List.mem_cons.mp ht with rfl | ht
        · rw [hb]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_tailsWith h L ht)
      · simp only [tailsWith, ifNeg hb] at ht
        exact List.mem_cons_of_mem _ (mem_tailsWith h L ht)

theorem tailsWith_nodup (h : Bool) :
    ∀ (L : List (List Bool)), L.Nodup → (tailsWith h L).Nodup
  | [], _ => List.nodup_nil
  | [] :: L, hL => by
      simp only [tailsWith]
      exact tailsWith_nodup h L (List.nodup_cons.mp hL).2
  | (b :: t') :: L, hL => by
      have hc := List.nodup_cons.mp hL
      by_cases hb : b = h
      · simp only [tailsWith, ifPos hb]
        refine List.nodup_cons.mpr ⟨?_, tailsWith_nodup h L hc.2⟩
        intro hmem
        apply hc.1
        have := mem_tailsWith h L hmem
        rw [hb]; exact this
      · simp only [tailsWith, ifNeg hb]
        exact tailsWith_nodup h L hc.2

theorem sumOver_split :
    ∀ (L : List (List Bool)), (∀ b, b ∈ L → b ≠ []) →
      sumOver vecMass L =
        64 * sumOver vecMass (tailsWith false L) + 225 * sumOver vecMass (tailsWith true L)
  | [], _ => by simp [sumOver, tailsWith]
  | [] :: _, h => (h [] List.mem_cons_self rfl).elim
  | (b :: t) :: L, h => by
      have ih := sumOver_split L fun c hc => h c (List.mem_cons_of_mem _ hc)
      cases b
      · simp [sumOver, tailsWith, vecMass, ih, Nat.mul_add]
        omega
      · simp [sumOver, tailsWith, vecMass, ih, Nat.mul_add]
        omega

/-- Distinct masks of length `n` accepted by `inc` have total mass at most
`selectedMass n inc`. -/
theorem sumOver_vecMass_le_selectedMass :
    ∀ (n : Nat) (L : List (List Bool)) (inc : List Bool → Bool), L.Nodup →
      (∀ b, b ∈ L → b.length = n ∧ inc b = true) →
      sumOver vecMass L ≤ selectedMass n inc
  | 0, [], _, _, _ => Nat.zero_le _
  | 0, b :: L, inc, hL, hb => by
      have hb0 : b = [] := List.eq_nil_of_length_eq_zero (hb b List.mem_cons_self).1
      have hinc : inc [] = true := hb0 ▸ (hb b List.mem_cons_self).2
      have hLnil : L = [] := by
        cases L with
        | nil => rfl
        | cons c L =>
            have hc0 : c = [] :=
              List.eq_nil_of_length_eq_zero
                (hb c (List.mem_cons_of_mem _ List.mem_cons_self)).1
            exact ((List.nodup_cons.mp hL).1 (by rw [hb0, ← hc0]; exact List.mem_cons_self)).elim
      subst hb0; subst hLnil
      simp [sumOver, vecMass, selectedMass, hinc]
  | n + 1, L, inc, hL, hb => by
      have hne : ∀ b, b ∈ L → b ≠ [] := by
        intro b hbL h0
        have := (hb b hbL).1
        rw [h0] at this
        cases this
      rw [sumOver_split L hne, selectedMass]
      have hsub : ∀ h : Bool, ∀ t, t ∈ tailsWith h L →
          t.length = n ∧ inc (h :: t) = true := by
        intro h t ht
        have hm := hb _ (mem_tailsWith h L ht)
        exact ⟨by simpa using hm.1, hm.2⟩
      have h0 := sumOver_vecMass_le_selectedMass n (tailsWith false L)
        (fun v => inc (false :: v)) (tailsWith_nodup false L hL) (hsub false)
      have h1 := sumOver_vecMass_le_selectedMass n (tailsWith true L)
        (fun v => inc (true :: v)) (tailsWith_nodup true L hL) (hsub true)
      exact Nat.add_le_add (Nat.mul_le_mul_left 64 h0) (Nat.mul_le_mul_left 225 h1)

/-- Distinct masks of length `n` have total mass at most `289 ^ n`. -/
theorem distinct_masks_mass_le (n : Nat) (L : List (List Bool)) (hL : L.Nodup)
    (hlen : ∀ b, b ∈ L → b.length = n) : sumOver vecMass L ≤ 289 ^ n :=
  Nat.le_trans
    (sumOver_vecMass_le_selectedMass n L (fun v => decide (v ∈ L)) hL
      fun b hb => ⟨hlen b hb, decide_eq_true hb⟩)
    (preimage_mass_bound n _)

theorem map_nodup_of_injOn {α β : Type} (f : α → β) :
    ∀ (L : List α), L.Nodup → (∀ x, x ∈ L → ∀ y, y ∈ L → f x = f y → x = y) →
      (L.map f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: L, hL, hinj => by
      have hc := List.nodup_cons.mp hL
      rw [List.map_cons]
      refine List.nodup_cons.mpr ⟨?_, map_nodup_of_injOn f L hc.2
        fun a ha b hb => hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
      have hyx := hinj y (List.mem_cons_of_mem _ hy) x List.mem_cons_self hfy
      exact hc.1 (hyx ▸ hy)

/-! ### Weights and the fibre bound -/

section Fibre

variable {V : Type} (adj : V → V → Prop) (interior : V → Prop)

/-- Occupied by `F` and redundant for interior domination in `F`. -/
def inR (F : V → Prop) (s : V) : Prop :=
  F s ∧ redundant adj interior F s

/-- Per-site numerator of an input. -/
noncomputable def numer (P : V → Prop) (s : V) : Nat :=
  if uncovered adj P s then 225 else if P s ∧ redundant adj interior P s then 64 else 289

/-- Product of the numerators over the scanned sites. -/
noncomputable def weight (sites : List V) (P : V → Prop) : Nat :=
  prodOver (numer adj interior P) sites

/-- `R(F)`: scanned sites occupied and redundant in `F`, in scan order. -/
noncomputable def Rlist (sites : List V) (F : V → Prop) : List V :=
  sites.filter fun s => decide (inR adj interior F s)

/-- Mask of `P` on `R(F)`: `true` where `P` leaves the site vacant (inserted). -/
noncomputable def mask (sites : List V) (F P : V → Prop) : List Bool :=
  (Rlist adj interior sites F).map fun r => decide (¬ P r)

/-- Upper factor of an input for a fixed output. -/
noncomputable def gfac (F P : V → Prop) (s : V) : Nat :=
  if inR adj interior F s then (if P s then 64 else 225) else 289

theorem numer_le_289 (P : V → Prop) (s : V) : numer adj interior P s ≤ 289 := by
  unfold numer
  split
  · decide
  · split <;> decide

theorem prodOver_gfac (F P : V → Prop) :
    ∀ (l : List V),
      prodOver (gfac adj interior F P) l =
        289 ^ (l.filter fun s => !decide (inR adj interior F s)).length *
          vecMass ((l.filter fun s => decide (inR adj interior F s)).map
            fun r => decide (¬ P r))
  | [] => by simp [prodOver, vecMass]
  | s :: l => by
      have ih := prodOver_gfac F P l
      by_cases hR : inR adj interior F s
      · simp only [prodOver, gfac, ifPos hR, List.filter_cons, decide_eq_true hR,
          Bool.not_true, ite_true, List.map_cons, ih]
        by_cases hP : P s
        · simp [hP, vecMass]
          exact Nat.mul_left_comm _ _ _
        · simp [hP, vecMass]
          exact Nat.mul_left_comm _ _ _
      · simp only [prodOver, gfac, ifNeg hR, List.filter_cons, decide_eq_false hR,
          Bool.not_false, ite_true, List.length_cons, ih, Nat.pow_succ]
        simp only [Bool.false_eq_true, ite_false]
        rw [Nat.mul_comm (289 ^ _) 289, Nat.mul_assoc]

theorem filter_length_add {α : Type} (p : α → Bool) :
    ∀ (l : List α),
      (l.filter fun x => !p x).length + (l.filter p).length = l.length
  | [] => rfl
  | x :: l => by
      have ih := filter_length_add p l
      cases hp : p x
      · simp only [List.filter_cons, hp, Bool.not_false, ite_true, List.length_cons]
        simp only [Bool.false_eq_true, ite_false]
        omega
      · simp only [List.filter_cons, hp, Bool.not_true, ite_true, List.length_cons]
        simp only [Bool.false_eq_true, ite_false]
        omega

variable (seam : V → Prop) (sites : List V)

/-- Hypotheses on one fibre member. -/
structure InFibre (F P : V → Prop) : Prop where
  indep : independent adj P
  dom : dominates adj interior P
  out : greedy adj sites P = F

variable {adj interior seam sites}

theorem union_eq {F P : V → Prop} (hP : InFibre adj interior sites F P) :
    (fun v => P v ∨ (F v ∧ ¬ P v)) = F := by
  funext v
  apply propext
  constructor
  · rintro (h | h)
    · rw [← hP.out]; exact greedy_mono sites h
    · exact h.1
  · intro h
    by_cases hv : P v
    · exact Or.inl hv
    · exact Or.inr ⟨h, hv⟩

theorem inserted_scanned {F P : V → Prop} (hP : InFibre adj interior sites F P) {v : V}
    (hF : F v) (hv : ¬ P v) : v ∈ sites ∧ uncovered adj P v := by
  rw [← hP.out] at hF
  rcases greedy_new sites hF with h | h
  · exact (hv h).elim
  · exact h

/-- Inserted sites lie in `R(F)`. -/
theorem inserted_in_R (hseam : ∀ s, s ∈ sites → seam s) {F P : V → Prop}
    (hP : InFibre adj interior sites F P) {v : V} (hF : F v) (hv : ¬ P v) :
    inR adj interior F v := by
  have h := inserted_redundant adj interior seam P (fun x => F x ∧ ¬ P x)
    (fun s hs => hseam s (inserted_scanned hP hs.1 hs.2).1)
    (fun x hx hins => hins.2 hx) hP.dom (s := v) ⟨hF, hv⟩
  rw [union_eq hP] at h
  exact ⟨h.1, h.2.2⟩

/-- Retained sites of `R(F)` were redundant in the input. -/
theorem retained_redundant (symm : ∀ a b, adj a b → adj b a) (irrefl : ∀ a, ¬ adj a a)
    (hclique : seamClique adj interior seam) (hseam : ∀ s, s ∈ sites → seam s)
    {F P : V → Prop} (hP : InFibre adj interior sites F P) {s : V} (hs : s ∈ sites)
    (hR : inR adj interior F s) (hPs : P s) : redundant adj interior P s := by
  have hindF : independent adj F := by
    rw [← hP.out]; exact greedy_independent symm irrefl sites hP.indep
  have hr : redundantSeam adj interior seam (fun v => P v ∨ (F v ∧ ¬ P v)) s := by
    rw [union_eq hP]; exact ⟨hR.1, hseam s hs, hR.2⟩
  have hind' : independent adj (fun v => P v ∨ (F v ∧ ¬ P v)) := by
    rw [union_eq hP]; exact hindF
  exact retained_already_redundant adj symm interior seam P (fun x => F x ∧ ¬ P x)
    (fun x hx => hseam x (inserted_scanned hP hx.1 hx.2).1) hind' hP.dom hclique hr
    (fun h => h.2 hPs)

/-- Per-site comparison of the actual numerator with the upper factor. -/
theorem numer_le_gfac (symm : ∀ a b, adj a b → adj b a) (irrefl : ∀ a, ¬ adj a a)
    (hclique : seamClique adj interior seam) (hseam : ∀ s, s ∈ sites → seam s)
    {F P : V → Prop} (hP : InFibre adj interior sites F P) {s : V} (hs : s ∈ sites) :
    numer adj interior P s ≤ gfac adj interior F P s := by
  by_cases hR : inR adj interior F s
  · by_cases hPs : P s
    · have hred := retained_redundant symm irrefl hclique hseam hP hs hR hPs
      rw [numer, ifNeg (fun h => h.1 hPs), ifPos ⟨hPs, hred⟩, gfac, ifPos hR, ifPos hPs]
      exact Nat.le_refl _
    · have hunc := (inserted_scanned hP hR.1 hPs).2
      rw [numer, ifPos hunc, gfac, ifPos hR, ifNeg hPs]
      exact Nat.le_refl _
  · rw [gfac, ifNeg hR]; exact numer_le_289 adj interior P s

/-- The output determines the input from its mask. -/
theorem mask_injective (hseam : ∀ s, s ∈ sites → seam s) (hnodup : sites.Nodup)
    {F P Q : V → Prop} (hP : InFibre adj interior sites F P)
    (hQ : InFibre adj interior sites F Q)
    (hmask : mask adj interior sites F P = mask adj interior sites F Q) : P = Q := by
  have hRnd : (Rlist adj interior sites F).Nodup :=
    List.Nodup.sublist List.filter_sublist hnodup
  have offR : ∀ {X : V → Prop}, InFibre adj interior sites F X → ∀ v,
      v ∉ Rlist adj interior sites F → (X v ↔ F v) := by
    intro X hX v hv
    constructor
    · intro h; rw [← hX.out]; exact greedy_mono sites h
    · intro hF
      apply Classical.byContradiction
      intro hXv
      apply hv
      have hin := inserted_in_R hseam hX hF hXv
      exact List.mem_filter.mpr ⟨(inserted_scanned hX hF hXv).1, decide_eq_true hin⟩
  funext v
  apply propext
  by_cases hv : v ∈ Rlist adj interior sites F
  · have hag := mask_agrees_on_support hRnd hmask hv
    simp only [decide_eq_decide] at hag
    constructor
    · intro h; exact Classical.byContradiction fun hq => (hag.mpr hq) h
    · intro h; exact Classical.byContradiction fun hp => (hag.mp hp) h
  · rw [offR hP v hv, offR hQ v hv]

/-- **Fibre mass bound.** For a fixed output `F` of greedy completion over a
duplicate-free list of `m` seam sites, any duplicate-free list of inputs in the
fibre of `F` has total weight at most `289 ^ m`. -/
theorem fibre_mass_le (symm : ∀ a b, adj a b → adj b a) (irrefl : ∀ a, ¬ adj a a)
    (hclique : seamClique adj interior seam) (hseam : ∀ s, s ∈ sites → seam s)
    (hnodup : sites.Nodup) (F : V → Prop) (Ps : List (V → Prop)) (hPs : Ps.Nodup)
    (hfib : ∀ P, P ∈ Ps → InFibre adj interior sites F P) :
    sumOver (weight adj interior sites) Ps ≤ 289 ^ sites.length := by
  let k := (sites.filter fun s => !decide (inR adj interior F s)).length
  let n := (Rlist adj interior sites F).length
  have hkn : k + n = sites.length := filter_length_add _ sites
  have hstep1 : sumOver (weight adj interior sites) Ps ≤
      sumOver (fun P => 289 ^ k * vecMass (mask adj interior sites F P)) Ps := by
    apply sumOver_le
    intro P hP
    have h := prodOver_le (f := numer adj interior P) (g := gfac adj interior F P) sites
      fun s hs => numer_le_gfac symm irrefl hclique hseam (hfib P hP) hs
    rw [prodOver_gfac] at h
    exact h
  rw [sumOver_const_mul, ← sumOver_map vecMass (mask adj interior sites F)] at hstep1
  have hnd : (Ps.map (mask adj interior sites F)).Nodup :=
    map_nodup_of_injOn _ Ps hPs fun P hP Q hQ h =>
      mask_injective hseam hnodup (hfib P hP) (hfib Q hQ) h
  have hmass := distinct_masks_mass_le n _ hnd fun b hb => by
    rcases List.mem_map.mp hb with ⟨P, _, rfl⟩
    simp [mask, n]
  calc
    sumOver (weight adj interior sites) Ps ≤
        289 ^ k * sumOver vecMass (Ps.map (mask adj interior sites F)) := hstep1
    _ ≤ 289 ^ k * 289 ^ n := Nat.mul_le_mul_left _ hmass
    _ = 289 ^ sites.length := by rw [← Nat.pow_add, hkn]

/-- Output properties of greedy completion: independent, dominating the
interior, and dominating every scanned seam site. -/
theorem output_properties (symm : ∀ a b, adj a b → adj b a) (irrefl : ∀ a, ¬ adj a a)
    {P : V → Prop} (hind : independent adj P) (hdom : dominates adj interior P) :
    independent adj (greedy adj sites P) ∧ dominates adj interior (greedy adj sites P) ∧
      ∀ s, s ∈ sites → greedy adj sites P s ∨ ∃ u, greedy adj sites P u ∧ adj u s :=
  ⟨greedy_independent symm irrefl sites hind, greedy_dominates interior sites hdom,
    greedy_dominates_sites sites P⟩

end Fibre

/-! ### Control: without the clique the actual fibre is too heavy -/

namespace ControlFibre

open AutoMath.TriangularWeightedCompletion.Control

def sites : List V3 := [V3.a, V3.b]

def inA : V3 → Prop := fun v => v = V3.a
def inB : V3 → Prop := fun v => v = V3.b
def inAB : V3 → Prop := fun v => v = V3.a ∨ v = V3.b

theorem adj_irrefl : ∀ x : V3, ¬ adj x x := adj_loopless

theorem not_adj_ab : ¬ adj V3.a V3.b := by simp [adj, edge]
theorem not_adj_ba : ¬ adj V3.b V3.a := by simp [adj, edge]

theorem unc_A_b : uncovered adj inA V3.b := by
  refine ⟨by simp [inA], ?_⟩
  intro u hu; rw [hu]; exact not_adj_ab

theorem unc_B_a : uncovered adj inB V3.a := by
  refine ⟨by simp [inB], ?_⟩
  intro u hu; rw [hu]; exact not_adj_ba

theorem greedy_A : greedy adj sites inA = inAB := by
  show step adj (step adj inA V3.a) V3.b = inAB
  rw [step_of_covered (adj := adj) (occ := inA) (s := V3.a) (fun h => h.1 rfl),
    step_of_uncovered unc_A_b]
  rfl

theorem greedy_B : greedy adj sites inB = inAB := by
  show step adj (step adj inB V3.a) V3.b = inAB
  rw [step_of_uncovered unc_B_a]
  rw [step_of_covered (adj := adj) (occ := fun v => inB v ∨ v = V3.a) (s := V3.b)
    (fun h => h.1 (Or.inl rfl))]
  funext v; apply propext; simp only [inB, inAB]
  constructor
  · rintro (h | h)
    · exact Or.inr h
    · exact Or.inl h
  · rintro (h | h)
    · exact Or.inr h
    · exact Or.inl h

theorem greedy_AB : greedy adj sites inAB = inAB := by
  show step adj (step adj inAB V3.a) V3.b = inAB
  rw [step_of_covered (adj := adj) (occ := inAB) (s := V3.a) (fun h => h.1 (Or.inl rfl)),
    step_of_covered (adj := adj) (occ := inAB) (s := V3.b) (fun h => h.1 (Or.inr rfl))]

theorem indep_of_seam {X : V3 → Prop} (hX : ∀ v, X v → v = V3.a ∨ v = V3.b) :
    independent adj X := by
  intro x y hx hy hxy
  rcases hX x hx with rfl | rfl <;> rcases hX y hy with rfl | rfl <;> simp [adj, edge] at hxy

theorem dom_of_a {X : V3 → Prop} (h : X V3.a) : dominates adj interior X := by
  intro v hv
  cases v <;> simp [interior] at hv
  exact Or.inr ⟨V3.a, h, by simp [adj, edge]⟩

theorem dom_of_b {X : V3 → Prop} (h : X V3.b) : dominates adj interior X := by
  intro v hv
  cases v <;> simp [interior] at hv
  exact Or.inr ⟨V3.b, h, by simp [adj, edge]⟩

theorem fibre_A : InFibre adj interior sites inAB inA :=
  ⟨indep_of_seam fun _ h => Or.inl h, dom_of_a rfl, greedy_A⟩
theorem fibre_B : InFibre adj interior sites inAB inB :=
  ⟨indep_of_seam fun _ h => Or.inr h, dom_of_b rfl, greedy_B⟩
theorem fibre_AB : InFibre adj interior sites inAB inAB :=
  ⟨indep_of_seam fun _ h => h, dom_of_a (Or.inl rfl), greedy_AB⟩

theorem A_a_not_redundant : ¬ redundant adj interior inA V3.a := by
  intro h
  rcases h V3.interior trivial with ⟨h1, _⟩ | ⟨u, ⟨hu, hne⟩, _⟩
  · exact V3.noConfusion h1
  · exact hne hu

theorem B_b_not_redundant : ¬ redundant adj interior inB V3.b := by
  intro h
  rcases h V3.interior trivial with ⟨h1, _⟩ | ⟨u, ⟨hu, hne⟩, _⟩
  · exact V3.noConfusion h1
  · exact hne hu

theorem AB_a_redundant : redundant adj interior inAB V3.a := by
  intro v hv
  cases v <;> simp [interior] at hv
  exact Or.inr ⟨V3.b, ⟨Or.inr rfl, by decide⟩, by simp [adj, edge]⟩

theorem AB_b_redundant : redundant adj interior inAB V3.b := by
  intro v hv
  cases v <;> simp [interior] at hv
  exact Or.inr ⟨V3.a, ⟨Or.inl rfl, by decide⟩, by simp [adj, edge]⟩

theorem weight_A : weight adj interior sites inA = 289 * 225 := by
  show numer adj interior inA V3.a * (numer adj interior inA V3.b * 1) = 289 * 225
  rw [numer, ifNeg (fun h => h.1 rfl), ifNeg (fun h => A_a_not_redundant h.2),
    numer, ifPos unc_A_b]

theorem weight_B : weight adj interior sites inB = 225 * 289 := by
  show numer adj interior inB V3.a * (numer adj interior inB V3.b * 1) = 225 * 289
  rw [numer, ifPos unc_B_a, numer, ifNeg (fun h => h.1 rfl),
    ifNeg (fun h => B_b_not_redundant h.2)]

theorem weight_AB : weight adj interior sites inAB = 64 * 64 := by
  show numer adj interior inAB V3.a * (numer adj interior inAB V3.b * 1) = 64 * 64
  rw [numer, ifNeg (fun h => h.1 (Or.inl rfl)), ifPos ⟨Or.inl rfl, AB_a_redundant⟩,
    numer, ifNeg (fun h => h.1 (Or.inr rfl)), ifPos ⟨Or.inr rfl, AB_b_redundant⟩]

theorem inputs_nodup : [inA, inB, inAB].Nodup := by
  have hAB : inA ≠ inB := fun h => by
    have : inB V3.a := h ▸ (rfl : inA V3.a)
    exact V3.noConfusion this
  have hAAB : inA ≠ inAB := fun h => by
    have : inA V3.b := h ▸ (Or.inr rfl : inAB V3.b)
    exact V3.noConfusion this
  have hBAB : inB ≠ inAB := fun h => by
    have : inB V3.a := h ▸ (Or.inl rfl : inAB V3.a)
    exact V3.noConfusion this
  simp [List.nodup_cons, hAB, hAAB, hBAB]

/-- Every hypothesis of `fibre_mass_le` except the clique holds, and the actual
fibre mass `134146` exceeds `289 ^ 2 = 83521`. -/
theorem control_fibre_exceeds :
    ¬ seamClique adj interior seam ∧
      (∀ x y, adj x y → adj y x) ∧ (∀ x, ¬ adj x x) ∧
      (∀ s, s ∈ sites → seam s) ∧ sites.Nodup ∧
      [inA, inB, inAB].Nodup ∧
      (∀ P, P ∈ [inA, inB, inAB] → InFibre adj interior sites inAB P) ∧
      sumOver (weight adj interior sites) [inA, inB, inAB] = 134146 ∧
      289 ^ sites.length < sumOver (weight adj interior sites) [inA, inB, inAB] := by
  have hsum : sumOver (weight adj interior sites) [inA, inB, inAB] = 134146 := by
    simp only [sumOver, weight_A, weight_B, weight_AB]
  refine ⟨seam_not_clique, fun _ _ h => adj_symm h, adj_irrefl, ?_, ?_, inputs_nodup,
    ?_, hsum, ?_⟩
  · intro s hs
    simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> trivial
  · simp [sites]
  · intro P hP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl
    · exact fibre_A
    · exact fibre_B
    · exact fibre_AB
  · rw [hsum]; decide

end ControlFibre

end AutoMath.TriangularCompletionFibre
