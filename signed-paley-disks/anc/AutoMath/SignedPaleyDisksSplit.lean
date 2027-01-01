import AutoMath.SignedPaleyDisksGlue

/-!
# Splitting a signed Paley disk along a–z–c

The two child requests share a single doubled label before either child's
path normalization. First certify positive witnesses on the scout's
representatives. Then transport the whole split and undo the switches.
-/

namespace AutoMath.SignedPaleyDisks

def splitLeft {α : Type*} (t : Fin 4 → α) (z : α) : Fin 4 → α :=
  ![t 0, t 1, t 2, z]

def splitRight {α : Type*} (t : Fin 4 → α) (z : α) : Fin 4 → α :=
  ![t 0, z, t 2, t 3]

def leftSigns (s : Signs) (az cz : Bool) : Signs := ![s 0, s 1, cz, az]

def rightSigns (s : Signs) (az cz : Bool) : Signs := ![az, cz, s 2, s 3]

/-- The unswitched tuple must realize the signs. Only the mask lookup
uses the child's own normalized tuple. -/
def Meets (s : Signs) (m : ℕ) (t : Rim) : Prop :=
  Realizes s t ∧ Selected (parity s) m (diagonals (normalize s t))

instance (s : Signs) (m : ℕ) (t : Rim) : Decidable (Meets s m t) := by
  unfold Meets Realizes
  infer_instance

def SplitWitness (s : Signs) (az cz : Bool) (l r : ℕ) (t : Rim) (x : Label) : Prop :=
  Meets (leftSigns s az cz) l (splitLeft t x) ∧ Meets (rightSigns s az cz) r (splitRight t x)

instance (s : Signs) (az cz : Bool) (l r : ℕ) (t : Rim) (x : Label) :
    Decidable (SplitWitness s az cz l r t x) := by
  unfold SplitWitness
  infer_instance

theorem SplitWitness.path {s : Signs} {az cz : Bool} {l r : ℕ} {t : Rim} {x : Label}
    (h : SplitWitness s az cz l r t x) :
    state (t 0) x = some az ∧ state (t 2) x = some cz :=
  ⟨h.2.1 0, h.1.1 2⟩

/-! ## Positive witnesses -/

/-- Compare both the bit order and the doubled-label encoding with
the first occurrences in labelled.rims. -/
theorem scout_representatives : ∀ p,
    (typeOrder p).map (fun d => List.ofFn fun i =>
      let x := representative p d i
      2 * x.1.val + x.2.toNat) =
    if p then [[0,2,4,7], [0,2,4,10], [0,2,7,13], [0,2,7,16]]
    else [[0,2,0,2], [0,2,0,4], [0,2,0,6], [0,2,4,2], [0,2,4,9],
      [0,2,4,18], [0,2,7,2], [0,2,7,4], [0,2,7,9]] := by decide +kernel

/-- Each row is (left bits used, right bits used, parent mask, labels at z).
Labels are indexed by the parent bit, with zero padding for unused bits.
Regenerate with projects/signed-paley-disks/search/split.py --emit.
The first two fields only guide the lookup. The kernel checks the chosen
label against the actual child masks for every requested representative. -/
private def splitRows : Bool → Bool → List (ℕ × ℕ × ℕ × List ℕ)
  | false, false =>
    [(72, 216, 216, [0, 0, 0, 2, 2, 0, 2, 2, 0]),
     (144, 432, 216, [0, 0, 0, 9, 15, 0, 4, 11, 0]),
     (432, 72, 432, [0, 0, 0, 0, 9, 18, 0, 4, 9]),
     (73, 111, 111, [2, 2, 2, 2, 0, 2, 2, 0, 0]),
     (146, 146, 111, [4, 18, 17, 9, 0, 9, 4, 0, 0]),
     (276, 276, 111, [6, 6, 9, 9, 0, 9, 9, 0, 0]),
     (73, 150, 150, [0, 2, 2, 0, 2, 0, 0, 2, 0]),
     (146, 77, 150, [0, 4, 4, 0, 9, 0, 0, 4, 0]),
     (276, 162, 150, [0, 9, 12, 0, 15, 0, 0, 9, 0]),
     (162, 276, 150, [0, 11, 4, 0, 18, 0, 0, 11, 0]),
     (216, 72, 216, [0, 0, 0, 2, 9, 0, 2, 4, 0]),
     (73, 335, 335, [2, 2, 2, 2, 0, 0, 2, 0, 2]),
     (72, 432, 432, [0, 0, 0, 0, 2, 2, 0, 2, 2]),
     (73, 121, 121, [2, 0, 0, 2, 2, 2, 2, 0, 0]),
     (73, 167, 167, [2, 2, 2, 0, 0, 2, 0, 2, 0]),
     (167, 73, 167, [2, 4, 6, 0, 0, 18, 0, 4, 0]),
     (73, 186, 186, [0, 2, 0, 2, 2, 2, 0, 2, 0]),
     (73, 279, 279, [2, 2, 2, 0, 2, 0, 0, 0, 2]),
     (279, 73, 279, [2, 4, 6, 0, 9, 0, 0, 0, 9]),
     (73, 457, 457, [2, 0, 0, 2, 0, 0, 2, 2, 2]),
     (73, 468, 468, [0, 0, 2, 0, 2, 0, 2, 2, 2]),
     (468, 73, 468, [0, 0, 6, 0, 9, 0, 2, 4, 9]),
     (216, 144, 216, [0, 0, 0, 9, 2, 0, 4, 2, 0]),
     (144, 216, 216, [0, 0, 0, 9, 9, 0, 4, 4, 0]),
     (432, 144, 216, [0, 0, 0, 9, 18, 0, 4, 9, 0]),
     (162, 162, 335, [4, 18, 17, 18, 0, 0, 4, 0, 4]),
     (148, 148, 111, [6, 6, 9, 9, 0, 9, 4, 0, 0]),
     (150, 73, 150, [0, 4, 6, 0, 9, 0, 0, 4, 0]),
     (186, 73, 186, [0, 4, 0, 2, 9, 18, 0, 4, 0]),
     (272, 432, 216, [0, 0, 0, 9, 15, 0, 9, 9, 0]),
     (432, 272, 216, [0, 0, 0, 9, 18, 0, 9, 11, 0]),
     (432, 160, 216, [0, 0, 0, 18, 15, 0, 4, 9, 0]),
     (160, 432, 216, [0, 0, 0, 18, 18, 0, 4, 11, 0]),
     (216, 272, 432, [0, 0, 0, 0, 2, 9, 0, 11, 2]),
     (272, 216, 432, [0, 0, 0, 0, 9, 9, 0, 9, 9]),
     (216, 160, 432, [0, 0, 0, 0, 15, 2, 0, 2, 4]),
     (160, 216, 432, [0, 0, 0, 0, 18, 18, 0, 4, 4]),
     (275, 150, 167, [4, 2, 2, 0, 0, 9, 0, 9, 0]),
     (146, 279, 167, [4, 4, 4, 0, 0, 9, 0, 11, 0]),
     (163, 150, 279, [4, 2, 2, 0, 18, 0, 0, 0, 4]),
     (146, 167, 279, [4, 4, 4, 0, 15, 0, 0, 0, 4])]
  | false, true =>
    [(5, 5, 216, [0, 0, 0, 6, 6, 0, 12, 12, 0]),
     (10, 10, 216, [0, 0, 0, 11, 11, 0, 17, 18, 0]),
     (5, 10, 432, [0, 0, 0, 0, 12, 6, 0, 15, 12]),
     (10, 5, 432, [0, 0, 0, 0, 17, 11, 0, 17, 17])]
  | true, false =>
    [(144, 5, 7, [9, 15, 4, 0]),
     (144, 10, 7, [15, 9, 11, 0]),
     (72, 7, 7, [2, 2, 2, 0]),
     (72, 11, 11, [2, 2, 0, 2]),
     (72, 13, 13, [2, 0, 2, 2]),
     (72, 14, 14, [0, 2, 2, 2]),
     (272, 9, 7, [9, 15, 9, 0]),
     (272, 6, 11, [15, 9, 0, 9]),
     (160, 6, 13, [18, 0, 4, 4]),
     (160, 9, 14, [0, 18, 11, 11])]
  | true, true =>
    [(5, 144, 7, [12, 12, 15, 0]),
     (10, 144, 7, [17, 17, 17, 0]),
     (5, 328, 7, [6, 6, 12, 0]),
     (11, 72, 11, [6, 11, 0, 17]),
     (5, 104, 13, [6, 0, 12, 15]),
     (14, 72, 14, [0, 11, 12, 17]),
     (9, 160, 7, [12, 12, 18, 0]),
     (6, 160, 11, [17, 17, 0, 15]),
     (6, 272, 13, [11, 0, 15, 12]),
     (9, 272, 14, [0, 6, 17, 18])]

def splitChoice (p q : Bool) (l r : ℕ) : ℕ × List ℕ :=
  let row := (splitRows p q).find? fun w => (l &&& w.1) == w.1 && (r &&& w.2.1) == w.2.1
  (row.getD (0, 0, 0, [])).2.2

def splitLabel (p : Bool) (zs : List ℕ) (d : Diagonals) : Label :=
  let code := zs[(typeOrder p).idxOf d]?.getD 0
  (Fin.ofNat 10 (code / 2), decide (code % 2 = 1))

/-- Count the ordered mask pairs separately for q false and q true. -/
theorem split_case_count : ∀ p, (masks p).Nodup ∧
    (masks false).length * (masks (p ^^ false)).length +
    (masks true).length * (masks (p ^^ true)).length = if p then 88 else 137 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
/-- 11² + 4² even cases and twice 11 × 4 odd cases. With az positive
the child signs in order are (0,0,q,0) and (0,q,0,p). -/
theorem split_positive : ∀ p q, ∀ l ∈ masks q, ∀ r ∈ masks (p ^^ q),
    let w := splitChoice p q l r
    w.1 ∈ masks p ∧ ∀ d, Selected p w.1 d →
      SplitWitness (normalSigns p) false q l r (representative p d) (splitLabel p w.2 d) := by
  decide +kernel

/-- At parent bit 6, flipping only the right copy of z from code 12 to
13 still passes that mask lookup, but violates the right signs. -/
theorem split_flip_rejected :
    let d : Diagonals := (some true, none)
    let t := representative false d
    let w := splitChoice false true 7 7
    let x := splitLabel false w.2 d
    let s := rightSigns (normalSigns false) false true
    let bad := splitRight t (toggle true x)
    Selected false w.1 d ∧ x = (6, false) ∧
      SplitWitness (normalSigns false) false true 7 7 t x ∧
      Selected (parity s) 7 (diagonals (normalize s bad)) ∧ ¬ Meets s 7 bad := by
  decide +kernel

/-! ## Normalize and undo the same five switches -/

/-- The switch at a is zero, so switching z by az clears the first
path edge. This is the resulting sign of cz. -/
def splitQ (s : Signs) (az cz : Bool) : Bool := cz ^^ pathSwitch s 2 ^^ az

theorem split_parities : ∀ s az cz,
    parity (leftSigns s az cz) = splitQ s az cz ∧
    parity (rightSigns s az cz) = (parity s ^^ splitQ s az cz) := by
  decide +kernel

/-- Both paths start at a. The switch inherited from the parent followed
by the new child prefix equals the old child prefix, including at z. -/
private theorem split_prefix : ∀ s az cz,
    let n := normalSigns (parity s)
    let q := splitQ s az cz
    (parity (leftSigns n false q) = parity (leftSigns s az cz) ∧
      ∀ i, (splitLeft (pathSwitch s) az i ^^ pathSwitch (leftSigns n false q) i) =
        pathSwitch (leftSigns s az cz) i) ∧
    (parity (rightSigns n false q) = parity (rightSigns s az cz) ∧
      ∀ i, (splitRight (pathSwitch s) az i ^^ pathSwitch (rightSigns n false q) i) =
        pathSwitch (rightSigns s az cz) i) := by
  decide +kernel

private theorem meets_switch (s s' b : Signs) (t : Rim) (m : ℕ)
    (h : parity s' = parity s ∧ ∀ i, (b i ^^ pathSwitch s' i) = pathSwitch s i) :
    Meets s' m (fun i => toggle (b i) (t i)) ↔ Meets s m t := by
  have same : normalize s' (fun i => toggle (b i) (t i)) = normalize s t := by
    funext i
    simp only [normalize, toggle, Bool.xor_assoc, h.2 i]
  unfold Meets
  rw [← normalize_iff, ← normalize_iff s t, same, h.1]

/-- Both directed implications use one and the same input x. -/
theorem split_normalize_iff (s : Signs) (az cz : Bool) (l r : ℕ) (t : Rim) (x : Label) :
    SplitWitness (normalSigns (parity s)) false (splitQ s az cz) l r
      (normalize s t) (toggle az x) ↔ SplitWitness s az cz l r t x := by
  have left : splitLeft (normalize s t) (toggle az x) =
      fun i => toggle (splitLeft (pathSwitch s) az i) (splitLeft t x i) := by
    funext i
    fin_cases i <;> rfl
  have right : splitRight (normalize s t) (toggle az x) =
      fun i => toggle (splitRight (pathSwitch s) az i) (splitRight t x i) := by
    funext i
    fin_cases i <;> rfl
  unfold SplitWitness
  rw [left, right]
  exact and_congr (meets_switch _ _ _ _ _ (split_prefix s az cz).1)
    (meets_switch _ _ _ _ _ (split_prefix s az cz).2)

/-! ## From representatives to arbitrary doubled rims -/

variable {p q az cz : Bool} {s : Signs} {l r m : ℕ} {t : Rim} {x : Label}

theorem split_representatives (hl : l ∈ masks q) (hr : r ∈ masks (p ^^ q)) :
    ∃ m ∈ masks p, ∀ d, Selected p m d → ∃ x,
      SplitWitness (normalSigns p) false q l r (representative p d) x := by
  obtain ⟨hm, h⟩ := split_positive p q l hl r hr
  exact ⟨_, hm, fun d hd => ⟨_, h d hd⟩⟩

theorem Meets.map (h : Meets s m t) (g : Aut) : Meets s m (g ∘ t) := by
  refine ⟨fun i => (g.preserves _ _).trans (h.1 i), ?_⟩
  rw [g.normalize, g.diagonals]
  exact h.2

/-- Apply one target automorphism to both children, including z. -/
theorem SplitWitness.map (h : SplitWitness s az cz l r t x) (g : Aut) :
    SplitWitness s az cz l r (g ∘ t) (g x) := by
  have left : splitLeft (g ∘ t) (g x) = g ∘ splitLeft t x := by
    funext i
    fin_cases i <;> rfl
  have right : splitRight (g ∘ t) (g x) = g ∘ splitRight t x := by
    funext i
    fin_cases i <;> rfl
  unfold SplitWitness
  rw [left, right]
  exact ⟨h.1.map g, h.2.map g⟩

/-- For arbitrary signs in the chosen order, choose the parent mask
before seeing any tuple. Undo az just once on the transported label. -/
theorem split_step (s : Signs) (az cz : Bool)
    (hl : l ∈ masks (parity (leftSigns s az cz)))
    (hr : r ∈ masks (parity (rightSigns s az cz))) :
    ∃ m ∈ masks (parity s), ∀ t, Meets s m t → ∃ x, SplitWitness s az cz l r t x := by
  rw [(split_parities s az cz).1] at hl
  rw [(split_parities s az cz).2] at hr
  obtain ⟨m, hm, step⟩ := split_representatives (p := parity s) hl hr
  refine ⟨m, hm, ?_⟩
  intro t ht
  obtain ⟨x, hx⟩ := step _ ht.2
  obtain ⟨g, hg⟩ := (to_representative ((normalize_iff _ _).mpr ht.1)).2
  have mapped := hx.map g.symm
  rw [g.symm_maps hg] at mapped
  refine ⟨toggle az (g.symm x), (split_normalize_iff _ _ _ _ _ _ _).mp ?_⟩
  rw [toggle_twice]
  exact mapped

/-- The parent mask is in the original order. The two path signs
refer to positions 0 and 2 of the chosen order. -/
theorem split_ordered (s : Signs) (k : Fin 4) (rev az cz : Bool)
    (hl : l ∈ masks (parity (leftSigns (readSigns s k rev) az cz)))
    (hr : r ∈ masks (parity (rightSigns (readSigns s k rev) az cz))) :
    ∃ m ∈ masks (parity s), ∀ t, Meets s m t →
      ∃ x, SplitWitness (readSigns s k rev) az cz l r (t ∘ rimIndex k rev) x := by
  obtain ⟨b, hb, step⟩ := split_step _ _ _ hl hr
  rw [parity_readSigns] at hb
  obtain ⟨a, ha, pull⟩ := pullback_closed _ k rev b hb
  refine ⟨a, ha, ?_⟩
  intro t ht
  apply step
  refine ⟨ht.1.order k rev, ?_⟩
  rw [parity_readSigns, diagonals_order]
  exact (pull _).mp ht.2

/-! ## Interface to the child extension guarantees -/

variable {V : Type*} {σ : Sym2 V → Bool} {a : Fin 4 → V} {L R : Set (Sym2 V)}

/-- With the parent's normalized signing, each of its selected
representatives is a request in the sense of split_ordered. -/
theorem representative_meets (ha : Function.Injective a) {d : Diagonals}
    (hd : Selected (parity (rimSigns σ a)) m d) :
    Meets (rimSigns (normalizedSigning σ a) a) m (representative (parity (rimSigns σ a)) d) := by
  rw [normalizedSigning_spec ha]
  obtain ⟨hn, he⟩ := representative_spec _ _ hd.1
  have norm (p : Bool) (u : Rim) : normalize (normalSigns p) u = u := by
    funext i
    fin_cases i <;> simp [normalize, pathSwitch, normalSigns, toggle]
  refine ⟨(normalized_iff _ _).mp hn, ?_⟩
  rw [norm, he, show ∀ p, parity (normalSigns p) = p by decide +kernel]
  exact hd

theorem split_rimSigns (σ : Sym2 V → Bool) (a : Fin 4 → V) (z : V) :
    rimSigns σ (splitLeft a z) = leftSigns (rimSigns σ a) (σ s(a 0, z)) (σ s(a 2, z)) ∧
    rimSigns σ (splitRight a z) = rightSigns (rimSigns σ a) (σ s(a 0, z)) (σ s(a 2, z)) := by
  constructor
  · funext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · exact congrArg σ (Sym2.eq_swap (a := z) (b := a 0))
  · funext i
    fin_cases i
    · rfl
    · exact congrArg σ (Sym2.eq_swap (a := z) (b := a 2))
    · rfl
    · rfl

/-- Prescribe the two child rims together in the same signing. For use
in SupportsMask, take σ here to be the parent's normalized signing and
apply representative_meets. No vertex sets or pasting are needed yet. -/
theorem split_extensions (k : Fin 4) (rev : Bool) (z : V)
    (hl : Function.Injective (splitLeft (a ∘ rimIndex k rev) z))
    (hr : Function.Injective (splitRight (a ∘ rimIndex k rev) z))
    (left : DiskGuarantee L σ (splitLeft (a ∘ rimIndex k rev) z))
    (right : DiskGuarantee R σ (splitRight (a ∘ rimIndex k rev) z)) :
    ∃ m ∈ masks (parity (rimSigns σ a)), ∀ t, Meets (rimSigns σ a) m t →
      let b := a ∘ rimIndex k rev
      let u := t ∘ rimIndex k rev
      ∃ x, state (u 0) x = some (σ s(b 0, z)) ∧ state (u 2) x = some (σ s(b 2, z)) ∧
        Extends L σ (splitLeft b z) (splitLeft u x) ∧
        Extends R σ (splitRight b z) (splitRight u x) := by
  obtain ⟨l, hml, hL⟩ := left
  obtain ⟨r, hmr, hR⟩ := right
  obtain ⟨sl, sr⟩ := split_rimSigns σ (a ∘ rimIndex k rev) z
  rw [rimSigns_order] at sl sr
  rw [sl] at hml
  rw [sr] at hmr
  obtain ⟨m, hm, step⟩ := split_ordered _ k rev _ _ hml hmr
  refine ⟨m, hm, ?_⟩
  intro t ht
  obtain ⟨x, hx⟩ := step _ ht
  have ml : Meets (rimSigns σ (splitLeft (a ∘ rimIndex k rev) z)) l
      (splitLeft (t ∘ rimIndex k rev) x) := by rw [sl]; exact hx.1
  have mr : Meets (rimSigns σ (splitRight (a ∘ rimIndex k rev) z)) r
      (splitRight (t ∘ rimIndex k rev) x) := by rw [sr]; exact hx.2
  exact ⟨x, hx.path.1, hx.path.2, hL.extend hl ml.1 ml.2, hR.extend hr mr.1 mr.2⟩

end AutoMath.SignedPaleyDisks
