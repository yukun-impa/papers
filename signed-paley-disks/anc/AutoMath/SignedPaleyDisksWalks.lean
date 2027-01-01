import AutoMath.SignedPaleyDisksRecursion

/-!
# Seven walk words suffice for the annulus step

Read the two rims in the same direction, starting at the two coordinates
of an old cross edge. They keep their roles. We enumerate the walks
in the kernel. The sign and mask transport is uniform.
-/

namespace AutoMath.SignedPaleyDisks

abbrev Walk := Fin 8 → Bool

/-- Read bits left to right. A one advances the outer coordinate. -/
def walkBits (n : ℕ) : Walk := fun j => n.testBit (7 - j.val)

def shape (i : Fin 7) : Walk :=
  walkBits (![0b00010111, 0b00101011, 0b00011011, 0b00100111,
              0b00101101, 0b00110011, 0b01010101] i)

def ValidWalk (w : Walk) : Prop := advances w 8 = 4 ∧ Function.Injective (pos w)

instance (w : Walk) : Decidable (ValidWalk w) := by
  unfold ValidWalk Function.Injective
  infer_instance

/-- The old pre-step position visited at new time j. -/
def walkIndex (k : Fin 8) (rev : Bool) (j : Fin 8) : Fin 8 :=
  if rev then k - j else k + j

/-- Going backwards from k − j traverses the step *into* that position. -/
def walkStepIndex (k : Fin 8) (rev : Bool) (j : Fin 8) : Fin 8 :=
  walkIndex k rev (if rev then j + 1 else j)

def readWalk (w : Walk) (k : Fin 8) (rev : Bool) : Walk :=
  fun j => w (walkStepIndex k rev j)

/-- Each point records a cross edge, including at time zero. -/
def Aligns (w v : Walk) (k : Fin 8) (rev : Bool) : Prop :=
  ∀ j, pos w (walkIndex k rev j) =
    (rimIndex (pos w k).1 rev (pos v j).1, rimIndex (pos w k).2 rev (pos v j).2)

instance (w v : Walk) (k : Fin 8) (rev : Bool) : Decidable (Aligns w v k rev) := by
  unfold Aligns
  infer_instance

theorem shape_valid : ∀ i, ValidWalk (shape i) := by decide +kernel

theorem shape_distinct : ∀ i k rev h, (∀ j, readWalk (shape i) k rev j = shape h j) →
    i = h := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem walk_count : Fintype.card {w // ValidWalk w} = 62 := by decide +kernel

set_option maxHeartbeats 6000000 in
private theorem shape_cover : ∀ w, ValidWalk w → ∃ i k rev,
    (∀ j, readWalk w k rev j = shape i j) ∧ Aligns w (shape i) k rev := by
  decide +kernel

/-- Two readings of the same walk differ by another such reading.
The shape is unique even when its starting position is not. -/
theorem classify_walk (w : Walk) (h : ValidWalk w) :
    ∃! i, ∃ k rev, readWalk w k rev = shape i ∧ Aligns w (shape i) k rev := by
  have changeStart : ∀ k r l s j,
      walkStepIndex k r (walkStepIndex (if r then k - l else l - k) (r ^^ s) j) =
        walkStepIndex l s j := by decide +kernel
  obtain ⟨i, k, r, eq, align⟩ := shape_cover w h
  refine ⟨i, ⟨k, r, funext eq, align⟩, ?_⟩
  rintro i' ⟨l, s, eq', _⟩
  symm
  apply shape_distinct i (if r then k - l else l - k) (r ^^ s) i'
  intro j
  rw [← funext eq, ← eq']
  exact congrArg w (changeStart k r l s j)

theorem shape_sizes : ∀ i,
    (Finset.univ.image fun e : Fin 8 × Bool => readWalk (shape i) e.1 e.2).card =
      ![16,16,8,8,8,4,2] i := by decide +kernel

private theorem walkIndex_onto : ∀ k rev j, ∃ i, walkIndex k rev i = j := by
  decide +kernel

/-! ## The obligation for a single word -/

def AnnulusWitness (w : Walk) (q : Bool) (cross : Fin 8 → Bool) (l : ℕ) (x y : Rim) : Prop :=
  Normalized q y ∧ Selected q l (diagonals y) ∧
    ∀ j, state (x (pos w j).1) (y (pos w j).2) = some (cross j)

def AnnulusRow (w : Walk) (p q : Bool) (cross : Fin 8 → Bool) (l : ℕ) : Prop :=
  ∃ m ∈ masks p, ∀ d, Selected p m d →
    ∃ y, AnnulusWitness w q cross l (representative p d) y

def AnnulusCases (w : Walk) : Prop :=
  ∀ p q cross, cross 0 = false → ∀ l ∈ masks q, AnnulusRow w p q cross l

def SevenAnnulusStep : Prop := ∀ i, AnnulusCases (shape i)

variable {w v : Walk} {p q rev : Bool} {k : Fin 8} {l : ℕ} {x y : Rim}

/-- Restore the common inner switch. It leaves the inner perimeter
and both diagonal states unchanged and flips all cross signs together. -/
private theorem restore_first {cross : Fin 8 → Bool}
    (h : AnnulusWitness v q (fun j => cross j ^^ cross 0) l x y) :
    AnnulusWitness v q cross l x (toggle (cross 0) ∘ y) := by
  have same : Normalized q (toggle (cross 0) ∘ y) ∧
      diagonals (toggle (cross 0) ∘ y) = diagonals y := by
    cases cross 0
    · simpa [toggle, Function.comp_def] using And.intro h.1 (rfl : diagonals y = diagonals y)
    · exact ⟨(generator 0).normalized h.1, (generator 0).diagonals y⟩
  refine ⟨same.1, same.2.symm ▸ h.2.1, ?_⟩
  intro j
  simpa [toggle] using (state_toggle_iff false (cross 0) _ _ _).mpr (h.2.2 j)

/-- One mask works for every normalized outer tuple. Use the same
target automorphism on both ends of each cross edge. -/
theorem AnnulusCases.request (cases : AnnulusCases v) (p q : Bool) (cross : Fin 8 → Bool)
    (hl : l ∈ masks q) :
    ∃ m ∈ masks p, ∀ x, Normalized p x → Selected p m (diagonals x) →
      ∃ y, AnnulusWitness v q cross l x y := by
  obtain ⟨m, hm, get⟩ := cases p q (fun j => cross j ^^ cross 0) (by simp) l hl
  refine ⟨m, hm, ?_⟩
  intro x hx sel
  obtain ⟨g, hg, _⟩ := representative_action.{0} hx
  obtain ⟨y, hy⟩ := get _ sel
  obtain ⟨hn, hs, link⟩ := restore_first (cross := cross) hy
  let z := toggle (cross 0) ∘ y
  refine ⟨g ∘ z, g.normalized hn, ?_, ?_⟩
  · rw [g.diagonals]
    exact hs
  · intro j
    rw [← hg]
    exact (g.preserves _ _).trans (link j)

/-! ## Change each rim's order with its own parity -/

def correction (p : Bool) (a : Fin 4) (rev : Bool) : Signs :=
  pathSwitch (readSigns (normalSigns p) a rev)

def reframe (p : Bool) (a : Fin 4) (rev : Bool) (x : Rim) : Rim :=
  fun i => toggle (correction p a rev i) (x (rimIndex a rev i))

theorem reframe_spec (a : Fin 4) (rev : Bool) (hx : Normalized p x) :
    Normalized p (reframe p a rev x) ∧
    diagonals (reframe p a rev x) = readPair p a rev (diagonals x) := by
  have hp : parity (normalSigns p) = p := by cases p <;> rfl
  have fixed : normalize (normalSigns p) x = x := by
    funext i
    fin_cases i <;> simp [normalize, pathSwitch, normalSigns, toggle]
  have hn := (normalize_iff _ _).mpr (((normalized_iff _ _).mp hx).order a rev)
  rw [parity_readSigns, hp] at hn
  have hd := diagonals_order (normalSigns p) x a rev
  rw [hp, fixed] at hd
  exact ⟨hn, hd⟩

/-- The outer rim is read from old to new. We will carry the inner
witness from new to old, so its change of order uses the inverse start. -/
def backStart (b : Fin 4) (rev : Bool) : Fin 4 := if rev then b else -b

private theorem back_index : ∀ b rev i,
    rimIndex (backStart b rev) rev (rimIndex b rev i) = i := by decide +kernel

/-- Evaluate the outer prefix at the new outer endpoint and the
inverse inner prefix at the old inner endpoint. -/
def readCross (w v : Walk) (k : Fin 8) (rev p q : Bool) (cross : Fin 8 → Bool) :
    Fin 8 → Bool :=
  let (a,b) := pos w k
  fun j => cross (walkIndex k rev j) ^^ correction p a rev (pos v j).1 ^^
    correction q (backStart b rev) rev (rimIndex b rev (pos v j).2)

private theorem Aligns.links (align : Aligns w v k rev) {cross : Fin 8 → Bool}
    (link : ∀ i, state (reframe p (pos w k).1 rev x (pos v i).1) (y (pos v i).2) =
      some (readCross w v k rev p q cross i)) :
    ∀ j, state (x (pos w j).1)
      (reframe q (backStart (pos w k).2 rev) rev y (pos w j).2) = some (cross j) := by
  intro j
  obtain ⟨i, rfl⟩ := walkIndex_onto k rev j
  rw [align i]
  apply (state_toggle_iff (correction p (pos w k).1 rev (pos v i).1)
    (correction q (backStart (pos w k).2 rev) rev (rimIndex (pos w k).2 rev (pos v i).2))
    _ _ _).mp
  simp only [reframe, toggle_twice, back_index]
  exact link i

/-- Pull the requested inner mask along the inverse order, then
pull the supplied outer mask along the forward order. Both choices
precede the quantifier over the old diagonal request. -/
theorem Aligns.transport (align : Aligns w v k rev) (cases : AnnulusCases v) :
    AnnulusCases w := by
  intro p q cross _ l hl
  let a := (pos w k).1
  let c := backStart (pos w k).2 rev
  obtain ⟨l', hl', inner⟩ := pullback_closed q c rev l hl
  obtain ⟨m', hm', get⟩ := cases.request p q (readCross w v k rev p q cross) hl'
  obtain ⟨m, hm, outer⟩ := pullback_closed p a rev m' hm'
  refine ⟨m, hm, ?_⟩
  intro d hd
  obtain ⟨hx, dx⟩ := representative_spec p d hd.1
  obtain ⟨ht, dt⟩ := reframe_spec a rev hx
  obtain ⟨y, hy, sel, link⟩ := get _ ht (by rw [dt, dx]; exact (outer d).mp hd)
  obtain ⟨hu, du⟩ := reframe_spec c rev hy
  refine ⟨reframe q c rev y, hu, ?_, align.links (p := p) link⟩
  rw [du]
  exact (inner _).mp sel

theorem annulusStep_iff_seven : AnnulusStep ↔ SevenAnnulusStep := by
  constructor
  · intro step i
    exact step _ (shape_valid i).1 (shape_valid i).2
  · intro seven w hw hi
    obtain ⟨i, k, rev, _, align⟩ := (classify_walk w ⟨hw, hi⟩).exists
    exact align.transport (seven i)

theorem of_seven_annulus_step (step : SevenAnnulusStep) :
    AutoMath.Statements.SignedPaleyDisks :=
  of_annulus_step (annulusStep_iff_seven.mpr step)

/-! ## Count the inputs, excluding the existential outputs -/

abbrev FixedCross := {cross : Fin 8 → Bool // cross 0 = false}
abbrev InnerMask := Σ q : Bool, ↥((masks q).toFinset)
abbrev AnnulusIndex (α : Type) := α × Bool × FixedCross × InnerMask

/-- The inner parity and its mask form one dependent input. -/
def indexedRow {α : Type} (words : α → Walk) (r : AnnulusIndex α) : Prop :=
  let (i, p, cross, ⟨q,l⟩) := r
  AnnulusRow (words i) p q cross.val l.val

theorem indexed_iff {α : Type} (words : α → Walk) :
    (∀ r, indexedRow words r) ↔ ∀ i, AnnulusCases (words i) := by
  constructor
  · intro all i p q cross h l hl
    exact all (i, p, ⟨cross, h⟩, ⟨q, ⟨l, List.mem_toFinset.mpr hl⟩⟩)
  · rintro cases ⟨i, p, ⟨cross, h⟩, ⟨q, ⟨l, hl⟩⟩⟩
    exact cases i p q cross h l (List.mem_toFinset.mp hl)

theorem annulusStep_iff_indexed :
    AnnulusStep ↔ ∀ r : AnnulusIndex (Fin 7), indexedRow shape r :=
  annulusStep_iff_seven.trans (indexed_iff shape).symm

theorem annulus_index_card (α : Type) [Fintype α] :
    Fintype.card (AnnulusIndex α) = Fintype.card α * (2 * (128 * 15)) := by
  have hc : Fintype.card FixedCross = 128 := by decide +kernel
  have hm : Fintype.card InnerMask = 15 := by decide +kernel
  unfold AnnulusIndex
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_bool, hc, hm]

theorem annulus_counts :
    Fintype.card (AnnulusIndex {w // ValidWalk w}) = 238080 ∧
    Fintype.card (AnnulusIndex (Fin 7)) = 26880 := by
  rw [annulus_index_card, walk_count, annulus_index_card, Fintype.card_fin]
  decide

/-! ## Controls for orientation, switching and simplicity -/

instance (w : Walk) (q : Bool) (cross : Fin 8 → Bool) (l : ℕ) (x y : Rim) :
    Decidable (AnnulusWitness w q cross l x y) := by
  unfold AnnulusWitness
  infer_instance

/-- Reverse from old edge 4 with both rim parities odd. The new
prefixes are 0011 and 0000. The first transformed sign is negative,
so the new witness uses the common toggle. Starting with step 4
instead of step 3 breaks even the cross edge at new time 1. -/
theorem odd_reversal_control :
    let w := walkBits 0b10001110
    let bad := fun j => w (walkIndex 4 true j)
    let x := representative true (some false, some false)
    let t := reframe true 1 true x
    let z : Rim := ![(6,true), (4,false), (3,false), (2,true)]
    let y := reframe true 3 true (toggle true ∘ z)
    let old := walkBits 0b00011110
    let e := readCross w (shape 0) 4 true true true old
    let newSigns := fun j => e j ^^ e 0
    ValidWalk w ∧ pos w 4 = (1,3) ∧
    (∀ j, readWalk w 4 true j = shape 0 j) ∧ Aligns w (shape 0) 4 true ∧
    e 0 = true ∧ (∀ j, newSigns j = walkBits 0b00111111 j) ∧
    Normalized true t ∧ Selected true 14 (diagonals t) ∧
    AnnulusWitness (shape 0) true newSigns 13 t z ∧
    AnnulusWitness w true old 11 x y ∧
    ValidWalk bad ∧ ¬ Aligns w bad 4 true ∧
    state (t (pos bad 1).1) (z (pos bad 1).2) = some true ∧ newSigns 1 = false ∧
    ¬ AnnulusWitness bad true newSigns 13 t z := by
  decide +kernel

/-- With a forward start away from zero the inverse inner start matters.
Using the forward start twice would reject the indicated diagonal. -/
theorem forward_start_control :
    let w := walkBits 0b01110001
    let d : Diagonals := (some false, some true)
    ValidWalk w ∧ pos w 4 = (3,1) ∧ Aligns w (shape 0) 4 false ∧
    (∀ j, readCross w (shape 0) 4 false false true (fun _ => false) j =
      walkBits 0b11100111 j) ∧
    Selected true 7 (readPair true (backStart 1 false) false d) ∧
    ¬ Selected true 7 (readPair true 1 false d) := by
  decide +kernel

theorem repeated_pair_rejected :
    let w := walkBits 0b00001111
    advances w 8 = 4 ∧ pos w 0 = pos w 4 ∧ ¬ ValidWalk w := by decide +kernel

end AutoMath.SignedPaleyDisks
