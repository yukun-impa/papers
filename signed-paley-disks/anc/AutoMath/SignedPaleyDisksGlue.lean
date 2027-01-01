import AutoMath.SignedPaleyDisksTransport

/-!
# Gluing along the ordered quadrilateral

Each disk promises extensions at representatives under its own normalized
signing. Reindex the diagonal states before intersecting the masks, then
undo both normalizations to prescribe one doubled label per shared vertex.
The recursive steps giving the promises are separate obligations.
-/

namespace AutoMath.SignedPaleyDisks

theorem state_eq_none (x y : Label) : state x y = none ↔ x.1 = y.1 := by
  by_cases h : x.1 = y.1 <;> simp [state, h]

theorem state_comm : ∀ x y, state x y = state y x := by decide +kernel

/-- Reindex from the second disk to the first, as in the frozen order. -/
def rimIndex (k : Fin 4) (rev : Bool) (i : Fin 4) : Fin 4 := if rev then k - i else k + i

private def inverseIndex (k : Fin 4) (rev : Bool) := rimIndex (if rev then k else -k) rev

private theorem inverse_index : ∀ k rev i,
    inverseIndex k rev (rimIndex k rev i) = i ∧ rimIndex k rev (inverseIndex k rev i) = i := by
  decide +kernel

def rimPerm (k : Fin 4) (rev : Bool) : Equiv.Perm (Fin 4) :=
  ⟨rimIndex k rev, inverseIndex k rev,
   fun i => (inverse_index k rev i).1, fun i => (inverse_index k rev i).2⟩

/-- In reverse order the next vertex starts the edge in the old order. -/
def readSigns (s : Signs) (k : Fin 4) (rev : Bool) : Signs :=
  fun i => s (if rev then rimIndex k rev (i + 1) else rimIndex k rev i)

private theorem index_step : ∀ k i,
    rimIndex k false (i + 1) = rimIndex k false i + 1 ∧
    rimIndex k true (i + 1) + 1 = rimIndex k true i := by decide +kernel

theorem parity_readSigns : ∀ s k rev, parity (readSigns s k rev) = parity s := by
  decide +kernel

variable {V : Type*} {σ : Sym2 V → Bool} {r : Fin 4 → V} {s : Signs} {t : Rim}

theorem rimSigns_order (σ : Sym2 V → Bool) (r : Fin 4 → V) (k : Fin 4) (rev : Bool) :
    rimSigns σ (r ∘ rimIndex k rev) = readSigns (rimSigns σ r) k rev := by
  funext i
  cases rev <;> simp only [rimSigns, Function.comp_apply, readSigns, Bool.false_eq_true,
    ite_false, ite_true]
  · rw [(index_step k i).1]
  · rw [(index_step k i).2, Sym2.eq_swap]

theorem Realizes.order (h : Realizes s t) (k : Fin 4) (rev : Bool) :
    Realizes (readSigns s k rev) (t ∘ rimIndex k rev) := by
  intro i
  cases rev <;> simp only [Function.comp_apply, readSigns, Bool.false_eq_true, ite_false, ite_true]
  · rw [(index_step k i).1]
    exact h _
  · rw [state_comm, ← (index_step k i).2]
    exact h _

/-! ## Two normalizations on the same labels -/

/-- The change of prefix at the new start is constant across the whole
rim. The remaining difference uses only the old parity and the order. -/
theorem prefix_change : ∀ (s : Signs) k rev i,
    (pathSwitch s (rimIndex k rev i) ^^ pathSwitch (readSigns s k rev) i) =
    (pathSwitch s k ^^ pathSwitch (readSigns (normalSigns (parity s)) k rev) i) := by
  decide +kernel

private theorem normalize_order (s : Signs) (t : Rim) (k : Fin 4) (rev : Bool) (i : Fin 4) :
    normalize (readSigns s k rev) (t ∘ rimIndex k rev) i =
      toggle (pathSwitch s k ^^ pathSwitch (readSigns (normalSigns (parity s)) k rev) i)
        (normalize s t (rimIndex k rev i)) := by
  rw [← prefix_change]
  simp [normalize, toggle, ← Bool.xor_assoc]

/-- A common toggle cancels. Equal bases stay forbidden under every toggle. -/
private theorem state_change (x y : Label) (c a b : Bool) :
    state (toggle (c ^^ a) x) (toggle (c ^^ b) y) =
      (state x y).map (fun d => d ^^ a ^^ b) := by
  cases h : state x y with
  | none => exact (state_eq_none _ _).mpr ((state_eq_none x y).mp h)
  | some d =>
    have cancel : ∀ u v w z : Bool, (u ^^ (v ^^ w) ^^ (v ^^ z)) = (u ^^ w ^^ z) := by
      decide +kernel
    change _ = some (d ^^ a ^^ b)
    rw [← cancel d c a b]
    exact (state_toggle_iff _ _ _ _ _).mpr h

private def opposite (q : Diagonals) (i : Fin 4) : Option Bool :=
  if i = 0 ∨ i = 2 then q.1 else q.2

private theorem opposite_spec (t : Rim) (i : Fin 4) :
    state (t i) (t (i + 2)) = opposite (diagonals t) i := by
  fin_cases i
  · rfl
  · rfl
  · exact state_comm (t 2) (t 0)
  · exact state_comm (t 3) (t 1)

private theorem index_opposite : ∀ k rev i,
    rimIndex k rev (i + 2) = rimIndex k rev i + 2 := by decide +kernel

/-- Read the old diagonal and switch its two endpoints using the
prefixes of the reordered normal signs. -/
private def readDiagonal (p : Bool) (k : Fin 4) (rev : Bool) (q : Diagonals) (i : Fin 4) :
    Option Bool :=
  let b := pathSwitch (readSigns (normalSigns p) k rev)
  (opposite q (rimIndex k rev i)).map (fun d => d ^^ b i ^^ b (i + 2))

def readPair (p : Bool) (k : Fin 4) (rev : Bool) (q : Diagonals) : Diagonals :=
  (readDiagonal p k rev q 0, readDiagonal p k rev q 1)

private theorem readDiagonal_spec (s : Signs) (t : Rim) (k : Fin 4) (rev : Bool) (i : Fin 4) :
    let u := normalize (readSigns s k rev) (t ∘ rimIndex k rev)
    state (u i) (u (i + 2)) =
      readDiagonal (parity s) k rev (diagonals (normalize s t)) i := by
  dsimp only
  rw [normalize_order, normalize_order, state_change, index_opposite, opposite_spec]
  rfl

theorem diagonals_order (s : Signs) (t : Rim) (k : Fin 4) (rev : Bool) :
    diagonals (normalize (readSigns s k rev) (t ∘ rimIndex k rev)) =
      readPair (parity s) k rev (diagonals (normalize s t)) :=
  Prod.ext (readDiagonal_spec s t k rev 0) (readDiagonal_spec s t k rev 1)

private theorem pair_inverse : ∀ p k rev q,
    readPair p (if rev then k else -k) rev (readPair p k rev q) = q ∧
    readPair p k rev (readPair p (if rev then k else -k) rev q) = q := by decide +kernel

def pairPerm (p : Bool) (k : Fin 4) (rev : Bool) : Equiv.Perm Diagonals :=
  ⟨readPair p k rev, readPair p (if rev then k else -k) rev,
   fun q => (pair_inverse p k rev q).1, fun q => (pair_inverse p k rev q).2⟩

theorem admissible_order : ∀ p k rev q,
    Admissible p (readPair p k rev q) ↔ Admissible p q := by decide +kernel

/-! ## Masks in the scout's first-occurrence order -/

/-- Bit zero is the first type seen by labelled.py. Its code 2 is
`none` by `state_eq_none`, and 0,1 are `some false`, `some true`. -/
def typeOrder (p : Bool) : List Diagonals :=
  if p then
    [(some false, some false), (some false, some true),
     (some true, some false), (some true, some true)]
  else
    [(none, none), (none, some false), (none, some true),
     (some false, none), (some false, some true), (some false, some false),
     (some true, none), (some true, some false), (some true, some true)]

theorem typeOrder_spec : ∀ p, (typeOrder p).Nodup ∧
    ∀ q, q ∈ typeOrder p ↔ Admissible p q := by decide +kernel

/-- Each row gives the new bit index for each old type. In the odd
case even a reversal fixing corner zero changes the first diagonal. -/
theorem scout_rows : ∀ p k rev,
    (typeOrder p).map (fun q => (typeOrder p).idxOf (readPair p k rev q)) =
    if p then
      if rev then ![[2,3,0,1], [3,1,2,0], [1,0,3,2], [0,2,1,3]] k
      else ![[0,1,2,3], [1,3,0,2], [3,2,1,0], [2,0,3,1]] k
    else if k = 0 ∨ k = 2 then [0,1,2,3,4,5,6,7,8]
    else [0,3,6,1,7,5,2,4,8] := by decide +kernel

def masks (p : Bool) : List ℕ :=
  if p then [7,11,13,14] else [111,150,216,335,432,121,167,186,279,457,468]

/-- Only admissible representatives can be requested. -/
def Selected (p : Bool) (m : ℕ) (q : Diagonals) : Prop :=
  Admissible p q ∧ m.testBit ((typeOrder p).idxOf q) = true

instance (p : Bool) (m : ℕ) (q : Diagonals) : Decidable (Selected p m q) := by
  unfold Selected
  infer_instance

set_option maxHeartbeats 2000000 in
theorem pullback_closed : ∀ p k rev, ∀ m ∈ masks p, ∃ a ∈ masks p, ∀ q,
    Selected p a q ↔ Selected p m (readPair p k rev q) := by decide +kernel

theorem masks_intersect : ∀ p, ∀ a ∈ masks p, ∀ b ∈ masks p,
    ∃ q, Selected p a q ∧ Selected p b q := by decide +kernel

/-- A tight identity case. Both diagonals must be positive. -/
theorem tight_overlap : ∀ q,
    Selected false 111 q ∧ Selected false 432 (readPair false 0 false q) ↔
      q = (some false, some false) := by decide +kernel

/-- At odd parity all 128 ordered comparisons leave at least two types. -/
theorem odd_overlap : ∀ k rev, ∀ a ∈ masks true, ∀ b ∈ masks true,
    2 ≤ ((typeOrder true).filter fun q =>
      decide (Selected true a q ∧ Selected true b (readPair true k rev q))).length := by
  decide +kernel

/-- Pull back the second mask before choosing a type in the first order. -/
theorem compatible_type {p : Bool} (k : Fin 4) (rev : Bool) {a b : ℕ}
    (ha : a ∈ masks p) (hb : b ∈ masks p) :
    ∃ q, Selected p a q ∧ Selected p b (readPair p k rev q) := by
  obtain ⟨m, hm, pull⟩ := pullback_closed p k rev b hb
  obtain ⟨q, hq, h⟩ := masks_intersect p a ha m hm
  exact ⟨q, hq, (pull q).mp h⟩

/-! ## Recover the same doubled labels in the original signing -/

variable {L R : Set (Sym2 V)} {A B : Set V}

/-- Different representatives can have different interior extensions. -/
def SupportsMask (E : Set (Sym2 V)) (σ : Sym2 V → Bool) (r : Fin 4 → V) (m : ℕ) : Prop :=
  ∀ q, Selected (parity (rimSigns σ r)) m q →
    Extends E (normalizedSigning σ r) r (representative (parity (rimSigns σ r)) q)

def DiskGuarantee (E : Set (Sym2 V)) (σ : Sym2 V → Bool) (r : Fin 4 → V) : Prop :=
  ∃ m ∈ masks (parity (rimSigns σ r)), SupportsMask E σ r m

/-- Recover a prescribed tuple, including all four original switch bits. -/
theorem SupportsMask.extend {m : ℕ} (h : SupportsMask L σ r m)
    (hr : Function.Injective r) (ht : Realizes (rimSigns σ r) t)
    (hq : Selected (parity (rimSigns σ r)) m (diagonals (normalize (rimSigns σ r) t))) :
    Extends L σ r t :=
  (normalized_representative_transport hr ht).mp (h _ hq)

/-- Both conclusions prescribe exactly t, in the first rim's order,
under σ. The two normalized graph signings need never agree. -/
theorem common_rim (k : Fin 4) (rev : Bool) (hr : Function.Injective r)
    (left : DiskGuarantee L σ r) (right : DiskGuarantee R σ (r ∘ rimIndex k rev)) :
    ∃ t, Realizes (rimSigns σ r) t ∧ Extends L σ r t ∧ Extends R σ r t := by
  obtain ⟨a, ha, hL⟩ := left
  obtain ⟨b, hb, hR⟩ := right
  rw [rimSigns_order, parity_readSigns] at hb
  obtain ⟨q, hqa, hqb⟩ := compatible_type k rev ha hb
  obtain ⟨hn, hd⟩ := representative_spec _ _ hqa.1
  let t := normalize (rimSigns σ r) (representative (parity (rimSigns σ r)) q)
  have undo : normalize (rimSigns σ r) t = representative (parity (rimSigns σ r)) q :=
    normalize_twice _ _
  have ht : Realizes (rimSigns σ r) t := (normalize_iff _ _).mp (undo.symm ▸ hn)
  refine ⟨t, ht, hL.extend hr ht ?_, ?_⟩
  · rw [undo, hd]
    exact hqa
  have hr' : Function.Injective (r ∘ rimIndex k rev) := hr.comp (rimPerm k rev).injective
  have ht' : Realizes (rimSigns σ (r ∘ rimIndex k rev)) (t ∘ rimIndex k rev) := by
    rw [rimSigns_order]
    exact ht.order k rev
  have sel : Selected (parity (rimSigns σ (r ∘ rimIndex k rev))) b
      (diagonals (normalize (rimSigns σ (r ∘ rimIndex k rev)) (t ∘ rimIndex k rev))) := by
    rw [rimSigns_order, parity_readSigns, diagonals_order, undo, hd]
    exact hqb
  obtain ⟨c, hc, he⟩ := hR.extend hr' ht' sel
  refine ⟨c, ?_, he⟩
  funext i
  obtain ⟨j, rfl⟩ := (rimPerm k rev).surjective i
  exact congrFun hc j

/-- Choose the left extension on A. On B it agrees everywhere with
the right extension because all common vertices are rim vertices. -/
theorem paste_extensions (hAB : A ∩ B = Set.range r)
    (hL : ∀ u v, s(u, v) ∈ L → u ∈ A ∧ v ∈ A)
    (hR : ∀ u v, s(u, v) ∈ R → u ∈ B ∧ v ∈ B)
    (left : Extends L σ r t) (right : Extends R σ r t) : Extends (L ∪ R) σ r t := by
  classical
  obtain ⟨c, hc, ec⟩ := left
  obtain ⟨d, hd, ed⟩ := right
  let f := fun x => if x ∈ A then c x else d x
  have onA (x) (hx : x ∈ A) : f x = c x := ite_eq_left hx
  have onB (x) (hx : x ∈ B) : f x = d x := by
    by_cases ha : x ∈ A
    · rw [onA x ha]
      obtain ⟨i, rfl⟩ : x ∈ Set.range r := hAB ▸ (show x ∈ A ∩ B from ⟨ha, hx⟩)
      exact (congrFun hc i).trans (congrFun hd i).symm
    · exact ite_eq_right ha
  refine ⟨f, ?_, ?_⟩
  · funext i
    have hi : r i ∈ A ∩ B := by rw [hAB]; exact ⟨i, rfl⟩
    exact (onA (r i) hi.1).trans (congrFun hc i)
  · rintro u v (h | h)
    · obtain ⟨hu, hv⟩ := hL u v h
      rw [onA u hu, onA v hv]
      exact ec u v h
    · obtain ⟨hu, hv⟩ := hR u v h
      rw [onB u hu, onB v hv]
      exact ed u v h

/-- Conditional final step of SignedPaleyDisks. The edge conclusion
does not require A ∪ B = univ, since labels outside both sets are free. -/
theorem glue {n : ℕ} {r : Fin 4 → Fin n} (k : Fin 4) (rev : Bool)
    {A B : Set (Fin n)} {L R : Set (Sym2 (Fin n))} (σ : Sym2 (Fin n) → Bool)
    (hr : Function.Injective r) (hAB : A ∩ B = Set.range r)
    (hL : ∀ u v, s(u, v) ∈ L → u ∈ A ∧ v ∈ A)
    (hR : ∀ u v, s(u, v) ∈ R → u ∈ B ∧ v ∈ B)
    (left : DiskGuarantee L σ r) (right : DiskGuarantee R σ (r ∘ rimIndex k rev)) :
    ∃ (sw : Fin n → Bool) (f : Fin n → Fin 10), ∀ u v : Fin n,
      s(u, v) ∈ L ∪ R → f u ≠ f v ∧ σ s(u, v) = (sw u ^^ sw v ^^ neg (f u) (f v)) := by
  obtain ⟨t, _, hl, hr'⟩ := common_rim k rev hr left right
  obtain ⟨sw, f, _, he⟩ := extends_iff.mp (paste_extensions hAB hL hR hl hr')
  exact ⟨sw, f, he⟩

end AutoMath.SignedPaleyDisks
