import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.FinCases

/-!
# Ordered rim types for signed Paley plus

A label contains both the base image and the switch of a vertex. The first
positive edge can be moved to infinity and zero, both unswitched. Only the
eight grid symmetries fixing that pair are then needed. No symmetry moves
rim positions or interchanges the two diagonals.
-/

namespace AutoMath.SignedPaleyDisks

abbrev Label := Fin 10 × Bool
abbrev Rim := Fin 4 → Label
abbrev Diagonals := Option Bool × Option Bool

/-- Exactly the local `neg` from the frozen statement. True means negative. -/
def neg (a b : Fin 10) : Bool :=
  decide (a ≠ 9 ∧ b ≠ 9 ∧ a.val / 3 ≠ b.val / 3 ∧ a.val % 3 ≠ b.val % 3)

/-- Same base is forbidden even with opposite switch bits. -/
def state (x y : Label) : Option Bool :=
  if x.1 = y.1 then none else some (x.2 ^^ y.2 ^^ neg x.1 y.1)

theorem state_eq_some (x y : Label) (s : Bool) :
    state x y = some s ↔ x.1 ≠ y.1 ∧ s = (x.2 ^^ y.2 ^^ neg x.1 y.1) := by
  by_cases h : x.1 = y.1 <;> simp [state, h, eq_comm]

def toggle (b : Bool) (x : Label) : Label := (x.1, x.2 ^^ b)

def diagonals (t : Rim) : Diagonals := (state (t 0) (t 2), state (t 1) (t 3))

def Normalized (p : Bool) (t : Rim) : Prop :=
  state (t 0) (t 1) = some false ∧ state (t 1) (t 2) = some false ∧
  state (t 2) (t 3) = some false ∧ state (t 3) (t 0) = some p

instance (p : Bool) (t : Rim) : Decidable (Normalized p t) := by
  unfold Normalized
  infer_instance

/-- A permutation acting on the whole target, including forbidden pairs.
Commutation with toggles lets us undo rim normalization pointwise. -/
structure Aut where
  perm : Equiv.Perm Label
  preserves : ∀ x y, state (perm x) (perm y) = state x y
  commutes : ∀ b x, perm (toggle b x) = toggle b (perm x)

instance : CoeFun Aut (fun _ => Label → Label) := ⟨fun g => g.perm⟩

def Aut.trans (g h : Aut) : Aut where
  perm := g.perm.trans h.perm
  preserves x y := (h.preserves _ _).trans (g.preserves x y)
  commutes b x := (congrArg h.perm (g.commutes b x)).trans (h.commutes b _)

def Aut.symm (g : Aut) : Aut where
  perm := g.perm.symm
  preserves x y := by
    simpa only [Equiv.apply_symm_apply] using
      (g.preserves (g.perm.symm x) (g.perm.symm y)).symm
  commutes b x := by
    apply g.perm.injective
    rw [Equiv.apply_symm_apply, g.commutes, Equiv.apply_symm_apply]

theorem Aut.diagonals (g : Aut) (t : Rim) :
    diagonals (g ∘ t) = diagonals t :=
  Prod.ext (g.preserves _ _) (g.preserves _ _)

theorem Aut.normalized (g : Aut) {t : Rim} {p : Bool} (h : Normalized p t) :
    Normalized p (g ∘ t) := by
  simpa only [Normalized, Function.comp_apply, g.preserves] using h

/-! ## Five generators in the order of `research/search/signed-rings/closure.py` -/

/-- Global toggle, row translation, transpose, column reflection and
inversion. The last map switches the four cells of norm two. -/
def move (g : Fin 5) (x : Label) : Label :=
  let a := x.1
  match g with
  | 0 => toggle true x
  | 1 => (![3,4,5,6,7,8,0,1,2,9] a, x.2)
  | 2 => (![0,3,6,1,4,7,2,5,8,9] a, x.2)
  | 3 => (![0,2,1,3,5,4,6,8,7,9] a, x.2)
  | 4 => (![9,2,1,3,7,8,6,4,5,0] a, x.2 ^^ neg 0 a)

private def undo (g : Fin 5) (x : Label) : Label :=
  if g = 1 then move g (move g x) else move g x

private theorem inverses : ∀ g x,
    undo g (move g x) = x ∧ move g (undo g x) = x := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem move_state : ∀ g x y, state (move g x) (move g y) = state x y := by
  decide +kernel

private theorem move_toggle : ∀ g b x, move g (toggle b x) = toggle b (move g x) := by
  decide +kernel

def generator (g : Fin 5) : Aut where
  perm := ⟨move g, undo g, fun x => (inverses g x).1, fun x => (inverses g x).2⟩
  preserves := move_state g
  commutes := move_toggle g

/-- Negative control. Omitting the inversion switch at base 4 (on both
copies) keeps a permutation but changes the state of the pair 0,4. -/
def corrupt (x : Label) : Label := toggle (decide (x.1 = 4)) (move 4 x)

theorem corrupt_bijective : Function.Bijective corrupt := by
  have inj : ∀ x y, corrupt x = corrupt y → x = y := by decide +kernel
  have onto : ∀ y, ∃ x, corrupt x = y := by decide +kernel
  exact ⟨fun _ _ => inj _ _, onto⟩

theorem corrupt_rejected :
    ¬ (∀ x y, state (corrupt x) (corrupt y) = state x y) := by
  intro h
  have bad := h (0, false) (4, false)
  change some false = some true at bad
  contradiction

/-! ## Stabilize the first edge -/

private def word : List (Fin 5) → Aut
  | [] => ⟨Equiv.refl _, fun _ _ => rfl, fun _ _ => rfl⟩
  | g :: gs => (generator g).trans (word gs)

/-- Translation by minus the row and column, fixing infinity. -/
private def center (a : Fin 10) : List (Fin 5) :=
  List.replicate ((3 - a.val / 3) % 3) 1 ++ [2] ++
  List.replicate ((3 - a.val % 3) % 3) 1 ++ [2]

private def apex : Label := (9, false)
private def zero : Label := (0, false)

/-- Clear the first bit and move its base to infinity via zero. Then
translate the second base to zero. Positivity forces its switch bit. -/
private def anchor (a b : Label) : Aut :=
  let g := word ((if a.2 then [0] else []) ++ (if a.1 = 9 then [] else center a.1 ++ [4]))
  g.trans (word (center (g b).1))

private theorem anchor_spec : ∀ a b, state a b = some false →
    anchor a b a = apex ∧ anchor a b b = zero := by decide +kernel

private def Tail (p : Bool) (c d : Label) : Prop :=
  state zero c = some false ∧ state c d = some false ∧ state d apex = some p

private instance (p : Bool) (c d : Label) : Decidable (Tail p c d) := by
  unfold Tail
  infer_instance

private theorem anchored {p : Bool} {t : Rim} (h : Normalized p t) :
    Tail p (anchor (t 0) (t 1) (t 2)) (anchor (t 0) (t 1) (t 3)) := by
  obtain ⟨ha, hb⟩ := anchor_spec _ _ h.1
  have ht := ((anchor (t 0) (t 1)).normalized h).2
  simp only [Function.comp_apply, ha, hb] at ht
  exact ht

/-! ## One representative per ordered pair of diagonals -/

/-- At odd parity neither diagonal can have equal bases. -/
def Admissible (p : Bool) (q : Diagonals) : Prop :=
  p = false ∨ (q.1 ≠ none ∧ q.2 ≠ none)

instance (p : Bool) (q : Diagonals) : Decidable (Admissible p q) := by
  unfold Admissible
  infer_instance

/-- The first occurrences in the lexicographic enumeration of
`labelled.py` (code `2 * base + switch`). Only used for admissible inputs. -/
def representative (p : Bool) (q : Diagonals) : Rim :=
  let c : Label := match q.1 with
    | none => (0, false)
    | some false => (2, false)
    | some true => (3, true)
  let d : Label := match p, q.1, q.2 with
    | _, _, none => (1, false)
    | _, none, some false => (2, false)
    | _, none, some true => (3, false)
    | false, some false, some false => (9, false)
    | false, some true, some false => (2, false)
    | false, some _, some true => (4, true)
    | true, some false, some false => (3, true)
    | true, some false, some true => (5, false)
    | true, some true, some false => (6, true)
    | true, some true, some true => (8, false)
  ![(0, false), (1, false), c, d]

theorem representative_spec : ∀ p q, Admissible p q →
    Normalized p (representative p q) ∧ diagonals (representative p q) = q := by
  decide +kernel

/-- Transpose and column reflection generate the eight square symmetries.
Follow a symmetry by undoing the anchoring of the pilot's first edge. -/
private def recover (k : Fin 8) : Aut :=
  let grid := word (![[], [2], [3], [2,3], [3,2], [2,3,2], [3,2,3], [2,3,2,3]] k)
  grid.trans (anchor (0, false) (1, false)).symm

private theorem recover_head : ∀ k, recover k apex = (0, false) ∧
    recover k zero = (1, false) := by decide +kernel

/- Only 41 even and 32 odd tails survive the three edge tests. -/
set_option maxHeartbeats 2000000 in
private theorem recover_tail : ∀ p c d, Tail p c d →
    Admissible p (state apex c, state zero d) ∧
    ∃ k, recover k c = representative p (state apex c, state zero d) 2 ∧
         recover k d = representative p (state apex c, state zero d) 3 := by
  decide +kernel

theorem to_representative {p : Bool} {t : Rim} (h : Normalized p t) :
    Admissible p (diagonals t) ∧ ∃ g : Aut, g ∘ t = representative p (diagonals t) := by
  let g := anchor (t 0) (t 1)
  obtain ⟨ha, hb⟩ := anchor_spec _ _ h.1
  have hq : (state apex (g (t 2)), state zero (g (t 3))) = diagonals t := by
    rw [← ha, ← hb]
    exact g.diagonals t
  have ht := recover_tail p (g (t 2)) (g (t 3)) (anchored h)
  rw [hq] at ht
  obtain ⟨hadm, k, hc, hd⟩ := ht
  refine ⟨hadm, g.trans (recover k), ?_⟩
  funext i
  change recover k (anchor (t 0) (t 1) (t i)) = representative p (diagonals t) i
  fin_cases i
  · exact (congrArg (recover k).perm ha).trans (recover_head k).1
  · exact (congrArg (recover k).perm hb).trans (recover_head k).2
  · exact hc
  · exact hd

/-- Both implications hold for ordered tuples. In particular the
forbidden state is never identified with either sign. -/
theorem orbit_iff {p : Bool} {t u : Rim} (ht : Normalized p t) (hu : Normalized p u) :
    (∃ g : Aut, g ∘ t = u) ↔ diagonals t = diagonals u := by
  constructor
  · rintro ⟨g, rfl⟩
    exact (g.diagonals t).symm
  intro same
  obtain ⟨g, hg⟩ := (to_representative ht).2
  obtain ⟨f, hf⟩ := (to_representative hu).2
  rw [same, ← hf] at hg
  refine ⟨g.trans f.symm, ?_⟩
  funext i
  exact f.perm.symm_apply_eq.mpr (congrFun hg i)

/-! ## Exact counts without enumerating all functions on four corners -/

theorem realized_iff (p : Bool) (q : Diagonals) :
    (∃ t, Normalized p t ∧ diagonals t = q) ↔ Admissible p q := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact (to_representative ht).1
  · exact fun h => ⟨representative p q, representative_spec p q h⟩

theorem type_count : ∀ p, Fintype.card {q // Admissible p q} = if p then 4 else 9 := by
  decide +kernel

private abbrev PositiveEdge := {e : Label × Label // state e.1 e.2 = some false}
private abbrev Completions (p : Bool) := {z : Label × Label // Tail p z.1 z.2}

private def assemble {p : Bool} (e : PositiveEdge) (z : Completions p) :
    {t // Normalized p t} := by
  let g := anchor e.val.1 e.val.2
  obtain ⟨ha, hb⟩ := anchor_spec _ _ e.property
  have h₀ : g.symm apex = e.val.1 := g.perm.symm_apply_eq.mpr ha.symm
  have h₁ : g.symm zero = e.val.2 := g.perm.symm_apply_eq.mpr hb.symm
  refine ⟨![e.val.1, e.val.2, g.symm z.val.1, g.symm z.val.2], e.property, ?_,
    (g.symm.preserves _ _).trans z.property.2.1, ?_⟩
  · change state e.val.2 (g.symm z.val.1) = some false
    simpa only [h₁] using (g.symm.preserves zero z.val.1).trans z.property.1
  · change state (g.symm z.val.2) e.val.1 = some p
    simpa only [h₀] using (g.symm.preserves z.val.2 apex).trans z.property.2.2

/-- Keep the initial edge and record the other labels in its fixed frame.
Inverting that *same* frame recovers the tuple, with multiplicity one. -/
private def decompose (p : Bool) :
    {t // Normalized p t} ≃ PositiveEdge × Completions p where
  toFun t :=
    let g := anchor (t.val 0) (t.val 1)
    (⟨(t.val 0, t.val 1), t.property.1⟩,
     ⟨(g (t.val 2), g (t.val 3)), anchored t.property⟩)
  invFun w := assemble w.1 w.2
  left_inv t := by
    apply Subtype.ext
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact (anchor (t.val 0) (t.val 1)).perm.symm_apply_apply (t.val 2)
    · exact (anchor (t.val 0) (t.val 1)).perm.symm_apply_apply (t.val 3)
  right_inv w := by
    let g := anchor w.1.val.1 w.1.val.2
    exact Prod.ext (Subtype.ext rfl) (Subtype.ext (Prod.ext
      (g.perm.apply_symm_apply w.2.val.1) (g.perm.apply_symm_apply w.2.val.2)))

private theorem edge_count : Fintype.card PositiveEdge = 180 := by decide +kernel

private theorem tail_count : ∀ p, Fintype.card (Completions p) = if p then 32 else 41 := by
  decide +kernel

theorem tuple_count (p : Bool) :
    Fintype.card {t // Normalized p t} = if p then 5760 else 7380 := by
  rw [Fintype.card_congr (decompose p), Fintype.card_prod, edge_count, tail_count]
  cases p <;> rfl

/-! ## Normalize signs along the first three edges -/

abbrev Signs := Fin 4 → Bool

def Realizes (s : Signs) (t : Rim) : Prop :=
  ∀ i, state (t i) (t (i + 1)) = some (s i)

def parity (s : Signs) : Bool := s 0 ^^ s 1 ^^ s 2 ^^ s 3

def normalSigns (p : Bool) : Signs := ![false, false, false, p]

theorem normalized_iff (p : Bool) (t : Rim) :
    Normalized p t ↔ Realizes (normalSigns p) t := by
  constructor
  · intro h i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2
  · exact fun h => ⟨h 0, h 1, h 2, h 3⟩

/-- Prefix xors, with no change to the first corner. -/
def pathSwitch (s : Signs) : Signs := ![false, s 0, s 0 ^^ s 1, s 0 ^^ s 1 ^^ s 2]

theorem pathSwitch_spec : ∀ (s : Signs) i,
    (s i ^^ pathSwitch s i ^^ pathSwitch s (i + 1)) = normalSigns (parity s) i := by
  decide +kernel

def normalize (s : Signs) (t : Rim) : Rim := fun i => toggle (pathSwitch s i) (t i)

theorem toggle_twice (b : Bool) (x : Label) : toggle b (toggle b x) = x := by
  simp [toggle]

theorem normalize_twice (s : Signs) (t : Rim) : normalize s (normalize s t) = t := by
  funext i
  exact toggle_twice _ _

theorem state_toggle_iff (a b : Bool) (x y : Label) (s : Bool) :
    state (toggle a x) (toggle b y) = some (s ^^ a ^^ b) ↔ state x y = some s := by
  simp only [state_eq_some, toggle]
  have h : ∀ a b c d e f : Bool,
      (a ^^ b ^^ c) = ((d ^^ b) ^^ (e ^^ c) ^^ f) ↔ a = (d ^^ e ^^ f) := by decide
  exact and_congr_right fun _ => h _ _ _ _ _ _

theorem normalize_iff (s : Signs) (t : Rim) :
    Normalized (parity s) (normalize s t) ↔ Realizes s t := by
  rw [normalized_iff]
  apply forall_congr'
  intro i
  rw [← pathSwitch_spec]
  exact state_toggle_iff _ _ _ _ _

theorem Aut.normalize (g : Aut) (s : Signs) (t : Rim) :
    normalize s (g ∘ t) = g ∘ normalize s t :=
  funext fun i => (g.commutes (pathSwitch s i) (t i)).symm

/-- For the same original four signs the transporting permutation works
without changing a single graph edge sign, even off the rim. -/
theorem signed_orbit_iff {s : Signs} {t u : Rim} (ht : Realizes s t) (hu : Realizes s u) :
    (∃ g : Aut, g ∘ t = u) ↔ diagonals (normalize s t) = diagonals (normalize s u) := by
  rw [← orbit_iff ((normalize_iff _ _).mpr ht) ((normalize_iff _ _).mpr hu)]
  apply exists_congr
  intro g
  rw [← g.normalize]
  exact (show Function.Involutive (normalize s) from normalize_twice s).injective.eq_iff.symm

/-! ## Signed extensions on arbitrary unordered edge sets -/

variable {V : Type*} {E : Set (Sym2 V)} {σ : Sym2 V → Bool} {r : Fin 4 → V}
  {p : Bool} {t u : Rim}

/-- The prescribed rim includes switches. The graph may have any
additional vertices and edges, including edges meeting the rim. -/
def IsExtension (E : Set (Sym2 V)) (σ : Sym2 V → Bool) (r : Fin 4 → V) (t : Rim)
    (c : V → Label) : Prop :=
  c ∘ r = t ∧ ∀ x y, s(x, y) ∈ E → state (c x) (c y) = some (σ s(x, y))

def Extends (E : Set (Sym2 V)) (σ : Sym2 V → Bool) (r : Fin 4 → V) (t : Rim) : Prop :=
  ∃ c, IsExtension E σ r t c

/-- Unpack precisely the two functions and edge test of the frozen
conclusion, with their values additionally prescribed on the rim. -/
theorem extends_iff :
    Extends E σ r t ↔
      ∃ (sw : V → Bool) (f : V → Fin 10), (∀ i, (f (r i), sw (r i)) = t i) ∧
        ∀ x y, s(x, y) ∈ E →
          f x ≠ f y ∧ σ s(x, y) = (sw x ^^ sw y ^^ neg (f x) (f y)) := by
  constructor
  · rintro ⟨c, hc, he⟩
    exact ⟨fun x => (c x).2, fun x => (c x).1, congrFun hc,
      fun x y h => (state_eq_some _ _ _).mp (he x y h)⟩
  · rintro ⟨sw, f, hr, he⟩
    exact ⟨fun x => (f x, sw x), funext hr,
      fun x y h => (state_eq_some _ _ _).mpr (he x y h)⟩

theorem Aut.map_extension (g : Aut) (h : g ∘ t = u) {c : V → Label}
    (hc : IsExtension E σ r t c) : IsExtension E σ r u (g ∘ c) := by
  refine ⟨?_, fun x y hxy => (g.preserves _ _).trans (hc.2 x y hxy)⟩
  rw [Function.comp_assoc, hc.1, h]

theorem Aut.symm_maps (g : Aut) (h : g ∘ t = u) : g.symm ∘ u = t := by
  rw [← h]
  exact funext fun i => g.perm.symm_apply_apply (t i)

theorem Aut.extends_iff (g : Aut) (h : g ∘ t = u) :
    Extends E σ r t ↔ Extends E σ r u := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨_, g.map_extension h hc⟩
  · rintro ⟨c, hc⟩
    exact ⟨_, g.symm.map_extension (g.symm_maps h) hc⟩

/-- The same target permutation works for every graph, signing and
extension of the representative, chosen after the permutation. -/
theorem representative_action (ht : Normalized p t) :
    ∃ g : Aut, g ∘ representative p (diagonals t) = t ∧
      ∀ {W : Type*} {F : Set (Sym2 W)} {τ : Sym2 W → Bool} {a : Fin 4 → W} {c : W → Label},
        IsExtension F τ a (representative p (diagonals t)) c → IsExtension F τ a t (g ∘ c) := by
  obtain ⟨g, hg⟩ := (to_representative ht).2
  have h := g.symm_maps hg
  exact ⟨g.symm, h, fun {_ _ _ _ _} hc => g.symm.map_extension h hc⟩

/-- Checking a representative is necessary and sufficient. There is no
promise that any particular representative extends. -/
theorem representative_transport (ht : Normalized p t) :
    Extends E σ r (representative p (diagonals t)) ↔ Extends E σ r t := by
  obtain ⟨g, hg⟩ := (to_representative ht).2
  exact (g.extends_iff hg).symm

theorem signed_transport {s : Signs} (ht : Realizes s t) (hu : Realizes s u)
    (h : diagonals (normalize s t) = diagonals (normalize s u)) :
    Extends E σ r t ↔ Extends E σ r u := by
  obtain ⟨g, hg⟩ := (signed_orbit_iff ht hu).mpr h
  exact g.extends_iff hg

/-! ## Switch the input signing and undo it on the entire extension -/

def rimSigns (σ : Sym2 V → Bool) (r : Fin 4 → V) : Signs :=
  fun i => σ s(r i, r (i + 1))

def switchSigning (σ : Sym2 V → Bool) (b : V → Bool) : Sym2 V → Bool :=
  Sym2.lift ⟨fun x y => σ s(x, y) ^^ b x ^^ b y, fun x y => by
    dsimp only
    rw [Sym2.eq_swap, Bool.xor_right_comm]⟩

theorem switchSigning_mk (σ : Sym2 V → Bool) (b : V → Bool) (x y : V) :
    switchSigning σ b s(x, y) = (σ s(x, y) ^^ b x ^^ b y) := rfl

theorem switch_extends_iff (b : V → Bool) :
    Extends E (switchSigning σ b) r (fun i => toggle (b (r i)) (t i)) ↔
    Extends E σ r t := by
  constructor
  · rintro ⟨c, hc, he⟩
    refine ⟨fun x => toggle (b x) (c x), ?_, ?_⟩
    · funext i
      exact (congrArg (toggle (b (r i))) (congrFun hc i)).trans (toggle_twice _ _)
    · intro x y h
      apply (state_toggle_iff (b x) (b y) _ _ _).mp
      rw [toggle_twice, toggle_twice]
      exact he x y h
  · rintro ⟨c, hc, he⟩
    exact ⟨fun x => toggle (b x) (c x),
      funext fun i => congrArg (toggle (b (r i))) (congrFun hc i),
      fun x y h => (state_toggle_iff (b x) (b y) _ _ _).mpr (he x y h)⟩

/-- Switch only the rim vertices. In particular an edge from a switched
corner to an interior vertex also changes sign. -/
noncomputable def normalizedSigning (σ : Sym2 V → Bool) (r : Fin 4 → V) : Sym2 V → Bool :=
  switchSigning σ (Function.extend r (pathSwitch (rimSigns σ r)) (fun _ => false))

theorem normalizedSigning_spec (hr : Function.Injective r) :
    rimSigns (normalizedSigning σ r) r = normalSigns (parity (rimSigns σ r)) := by
  funext i
  unfold normalizedSigning rimSigns
  rw [switchSigning_mk, hr.extend_apply, hr.extend_apply]
  exact pathSwitch_spec (rimSigns σ r) i

theorem normalize_extends_iff (hr : Function.Injective r) :
    Extends E (normalizedSigning σ r) r (normalize (rimSigns σ r) t) ↔ Extends E σ r t := by
  let b := Function.extend r (pathSwitch (rimSigns σ r)) (fun _ => false)
  have ht : normalize (rimSigns σ r) t = fun i => toggle (b (r i)) (t i) := by
    funext i
    unfold b
    rw [hr.extend_apply]
    rfl
  rw [ht]
  exact switch_extends_iff b

/-- One prescribed representative under the normalized signing suffices
for the original extension problem. The implication works in both
directions and returns both components of every original label. -/
theorem normalized_representative_transport (hr : Function.Injective r)
    (ht : Realizes (rimSigns σ r) t) :
    Extends E (normalizedSigning σ r) r
      (representative (parity (rimSigns σ r)) (diagonals (normalize (rimSigns σ r) t))) ↔
    Extends E σ r t :=
  (representative_transport ((normalize_iff _ _).mpr ht)).trans (normalize_extends_iff hr)

end AutoMath.SignedPaleyDisks
