import AutoMath.SignedPaleyDisksSplit
import AutoMath.Statements.SignedPaleyDisks

/-!
# The signed Paley disk invariant

At a split the overlap is a path. The middle vertex occupies position
3 on the left and 1 on the right. A single request to `split_extensions`
fixes its doubled label in both child functions. We also handle hubs
and reduce the frozen statement to the finite proposition `AnnulusStep`.
-/

namespace AutoMath.SignedPaleyDisks

variable {V : Type*} {r t : Fin 4 → V} {A B : Set V} {L R : Set (Sym2 V)}
  {σ : Sym2 V → Bool} {z : V} {u : Rim} {x : Label}

def boundary (r : Fin 4 → V) : Set (Sym2 V) :=
  Set.range (fun i : Fin 4 => s(r i, r (i + 1)))

structure DiskInvariant (r : Fin 4 → V) (A : Set V) (L : Set (Sym2 V)) : Prop where
  inj : Function.Injective r
  rim : boundary r ⊆ L
  ends : ∀ a b, s(a, b) ∈ L → a ∈ A ∧ b ∈ A
  guarantee : ∀ σ, DiskGuarantee L σ r

theorem DiskInvariant.corner (h : DiskInvariant r A L) (i : Fin 4) : r i ∈ A :=
  (h.ends _ _ (h.rim ⟨i, rfl⟩)).1

/-- Every original edge occurs in the new order, possibly reversed. -/
theorem boundary_order_subset (r : Fin 4 → V) (k : Fin 4) (rev : Bool) :
    boundary r ⊆ boundary (r ∘ rimIndex k rev) := by
  have cover : ∀ k rev (i : Fin 4), ∃ j,
      (rimIndex k rev j = i ∧ rimIndex k rev (j + 1) = i + 1) ∨
      (rimIndex k rev j = i + 1 ∧ rimIndex k rev (j + 1) = i) := by decide +kernel
  rintro _ ⟨i, rfl⟩
  obtain ⟨j, h⟩ := cover k rev i
  refine ⟨j, ?_⟩
  rcases h with h | h <;> simp only [Function.comp_apply, h.1, h.2]
  exact Sym2.eq_swap

theorem boundary_split (t : Fin 4 → V) (z : V) :
    boundary t ⊆ boundary (splitLeft t z) ∪ boundary (splitRight t z) := by
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact Or.inl ⟨0, rfl⟩
  · exact Or.inl ⟨1, rfl⟩
  · exact Or.inr ⟨2, rfl⟩
  · exact Or.inr ⟨3, rfl⟩

/-- Paste under a single signing along exactly the three common vertices.
No equality of functions is assumed, even at z. -/
theorem paste_split (hAB : A ∩ B = {t 0, z, t 2})
    (hl : DiskInvariant (splitLeft t z) A L) (hr : DiskInvariant (splitRight t z) B R)
    (left : Extends L σ (splitLeft t z) (splitLeft u x))
    (right : Extends R σ (splitRight t z) (splitRight u x)) :
    Extends (L ∪ R) σ t u := by
  classical
  obtain ⟨c, hc, ec⟩ := left
  obtain ⟨d, hd, ed⟩ := right
  let f := fun v => if v ∈ A then c v else d v
  have onA (v) (hv : v ∈ A) : f v = c v := ite_eq_left hv
  have onB (v) (hv : v ∈ B) : f v = d v := by
    by_cases ha : v ∈ A
    · rw [onA v ha]
      have mem : v ∈ A ∩ B := ⟨ha, hv⟩
      rw [hAB, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at mem
      rcases mem with rfl | rfl | rfl
      · exact (congrFun hc 0).trans (congrFun hd 0).symm
      · exact (congrFun hc 3).trans (congrFun hd 1).symm
      · exact (congrFun hc 2).trans (congrFun hd 2).symm
    · exact ite_eq_right ha
  refine ⟨f, ?_, ?_⟩
  · funext i
    fin_cases i
    · exact (onA _ (hl.corner 0)).trans (congrFun hc 0)
    · exact (onA _ (hl.corner 1)).trans (congrFun hc 1)
    · exact (onA _ (hl.corner 2)).trans (congrFun hc 2)
    · exact (onB _ (hr.corner 3)).trans (congrFun hd 3)
  · rintro a b (h | h)
    · obtain ⟨ha, hb⟩ := hl.ends a b h
      rw [onA a ha, onA b hb]
      exact ec a b h
    · obtain ⟨ha, hb⟩ := hr.ends a b h
      rw [onB a ha, onB b hb]
      exact ed a b h

theorem Extends.undo_order (k : Fin 4) (rev : Bool)
    (h : Extends L σ (r ∘ rimIndex k rev) (u ∘ rimIndex k rev)) :
    Extends L σ r u := by
  obtain ⟨c, hc, ec⟩ := h
  refine ⟨c, ?_, ec⟩
  funext i
  obtain ⟨j, rfl⟩ := (rimPerm k rev).surjective i
  exact congrFun hc j

theorem normalized_parity (σ : Sym2 V → Bool) (hi : Function.Injective r) :
    parity (rimSigns (normalizedSigning σ r) r) = parity (rimSigns σ r) := by
  rw [normalizedSigning_spec hi]
  exact (show ∀ p, parity (normalSigns p) = p by decide +kernel) _

/-- Split clause, with the parent injectivity required at every successor
height. The child invariants supply both child injections and all corners.
The fresh-vertex condition is already implicit in those injections. -/
theorem DiskInvariant.split (hi : Function.Injective r) (k : Fin 4) (rev : Bool) (z : V)
    (hl : DiskInvariant (splitLeft (r ∘ rimIndex k rev) z) A L)
    (hr : DiskInvariant (splitRight (r ∘ rimIndex k rev) z) B R)
    (hAB : A ∩ B = {(r ∘ rimIndex k rev) 0, z, (r ∘ rimIndex k rev) 2}) :
    DiskInvariant r (A ∪ B) (L ∪ R) := by
  refine ⟨hi, ?_, ?_, ?_⟩
  · exact (boundary_order_subset r k rev).trans
      ((boundary_split _ z).trans (Set.union_subset_union hl.rim hr.rim))
  · rintro a b (h | h)
    · exact ⟨Or.inl (hl.ends a b h).1, Or.inl (hl.ends a b h).2⟩
    · exact ⟨Or.inr (hr.ends a b h).1, Or.inr (hr.ends a b h).2⟩
  · intro σ
    let τ := normalizedSigning σ r
    obtain ⟨m, hm, step⟩ := split_extensions k rev z hl.inj hr.inj
      (hl.guarantee τ) (hr.guarantee τ)
    rw [normalized_parity σ hi] at hm
    refine ⟨m, hm, ?_⟩
    intro q hq
    obtain ⟨x, _, _, left, right⟩ := step _ (representative_meets hi hq)
    exact Extends.undo_order k rev (paste_split hAB hl hr left right)

/-- In the original signing one mask works simultaneously for every
request, with switching undone on the entire union. -/
theorem DiskInvariant.requests (h : DiskInvariant r A L) (σ : Sym2 V → Bool) :
    ∃ m ∈ masks (parity (rimSigns σ r)), ∀ u, Meets (rimSigns σ r) m u → Extends L σ r u := by
  obtain ⟨m, hm, support⟩ := h.guarantee σ
  exact ⟨m, hm, fun _ hu => support.extend h.inj hu.1 hu.2⟩

/-! ## Adding an outer boundary -/

private theorem ends_range {ι : Type*} {a b : ι → V}
    (h : ∀ i, a i ∈ A ∧ b i ∈ A) {v w : V}
    (he : s(v, w) ∈ Set.range (fun i => s(a i, b i))) : v ∈ A ∧ w ∈ A := by
  obtain ⟨i, hi⟩ := he
  rcases Sym2.eq_iff.mp hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h i
  · exact (h i).symm

private theorem state_range {ι : Type*} {a b : ι → V} {c : V → Label}
    (h : ∀ i, state (c (a i)) (c (b i)) = some (σ s(a i, b i))) {v w : V}
    (he : s(v, w) ∈ Set.range (fun i => s(a i, b i))) :
    state (c v) (c w) = some (σ s(v, w)) := by
  obtain ⟨i, hi⟩ := he
  rcases Sym2.eq_iff.mp hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h i
  · rw [state_comm, Sym2.eq_swap]
    exact h i

private theorem ends_boundary (h : ∀ i, r i ∈ A) {v w : V} (he : s(v, w) ∈ boundary r) :
    v ∈ A ∧ w ∈ A :=
  ends_range (a := r) (b := fun i => r (i + 1)) (fun i => ⟨h i, h _⟩) he

private theorem state_boundary {c : V → Label} (hc : c ∘ r = u)
    (hu : Realizes (rimSigns σ r) u) {v w : V} (he : s(v, w) ∈ boundary r) :
    state (c v) (c w) = some (σ s(v, w)) := by
  subst u
  exact state_range (a := r) (b := fun i => r (i + 1)) hu he

/-! ## Hubs -/

def hubEdges (r : Fin 4 → V) (z : V) : Set (Sym2 V) :=
  boundary r ∪ Set.range (fun i : Fin 4 => s(z, r i))

set_option maxHeartbeats 4000000 in
/-- Both closing parities and all sixteen spoke signings. -/
theorem hub_positive : ∀ (p : Bool) (spoke : Signs), ∃ m ∈ masks p, ∀ q, Selected p m q →
    ∃ x : Label, ∀ i, state x (representative p q i) = some (spoke i) := by
  decide +kernel

theorem hub_supports (hi : Function.Injective r) (hz : z ∉ Set.range r) {m : ℕ}
    (step : ∀ q, Selected (parity (rimSigns σ r)) m q → ∃ x : Label, ∀ i,
      state x (representative (parity (rimSigns σ r)) q i) =
        some (normalizedSigning σ r s(z, r i))) :
    SupportsMask (hubEdges r z) σ r m := by
  intro q hq
  obtain ⟨x, hx⟩ := step q hq
  let u := representative (parity (rimSigns σ r)) q
  let c := Function.extend r u (fun _ => x)
  have hc : c ∘ r = u := funext (hi.extend_apply u (fun _ => x))
  have cz : c z = x := Function.extend_apply' _ _ _ hz
  refine ⟨c, hc, ?_⟩
  rintro v w (h | h)
  · exact state_boundary hc (representative_meets hi hq).1 h
  · apply state_range (a := fun _ => z) (b := r) _ h
    intro i
    rw [cz, show c (r i) = _ from congrFun hc i]
    exact hx i

theorem DiskInvariant.hub (hi : Function.Injective r) (hz : z ∉ Set.range r) :
    DiskInvariant r (insert z (Set.range r)) (hubEdges r z) := by
  refine ⟨hi, Set.subset_union_left, ?_, ?_⟩
  · have corner (i) : r i ∈ insert z (Set.range r) := Or.inr ⟨i, rfl⟩
    rintro v w (h | h)
    · exact ends_boundary corner h
    · exact ends_range (a := fun _ => z) (b := r)
        (fun i => ⟨Set.mem_insert z _, corner i⟩) h
  · intro σ
    let τ := normalizedSigning σ r
    let p := parity (rimSigns σ r)
    obtain ⟨m, hm, step⟩ := hub_positive p (fun i => τ s(z, r i))
    exact ⟨m, hm, hub_supports hi hz step⟩

/-! ## Controls on a split with two hubs -/

private theorem reversed_hubs :
    let l : Fin 4 → Fin 7 := ![1,0,3,4]
    let b : Fin 4 → Fin 7 := ![1,4,3,2]
    5 ∉ Set.range l ∧ 6 ∉ Set.range b ∧
    DiskInvariant l (insert 5 (Set.range l)) (hubEdges l 5) ∧
    DiskInvariant b (insert 6 (Set.range b)) (hubEdges b 6) ∧
    insert 5 (Set.range l) ∩ insert 6 (Set.range b) = {1,4,3} := by
  intro l b
  have hl : Function.Injective l := by unfold Function.Injective l; decide +kernel
  have hb : Function.Injective b := by unfold Function.Injective b; decide +kernel
  have h5 : 5 ∉ Set.range l := by unfold Set.range l; change ¬∃ i, _; decide +kernel
  have h6 : 6 ∉ Set.range b := by unfold Set.range b; change ¬∃ i, _; decide +kernel
  refine ⟨h5, h6, .hub hl h5, .hub hb h6, ?_⟩
  apply Set.ext
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, l, b]
  decide +kernel

/-- Read [0,1,2,3] from 1 in reverse. The children are [1,0,3,4]
and [1,4,3,2]. The returned requests use the original order and signs. -/
theorem reversed_split_requests (σ : Sym2 (Fin 7) → Bool) :
    let r : Fin 4 → Fin 7 := ![0,1,2,3]
    let E := hubEdges ![1,0,3,4] (5 : Fin 7) ∪ hubEdges ![1,4,3,2] (6 : Fin 7)
    ∃ m ∈ masks (parity (rimSigns σ r)), ∀ u, Meets (rimSigns σ r) m u → Extends E σ r u := by
  intro r E
  have hi : Function.Injective r := by unfold Function.Injective r; decide +kernel
  obtain ⟨_, _, hl, hr, hAB⟩ := reversed_hubs
  exact (DiskInvariant.split hi 1 true 4 hl hr hAB).requests σ

private theorem spoke_sign (hi : Function.Injective r) (hz : z ∉ Set.range r) (i : Fin 4) :
    normalizedSigning σ r s(z, r i) = (σ s(z, r i) ^^ pathSwitch (rimSigns σ r) i) := by
  unfold normalizedSigning
  rw [switchSigning_mk, hi.extend_apply, Function.extend_apply' _ _ _ hz, Bool.xor_false]

/-- Make 4--3 and 3--5 negative. Both hubs support mask 7 and the
uncorrupted request extends on the union. Changing just the right
switch at 4 keeps a selected bit but fails on the right boundary. -/
theorem right_flip_no_extension :
    let b : Fin 4 → Fin 7 := ![1,0,3,2]
    let l := splitLeft b 4
    let r := splitRight b 4
    let σ : Sym2 (Fin 7) → Bool := fun e => decide (e = s(4, 3) ∨ e = s(3, 5))
    let d : Diagonals := (some true, none)
    let w := splitChoice false true 7 7
    let x := splitLabel false w.2 d
    let t := representative false d
    let bad := splitRight t (toggle true x)
    SupportsMask (hubEdges l 5) σ l 7 ∧ SupportsMask (hubEdges r 6) σ r 7 ∧
    Extends (hubEdges l 5 ∪ hubEdges r 6) σ b t ∧
    Selected (parity (rimSigns σ r)) 7 (diagonals (normalize (rimSigns σ r) bad)) ∧
      ¬ Extends (hubEdges r 6) σ r bad := by
  intro b l r σ d w x t bad
  obtain ⟨h5, h6, hl, hr, hAB⟩ := reversed_hubs
  have sl : rimSigns σ l = leftSigns (normalSigns false) false true := by
    funext i
    fin_cases i <;> decide +kernel
  have sr : rimSigns σ r = rightSigns (normalSigns false) false true := by
    funext i
    fin_cases i <;> decide +kernel
  have left : SupportsMask (hubEdges l 5) σ l 7 := by
    apply hub_supports hl.inj h5
    simp only [spoke_sign hl.inj h5]
    decide +kernel
  have right : SupportsMask (hubEdges r 6) σ r 7 := by
    apply hub_supports hr.inj h6
    simp only [spoke_sign hr.inj h6]
    decide +kernel
  obtain ⟨_, _, good, sel, reject⟩ := split_flip_rejected
  have ml : Meets (rimSigns σ l) 7 (splitLeft t x) := by rw [sl]; exact good.1
  have mr : Meets (rimSigns σ r) 7 (splitRight t x) := by rw [sr]; exact good.2
  refine ⟨left, right, paste_split (t := b) (z := 4) hAB hl hr
    (left.extend hl.inj ml.1 ml.2) (right.extend hr.inj mr.1 mr.2), ?_⟩
  rw [sr]
  refine ⟨sel, ?_⟩
  rintro ⟨c, hc, ec⟩
  apply reject
  refine ⟨?_, sel⟩
  change Realizes _ bad
  rw [← sr, ← hc]
  exact fun i => ec _ _ (Or.inl ⟨i, rfl⟩)

/-! ## The remaining finite annulus obligation -/

/-- Count the first-coordinate steps strictly before j, as in the statement. -/
def advances (w : Fin 8 → Bool) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin 8 => i.val < j ∧ w i = true).card

def pos (w : Fin 8 → Bool) (j : Fin 8) : Fin 4 × Fin 4 :=
  (Fin.ofNat 4 (advances w j.val), Fin.ofNat 4 (j.val - advances w j.val))

/-- The outer rim is a representative, the inner rim can be any
normalized tuple of a selected type. Only the cross signs with the
first one positive need checking. -/
def AnnulusStep : Prop :=
  ∀ w, advances w 8 = 4 → Function.Injective (pos w) →
    ∀ (p q : Bool) (cross : Fin 8 → Bool), cross 0 = false →
      ∀ l ∈ masks q, ∃ m ∈ masks p, ∀ d, Selected p m d →
        ∃ y, Normalized q y ∧ Selected q l (diagonals y) ∧
          ∀ j, state (representative p d (pos w j).1) (y (pos w j).2) = some (cross j)

private theorem untoggle_right {a b : Label} {s bit : Bool}
    (h : state a b = some (s ^^ bit)) : state a (toggle bit b) = some s := by
  simpa [toggle] using (state_toggle_iff false bit a b (s ^^ bit)).mpr h

/-- Undo both the common inner toggle and the inner rim normalization.
The child is now requested in the parent's signing. -/
theorem AnnulusStep.lift (step : AnnulusStep) {w : Fin 8 → Bool}
    (hw : advances w 8 = 4) (hp : Function.Injective (pos w))
    (p : Bool) (s : Signs) (cross : Fin 8 → Bool) {l : ℕ} (hl : l ∈ masks (parity s)) :
    ∃ m ∈ masks p, ∀ d, Selected p m d →
      ∃ v, Meets s l v ∧
        ∀ j, state (representative p d (pos w j).1) (v (pos w j).2) = some (cross j) := by
  let e := fun j => cross j ^^ pathSwitch s (pos w j).2
  obtain ⟨m, hm, get⟩ := step w hw hp p (parity s) (fun j => e j ^^ e 0) (by simp) l hl
  refine ⟨m, hm, ?_⟩
  intro d hd
  obtain ⟨y, hy, sel, link⟩ := get d hd
  let f : Rim := fun i => toggle (e 0) (y i)
  have hf : Normalized (parity s) f ∧ diagonals f = diagonals y := by
    unfold f
    cases e 0
    · simpa [toggle] using And.intro hy (rfl : diagonals y = diagonals y)
    · exact ⟨(generator 0).normalized hy, (generator 0).diagonals y⟩
  refine ⟨normalize s f, ⟨(normalize_iff _ _).mp ?_, ?_⟩, ?_⟩
  · rw [normalize_twice]
    exact hf.1
  · rw [normalize_twice, hf.2]
    exact sel
  · intro j
    have he : state (representative p d (pos w j).1) (f (pos w j).2) = some (e j) :=
      untoggle_right (link j)
    exact untoggle_right he

def crossEdges (r t : Fin 4 → V) (w : Fin 8 → Bool) : Set (Sym2 V) :=
  Set.range (fun j : Fin 8 => s(r (pos w j).1, t (pos w j).2))

/-- Extend the inner disk first. Overwrite just the four outer corners,
which are disjoint from every endpoint of every inner edge. -/
theorem DiskInvariant.annulus (step : AnnulusStep) (hi : Function.Injective r)
    (inner : DiskInvariant t A L) (dis : Disjoint (Set.range r) A) {w : Fin 8 → Bool}
    (hw : advances w 8 = 4) (hp : Function.Injective (pos w)) :
    DiskInvariant r (Set.range r ∪ A) (boundary r ∪ L ∪ crossEdges r t w) := by
  let a := fun j => r (pos w j).1
  let b := fun j => t (pos w j).2
  refine ⟨hi, fun _ h => Or.inl (Or.inl h), ?_, ?_⟩
  · have corner (i) : r i ∈ Set.range r ∪ A := Or.inl ⟨i, rfl⟩
    rintro v u ((h | h) | h)
    · exact ends_boundary corner h
    · exact ⟨Or.inr (inner.ends v u h).1, Or.inr (inner.ends v u h).2⟩
    · exact ends_range (a := a) (b := b) (fun j =>
        ⟨corner (pos w j).1, Or.inr (inner.corner (pos w j).2)⟩) h
  · intro σ
    let τ := normalizedSigning σ r
    let p := parity (rimSigns σ r)
    obtain ⟨l, hl, get⟩ := inner.requests τ
    obtain ⟨m, hm, extend⟩ := step.lift hw hp p (rimSigns τ t) (fun j => τ s(a j, b j)) hl
    refine ⟨m, hm, ?_⟩
    intro d hd
    obtain ⟨v, hv, link⟩ := extend d hd
    obtain ⟨c, hc, ec⟩ := get v hv
    let f := Function.extend r (representative p d) c
    have hf : f ∘ r = representative p d := funext (hi.extend_apply (representative p d) c)
    have onA (u) (hu : u ∈ A) : f u = c u :=
      Function.extend_apply' _ _ _ (fun h => Set.disjoint_left.mp dis h hu)
    refine ⟨f, hf, ?_⟩
    rintro u v ((h | h) | h)
    · exact state_boundary hf (representative_meets hi hd).1 h
    · obtain ⟨hu, hv⟩ := inner.ends u v h
      rw [onA u hu, onA v hv]
      exact ec u v h
    · apply state_range (a := a) (b := b) _ h
      intro j
      have ha : f (a j) = representative p d (pos w j).1 := congrFun hf _
      have hb : f (b j) = _ := (onA _ (inner.corner (pos w j).2)).trans (congrFun hc _)
      rw [ha, hb]
      exact link j

/-- Apply the invariant directly to the frozen height recursion, then
use full-rim glue only at the root. -/
theorem of_annulus_step (step : AnnulusStep) : AutoMath.Statements.SignedPaleyDisks := by
  unfold AutoMath.Statements.SignedPaleyDisks
  intro n Rim Vertices Edges boundary order advances pos Disk fill neg
  have invariant : ∀ h r A L, fill h r A L → DiskInvariant r A L := by
    intro h
    induction h with
    | zero => exact fun _ _ _ h0 => False.elim h0
    | succ h ih =>
      intro r V E hfill
      obtain ⟨hi, hub | split | ring⟩ := hfill
      · obtain ⟨z, hz, rfl, rfl⟩ := hub
        exact .hub hi hz
      · obtain ⟨k, rev, z, A, B, L, R, _, left, right, hAB, rfl, rfl⟩ := split
        exact .split hi k rev z (ih _ _ _ left) (ih _ _ _ right) hAB
      · obtain ⟨t, A, L, w, inner, dis, hw, hp, rfl, rfl⟩ := ring
        exact .annulus step hi (ih _ _ _ inner) dis hw hp
  intro r k rev h g A B L R left right hAB _ σ
  have hl := invariant h _ _ _ left
  have hr := invariant g _ _ _ right
  exact glue k rev σ hl.inj hAB hl.ends hr.ends (hl.guarantee σ) (hr.guarantee σ)

end AutoMath.SignedPaleyDisks
