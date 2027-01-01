import Mathlib

/-!
# Paying for common spares in the outerplanar recolouring induction

The payment works in any finite graph. Work on an induced vertex set S, leaving
colours outside S unchanged. Matchings are involutions on the ambient vertices,
fixed off S. This lets the two smaller matchings and the two ends of a walk
be assembled without vertex renumbering. See `payment` and `toFrozenWalk`.
-/

namespace AutoMath.OuterplanarRecolouring

open Finset

variable {V K : Type}
variable {G : SimpleGraph V} {L : V → Finset K} {S D W U : Finset V}
variable {a b x y z p : V → K} {m n : ℕ}

def Legal (G : SimpleGraph V) (L : V → Finset K) (S : Finset V) (a : V → K) : Prop :=
  (∀ v ∈ S, a v ∈ L v) ∧ ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → a u ≠ a v

def Step (S : Finset V) (a b : V → K) : Prop :=
  ∃ v ∈ S, a v ≠ b v ∧ ∀ u, u ≠ v → a u = b u

inductive Route (G : SimpleGraph V) (L : V → Finset K) (S : Finset V) :
    (V → K) → (V → K) → ℕ → Prop
  | nil {a : V → K} : Legal G L S a → Route G L S a a 0
  | cons {a b c : V → K} {m : ℕ} : Legal G L S a → Step S a b → Route G L S b c m → Route G L S a c (m+1)

theorem Route.start (h : Route G L S a b m) : Legal G L S a := by
  cases h with
  | nil ha => exact ha
  | cons ha _ _ => exact ha

theorem Route.join (h : Route G L S a b m) (k : Route G L S b x n) :
    Route G L S a x (m+n) := by
  induction h with
  | nil => simpa using k
  | cons ha hs _ ih => rw [Nat.succ_add]; exact .cons ha hs (ih k)

theorem Route.reverse (h : Route G L S a b m) : Route G L S b a m := by
  induction h with
  | nil ha => exact .nil ha
  | cons ha hs h ih =>
    obtain ⟨v,hv,hne,he⟩ := hs
    exact ih.join (.cons h.start ⟨v,hv,hne.symm,fun u hu => (he u hu).symm⟩ (.nil ha))

/-- Directly the finite sequence and single-change conditions in the frozen statement. -/
theorem toFrozenWalk [Fintype V] (h : Route G L univ a b m) :
    ∃ f : Fin (m+1) → V → K,
      f 0 = a ∧ f (Fin.last m) = b ∧ (∀ i u v, G.Adj u v → f i u ≠ f i v) ∧
      ∀ i : Fin m, ∃! v, f i.castSucc v ≠ f i.succ v := by
  induction h with
  | @nil a ha =>
    exact ⟨fun _ => a, rfl, rfl, fun _ u v => ha.2 u (mem_univ u) v (mem_univ v),
      fun i => Fin.elim0 i⟩
  | @cons a b c m ha hs h ih =>
    obtain ⟨f,h0,hl,hp,hd⟩ := ih
    refine ⟨Fin.cons a f, by simp, ?_, ?_, ?_⟩
    · rw [← Fin.succ_last, Fin.cons_succ, hl]
    · intro i
      cases i using Fin.cases with
      | zero => simpa using (show ∀ u v, G.Adj u v → a u ≠ a v from
          fun u v => ha.2 u (mem_univ u) v (mem_univ v))
      | succ i => simpa using hp i
    · intro i
      cases i using Fin.cases with
      | zero =>
        obtain ⟨v,_,hv,he⟩ := hs
        simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, h0]
        exact ⟨v,hv,fun u hu => Classical.byContradiction fun hne => hu (he u hne)⟩
      | succ i => simpa only [← Fin.succ_castSucc, Fin.cons_succ] using hd i

variable [DecidableEq V]

def paint (D : Finset V) (a p : V → K) (v : V) := if v ∈ D then p v else a v

def Independent (G : SimpleGraph V) (D : Finset V) :=
  ∀ u ∈ D, ∀ v ∈ D, ¬ G.Adj u v

/-- Partial painting is legal in any order. Only conflicts with vertices outside
the independent set need to be ruled out. -/
theorem paintRoute (ha : Legal G L S a) (hd : D ⊆ S) (hi : Independent G D)
    (hp : ∀ u ∈ D, p u ∈ L u ∧ p u ≠ a u ∧
      ∀ v ∈ S, v ∉ D → G.Adj u v → p u ≠ a v) :
    Route G L S a (paint D a p) D.card := by
  have good (T : Finset V) (ht : T ⊆ D) : Legal G L S (paint T a p) := by
    constructor
    · intro u hu
      by_cases h : u ∈ T
      · simpa [paint,h] using (hp u (ht h)).1
      · simpa [paint,h] using ha.1 u hu
    · intro u hu v hv e
      by_cases h : u ∈ T
      · have nv : v ∉ D := fun h' => hi u (ht h) v h' e
        simpa [paint,h,show v ∉ T from fun h' => nv (ht h')] using
          (hp u (ht h)).2.2 v hv nv e
      · by_cases h' : v ∈ T
        · have nu : u ∉ D := fun h'' => hi u h'' v (ht h') e
          simpa [paint,h,h'] using ((hp v (ht h')).2.2 u hu nu e.symm).symm
        · simpa [paint,h,h'] using ha.2 u hu v hv e
  suffices ∀ T : Finset V, T ⊆ D → Route G L S a (paint T a p) T.card from
    this D Subset.rfl
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    have eq : paint ∅ a p = a := by funext; simp [paint]
    rw [eq, card_empty]
    exact .nil ha
  | @insert v T hv ih =>
    intro ht
    have hvd := ht (mem_insert_self v T)
    have hs : Step S (paint T a p) (paint (insert v T) a p) := by
      refine ⟨v, hd hvd, ?_, ?_⟩
      · simpa [paint,hv] using (hp v hvd).2.1.symm
      · intro u hu
        simp [paint,hu]
    rw [card_insert_of_notMem hv]
    have hsub := Subset.trans (subset_insert v T) ht
    exact (ih hsub).join (.cons (good T hsub) hs (.nil (good _ ht)))

/-- The matching is already in the involution form of the target statement. -/
def Matches (G : SimpleGraph V) (S : Finset V) (M : V → V) :=
  Function.Involutive M ∧ ∀ v, M v ≠ v → v ∈ S ∧ G.Adj v (M v)

def support [Fintype V] (M : V → V) := univ.filter fun v => M v ≠ v

/-- A certificate for the ordered pair a,b. U consists only of the matched waiters.
The final two fields mean that the paying matching covers exactly W ∪ U. -/
structure Group (G : SimpleGraph V) (L : V → Finset K) (S : Finset V)
    (a b : V → K) (W U : Finset V) (p : V → K) (P : V → V) (c : K) : Prop where
  nonempty : W.Nonempty
  sub : W ∪ U ⊆ S
  sep : Disjoint W U
  size : U.card = W.card
  colour : ∀ w ∈ W, a w = c
  spare : ∀ w ∈ W, p w ∈ L w ∧ p w ≠ a w ∧ p w ≠ b w ∧
    ∀ v ∈ S, G.Adj w v → p w ≠ a v ∧ p w ≠ b v
  wants : ∀ u ∈ U, b u = c
  privateWait : ∀ u ∈ U, ∀ v ∈ S, G.Adj u v → b u = a v → v ∈ W
  edges : Matches G (W ∪ U) P
  covers : ∀ v ∈ W ∪ U, P v ≠ v

variable {P M : V → V} {c : K}

section Private

/-- A private waiter has a nonempty neighbourhood in W. If Hall fails, remove a
deficient set and *all* its neighbouring waiters. The strict surplus left over
ensures nonemptiness and privacy is preserved for the smaller instance. -/
theorem privateMatching [DecidableRel G.Adj] (hw : W.Nonempty) (size : W.card ≤ U.card)
    (priv : ∀ u ∈ U, ∃ w ∈ W, G.Adj u w) :
    ∃ T : Finset V, T ⊆ W ∧ T.Nonempty ∧ ∃ f : T → V, Function.Injective f ∧
      ∀ w, f w ∈ U ∧ G.Adj (f w) w ∧ ∀ v ∈ W, G.Adj (f w) v → v ∈ T := by
  induction W using Finset.strongInductionOn generalizing U with
  | _ W ih =>
    let adj := fun w : W => U.filter (fun u => G.Adj u w)
    by_cases hall : ∀ A : Finset W, A.card ≤ (A.biUnion adj).card
    · obtain ⟨f,hf,h⟩ := (all_card_le_biUnion_card_iff_existsInjective' adj).mp hall
      refine ⟨W,Subset.rfl,hw,f,hf,?_⟩
      intro w
      obtain ⟨hu,e⟩ := mem_filter.mp (h w)
      exact ⟨hu,e,fun _ hv _ => hv⟩
    push Not at hall
    obtain ⟨A,deficit⟩ := hall
    let X := A.image (fun w : W => (w : V))
    let Y := A.biUnion adj
    have xs : X ⊆ W := by
      intro x hx
      obtain ⟨w,_,rfl⟩ := mem_image.mp hx
      exact w.property
    have ys : Y ⊆ U := by
      intro u hu
      obtain ⟨w,_,h⟩ := mem_biUnion.mp hu
      exact (mem_filter.mp h).1
    have xi : X.card = A.card := card_image_of_injective A Subtype.val_injective
    have less : Y.card < X.card := by rw [xi]; exact deficit
    have sx := card_sdiff_add_card_eq_card xs
    have sy := card_sdiff_add_card_eq_card ys
    have keep (u : V) (hu : u ∈ U \ Y) (v : V) (hv : v ∈ W) (e : G.Adj u v) :
        v ∈ W \ X := by
      refine mem_sdiff.mpr ⟨hv,?_⟩
      intro h
      obtain ⟨w,ha,rfl⟩ := mem_image.mp h
      exact (mem_sdiff.mp hu).2 (mem_biUnion.mpr
        ⟨w,ha,mem_filter.mpr ⟨(mem_sdiff.mp hu).1,e⟩⟩)
    have still (u : V) (hu : u ∈ U \ Y) : ∃ w ∈ W \ X, G.Adj u w := by
      obtain ⟨w,hw',e⟩ := priv u (mem_sdiff.mp hu).1
      exact ⟨w,keep u hu w hw' e,e⟩
    obtain ⟨u,hu⟩ := (card_pos.mp (show 0 < (U \ Y).card by omega))
    obtain ⟨v,hv,_⟩ := still u hu
    have ss : W \ X ⊂ W := (ssubset_iff_of_subset sdiff_subset).mpr
      (exists_mem_notMem_of_card_lt_card (by omega))
    obtain ⟨T,sub,ne,f,hf,h⟩ := ih _ ss ⟨v,hv⟩ (by omega : (W \ X).card ≤ (U \ Y).card) still
    refine ⟨T,Subset.trans sub sdiff_subset,ne,f,hf,?_⟩
    intro w
    obtain ⟨hw',e,only⟩ := h w
    exact ⟨(mem_sdiff.mp hw').1,e,fun v hv ev => only v (keep _ hw' v hv ev) ev⟩

/-- Turn the system of distinct representatives into swaps, fixed elsewhere. -/
theorem pairRepresentatives (hw : W.Nonempty) (f : W → V) (hf : Function.Injective f)
    (hout : ∀ w, f w ∉ W) (he : ∀ w, G.Adj (f w) w) :
    ∃ P, Matches G (W ∪ W.attach.image f) P ∧ ∀ v ∈ W ∪ W.attach.image f, P v ≠ v := by
  let _ : Nonempty W := hw.to_subtype
  let U := W.attach.image f
  let P := fun v => if h : v ∈ W then f ⟨v,h⟩ else
    if v ∈ U then (Function.invFun f v).val else v
  have fw (w : W) : P w = f w := by simp [P,w.property]
  have bw (w : W) : P (f w) = w := by
    have mem : f w ∈ U := mem_image.mpr ⟨w,mem_attach _ _,rfl⟩
    simp [P,hout w,mem,Function.leftInverse_invFun hf w]
  have edge (v : V) (hv : v ∈ W ∪ U) : G.Adj v (P v) ∧ P (P v) = v := by
    rcases mem_union.mp hv with h | h
    · let w : W := ⟨v,h⟩
      change G.Adj w.val (P w.val) ∧ P (P w.val) = w.val
      rw [fw,bw]
      exact ⟨(he w).symm,rfl⟩
    · obtain ⟨w,_,rfl⟩ := mem_image.mp h
      rw [bw,fw]
      exact ⟨he w,rfl⟩
  have sub (v : V) (hn : P v ≠ v) : v ∈ W ∪ U := by
    by_contra h
    simp only [mem_union,not_or] at h
    exact hn (by simp [P,h.1,h.2])
  refine ⟨P,⟨?_,fun v hn => ⟨sub v hn,(edge v (sub v hn)).1⟩⟩,?_⟩
  · intro v
    by_cases h : P v = v
    · rw [h,h]
    · exact (edge v (sub v h)).2
  · intro v hv
    exact (edge v hv).1.ne.symm

/-- The count criterion need not provide a matching, nor require paying for
every candidate blocker. The result is a nonempty payable subset. -/
theorem groupOfCount [DecidableRel G.Adj] (hw : W.Nonempty) (sub : W ∪ U ⊆ S)
    (sep : Disjoint W U) (size : W.card ≤ U.card) (col : ∀ w ∈ W, a w = c)
    (spare : ∀ w ∈ W, p w ∈ L w ∧ p w ≠ a w ∧ p w ≠ b w ∧
      ∀ v ∈ S, G.Adj w v → p w ≠ a v ∧ p w ≠ b v)
    (wait : ∀ u ∈ U, (∃ w ∈ W, G.Adj u w ∧ b u = a w) ∧
      ∀ v ∈ S, G.Adj u v → b u = a v → v ∈ W) :
    ∃ T R P, T ⊆ W ∧ R ⊆ U ∧ Group G L S a b T R p P c := by
  have priv (u : V) (hu : u ∈ U) : ∃ w ∈ W, G.Adj u w := by
    obtain ⟨w,h,e,_⟩ := (wait u hu).1
    exact ⟨w,h,e⟩
  obtain ⟨T,ts,ne,f,hf,h⟩ := privateMatching hw size priv
  have rs : T.attach.image f ⊆ U := by
    intro u hu
    obtain ⟨w,_,rfl⟩ := mem_image.mp hu
    exact (h w).1
  have hout (w : T) : f w ∉ T := fun he => disjoint_left.mp sep (ts he) (h w).1
  obtain ⟨P,hm,cover⟩ := pairRepresentatives ne f hf hout (fun w => (h w).2.1)
  refine ⟨T,T.attach.image f,P,ts,rs,ne,Subset.trans (union_subset_union ts rs) sub,
    Disjoint.mono ts rs sep,?_,fun v hv => col v (ts hv),
    fun v hv => spare v (ts hv),?_,?_,hm,cover⟩
  · rw [card_image_of_injective _ hf,card_attach]
  · intro u hu
    obtain ⟨w,hw',_,eq⟩ := (wait u (rs hu)).1
    exact eq.trans (col w hw')
  · intro u hu v hv e eq
    obtain ⟨w,_,rfl⟩ := mem_image.mp hu
    exact (h w).2.2 v ((wait _ (h w).1).2 v hv e eq) e

end Private

/-- Park from both ends, then take only the matched waiters to their targets.
The cost is exactly 2|W| on the left and |W| on the right. -/
theorem parkAndSettle (ha : Legal G L S a) (hb : Legal G L S b)
    (h : Group G L S a b W U p P c) :
    ∃ x y, Route G L S a x (2*W.card) ∧ Route G L S b y W.card ∧
      ∀ v ∈ W ∪ U, x v = y v := by
  have hw : W ⊆ S := Subset.trans subset_union_left h.sub
  have hu : U ⊆ S := Subset.trans subset_union_right h.sub
  have iw : Independent G W := fun u h₁ v h₂ e =>
    ha.2 u (hw h₁) v (hw h₂) e ((h.colour u h₁).trans (h.colour v h₂).symm)
  have iu : Independent G U := fun u h₁ v h₂ e =>
    hb.2 u (hu h₁) v (hu h₂) e ((h.wants u h₁).trans (h.wants v h₂).symm)
  have left : Route G L S a (paint W a p) W.card :=
    paintRoute ha hw iw fun w hw' => by
      obtain ⟨hl,hn,_,hs⟩ := h.spare w hw'
      exact ⟨hl,hn,fun v hv _ e => (hs v hv e).1⟩
  have right : Route G L S b (paint W b p) W.card :=
    paintRoute hb hw iw fun w hw' => by
      obtain ⟨hl,_,hn,hs⟩ := h.spare w hw'
      exact ⟨hl,hn,fun v hv _ e => (hs v hv e).2⟩
  have settle : Route G L S (paint W a p) (paint U (paint W a p) b) U.card := by
    apply paintRoute left.reverse.start hu iu
    intro u hmem
    have hn : u ∉ W := fun hh => disjoint_left.mp h.sep hh hmem
    have hne := h.covers u (mem_union_right W hmem)
    have e := (h.edges.2 u hne).2
    have hm := (h.edges.2 (P u) (by rw [h.edges.1 u]; exact hne.symm)).1
    have mw : P u ∈ W := (mem_union.mp hm).resolve_right (fun hh => iu u hmem _ hh e)
    refine ⟨hb.1 u (hu hmem), ?_, ?_⟩
    · have hd := (ha.2 u (hu hmem) _ (hw mw) e).symm
      rw [h.colour _ mw] at hd
      simpa [paint,hn,h.wants u hmem] using hd
    · intro v hv _ e'
      by_cases hvw : v ∈ W
      · simpa [paint,hvw] using ((h.spare v hvw).2.2.2 u (hu hmem) e'.symm).2.symm
      · simp [paint,hvw]
        exact fun eq => hvw (h.privateWait u hmem v hv e' eq)
  refine ⟨paint U (paint W a p) b,paint W b p,?_,right,?_⟩
  · simpa [two_mul,h.size] using left.join settle
  · intro v hv
    rcases mem_union.mp hv with h' | h'
    · have hn := disjoint_left.mp h.sep h'
      simp [paint,h',hn]
    · have hn : v ∉ W := fun hh => disjoint_left.mp h.sep hh h'
      simp [paint,h',hn]

omit [DecidableEq V] in
theorem Route.off (h : Route G L S a b m) (v : V) (hv : v ∉ S) : a v = b v := by
  induction h with
  | nil => rfl
  | cons _ hs _ ih =>
    obtain ⟨u,hu,_,he⟩ := hs
    exact (he v (fun eq => hv (eq.symm ▸ hu))).trans ih

section Restrict

variable [DecidableEq K] [DecidableRel G.Adj]

def Wide (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset K) (S : Finset V) :=
  ∀ v ∈ S, (S.filter (G.Adj v)).card + 2 ≤ (L v).card

def trim (G : SimpleGraph V) [DecidableRel G.Adj] (L : V → Finset K)
    (D : Finset V) (p : V → K) (v : V) :=
  L v \ ((D.filter (G.Adj v)).image p)

/-- A deleted neighbour costs at most one list entry. -/
theorem Wide.trim (hw : Wide G L S) (hd : D ⊆ S) (p : V → K) :
    Wide G (trim G L D p) (S \ D) := by
  intro v hv
  have h := hw v (mem_sdiff.mp hv).1
  have sub : D.filter (G.Adj v) ⊆ S.filter (G.Adj v) := filter_subset_filter _ hd
  have eq : (S \ D).filter (G.Adj v) = S.filter (G.Adj v) \ D.filter (G.Adj v) := by
    ext u
    simp only [mem_sdiff, mem_filter]
    tauto
  have he := card_sdiff_add_card_eq_card sub
  have hl := card_le_card_sdiff_add_card (s := L v) (t := (D.filter (G.Adj v)).image p)
  have hi : ((D.filter (G.Adj v)).image p).card ≤ (D.filter (G.Adj v)).card := card_image_le
  rw [eq]
  unfold AutoMath.OuterplanarRecolouring.trim
  omega

theorem Legal.restrict (ha : Legal G L S a) (hd : D ⊆ S)
    (hp : ∀ v ∈ D, a v = p v) : Legal G (trim G L D p) (S \ D) a := by
  refine ⟨?_, fun u hu v hv => ha.2 u (mem_sdiff.mp hu).1 v (mem_sdiff.mp hv).1⟩
  intro v hv
  have hvs := (mem_sdiff.mp hv).1
  refine mem_sdiff.mpr ⟨ha.1 v hvs, ?_⟩
  intro hm
  obtain ⟨u,hu,he⟩ := mem_image.mp hm
  obtain ⟨hud,e⟩ := mem_filter.mp hu
  exact ha.2 v hvs u (hd hud) e ((hp u hud).trans he).symm

theorem Legal.restore (ha : Legal G (trim G L D p) (S \ D) a)
    (hf : Legal G L S p) (hp : ∀ v ∈ D, a v = p v) : Legal G L S a := by
  have cross (u : V) (hu : u ∈ S) (hun : u ∉ D) (v : V) (hv : v ∈ D)
      (e : G.Adj u v) : a u ≠ a v := by
    intro eq
    apply (mem_sdiff.mp (ha.1 u (mem_sdiff.mpr ⟨hu,hun⟩))).2
    exact mem_image.mpr ⟨v,mem_filter.mpr ⟨hv,e⟩,(eq.trans (hp v hv)).symm⟩
  constructor
  · intro v hv
    by_cases h : v ∈ D
    · rw [hp v h]
      exact hf.1 v hv
    · exact (mem_sdiff.mp (ha.1 v (mem_sdiff.mpr ⟨hv,h⟩))).1
  · intro u hu v hv e
    by_cases h : u ∈ D
    · by_cases h' : v ∈ D
      · rw [hp u h,hp v h']
        exact hf.2 u hu v hv e
      · exact (cross v hv h' u h e.symm).symm
    · by_cases h' : v ∈ D
      · exact cross u hu h v h' e
      · exact ha.2 u (mem_sdiff.mpr ⟨hu,h⟩) v (mem_sdiff.mpr ⟨hv,h'⟩) e

theorem Route.restore (r : Route G (trim G L D p) (S \ D) a b m)
    (hf : Legal G L S p) (hp : ∀ v ∈ D, a v = p v) : Route G L S a b m := by
  induction r with
  | nil ha => exact .nil (ha.restore hf hp)
  | cons ha hs _ ih =>
    obtain ⟨u,hu,hne,he⟩ := hs
    obtain ⟨hus,hud⟩ := mem_sdiff.mp hu
    refine .cons (ha.restore hf hp) ⟨u,hus,hne,he⟩ (ih ?_)
    intro v hv
    exact (he v (fun eq => hud (eq ▸ hv))).symm.trans (hp v hv)

end Restrict

variable [Fintype V]

theorem combineMatches (hd : D ⊆ S) (h : Matches G D P) (k : Matches G (S \ D) M) :
    ∃ N, Matches G S N ∧ (support N).card = (support P).card + (support M).card := by
  let N := fun v => if v ∈ D then P v else M v
  have pin (v : V) (hv : v ∈ D) : P v ∈ D := by
    by_cases he : P v = v
    · rwa [he]
    · exact (h.2 (P v) (by rw [h.1 v]; exact Ne.symm he)).1
  have mout (v : V) (hv : v ∉ D) : M v ∉ D := by
    by_cases he : M v = v
    · rwa [he]
    · exact (mem_sdiff.mp (k.2 (M v) (by rw [k.1 v]; exact Ne.symm he)).1).2
  have ds : Disjoint (support P) (support M) := by
    apply disjoint_left.mpr
    intro v hp hm
    exact (mem_sdiff.mp (k.2 v (mem_filter.mp hm).2).1).2 (h.2 v (mem_filter.mp hp).2).1
  have sp : support N = support P ∪ support M := by
    ext v
    by_cases hv : v ∈ D
    · have eq : M v = v := by
        by_contra hn
        exact (mem_sdiff.mp (k.2 v hn).1).2 hv
      simp [support,N,hv,eq]
    · have eq : P v = v := by
        by_contra hn
        exact hv (h.2 v hn).1
      simp [support,N,hv,eq]
  refine ⟨N, ⟨?_,?_⟩, by rw [sp,card_union_of_disjoint ds]⟩
  · intro v
    by_cases hv : v ∈ D
    · simp [N,hv,pin v hv,h.1 v]
    · simp [N,hv,mout v hv,k.1 v]
  · intro v
    by_cases hv : v ∈ D
    · unfold N; rw [ite_eq_left hv]
      exact fun hn => ⟨hd hv,(h.2 v hn).2⟩
    · unfold N; rw [ite_eq_right hv]
      exact fun hn => ⟨(mem_sdiff.mp (k.2 v hn).1).1,(k.2 v hn).2⟩

/-- A walk together with a matching paying for all changes beyond one per vertex. -/
def Paid (G : SimpleGraph V) (L : V → Finset K) (S : Finset V) (a b : V → K) :=
  ∃ m M, Route G L S a b m ∧ Matches G S M ∧ 2*m ≤ 2*S.card + (support M).card

variable [DecidableEq K] [DecidableRel G.Adj]

/-- The induction hypothesis is used only on a strict subset and with legal
endpoints agreeing everywhere outside that subset. -/
def Smaller (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (K : Type) :=
  ∀ (T : Finset V), T.card < S.card → T ⊆ S → ∀ (L' : V → Finset K) (x y : V → K),
    Wide G L' T → Legal G L' T x → Legal G L' T y →
    (∀ v ∉ T, x v = y v) → Paid G L' T x y

/-- Costed two-ended deletion, also useful for other reductions. -/
theorem retire (hw : Wide G L S) (ho : ∀ v ∉ S, a v = b v) (ih : Smaller G S K)
    (hd : D ⊆ S) (hne : D.Nonempty) (hm : Matches G D P)
    (r : Route G L S a x m) (s : Route G L S b y n) (he : ∀ v ∈ D, x v = y v)
    (budget : 2*(m+n) ≤ 2*D.card + (support P).card) : Paid G L S a b := by
  have hs := card_sdiff_add_card_eq_card hd
  have hpos := card_pos.mpr hne
  have hx := r.reverse.start
  have hy := s.reverse.start
  have eq (v : V) (hv : v ∉ S \ D) : x v = y v := by
    by_cases h : v ∈ D
    · exact he v h
    · have hn : v ∉ S := fun h' => hv (mem_sdiff.mpr ⟨h',h⟩)
      exact (r.off v hn).symm.trans ((ho v hn).trans (s.off v hn))
  obtain ⟨q,M,t,hM,cost⟩ := ih (S \ D) (by omega) sdiff_subset _ x y (hw.trim hd x)
    (hx.restrict hd (fun _ _ => rfl)) (hy.restrict hd (fun v hv => (he v hv).symm)) eq
  obtain ⟨N,hN,hn⟩ := combineMatches hd hm hM
  exact ⟨m+q+n,N,(r.join (t.restore hx (fun _ _ => rfl))).join s.reverse,hN,by omega⟩

/-- The matched group pays for all 3|W| moves and preserves the list induction. -/
theorem payment (hw : Wide G L S) (ha : Legal G L S a) (hb : Legal G L S b)
    (ho : ∀ v ∉ S, a v = b v) (ih : Smaller G S K)
    (h : Group G L S a b W U p P c) : Paid G L S a b := by
  obtain ⟨x,y,r,s,he⟩ := parkAndSettle ha hb h
  have eq : support P = W ∪ U := by
    ext v
    simp only [support,mem_filter,mem_univ,true_and]
    exact ⟨fun hn => (h.edges.2 v hn).1, h.covers v⟩
  apply retire hw ho ih h.sub (h.nonempty.mono subset_union_left) h.edges r s he
  rw [eq,card_union_of_disjoint h.sep,h.size]
  omega

end AutoMath.OuterplanarRecolouring
