import AutoMath.OuterplanarPayment

/-!
# List recolouring induction

`HasGroups` isolates the structural assertion in the paper argument. This file
proves the list bound conditional on that assertion. The digraph is strongly
connected exactly when no nonempty proper subset is closed under waiting.
-/

namespace AutoMath.OuterplanarRecolouring

open Finset

variable {V K : Type} {G : SimpleGraph V} {L : V → Finset K}
variable {S T : Finset V} {a b : V → K} {u v w : V}

def ClosedWait (G : SimpleGraph V) (S T : Finset V) (a b : V → K) : Prop :=
  ∀ u ∈ T, ∀ v ∈ S, G.Adj u v → b u = a v → v ∈ T

def StrongWait (G : SimpleGraph V) (S : Finset V) (a b : V → K) : Prop :=
  ¬ ∃ T : Finset V, T.Nonempty ∧ T ⊆ S ∧ T.card < S.card ∧ ClosedWait G S T a b

structure Only (G : SimpleGraph V) (S : Finset V) (a b : V → K) (u v : V) : Prop where
  left : u ∈ S
  right : v ∈ S
  adj : G.Adj u v
  eq : b u = a v
  unique : ∀ x ∈ S, G.Adj u x → b u = a x → x = v

def Chain (G : SimpleGraph V) (S : Finset V) (a b : V → K) : Prop :=
  ∃ u v w, Only G S a b u v ∧ Only G S a b v w

variable [DecidableEq V]

def HasGroup (G : SimpleGraph V) (L : V → Finset K) (S : Finset V) (a b : V → K) :=
  ∃ W U p P c, Group G L S a b W U p P c

/-- Precise structural obligation on all induced vertex sets. It does not
require any hypothesis about which vertices a maximum matching can miss. -/
def HasGroups (G : SimpleGraph V) [DecidableRel G.Adj] (K : Type) :=
  ∀ (S : Finset V) (L : V → Finset K) (a b : V → K),
    2 ≤ S.card → Wide G L S → Legal G L S a → Legal G L S b →
    StrongWait G S a b → ¬ Chain G S a b → ¬ Chain G S b a →
    HasGroup G L S a b ∨ HasGroup G L S b a

theorem paintOne (ha : Legal G L S a) (hu : u ∈ S) {c : K}
    (hc : c ∈ L u) (hne : c ≠ a u) (safe : ∀ x ∈ S, G.Adj u x → c ≠ a x) :
    Route G L S a (Function.update a u c) 1 := by
  have hi : Independent G {u} := by
    intro x hx y hy
    simp only [mem_singleton] at hx hy
    subst x y
    exact G.loopless.irrefl u
  have hr : Route G L S a (paint {u} a (fun _ => c)) ({u} : Finset V).card := by
    apply paintRoute ha (singleton_subset_iff.mpr hu) hi
    intro x hx
    rw [mem_singleton.mp hx]
    exact ⟨hc,hne,fun v hv _ => safe v hv⟩
  have eq : paint {u} a (fun _ => c) = Function.update a u c := by
    funext x
    simp [paint,Function.update_apply]
  simpa [eq] using hr

variable [DecidableRel G.Adj] [DecidableEq K]

omit [DecidableEq V] in
theorem spareNow (hw : Wide G L S) (hu : u ∈ S) (a : V → K) :
    ∃ c ∈ L u, c ≠ a u ∧ ∀ v ∈ S, G.Adj u v → c ≠ a v := by
  let F := (S.filter (G.Adj u)).image a
  have hi : F.card ≤ (S.filter (G.Adj u)).card := card_image_le
  have hc : (insert (a u) F).card < (L u).card := by
    have := card_insert_le (a u) F
    have := hw u hu
    omega
  obtain ⟨c,hc1,hc2⟩ := exists_mem_notMem_of_card_lt_card hc
  refine ⟨c,hc1,fun e => hc2 (mem_insert.mpr (.inl e)),?_⟩
  intro v hv e eq
  exact hc2 (mem_insert_of_mem (mem_image.mpr ⟨v,mem_filter.mpr ⟨hv,e⟩,eq.symm⟩))

/-- The three moves in the chain reduction, allowing w = u. -/
theorem settleChain (hw : Wide G L S) (ha : Legal G L S a) (hb : Legal G L S b)
    (h : Only G S a b u v) (k : Only G S a b v w) :
    ∃ x, Route G L S a x 3 ∧ x u = b u ∧ x v = b v := by
  obtain ⟨d,hd,hn,hs⟩ := spareNow hw k.right a
  let x := Function.update a w d
  have r : Route G L S a x 1 := paintOne ha k.right hd hn hs
  have xv : x v = a v := Function.update_of_ne k.adj.ne _ _
  have safeV (t : V) (ht : t ∈ S) (e : G.Adj v t) : b v ≠ x t := by
    by_cases eq : t = w
    · subst t
      simpa [x,k.eq] using hn.symm
    · rw [show x t = a t from Function.update_of_ne eq _ _]
      exact fun he => eq (k.unique t ht e he)
  have nv : b v ≠ x v := by rw [xv,k.eq]; exact (ha.2 _ h.right _ k.right k.adj).symm
  let y := Function.update x v (b v)
  have s : Route G L S x y 1 := paintOne r.reverse.start h.right (hb.1 _ h.right) nv safeV
  have yu : y u = x u := Function.update_of_ne h.adj.ne _ _
  have nu : b u ≠ y u := by
    rw [yu,h.eq,← xv]
    exact (r.reverse.start.2 _ h.left _ h.right h.adj).symm
  have safeU (t : V) (ht : t ∈ S) (e : G.Adj u t) : b u ≠ y t := by
    by_cases eq : t = v
    · subst t
      simpa [y] using hb.2 _ h.left _ h.right e
    · rw [show y t = x t from Function.update_of_ne eq _ _]
      by_cases eq' : t = w
      · subst t
        simpa [x,h.eq] using (hs v h.right k.adj.symm).symm
      · rw [show x t = a t from Function.update_of_ne eq' _ _]
        exact fun he => eq (h.unique t ht e he)
  have t := paintOne s.reverse.start h.left (hb.1 _ h.left) nu safeU
  exact ⟨_,(r.join s).join t,by simp,by simp [h.adj.ne.symm,y]⟩

variable [Fintype V]

theorem chainPayment (hw : Wide G L S) (ha : Legal G L S a) (hb : Legal G L S b)
    (ho : ∀ v ∉ S, a v = b v) (ih : Smaller G S K) (ch : Chain G S a b) :
    Paid G L S a b := by
  obtain ⟨u,v,w,h,k⟩ := ch
  obtain ⟨x,r,hu,hv⟩ := settleChain hw ha hb h k
  have hn := h.adj.ne
  have hd : ({u,v} : Finset V) ⊆ S := by
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact h.left
    · rw [mem_singleton.mp ht]; exact h.right
  have hm : Matches G {u,v} (Equiv.swap u v) := by
    refine ⟨Equiv.swap_apply_self u v,?_⟩
    intro t ht
    by_cases htu : t = u
    · subst t
      simpa using h.adj
    by_cases htv : t = v
    · subst t
      simpa using h.adj.symm
    exact (ht (Equiv.swap_apply_of_ne_of_ne htu htv)).elim
  have supp : support (Equiv.swap u v) = {u,v} := by
    ext t
    by_cases htu : t = u
    · subst t
      simp [support,hn.symm]
    by_cases htv : t = v
    · subst t
      simp [support,hn]
    simp [support,htu,htv,Equiv.swap_apply_of_ne_of_ne htu htv]
  apply retire hw ho ih hd (by simp) hm r (.nil hb)
  · simp [hu,hv]
  · simp [supp,hn]

/-- Solve a proper closed set of waits and then its complement. -/
theorem splitPayment (hw : Wide G L S) (ha : Legal G L S a) (hb : Legal G L S b)
    (ho : ∀ v ∉ S, a v = b v) (ih : Smaller G S K) (ht : T.Nonempty)
    (sub : T ⊆ S) (lt : T.card < S.card) (sink : ClosedWait G S T a b) :
    Paid G L S a b := by
  let x := paint T a b
  have hx : Legal G L S x := by
    constructor
    · intro v hv
      by_cases h : v ∈ T
      · simpa [x,paint,h] using hb.1 v hv
      · simpa [x,paint,h] using ha.1 v hv
    · intro u hu v hv e
      by_cases h : u ∈ T
      · by_cases k : v ∈ T
        · simpa [x,paint,h,k] using hb.2 u hu v hv e
        · simp [x,paint,h,k]
          exact fun he => k (sink u h v hv e he)
      · by_cases k : v ∈ T
        · simp [x,paint,h,k]
          exact fun he => h (sink v k u hu e.symm he.symm)
        · simpa [x,paint,h,k] using ha.2 u hu v hv e
  have eq (v : V) (hv : v ∉ T) : x v = a v := by simp [x,paint,hv]
  have ht' : S \ (S \ T) = T := by
    ext v
    simp only [mem_sdiff]
    exact ⟨fun h => Classical.byContradiction fun hn => h.2 ⟨h.1,hn⟩,fun h => ⟨sub h,fun k => k.2 h⟩⟩
  have small := ih (S \ (S \ T)) (by rwa [ht']) sdiff_subset _ a x
    (hw.trim sdiff_subset a) (ha.restrict sdiff_subset (fun _ _ => rfl))
    (hx.restrict sdiff_subset (fun v hv => eq v (mem_sdiff.mp hv).2))
    (by rw [ht']; exact fun v hv => (eq v hv).symm)
  obtain ⟨m,M,r,hm,cost⟩ := small
  have full := r.restore ha (fun _ _ => rfl)
  rw [ht'] at hm cost
  exact retire hw ho ih sub ht hm full (.nil hb) (by intro v hv; simp [x,paint,hv]) cost

omit [DecidableRel G.Adj] [DecidableEq K] in
theorem Paid.reverse (h : Paid G L S a b) : Paid G L S b a := by
  obtain ⟨m,M,r,hm,hb⟩ := h
  exact ⟨m,M,r.reverse,hm,hb⟩

omit [DecidableRel G.Adj] [DecidableEq K] in
theorem smallOrder (ha : Legal G L S a) (hb : Legal G L S b)
    (ho : ∀ v ∉ S, a v = b v) (hs : S.card ≤ 1) : Paid G L S a b := by
  have hm : Matches G S id := ⟨fun _ => rfl,fun _ hn => (hn rfl).elim⟩
  by_cases eq : a = b
  · subst b
    exact ⟨0,id,.nil ha,hm,by omega⟩
  obtain ⟨v,hv⟩ := Function.ne_iff.mp eq
  have hv' : v ∈ S := Classical.byContradiction fun hn => hv (ho v hn)
  have pos := card_pos.mpr (show S.Nonempty from ⟨v,hv'⟩)
  have st : Step S a b := by
    refine ⟨v,hv',hv,?_⟩
    intro u hu
    exact ho u fun h => hu (card_le_one.mp hs u h v hv')
  exact ⟨1,id,.cons ha st (.nil hb),hm,by omega⟩

/-- All branches of the induction except the structural group existence argument. -/
theorem paidOfGroups (hg : HasGroups G K) (S : Finset V) (L : V → Finset K)
    (a b : V → K) (hw : Wide G L S) (ha : Legal G L S a) (hb : Legal G L S b)
    (ho : ∀ v ∉ S, a v = b v) : Paid G L S a b := by
  induction S using Finset.strongInductionOn generalizing L a b with
  | _ S smaller =>
    have ih : Smaller G S K := by
      intro T lt sub
      exact smaller T ((ssubset_iff_of_subset sub).mpr (exists_mem_notMem_of_card_lt_card lt))
    by_cases hs : 2 ≤ S.card
    · by_cases hd : StrongWait G S a b
      · have rev : ∀ v ∉ S, b v = a v := fun v hv => (ho v hv).symm
        by_cases ch : Chain G S a b
        · exact chainPayment hw ha hb ho ih ch
        by_cases ch' : Chain G S b a
        · exact (chainPayment hw hb ha rev ih ch').reverse
        rcases hg S L a b hs hw ha hb hd ch ch' with
          ⟨W,U,p,P,c,h⟩ | ⟨W,U,p,P,c,h⟩
        · exact payment hw ha hb ho ih h
        · exact (payment hw hb ha rev ih h).reverse
      · obtain ⟨T,ht,sub,lt,h⟩ := Classical.byContradiction (fun hn => hd hn)
        exact splitPayment hw ha hb ho ih ht sub lt h
    · exact smallOrder ha hb ho (by omega)

def Circular {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ p : Equiv.Perm (Fin n), ∀ a b c d : Fin n, a < b → b < c → c < d →
    G.Adj (p a) (p c) → ¬ G.Adj (p b) (p d)

/-- An arbitrary finite palette suffices since only finitely many list entries
are needed. The upper inequality on moved vertices is the one in the target.
Walk states here additionally respect the lists. -/
def OuterplanarListBound : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], Circular G →
    ∀ μ : ℕ, (∀ M : Fin n → Fin n, Function.Involutive M →
      (∀ v, M v ≠ v → G.Adj v (M v)) → (univ.filter fun v => M v ≠ v).card ≤ 2*μ) →
    ∀ (k : ℕ) (L : Fin n → Finset (Fin k)), (∀ v, G.degree v + 2 ≤ (L v).card) →
    ∀ a b, Legal G L univ a → Legal G L univ b →
      ∃ m, m ≤ n+μ ∧ Route G L univ a b m

def OuterplanarGroups : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], Circular G →
    ∀ k : ℕ, HasGroups G (Fin k)

theorem listBoundOfGroups (hg : OuterplanarGroups) : OuterplanarListBound := by
  intro n G inst hc μ hm k L hw a b ha hb
  have wide : Wide G L univ := by
    intro v _
    have eq : univ.filter (G.Adj v) = G.neighborFinset v := by ext; simp
    rw [eq,SimpleGraph.card_neighborFinset_eq_degree]
    exact hw v
  obtain ⟨m,M,r,hM,le⟩ := paidOfGroups (hg n G hc k) univ L a b wide ha hb (by simp)
  have bound : (support M).card ≤ 2*μ := hm M hM.1 fun v hv => (hM.2 v hv).2
  rw [card_univ, Fintype.card_fin] at le
  exact ⟨m,by omega,r⟩

/-- The ordinary-colouring upper half, with the frozen walk convention. -/
theorem ordinaryUpperOfGroups (hg : OuterplanarGroups)
    (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hc : Circular G)
    (μ : ℕ) (hm : ∀ M : Fin n → Fin n, (Function.Involutive M ∧
      ∀ v, M v ≠ v → G.Adj v (M v)) → (univ.filter fun v => M v ≠ v).card ≤ 2*μ)
    (k : ℕ) (hk : G.maxDegree + 2 ≤ k) (a b : Fin n → Fin k)
    (ha : ∀ u v, G.Adj u v → a u ≠ a v) (hb : ∀ u v, G.Adj u v → b u ≠ b v) :
    ∃ m, m ≤ n + μ ∧ ∃ f : Fin (m+1) → Fin n → Fin k,
      f 0 = a ∧ f (Fin.last m) = b ∧ (∀ i u v, G.Adj u v → f i u ≠ f i v) ∧
      ∀ i : Fin m, ∃! v, f i.castSucc v ≠ f i.succ v := by
  have hw (v : Fin n) : G.degree v + 2 ≤ (univ : Finset (Fin k)).card := by
    rw [card_univ,Fintype.card_fin]
    exact (Nat.add_le_add_right (G.degree_le_maxDegree v) 2).trans hk
  obtain ⟨m,le,r⟩ := listBoundOfGroups hg n G hc μ (fun M h e => hm M ⟨h,e⟩) k
    (fun _ => univ) hw a b ⟨by simp,fun u _ v _ => ha u v⟩ ⟨by simp,fun u _ v _ => hb u v⟩
  exact ⟨m,le,toFrozenWalk r⟩

/-- Count colours seen on the neighbours, excluding the two at w itself. -/
def otherColours (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (a b : V → K) (w : V) :=
  let N := S.filter (G.Adj w)
  (N.image a ∪ N.image b) \ {a w,b w}

/-- A purely graph-theoretic sufficient condition. There is no matching,
list or chosen spare in this predicate. -/
def Boundary (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (a b : V → K) :=
  ∃ (W U : Finset V) (c : K), W.Nonempty ∧ W ∪ U ⊆ S ∧ Disjoint W U ∧ W.card ≤ U.card ∧
    (∀ w ∈ W, a w = c ∧ (otherColours G S a b w).card < (S.filter (G.Adj w)).card) ∧
    (∀ u ∈ U, (∃ w ∈ W, G.Adj u w ∧ b u = a w) ∧
      ∀ v ∈ S, G.Adj u v → b u = a v → v ∈ W)

omit [Fintype V] [DecidableEq V] in
theorem spareOfFew (hw : Wide G L S) (hv : v ∈ S)
    (few : (otherColours G S a b v).card < (S.filter (G.Adj v)).card) :
    ∃ d ∈ L v, d ≠ a v ∧ d ≠ b v ∧ ∀ x ∈ S, G.Adj v x → d ≠ a x ∧ d ≠ b x := by
  let N := S.filter (G.Adj v)
  let F := otherColours G S a b v
  let P : Finset K := {a v, b v}
  have bound : P.card ≤ 2 := by
    by_cases h : a v = b v
    · simp [P,h]
    · simp [P,h]
  have lt : (F ∪ P).card < (L v).card := by
    have := card_union_le F P
    have := hw v hv
    change F.card < _ at few
    omega
  obtain ⟨d,hd,hne⟩ := exists_mem_notMem_of_card_lt_card lt
  have np : d ∉ P := fun h => hne (mem_union_right F h)
  have nf : d ∉ N.image a ∪ N.image b :=
    fun h => hne (mem_union_left P (mem_sdiff.mpr ⟨h,np⟩))
  simp only [P,mem_insert,mem_singleton,not_or] at np
  refine ⟨d,hd,np.1,np.2,?_⟩
  intro x hx e
  have hn : x ∈ N := mem_filter.mpr ⟨hx,e⟩
  exact ⟨fun he => nf (mem_union_left _ (mem_image.mpr ⟨x,hn,he.symm⟩)),
    fun he => nf (mem_union_right _ (mem_image.mpr ⟨x,hn,he.symm⟩))⟩

omit [Fintype V] in
theorem Boundary.group (h : Boundary G S a b) (hw : Wide G L S) : HasGroup G L S a b := by
  obtain ⟨W,U,c,ne,sub,sep,size,few,wait⟩ := h
  have choices (w : W) := spareOfFew hw (sub (mem_union_left U w.property)) (few w w.property).2
  choose d hd using choices
  let p := fun v => if h : v ∈ W then d ⟨v,h⟩ else a v
  have good (w : V) (h : w ∈ W) : p w ∈ L w ∧ p w ≠ a w ∧ p w ≠ b w ∧
      ∀ v ∈ S, G.Adj w v → p w ≠ a v ∧ p w ≠ b v := by
    simpa [p,h] using hd ⟨w,h⟩
  obtain ⟨T,R,P,_,_,g⟩ := groupOfCount ne sub sep size (fun w h => (few w h).1) good wait
  exact ⟨T,R,p,P,c,g⟩

/-- The remaining boundary assertion for circular noncrossing orders. -/
def OuterplanarBoundary : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], Circular G →
    ∀ (k : ℕ) (S : Finset (Fin n)) (a b : Fin n → Fin k), 2 ≤ S.card →
      (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → a u ≠ a v) →
      (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → b u ≠ b v) →
      StrongWait G S a b → ¬ Chain G S a b → ¬ Chain G S b a →
      Boundary G S a b ∨ Boundary G S b a

theorem groupsOfBoundary (h : OuterplanarBoundary) : OuterplanarGroups := by
  intro n G inst hc k S L a b hs hw ha hb strong ch ch'
  exact (h n G hc k S a b hs ha.2 hb.2 strong ch ch').imp
    (fun g => g.group hw) (fun g => g.group hw)

theorem listBoundOfBoundary (h : OuterplanarBoundary) : OuterplanarListBound :=
  listBoundOfGroups (groupsOfBoundary h)

end AutoMath.OuterplanarRecolouring
