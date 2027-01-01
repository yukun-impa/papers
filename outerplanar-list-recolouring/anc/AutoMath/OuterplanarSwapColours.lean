import Mathlib

/-!
# Endpoints exchanging colours on a matching

The endpoint construction for the outerplanar case of Cambie, Cames van
Batenburg and Cranston, Proposition 3(3). We use the circular order directly.
No connectedness or maximality is required.
-/

namespace AutoMath.OuterplanarRecolouring

open Finset

namespace SwapColours

variable {V : Type*} {G : SimpleGraph V} {S : Finset V} {M : V → V} {k : ℕ}

/-- Minimize span only among edges skipping a member of S. The skipped vertex
has at most one neighbour on each side, even when the ranks have gaps. -/
theorem lowDegree [DecidableRel G.Adj] (r : V → ℕ) (inj : Function.Injective r)
    (nc : ∀ a b c d, r a < r b → r b < r c → r c < r d → G.Adj a c → ¬ G.Adj b d)
    (ne : S.Nonempty) : ∃ x ∈ S, (S.filter (G.Adj x)).card ≤ 2 := by
  classical
  let skips (d : ℕ) := ∃ a ∈ S, ∃ x ∈ S, ∃ b ∈ S,
    r a < r x ∧ r x < r b ∧ G.Adj a b ∧ r b - r a = d
  have consecutive : ∃ x ∈ S, ∀ y ∈ S, G.Adj x y → ∀ z ∈ S,
      ¬ (r x < r z ∧ r z < r y) ∧ ¬ (r y < r z ∧ r z < r x) := by
    by_cases h : ∃ d, skips d
    · obtain ⟨a, ha, x, hx, b, hb, ax, xb, ab, span⟩ := Nat.find_spec h
      refine ⟨x, hx, ?_⟩
      intro y hy xy z hz
      have ay := le_of_not_gt fun ya => nc y a x b ya ax xb xy.symm ab
      have yb := le_of_not_gt fun by' => nc a x b y ax xb by' ab xy
      constructor
      · rintro ⟨xz, zy⟩
        have : Nat.find h ≤ r y - r x := Nat.find_min' h ⟨x, hx, z, hz, y, hy, xz, zy, xy, rfl⟩
        omega
      · rintro ⟨yz, zx⟩
        have : Nat.find h ≤ r x - r y :=
          Nat.find_min' h ⟨y, hy, z, hz, x, hx, yz, zx, xy.symm, rfl⟩
        omega
    · obtain ⟨x, hx⟩ := ne
      refine ⟨x, hx, ?_⟩
      intro y hy xy z hz
      exact ⟨fun ⟨xz, zy⟩ => h ⟨_, x, hx, z, hz, y, hy, xz, zy, xy, rfl⟩,
        fun ⟨yz, zx⟩ => h ⟨_, y, hy, z, hz, x, hx, yz, zx, xy.symm, rfl⟩⟩
  obtain ⟨x, hx, step⟩ := consecutive
  -- Two neighbours on the same side would force one edge to skip the other.
  suffices (S.filter (G.Adj x)).card ≤ (univ : Finset Bool).card from ⟨x, hx, by simpa⟩
  apply card_le_card_of_injOn (fun y => decide (r y < r x)) (fun _ _ => mem_univ _)
  intro y hy z hz eq
  obtain ⟨hy, xy⟩ := mem_filter.mp hy
  obtain ⟨hz, xz⟩ := mem_filter.mp hz
  apply inj
  have same : r y < r x ↔ r z < r x := decide_eq_decide.mp eq
  have := inj.ne xy.ne
  have := inj.ne xz.ne
  have := step y hy xy z hz
  have := step z hz xz y hy
  omega

/-- Only pairs with both ends in S impose a swap. This also makes sense
halfway through restoring a pair. -/
private structure On (G : SimpleGraph V) (M : V → V) (S : Finset V)
    (a b : V → Fin k) : Prop where
  proper : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → a x ≠ a y ∧ b x ≠ b y
  different : ∀ x ∈ S, a x ≠ b x
  swap : ∀ x ∈ S, ∀ y ∈ S, M x = y → x ≠ y → b x = a y

variable {u v : V} {a b : V → Fin k}

/-- A single insertion checks both directions of every new constraint. -/
private theorem On.extend [DecidableEq V] (h : On G M S a b) (inv : Function.Involutive M)
    (hu : u ∉ S) {c d : Fin k} (diff : c ≠ d)
    (safe : ∀ y ∈ S, G.Adj u y → c ≠ a y ∧ d ≠ b y)
    (paired : ∀ y ∈ S, M u = y → c = b y ∧ d = a y) :
    On G M (insert u S) (Function.update a u c) (Function.update b u d) := by
  have old (x : V) (hx : x ∈ S) : x ≠ u := fun eq => hu (eq ▸ hx)
  constructor
  · intro x hx y hy e
    by_cases xu : x = u
    · subst x
      have yu := e.ne.symm
      simpa [yu] using safe y ((mem_insert.mp hy).resolve_left yu) e
    have hx := (mem_insert.mp hx).resolve_left xu
    by_cases yu : y = u
    · subst y
      obtain ⟨p, q⟩ := safe x hx e.symm
      simpa [xu] using And.intro p.symm q.symm
    simpa [xu, yu] using h.proper x hx y ((mem_insert.mp hy).resolve_left yu) e
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · simpa using diff
    · simpa [old x hx] using h.different x hx
  · intro x hx y hy xy ne
    by_cases xu : x = u
    · subst x
      simpa [ne.symm] using (paired y ((mem_insert.mp hy).resolve_left ne.symm) xy).2
    have hx := (mem_insert.mp hx).resolve_left xu
    by_cases yu : y = u
    · rw [yu] at xy ⊢
      have ux : M u = x := by rw [← xy, inv x]
      simpa [xu] using (paired x hx ux).1.symm
    simpa [xu, yu] using h.swap x hx y ((mem_insert.mp hy).resolve_left yu) xy ne

/-- The second choice has to avoid one extra colour. -/
private theorem chooseTwo {A B : Finset (Fin k)} (ha : A.card + 2 ≤ k) (hb : B.card + 2 ≤ k) :
    ∃ c d, c ∉ A ∧ d ∉ B ∧ c ≠ d := by
  have size : (univ : Finset (Fin k)).card = k := by simp
  obtain ⟨c, _, hc⟩ := exists_mem_notMem_of_card_lt_card
    (show A.card < (univ : Finset (Fin k)).card by omega)
  have := card_insert_le c B
  obtain ⟨d, _, hd⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert c B).card < (univ : Finset (Fin k)).card by omega)
  exact ⟨c, d, hc, fun h => hd (mem_insert_of_mem h), fun e => hd (mem_insert.mpr (.inl e.symm))⟩

variable [DecidableRel G.Adj]

private def seen (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (u : V)
    (a : V → Fin k) := (S.filter (G.Adj u)).image a

private theorem avoid {c : Fin k} (hc : c ∉ seen G S u a) (hv : v ∈ S)
    (uv : G.Adj u v) : c ≠ a v :=
  fun eq => hc (mem_image.mpr ⟨v, mem_filter.mpr ⟨hv, uv⟩, eq.symm⟩)

variable [Fintype V]

private theorem degree_bound (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (u : V) :
    (S.filter (G.Adj u)).card ≤ G.maxDegree := by
  refine (card_le_card (t := G.neighborFinset u) ?_).trans (G.degree_le_maxDegree u)
  intro x hx
  exact (G.mem_neighborFinset u x).mpr (mem_filter.mp hx).2

variable [DecidableEq V]

private theorem restoreSingle (h : On G M S a b) (inv : Function.Involutive M)
    (hk : G.maxDegree + 2 ≤ k) (hu : u ∉ S) (free : M u ∉ S) :
    ∃ a b : V → Fin k, On G M (insert u S) a b := by
  have bound (f : V → Fin k) : (seen G S u f).card + 2 ≤ k :=
    (Nat.add_le_add_right (card_image_le.trans (degree_bound G S u)) 2).trans hk
  obtain ⟨c, d, hc, hd, diff⟩ := chooseTwo (bound a) (bound b)
  refine ⟨_, _, h.extend inv hu diff ?_ ?_⟩
  · exact fun y hy e => ⟨avoid hc hy e, avoid hd hy e⟩
  · exact fun y hy eq => (free (eq.symm ▸ hy)).elim

/-- The two orientations can have different forbidden sets. Colour u with
(c,d), then v with (d,c). The edge between them costs only the inequality. -/
private theorem restorePair (h : On G M S a b) (inv : Function.Involutive M)
    (hk : G.maxDegree + 2 ≤ k) (hu : u ∉ S) (hv : v ∉ S) (uv : u ≠ v) (mate : M u = v)
    (few : (S.filter (G.Adj u)).card + (S.filter (G.Adj v)).card ≤ G.maxDegree) :
    ∃ a b : V → Fin k, On G M (insert v (insert u S)) a b := by
  have bound (f g : V → Fin k) : (seen G S u f ∪ seen G S v g).card + 2 ≤ k := by
    have le := (card_union_le (seen G S u f) (seen G S v g)).trans
      (Nat.add_le_add card_image_le card_image_le)
    exact (Nat.add_le_add_right (le.trans few) 2).trans hk
  obtain ⟨c, d, hc, hd, diff⟩ := chooseTwo (bound a b) (bound b a)
  rw [mem_union, not_or] at hc hd
  have first := h.extend inv hu diff
    (fun y hy e => ⟨avoid hc.1 hy e, avoid hd.1 hy e⟩)
    (fun y hy eq => (hv ((eq.symm.trans mate) ▸ hy)).elim)
  refine ⟨_, _, first.extend inv (by simp [uv.symm, hv]) diff.symm ?_ ?_⟩
  · intro y hy e
    rcases mem_insert.mp hy with rfl | hy
    · simp [diff, diff.symm]
    · have yu : y ≠ u := fun eq => hu (eq ▸ hy)
      simpa [yu] using And.intro (avoid hd.2 hy e) (avoid hc.2 hy e)
  · intro y _ eq
    have vu : M v = u := by rw [← mate, inv u]
    rw [← eq, vu]
    simp

/-- Delete unmatched vertices first. The only sets that need a low-degree
vertex are nonempty unions of matched pairs. -/
private theorem build (inv : Function.Involutive M) (edges : ∀ x, M x ≠ x → G.Adj x (M x))
    (hk : G.maxDegree + 2 ≤ k)
    (low : ∀ T : Finset V, T.Nonempty → (∀ x ∈ T, M x ∈ T.erase x) →
      ∃ x ∈ T, (T.filter (G.Adj x)).card ≤ 2)
    (S : Finset V) : ∃ a b : V → Fin k, On G M S a b := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases ne : S.Nonempty
    · by_cases free : ∃ x ∈ S, M x ∉ S.erase x
      · obtain ⟨x, hx, out⟩ := free
        obtain ⟨a, b, h⟩ := ih (S.erase x) (erase_ssubset hx)
        rw [← insert_erase hx]
        exact restoreSingle h inv hk (notMem_erase x S) out
      push Not at free
      obtain ⟨u, hu, small⟩ := low S ne free
      let v := M u
      have hv : v ∈ S.erase u := free u hu
      have vu := (mem_erase.mp hv).1
      have e : G.Adj u v := edges u vu
      let T := (S.erase u).erase v
      have sub : T ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
      have goneU : u ∉ T := fun m => notMem_erase u S (mem_of_mem_erase m)
      have goneV : v ∉ T := notMem_erase _ _
      obtain ⟨a, b, h⟩ := ih T (ssubset_iff_exists_subset_erase.mpr ⟨u, hu, erase_subset _ _⟩)
      -- At u at most one old neighbour remains. At v at most Δ - 1 remain.
      have loss {x y : V} (hy : y ∈ S) (gone : y ∉ T) (xy : G.Adj x y) :
          (T.filter (G.Adj x)).card < (S.filter (G.Adj x)).card := by
        apply card_lt_card
        exact ⟨filter_subset_filter _ sub, fun back =>
          gone (mem_filter.mp (back (mem_filter.mpr ⟨hy, xy⟩))).1⟩
      have few : (T.filter (G.Adj u)).card + (T.filter (G.Adj v)).card ≤ G.maxDegree := by
        have := loss (mem_of_mem_erase hv) goneV e
        have := (loss hu goneU e.symm).trans_le (degree_bound G S v)
        omega
      have eq : insert v (insert u T) = S := by
        rw [insert_comm, show insert v T = S.erase u from insert_erase hv, insert_erase hu]
      rw [← eq]
      exact restorePair h inv hk goneU goneV vu.symm rfl few
    · rw [not_nonempty_iff_eq_empty.mp ne]
      let f : V → Fin k := fun _ => ⟨0, by omega⟩
      exact ⟨f, f, by constructor <;> simp⟩

end SwapColours

/-- For the circular order and matching of the frozen statement, construct
proper endpoints differing everywhere and swapping on each matched edge. -/
theorem swapColours {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (order : ∃ p : Equiv.Perm (Fin n), ∀ a b c d : Fin n, a < b → b < c → c < d →
      G.Adj (p a) (p c) → ¬ G.Adj (p b) (p d))
    {M : Fin n → Fin n} (matching : Function.Involutive M ∧ ∀ v, M v ≠ v → G.Adj v (M v))
    {k : ℕ} (hk : G.maxDegree + 2 ≤ k) :
    ∃ a b : Fin n → Fin k, (∀ u v, G.Adj u v → a u ≠ a v) ∧
      (∀ u v, G.Adj u v → b u ≠ b v) ∧ (∀ v, a v ≠ b v) ∧
      ∀ v, M v ≠ v → b v = a (M v) ∧ b (M v) = a v := by
  obtain ⟨p, hp⟩ := order
  -- The frozen permutation sends positions to vertices.
  let r := fun x => (p.symm x).val
  have nc : ∀ x y z w, r x < r y → r y < r z → r z < r w → G.Adj x z → ¬ G.Adj y w := by
    intro x y z w xy yz zw xz yw
    exact hp (p.symm x) (p.symm y) (p.symm z) (p.symm w) xy yz zw
      (by simpa using xz) (by simpa using yw)
  obtain ⟨a, b, h⟩ := SwapColours.build matching.1 matching.2 hk
    (fun _ ne _ => SwapColours.lowDegree r (Fin.val_injective.comp p.symm.injective) nc ne) univ
  have proper (u v : Fin n) := h.proper u (mem_univ _) v (mem_univ _)
  refine ⟨a, b, fun u v e => (proper u v e).1, fun u v e => (proper u v e).2,
    fun v => h.different v (mem_univ _), ?_⟩
  intro v hv
  exact ⟨h.swap v (mem_univ _) _ (mem_univ _) rfl hv.symm,
    h.swap _ (mem_univ _) v (mem_univ _) (matching.1 v) hv⟩

namespace SwapColours.Checks

/-- The two empty colourings coincide as functions. -/
private theorem empty :
    ∃ a b : Fin 0 → Fin 2, a = b ∧ ∀ v, a v ≠ b v := by
  obtain ⟨a, b, _, _, diff, _⟩ := swapColours (G := ⊥) (M := id) (n := 0) (k := 2)
    ⟨Equiv.refl _, fun x => Fin.elim0 x⟩ ⟨fun _ => rfl, fun x => Fin.elim0 x⟩ (by simp)
  exact ⟨a, b, funext fun x => Fin.elim0 x, diff⟩

private abbrev diamond : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun i _ => i = 0 ∨ i = 1

local instance : DecidableRel diamond.Adj := fun _ _ => inferInstance

/-- Boundary 0-2-1-3-0 with diagonal 0-1. The identity order would cross
the two matching edges. -/
private theorem quadrilateral :
    ∃ a b : Fin 4 → Fin 5, (∀ x y, diamond.Adj x y → a x ≠ a y) ∧
      (∀ x y, diamond.Adj x y → b x ≠ b y) ∧ (∀ x, a x ≠ b x) ∧
      (b 0 = a 2 ∧ b 2 = a 0) ∧ (b 1 = a 3 ∧ b 3 = a 1) := by
  let M : Fin 4 → Fin 4 := ![2, 3, 0, 1]
  have bound : diamond.maxDegree < 4 := by simpa using diamond.maxDegree_lt_card_verts
  obtain ⟨a, b, pa, pb, diff, swap⟩ := swapColours (G := diamond) (M := M) (k := 5)
    ⟨Equiv.swap 1 2, by decide⟩ ⟨by unfold Function.Involutive; decide, by decide⟩ (by omega)
  exact ⟨a, b, pa, pb, diff, swap 0 (by decide), swap 1 (by decide)⟩

private abbrev hubGraph : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun i j =>
    (i = 0 ∧ j ≠ 4) ∨ (i = 1 ∧ j = 2) ∨ (i = 4 ∧ j = 5)

local instance : DecidableRel hubGraph.Adj := fun _ _ => inferInstance

/-- The unmatched centre 0 has degree four. Its neighbour 3 is also
unmatched. Removing both leaves two disjoint edges with a rank gap. -/
private theorem fixedCentre :
    hubGraph.degree 0 = 4 ∧ hubGraph.maxDegree = 4 ∧
    ∃ a b : Fin 6 → Fin 6, (∀ x y, hubGraph.Adj x y → a x ≠ a y) ∧
      (∀ x y, hubGraph.Adj x y → b x ≠ b y) ∧ (∀ x, a x ≠ b x) ∧
      (b 1 = a 2 ∧ b 2 = a 1) ∧ (b 4 = a 5 ∧ b 5 = a 4) := by
  let M : Fin 6 → Fin 6 := ![0, 2, 1, 3, 5, 4]
  have centre : hubGraph.degree 0 = 4 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    decide
  have maximum : hubGraph.maxDegree = 4 := by
    refine le_antisymm (hubGraph.maxDegree_le_of_forall_degree_le 4 ?_)
      (centre ▸ hubGraph.degree_le_maxDegree 0)
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    fin_cases v <;> decide
  obtain ⟨a, b, pa, pb, diff, swap⟩ := swapColours (G := hubGraph) (M := M) (k := 6)
    ⟨Equiv.refl _, by
      intro i j l m ij jl lm il jm
      simp only [Equiv.refl_apply, hubGraph, SimpleGraph.fromRel_adj] at il jm
      omega⟩ ⟨by unfold Function.Involutive; decide, by decide⟩ (by omega)
  exact ⟨centre, maximum, a, b, pa, pb, diff, swap 1 (by decide), swap 4 (by decide)⟩

end SwapColours.Checks

end AutoMath.OuterplanarRecolouring
