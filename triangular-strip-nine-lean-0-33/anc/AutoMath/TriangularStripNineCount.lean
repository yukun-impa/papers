import AutoMath.TriangularStripNineDefs
import AutoMath.TriangularStripTransfer

/-!
# Width-9 weighted row transfer: weighted walk sums

For any tree `t` with `allOk t t`, `cwalks t n st` is a duplicate-free list of row
lists of length `n + 1`, accepted from state `st` (the last row is the stored
closing row, after which no interior cell is missing), and

  `lam ^ n * vOf t st ≤ vmax * Σ_{w ∈ cwalks t n st} wprod st w`

where `wprod` is the product of the edge weights `edgeW` along the walk.
This is the certificate half (step 4) of research/notes/a8c2f920f6ee.md.  Init only.
-/

namespace AutoMath.TriangularStripNine

open AutoMath.TriangularCompletionFibre
open AutoMath.TriangularStripTransfer

/-- A state `(r, m, f, h)`. -/
structure St where
  r : Nat
  m : Nat
  f : Nat
  h : Nat

def St.next (q : St) (s : Nat) : St := ⟨s, nM q.r s, nF q.r s, nH q.f s⟩

def startSt : St := ⟨0, 0, 0, 0⟩

theorem find_spec {t0 : Tree} : ∀ {t : Tree} {a b c e v comp : Nat} {cs : List Nat},
    allOk t0 t = true → t.find a b c e = some (v, comp, cs) →
      nodeOk t0 a b c e v comp cs = true := by
  intro t
  induction t with
  | leaf => intro a b c e v comp cs _ hf; simp [Tree.find] at hf
  | node l r m f h v comp cs rt ihl ihr =>
    intro a b c e v' comp' cs' hok hf
    simp only [allOk, Bool.and_eq_true] at hok
    simp only [Tree.find] at hf
    split at hf
    · rename_i he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      cases hf
      exact hok.1.1
    · split at hf
      · exact ihl hok.1.2 hf
      · exact ihr hok.2 hf

structure NodeFacts (t : Tree) (q : St) (v comp : Nat) (cs : List Nat) : Prop where
  sorted : sortedLt cs = true
  succ : ∀ s ∈ cs, stepOk q.r q.m s = true ∧
    inTree t s (nM q.r s) (nF q.r s) (nH q.f s) = true
  compOk : stepOk q.r q.m comp = true
  compEnd : nM q.r comp &&& interiorM = 0
  growth : lam * v ≤ sumV t q.r q.m q.f q.h cs
  le_max : v ≤ vmax
  pos : 1 ≤ v

theorem nodeOk_facts {t : Tree} {q : St} {v comp : Nat} {cs : List Nat}
    (h : nodeOk t q.r q.m q.f q.h v comp cs = true) : NodeFacts t q v comp cs := by
  simp only [nodeOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

def find' (t : Tree) (q : St) : Option (Nat × Nat × List Nat) := t.find q.r q.m q.f q.h

def succs (t : Tree) (q : St) : List Nat :=
  match find' t q with
  | some (_, _, cs) => cs
  | none => []

def compOf (t : Tree) (q : St) : Nat :=
  match find' t q with
  | some (_, c, _) => c
  | none => 0

def inT (t : Tree) (q : St) : Bool := inTree t q.r q.m q.f q.h

def vAt (t : Tree) (q : St) : Nat := vOf t q.r q.m q.f q.h

/-- Accepted row sequences: each row admissible, and at the end no interior cell is missing. -/
def Run : St → List Nat → Prop
  | q, [] => q.m &&& interiorM = 0
  | q, s :: w => stepOk q.r q.m s = true ∧ Run (q.next s) w

/-- Product of the edge weights along a walk. -/
def wprod : St → List Nat → Nat
  | _, [] => 1
  | q, s :: w => edgeW q.m q.f q.h s * wprod (q.next s) w

def cwalks (t : Tree) : Nat → St → List (List Nat)
  | 0, q => [[compOf t q]]
  | n + 1, q => (succs t q).flatMap (fun s => (cwalks t n (q.next s)).map (s :: ·))

theorem sortedLt_pairwise : ∀ l : List Nat, sortedLt l = true → l.Pairwise (· < ·)
  | [] , _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: l, h => by
    simp only [sortedLt, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := sortedLt_pairwise (b :: l) h.2
    refine List.Pairwise.cons ?_ ih
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact Nat.lt_trans h.1 (List.rel_of_pairwise_cons ih hx)

theorem colW_pos (s e : Nat) : 1 ≤ colW s e := by unfold colW; split <;> decide

theorem endFac_pos (m f h s e : Nat) : 1 ≤ endFac m f h s e := by
  unfold endFac; split
  · decide
  · split <;> decide

theorem edgeW_pos (m f h s : Nat) : 1 ≤ edgeW m f h s := by
  unfold edgeW
  exact Nat.mul_le_mul (Nat.mul_le_mul (colW_pos _ _) (endFac_pos _ _ _ _ _))
    (Nat.mul_le_mul (colW_pos _ _) (endFac_pos _ _ _ _ _))

theorem sumV_eq (t : Tree) (q : St) : ∀ l : List Nat,
    sumV t q.r q.m q.f q.h l = sumOver (fun s => edgeW q.m q.f q.h s * vAt t (q.next s)) l
  | [] => rfl
  | s :: l => by simp only [sumV, sumOver, sumV_eq t q l]; rfl

theorem sumOver_flatMap_cons (f : List Nat → Nat) (g : Nat → List (List Nat)) :
    ∀ l : List Nat, sumOver f (l.flatMap (fun s => (g s).map (s :: ·))) =
      sumOver (fun s => sumOver (fun w => f (s :: w)) (g s)) l
  | [] => rfl
  | s :: l => by
    simp only [List.flatMap_cons, sumOver_append, sumOver, sumOver_flatMap_cons f g l]
    congr 1
    generalize g s = L
    induction L with
    | nil => rfl
    | cons w ws ih => simp only [List.map_cons, sumOver, ih]

theorem find_of_inT {t : Tree} {q : St} (h : inT t q = true) :
    ∃ v comp cs, find' t q = some (v, comp, cs) := by
  unfold inT inTree at h
  unfold find'
  cases hf : t.find q.r q.m q.f q.h with
  | none => rw [hf] at h; cases h
  | some x => obtain ⟨v, comp, cs⟩ := x; exact ⟨v, comp, cs, rfl⟩

variable {t : Tree} (hall : allOk t t = true)
include hall

theorem facts_of_inT {q : St} (h : inT t q = true) :
    ∃ v comp cs, find' t q = some (v, comp, cs) ∧ NodeFacts t q v comp cs := by
  obtain ⟨v, comp, cs, hf⟩ := find_of_inT h
  exact ⟨v, comp, cs, hf, nodeOk_facts (find_spec hall hf)⟩

theorem cwalks_run : ∀ (n : Nat) {q : St}, inT t q = true →
    ∀ w ∈ cwalks t n q, Run q w := by
  intro n
  induction n with
  | zero =>
    intro q h w hw
    obtain ⟨v, comp, cs, hf, F⟩ := facts_of_inT hall h
    simp only [cwalks, List.mem_singleton] at hw
    subst hw
    simp only [compOf, hf, Run, St.next]
    exact ⟨F.compOk, F.compEnd⟩
  | succ n ih =>
    intro q h w hw
    obtain ⟨v, comp, cs, hf, F⟩ := facts_of_inT hall h
    simp only [cwalks, succs, hf, List.mem_flatMap, List.mem_map] at hw
    obtain ⟨s, hs, w', hw', rfl⟩ := hw
    exact ⟨(F.succ s hs).1, ih (q := q.next s) (F.succ s hs).2 w' hw'⟩

theorem cwalks_nodup : ∀ (n : Nat) (q : St), (cwalks t n q).Nodup := by
  intro n
  induction n with
  | zero => intro q; simp [cwalks]
  | succ n ih =>
    intro q
    simp only [cwalks, succs]
    split
    · rename_i v comp cs hf
      have F := nodeOk_facts (find_spec hall hf)
      have hp := sortedLt_pairwise cs F.sorted
      unfold List.Nodup
      rw [List.pairwise_flatMap]
      refine ⟨fun c _ => ?_, ?_⟩
      · rw [List.pairwise_map]
        exact (ih (q.next c)).imp (fun h e => h (List.cons.inj e).2)
      · refine hp.imp ?_
        intro a b hab x hx y hy e
        simp only [List.mem_map] at hx hy
        obtain ⟨_, _, rfl⟩ := hx
        obtain ⟨_, _, rfl⟩ := hy
        exact Nat.ne_of_lt hab (List.cons.inj e).1
    · exact List.Pairwise.nil

/-- Certificate bound on the weighted walk sum. -/
theorem cwalks_mass : ∀ (n : Nat) {q : St}, inT t q = true →
    lam ^ n * vAt t q ≤ vmax * sumOver (wprod q) (cwalks t n q) := by
  intro n
  induction n with
  | zero =>
    intro q h
    obtain ⟨v, comp, cs, hf, F⟩ := facts_of_inT hall h
    simp only [vAt, vOf, cwalks, sumOver, wprod, Nat.pow_zero, Nat.one_mul, Nat.mul_one,
      Nat.add_zero]
    unfold find' at hf
    rw [hf]
    exact Nat.le_trans F.le_max (Nat.le_mul_of_pos_right _ (edgeW_pos _ _ _ _))
  | succ n ih =>
    intro q h
    obtain ⟨v, comp, cs, hf, F⟩ := facts_of_inT hall h
    have hv : vAt t q = v := by simp only [vAt, vOf]; unfold find' at hf; rw [hf]
    rw [hv]
    simp only [cwalks, succs, hf]
    rw [sumOver_flatMap_cons]
    have g := F.growth
    rw [sumV_eq] at g
    have step : sumOver (fun s => lam ^ n * (edgeW q.m q.f q.h s * vAt t (q.next s))) cs ≤
        sumOver (fun s => vmax * sumOver (fun w => wprod q (s :: w)) (cwalks t n (q.next s))) cs := by
      apply sumOver_le
      intro s hs
      have := ih (q := q.next s) (F.succ s hs).2
      have e : sumOver (fun w => wprod q (s :: w)) (cwalks t n (q.next s)) =
          edgeW q.m q.f q.h s * sumOver (wprod (q.next s)) (cwalks t n (q.next s)) := by
        simp only [wprod]; exact sumOver_const_mul _ _ _
      rw [e, Nat.mul_left_comm, Nat.mul_left_comm vmax]
      exact Nat.mul_le_mul_left _ this
    rw [sumOver_const_mul, sumOver_const_mul] at step
    calc lam ^ (n + 1) * v = lam ^ n * (lam * v) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ lam ^ n * sumOver (fun s => edgeW q.m q.f q.h s * vAt t (q.next s)) cs :=
          Nat.mul_le_mul_left _ g
      _ ≤ _ := step

omit hall in
theorem cwalks_length (n : Nat) : ∀ {q : St} (w : List Nat), w ∈ cwalks t n q → w.length = n + 1 := by
  induction n with
  | zero => intro q w hw; simp only [cwalks, List.mem_singleton] at hw; subst hw; rfl
  | succ n ih =>
    intro q w hw
    simp only [cwalks, List.mem_flatMap, List.mem_map] at hw
    obtain ⟨c, _, w', hw', rfl⟩ := hw
    simp [ih w' hw']

end AutoMath.TriangularStripNine
