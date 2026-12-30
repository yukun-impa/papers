import AutoMath.TriangularWidthTenDefs

/-!
# Width-10 free strips: walk lists and their number

For any tree `t` passing `allOk t t`, `cwalks t n r S` is a duplicate-free list of
row lists of length `n + 1` that are accepted from state `(r, S)` (the last row is
the stored completion), and its length is at least
`pp ^ n * vOf t r S / (qq ^ n * vmax)`.  Init only.
-/

namespace AutoMath.TriangularWidthTen

theorem find_spec {t0 : Tree} : ∀ {t : Tree} {a b v comp : Nat} {cs : List Nat},
    allOk t0 t = true → t.find a b = some (v, comp, cs) → nodeOk t0 a b v comp cs = true := by
  intro t
  induction t with
  | leaf => intro a b v comp cs _ hf; simp [Tree.find] at hf
  | node l r S v comp cs rt ihl ihr =>
    intro a b v' comp' cs' h hf
    simp only [allOk, Bool.and_eq_true] at h
    simp only [Tree.find] at hf
    split at hf
    · rename_i he
      obtain ⟨rfl, rfl⟩ := he
      cases hf
      exact h.1.1
    · split at hf
      · exact ihl h.1.2 hf
      · exact ihr h.2 hf

structure NodeFacts (t : Tree) (r S v comp : Nat) (cs : List Nat) : Prop where
  sorted : sortedLt cs = true
  succ : ∀ c ∈ cs, okRow r S c = true ∧ inTree t c (nextS r c) = true
  compOk : okRow r S comp = true
  compEnd : nextS r comp = 0
  growth : pp * v ≤ qq * sumV t r cs
  le_max : v ≤ vmax
  pos : 1 ≤ v

theorem nodeOk_facts {t : Tree} {r S v comp : Nat} {cs : List Nat}
    (h : nodeOk t r S v comp cs = true) : NodeFacts t r S v comp cs := by
  simp only [nodeOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

def succs (t : Tree) (r S : Nat) : List Nat :=
  match t.find r S with
  | some (_, _, cs) => cs
  | none => []

def compOf (t : Tree) (r S : Nat) : Nat :=
  match t.find r S with
  | some (_, c, _) => c
  | none => 0

/-- Accepted row sequences: each row admissible, and the final state has `S = 0`. -/
def Run : Nat → Nat → List Nat → Prop
  | _, S, [] => S = 0
  | r, S, c :: cs => okRow r S c = true ∧ Run c (nextS r c) cs

def cwalks (t : Tree) : Nat → Nat → Nat → List (List Nat)
  | 0, r, S => [[compOf t r S]]
  | n + 1, r, S => (succs t r S).flatMap (fun c => (cwalks t n c (nextS r c)).map (c :: ·))

def lsum (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | c :: cs => f c + lsum f cs

theorem lsum_mono {f g : Nat → Nat} : ∀ {l : List Nat}, (∀ c ∈ l, f c ≤ g c) → lsum f l ≤ lsum g l
  | [], _ => Nat.le_refl _
  | c :: l, h => by
    simp only [lsum]
    exact Nat.add_le_add (h c (List.mem_cons_self ..))
      (lsum_mono (fun d hd => h d (List.mem_cons_of_mem _ hd)))

theorem lsum_mul (k : Nat) (f : Nat → Nat) : ∀ l : List Nat, lsum (fun c => k * f c) l = k * lsum f l
  | [] => by simp [lsum]
  | c :: l => by simp only [lsum, lsum_mul k f l, Nat.mul_add]

theorem sumV_eq (t : Tree) (r : Nat) : ∀ l : List Nat, sumV t r l = lsum (fun c => vOf t c (nextS r c)) l
  | [] => rfl
  | c :: l => by simp only [sumV, lsum, sumV_eq t r l]

theorem length_flatMap_cons (g : Nat → List (List Nat)) : ∀ l : List Nat,
    (l.flatMap (fun c => (g c).map (c :: ·))).length = lsum (fun c => (g c).length) l
  | [] => rfl
  | c :: l => by
    simp only [List.flatMap_cons, List.length_append, List.length_map, lsum, length_flatMap_cons g l]

theorem find_of_inTree {t : Tree} {r S : Nat} (h : inTree t r S = true) :
    ∃ v comp cs, t.find r S = some (v, comp, cs) := by
  unfold inTree at h
  cases hf : t.find r S with
  | none => rw [hf] at h; cases h
  | some x => obtain ⟨v, comp, cs⟩ := x; exact ⟨v, comp, cs, rfl⟩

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

variable {t : Tree} (hall : allOk t t = true)
include hall

theorem facts_of_inTree {r S : Nat} (h : inTree t r S = true) :
    ∃ v comp cs, t.find r S = some (v, comp, cs) ∧ NodeFacts t r S v comp cs := by
  obtain ⟨v, comp, cs, hf⟩ := find_of_inTree h
  exact ⟨v, comp, cs, hf, nodeOk_facts (find_spec hall hf)⟩

theorem cwalks_run : ∀ (n : Nat) {r S : Nat}, inTree t r S = true →
    ∀ w ∈ cwalks t n r S, Run r S w := by
  intro n
  induction n with
  | zero =>
    intro r S h w hw
    obtain ⟨v, comp, cs, hf, F⟩ := facts_of_inTree hall h
    simp only [cwalks, List.mem_singleton] at hw
    subst hw
    simp only [compOf, hf, Run]
    exact ⟨F.compOk, F.compEnd⟩
  | succ n ih =>
    intro r S h w hw
    obtain ⟨v, comp, cs, hf, F⟩ := facts_of_inTree hall h
    simp only [cwalks, succs, hf, List.mem_flatMap, List.mem_map] at hw
    obtain ⟨c, hc, w', hw', rfl⟩ := hw
    exact ⟨(F.succ c hc).1, ih (F.succ c hc).2 w' hw'⟩

theorem cwalks_nodup : ∀ (n : Nat) (r S : Nat), (cwalks t n r S).Nodup := by
  intro n
  induction n with
  | zero => intro r S; simp [cwalks]
  | succ n ih =>
    intro r S
    simp only [cwalks, succs]
    split
    · rename_i v comp cs hf
      have F := nodeOk_facts (find_spec hall hf)
      have hp := sortedLt_pairwise cs F.sorted
      unfold List.Nodup
      rw [List.pairwise_flatMap]
      refine ⟨fun c _ => ?_, ?_⟩
      · rw [List.pairwise_map]
        exact (ih c (nextS r c)).imp (fun h e => h (List.cons.inj e).2)
      · refine hp.imp ?_
        intro a b hab x hx y hy e
        simp only [List.mem_map] at hx hy
        obtain ⟨_, _, rfl⟩ := hx
        obtain ⟨_, _, rfl⟩ := hy
        exact Nat.ne_of_lt hab (List.cons.inj e).1
    · exact List.Pairwise.nil

theorem cwalks_length_le : ∀ (n : Nat) {r S : Nat}, inTree t r S = true →
    pp ^ n * vOf t r S ≤ qq ^ n * vmax * (cwalks t n r S).length := by
  intro n
  induction n with
  | zero =>
    intro r S h
    obtain ⟨v, comp, cs, hf, F⟩ := facts_of_inTree hall h
    simp only [vOf, hf, cwalks, List.length_singleton, Nat.pow_zero, Nat.one_mul, Nat.mul_one]
    exact F.le_max
  | succ n ih =>
    intro r S h
    obtain ⟨v, comp, cs, hf, F⟩ := facts_of_inTree hall h
    simp only [vOf, hf, cwalks, succs]
    rw [length_flatMap_cons]
    have g := F.growth
    rw [sumV_eq] at g
    have step : lsum (fun c => pp ^ n * vOf t c (nextS r c)) cs ≤
        lsum (fun c => qq ^ n * vmax * (cwalks t n c (nextS r c)).length) cs :=
      lsum_mono (fun c hc => ih (F.succ c hc).2)
    rw [lsum_mul, lsum_mul] at step
    calc pp ^ (n + 1) * v = pp ^ n * (pp * v) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ pp ^ n * (qq * lsum (fun c => vOf t c (nextS r c)) cs) := Nat.mul_le_mul_left _ g
      _ = qq * (pp ^ n * lsum (fun c => vOf t c (nextS r c)) cs) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (pp ^ n) qq, Nat.mul_assoc]
      _ ≤ qq * (qq ^ n * vmax * lsum (fun c => (cwalks t n c (nextS r c)).length) cs) :=
          Nat.mul_le_mul_left _ step
      _ = qq ^ (n + 1) * vmax * lsum (fun c => (cwalks t n c (nextS r c)).length) cs := by
          rw [Nat.pow_succ]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

omit hall in
theorem cwalks_length (n : Nat) : ∀ {r S : Nat} (w : List Nat), w ∈ cwalks t n r S → w.length = n + 1 := by
  induction n with
  | zero => intro r S w hw; simp only [cwalks, List.mem_singleton] at hw; subst hw; rfl
  | succ n ih =>
    intro r S w hw
    simp only [cwalks, List.mem_flatMap, List.mem_map] at hw
    obtain ⟨c, _, w', hw', rfl⟩ := hw
    simp [ih w' hw']

end AutoMath.TriangularWidthTen
