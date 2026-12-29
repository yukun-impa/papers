import AutoMath.Schur46UFixedCapsBase

/-!
# Checked input rows and reverse unit propagation for fixed Schur boards

The bit-mask proof follows CyclicNestedOddRup. As in Schur46UBoundarySmallCheck,
an input records its mathematical reason, with sites indexed from zero in the
table. The only positive inputs are disjunctions over the three colours.
-/

namespace AutoMath.Schur46U.FixedCaps

/-! ## Propositional proof rules -/

def lit (v : Nat → Prop) (L : Nat) : Prop :=
  if L % 2 = 0 then v (L / 2) else ¬ v (L / 2)

def Holds (v : Nat → Prop) (c : Nat) : Prop := ∃ L, c.testBit L = true ∧ lit v L

def bits : List Nat → Nat
  | [] => 0
  | L :: ls => (1 <<< L) ||| bits ls

def opp (L : Nat) := if L % 2 = 0 then L+1 else L-1

private theorem neg (v : Nat → Prop) (L : Nat) (h : lit v L) : ¬ lit v (opp L) := by
  unfold lit opp at *
  by_cases e : L % 2 = 0
  · simp only [e,ite_true,show (L+1)%2 ≠ 0 by omega,show (L+1)/2 = L/2 by omega,ite_false]
    simp only [e,ite_true] at h
    exact fun f => f h
  · simp only [e,ite_false] at h ⊢
    simp only [show (L-1)%2 = 0 by omega,show (L-1)/2 = L/2 by omega,ite_true]
    exact h

private theorem of_bits (v : Nat → Prop) (ls : List Nat) (h : ∃ L ∈ ls, lit v L) :
    Holds v (bits ls) := by
  obtain ⟨L,mem,hl⟩ := h
  refine ⟨L,?_,hl⟩
  induction ls with
  | nil => cases mem
  | cons x xs ih =>
    simp only [bits,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp mem with rfl | m
    · left; rw [Nat.one_shiftLeft,Nat.testBit_two_pow]; exact decide_eq_true rfl
    · exact Or.inr (ih m)

private theorem blt {x y : Nat} (h : Nat.blt x y = true) : x < y := Nat.ble_eq.mp h

/-- Hint 4096*r+l cites row r and names the remaining literal l, if any. -/
def propagate (get : Nat → Nat) (bound : Nat) : List Nat → Nat → Bool
  | [], _ => false
  | h :: hs, fs =>
    let c := get (h / 4096)
    let rem := c ^^^ (c &&& fs)
    Nat.blt (h / 4096) bound && (Nat.beq rem 0 && hs.isEmpty && Nat.beq (h % 4096) 0 ||
      (Nat.beq rem (1 <<< (h % 4096)) &&
        propagate get bound hs (fs ||| (1 <<< opp (h % 4096)))))

private theorem rup (v : Nat → Prop) (get : Nat → Nat) (bound : Nat)
    (prev : ∀ id, id < bound → Holds v (get id)) (hs : List Nat) (fs : Nat)
    (run : propagate get bound hs fs = true) : Holds v fs := by
  induction hs generalizing fs with
  | nil => simp [propagate] at run
  | cons h hs ih =>
    simp only [propagate,Bool.and_eq_true,Bool.or_eq_true] at run
    obtain ⟨lt,run⟩ := run
    obtain ⟨L,bit,yes⟩ := prev _ (blt lt)
    cases e : fs.testBit L with
    | true => exact ⟨L,e,yes⟩
    | false =>
      let c := get (h / 4096)
      have remBit : (c ^^^ (c &&& fs)).testBit L = true := by
        simp only [Nat.testBit_xor,Nat.testBit_and,c,bit,e]; rfl
      rcases run with zero | ⟨unit,rest⟩
      · unfold c at remBit
        rw [Nat.eq_of_beq_eq_true zero.1.1] at remBit
        simp at remBit
      unfold c at remBit
      rw [Nat.eq_of_beq_eq_true unit,Nat.one_shiftLeft,Nat.testBit_two_pow] at remBit
      have eq : L = h % 4096 := (of_decide_eq_true remBit).symm
      obtain ⟨K,kbit,kyes⟩ := ih _ rest
      simp only [Nat.testBit_or,Bool.or_eq_true] at kbit
      rcases kbit with old | new
      · exact ⟨K,old,kyes⟩
      rw [Nat.one_shiftLeft,Nat.testBit_two_pow,← eq] at new
      have : K = opp L := (of_decide_eq_true new).symm
      exact False.elim (neg v L yes (by rwa [← this]))

/-! ## Cover and sum clauses -/

def pos (i c : Nat) := 2 * (3 * i + c)

inductive Entry
  | one (i : Nat)
  | two (a b r t c : Nat)
  | rup (clause : Nat) (hints : List Nat)

def Entry.mask : Entry → Nat
  | .one i => bits [pos i 0, pos i 1, pos i 2]
  | .two a b _ t c => bits [pos a c + 1, pos b c + 1, pos t c + 1]
  | .rup clause _ => clause

/-- Check the actual multiplicities before merging coincident literal bits. -/
def Entry.valid (M R : Nat) (get : Nat → Nat) (id : Nat) : Entry → Bool
  | .one i => Nat.blt i (bound M)
  | .two a b r t c =>
    Nat.blt c 3 && Nat.ble a b && Nat.blt b (bound M) &&
    Nat.blt 0 r && Nat.blt r (arity M c) && (Nat.blt c 2 || Nat.ble r R) &&
    Nat.blt t (bound M) && Nat.beq (target M c (a+1) (b+1) r) (t+1)
  | .rup clause hs => propagate get id hs clause

def atom (C : Sites) (x : Nat) : Prop := C (x / 3 + 1) (x % 3)

private theorem positive {C : Sites} {i c : Nat} (hc : c < 3) :
    lit (atom C) (pos i c) ↔ C (i+1) c := by
  simp only [lit, atom, show pos i c % 2 = 0 by unfold pos; omega, ite_true,
    show pos i c / 2 / 3 = i by unfold pos; omega,
    show pos i c / 2 % 3 = c by unfold pos; omega]

private theorem negative {C : Sites} {i c : Nat} (hc : c < 3) :
    lit (atom C) (pos i c + 1) ↔ ¬ C (i+1) c := by
  simp only [lit, atom, show (pos i c + 1) % 2 ≠ 0 by unfold pos; omega, ite_false,
    show (pos i c + 1) / 2 / 3 = i by unfold pos; omega,
    show (pos i c + 1) / 2 % 3 = c by unfold pos; omega]

private theorem valid {M R : Nat} {C : Sites} (cover : Cover M C) (avoid : ¬ Hit M R C)
    (get : Nat → Nat) (id : Nat) (prev : ∀ j, j < id → Holds (atom C) (get j))
    (e : Entry) (ok : e.valid M R get id = true) : Holds (atom C) e.mask := by
  cases e with
  | rup c hs => exact rup _ _ _ prev hs c ok
  | one i =>
    obtain ⟨c,hc,yes⟩ := cover (i+1) (Nat.succ_pos _) (blt ok)
    apply of_bits
    refine ⟨pos i c, ?_, (positive hc).mpr yes⟩
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl <;> simp
  | two a b r t c =>
    simp only [Entry.valid, Bool.and_eq_true, Bool.or_eq_true] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨cc,ab⟩,bn⟩,rp⟩,rh⟩,cap⟩,tn⟩,eq⟩ := ok
    have hc := blt cc
    have limit : c = 2 → r ≤ R := by
      intro green
      rcases cap with short | le
      · have := blt short
        omega
      exact Nat.ble_eq.mp le
    apply of_bits
    apply Classical.byContradiction
    intro bad
    have yes (i : Nat) (mem : pos i c + 1 ∈ [pos a c + 1, pos b c + 1, pos t c + 1]) :
        C (i+1) c :=
      Classical.byContradiction fun no => bad ⟨_,mem,(negative hc).mpr no⟩
    apply avoid
    refine ⟨c,a+1,b+1,r,?_,limit⟩
    unfold Triple
    rw [Nat.eq_of_beq_eq_true eq]
    exact ⟨hc, Nat.succ_pos _, Nat.succ_le_succ (Nat.ble_eq.mp ab), blt bn, blt rp,
      blt rh, Nat.succ_pos _, blt tn, yes a (by simp), yes b (by simp), yes t (by simp)⟩

/-! ## Table replay. Only the checked prefix through the empty clause matters. -/

inductive Tree
  | leaf (e : Entry)
  | node (l r : Tree)

noncomputable def Tree.find (t : Tree) (half i : Nat) : Entry :=
  Tree.rec (motive := fun _ => Nat → Nat → Entry) (fun e _ _ => e)
    (fun _ _ fl fr j h => bif Nat.blt j h then fl j (h/2) else fr (j-h) (h/2)) t i half

def row (M R : Nat) (get : Nat → Entry) (i : Nat) :=
  (get i).valid M R (fun j => (get j).mask) i

def check (M R : Nat) (get : Nat → Entry) (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => row M R get (start+n) && check M R get start n

theorem range_ok {M R i start n : Nat} {get : Nat → Entry}
    (ok : check M R get start n = true) (lo : start ≤ i) (hi : i < start+n) :
    row M R get i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have pair := Bool.and_eq_true_iff.mp ok
    by_cases e : i = start+n
    · exact e ▸ pair.1
    exact ih pair.2 (by omega)

theorem certified {M R last : Nat} {get : Nat → Entry}
    (rows : ∀ i, i ≤ last → row M R get i = true)
    (empty : (get last).mask = 0) : ForcesSets M R := by
  intro C cover
  apply Classical.byContradiction
  intro avoid
  have holds (i : Nat) (hi : i ≤ last) : Holds (atom C) (get i).mask := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      exact valid cover avoid _ i (fun j ji => ih j ji (by omega)) _ (rows i hi)
  obtain ⟨L,bit,_⟩ := holds last (Nat.le_refl _)
  rw [empty] at bit
  simp at bit

end AutoMath.Schur46U.FixedCaps
