import AutoMath.SignedPaleyDisksWalks

/-!
# Checking 128 annulus witnesses at once

Bit k refers to the cross word whose first sign is positive and whose
next seven signs are the bits of k, low bit first. We check each pair
of diagonal types independently of the inner mask. All logic below is
pointwise in k, including the outer mask choice.
-/

namespace AutoMath.SignedPaleyDisks.Annulus

abbrev Lane := Fin 128
def full : ℕ := 2^128 - 1

theorem full_bit (k : Lane) : full.testBit k.val = true := by
  rw [full, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  exact k.isLt

def signs : Fin 8 → ℕ :=
  ![0, 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccc,
    0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00,
    0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000,
    0xffffffffffffffff0000000000000000]

def cross (k : Lane) : Walk := fun j => (signs j).testBit k.val

theorem cross_onto (v : Walk) (hv : v 0 = false) : ∃ k, cross k = v := by
  let code (u : Walk) : Lane := Fin.ofNat 128
    ((u 1).toNat + 2 * (u 2).toNat + 4 * (u 3).toNat + 8 * (u 4).toNat +
      16 * (u 5).toNat + 32 * (u 6).toNat + 64 * (u 7).toNat)
  have all : ∀ u : Walk, u 0 = false → ∀ j, cross (code u) j = u j := by
    unfold code
    decide +kernel
  exact ⟨code v, funext (all v hv)⟩

/-! ## The signed target in bit planes -/

-- Two row bits, two column bits (low first), then the switch.
abbrev Fields (α : Type) := α × α × α × α × α
abbrev Planes := Fields ℕ

def project (k : Lane) (a : Planes) : Fields Bool :=
  (a.1.testBit k.val, a.2.1.testBit k.val, a.2.2.1.testBit k.val,
   a.2.2.2.1.testBit k.val, a.2.2.2.2.testBit k.val)

-- A 3 in either coordinate decodes to the apex. The decoder is total.
def label (a : Fields Bool) : Label :=
  let r := a.1.toNat + 2 * a.2.1.toNat
  let c := a.2.2.1.toNat + 2 * a.2.2.2.1.toNat
  (Fin.ofNat 10 (if r = 3 ∨ c = 3 then 9 else 3*r + c), a.2.2.2.2)

def constBits (b : Bool) : ℕ := if b then full else 0

theorem const_bit (k : Lane) (b : Bool) : (constBits b).testBit k.val = b := by
  cases b <;> simp [constBits, full_bit]

def broadcast (x : Label) : Planes :=
  let r := x.1.val / 3
  let c := x.1.val % 3
  (constBits (r.testBit 0), constBits (r.testBit 1),
   constBits (c.testBit 0), constBits (c.testBit 1), constBits x.2)

theorem broadcast_label (k : Lane) (x : Label) : label (project k (broadcast x)) = x := by
  simp only [broadcast, project, const_bit]
  revert x
  decide +kernel

def apex (a : Planes) : ℕ :=
  (a.1 &&& a.2.1) ||| (a.2.2.1 &&& a.2.2.2.1)

/-- First plane marks actual edges. The second gives their signs.
The switch bits can never make a forbidden pair into an edge. -/
def edge (a b : Planes) : ℕ × ℕ :=
  let r := (a.1 ^^^ b.1) ||| (a.2.1 ^^^ b.2.1)
  let c := (a.2.2.1 ^^^ b.2.2.1) ||| (a.2.2.2.1 ^^^ b.2.2.2.1)
  ((r ||| c) &&& (full ^^^ (apex a &&& apex b)),
   a.2.2.2.2 ^^^ b.2.2.2.2 ^^^ (r &&& c &&& (full ^^^ (apex a ||| apex b))))

set_option maxHeartbeats 2000000 in
private theorem truth : ∀ a b : Fields Bool,
    let x := (a.1 && a.2.1) || (a.2.2.1 && a.2.2.2.1)
    let y := (b.1 && b.2.1) || (b.2.2.1 && b.2.2.2.1)
    let r := (a.1 ^^ b.1) || (a.2.1 ^^ b.2.1)
    let c := (a.2.2.1 ^^ b.2.2.1) || (a.2.2.2.1 ^^ b.2.2.2.1)
    state (label a) (label b) =
      if (r || c) && !(x && y) then
        some (a.2.2.2.2 ^^ b.2.2.2.2 ^^ (r && c && !(x || y)))
      else none := by decide +kernel

theorem edge_spec (k : Lane) (a b : Planes) :
    state (label (project k a)) (label (project k b)) =
      if (edge a b).1.testBit k.val then some ((edge a b).2.testBit k.val) else none := by
  rw [truth]
  simp only [edge, apex, project, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor,
    full_bit, Bool.true_xor]
  rfl

def link (a b : Planes) (s : ℕ) : ℕ :=
  (edge a b).1 &&& (full ^^^ ((edge a b).2 ^^^ s))

theorem link_spec (k : Lane) (a b : Planes) (s : ℕ) :
    (link a b s).testBit k.val = true ↔
      state (label (project k a)) (label (project k b)) = some (s.testBit k.val) := by
  rw [edge_spec, link, Nat.testBit_and, Nat.testBit_xor, full_bit, Nat.testBit_xor]
  cases (edge a b).1.testBit k.val <;> cases (edge a b).2.testBit k.val <;>
    cases s.testBit k.val <;> decide

def diagonal (a b : Planes) : Option Bool → ℕ
  | none => full ^^^ (edge a b).1
  | some s => link a b (constBits s)

theorem diagonal_spec (k : Lane) (a b : Planes) (e : Option Bool) :
    (diagonal a b e).testBit k.val = true ↔
      state (label (project k a)) (label (project k b)) = e := by
  cases e with
  | none =>
    rw [edge_spec, diagonal, Nat.testBit_xor, full_bit]
    cases (edge a b).1.testBit k.val <;> simp
  | some s => rw [diagonal, link_spec, const_bit]

/-! ## Reading a positive witness -/

def unionBits {α : Type} (xs : List α) (f : α → ℕ) : ℕ :=
  xs.foldr (fun a t => f a ||| t) 0

def interBits {α : Type} (xs : List α) (f : α → ℕ) : ℕ :=
  xs.foldr (fun a t => f a &&& t) full

theorem union_bit {α : Type} (xs : List α) (f : α → ℕ) (k : Lane) :
    (unionBits xs f).testBit k.val = true ↔ ∃ x ∈ xs, (f x).testBit k.val = true := by
  induction xs with
  | nil => simp [unionBits]
  | cons x xs ih => simp [unionBits, ← ih]

theorem inter_bit {α : Type} (xs : List α) (f : α → ℕ) (k : Lane) :
    (interBits xs f).testBit k.val = true ↔ ∀ x ∈ xs, (f x).testBit k.val = true := by
  induction xs with
  | nil => simp [interBits, full_bit]
  | cons x xs ih => simp [interBits, ← ih]

/-- The 20 successive 128-bit planes are grouped by inner corner.
An omitted tuple has zero fields and fails its first perimeter edge. -/
def unpack (n : ℕ) (i : Fin 4) : Planes :=
  let get := fun j => (n >>> (128 * (5 * i.val + j))) &&& full
  (get 0, get 1, get 2, get 3, get 4)

def decode (n : ℕ) (k : Lane) : Rim := fun i => label (project k (unpack n i))

def valid (w : Walk) (q : Bool) (x : Rim) (e : Diagonals) (n : ℕ) : ℕ :=
  let y := unpack n
  link (y 0) (y 1) 0 &&& link (y 1) (y 2) 0 &&& link (y 2) (y 3) 0 &&&
    link (y 3) (y 0) (constBits q) &&&
    diagonal (y 0) (y 2) e.1 &&& diagonal (y 1) (y 3) e.2 &&&
    interBits (List.finRange 8) fun j =>
      link (broadcast (x (pos w j).1)) (y (pos w j).2) (signs j)

/-- A successful bit is sufficient for any mask selecting the indicated
inner type. This does not require trusting the generator or the packing. -/
theorem decode_sound {w : Walk} {q : Bool} {x : Rim} {e : Diagonals} {n l : ℕ}
    {k : Lane} (ok : (valid w q x e n).testBit k.val = true) (sel : Selected q l e) :
    AnnulusWitness w q (cross k) l x (decode n k) := by
  simp only [valid, Nat.testBit_and, Bool.and_eq_true, link_spec, diagonal_spec,
    const_bit, Nat.zero_testBit, inter_bit, broadcast_label] at ok
  obtain ⟨⟨⟨⟨⟨⟨ab, bc⟩, cd⟩, da⟩, ac⟩, bd⟩, all⟩ := ok
  have pair : diagonals (decode n k) = e := Prod.ext ac bd
  exact ⟨⟨ab, bc, cd, da⟩, pair.symm ▸ sel, fun j => all j (by simp)⟩

/-! ## Select a single mask for an entire row -/

abbrev Table := List (List ℕ)

def entry (t : Table) (p q : Bool) (d e : Diagonals) : ℕ :=
  let row := t[(typeOrder p).idxOf d]?.getD []
  row[(typeOrder q).idxOf e]?.getD 0

def available (w : Walk) (p q : Bool) (t : Table) (l : ℕ) (d : Diagonals) : ℕ :=
  unionBits (typeOrder q) fun e =>
    if Selected q l e then valid w q (representative p d) e (entry t p q d e) else 0

def cover (w : Walk) (p q : Bool) (t : Table) (l : ℕ) : ℕ :=
  unionBits (masks p) fun m =>
    interBits (typeOrder p) fun d =>
      if Selected p m d then available w p q t l d else full

theorem cover_sound {w : Walk} {p q : Bool} {t : Table} {l : ℕ}
    (ok : cover w p q t l = full) (v : Walk) (hv : v 0 = false) :
    AnnulusRow w p q v l := by
  obtain ⟨k, rfl⟩ := cross_onto v hv
  have hit : (cover w p q t l).testBit k.val = true := ok.symm ▸ full_bit k
  rw [cover, union_bit] at hit
  obtain ⟨m, hm, all⟩ := hit
  refine ⟨m, hm, ?_⟩
  intro d hd
  rw [inter_bit] at all
  have one := all d (((typeOrder_spec p).2 d).mpr hd.1)
  rw [ite_eq_left hd, available, union_bit] at one
  obtain ⟨e, _, good⟩ := one
  by_cases he : Selected q l e
  · rw [ite_eq_left he] at good
    exact ⟨_, decode_sound good he⟩
  · simp [he] at good

def Checked (w : Walk) (p q : Bool) (t : Table) : Prop :=
  ∀ l ∈ masks q, cover w p q t l = full

instance (w : Walk) (p q : Bool) (t : Table) : Decidable (Checked w p q t) := by
  unfold Checked
  infer_instance

theorem cases_of_checked (w : Walk) (t : Bool → Bool → Table)
    (h : ∀ p q, Checked w p q (t p q)) : AnnulusCases w :=
  fun p q v hv l hl => cover_sound (h p q l hl) v hv

end AutoMath.SignedPaleyDisks.Annulus
