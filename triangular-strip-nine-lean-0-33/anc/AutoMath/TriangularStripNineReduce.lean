import AutoMath.TriangularStripNineValid

/-!
# Width-9 one-strip bound: T1 from two per-end inequalities

`decode_valid` proves the validity half of `DecoderSpec`.  Splitting the walk
weight `wprod = lprod * rprod` (left and right end parts of `edgeW`) and the
strip weight `G = (xw col₀ * leftW) * (xw col₈ * rightW)`, T1 follows from

* `LeftSpec`:  `8 * lprod startSt w ≤ 17 * (xw (colPat n S 0) * leftW 8 n 0 S)`,
* `RightSpec`: `8 * rprod startSt w ≤ 17 * (xw (colPat n S 8) * rightW 8 n 0 S)`,

for every accepted walk `w` (`n = w.length`, `S = decode w`); see `t1_of_sides`.
Init only.  See research/notes/f0e65164b56e.md.
-/

namespace AutoMath.TriangularStripNine

open AutoMath.TriangularStripChain
open AutoMath.TriangularStripTransfer
open AutoMath.TriangularStripSymmetry

/-- Left end part of the walk weight. -/
def lprod : St → List Nat → Nat
  | _, [] => 1
  | q, s :: w => colW s 1 * endFac q.m q.f q.h s 1 * lprod (q.next s) w

/-- Right end part of the walk weight. -/
def rprod : St → List Nat → Nat
  | _, [] => 1
  | q, s :: w => colW s 256 * endFac q.m q.f q.h s 256 * rprod (q.next s) w

theorem wprod_split : ∀ (q : St) (w : List Nat), wprod q w = lprod q w * rprod q w
  | _, [] => rfl
  | q, s :: w => by
    show edgeW q.m q.f q.h s * wprod (q.next s) w = _
    rw [wprod_split (q.next s) w]
    show colW s 1 * endFac q.m q.f q.h s 1 * (colW s 256 * endFac q.m q.f q.h s 256) *
        (lprod (q.next s) w * rprod (q.next s) w) = _
    exact Nat.mul_mul_mul_comm _ _ _ _

def LeftSpec : Prop :=
  ∀ w : List Nat, Run startSt w →
    8 * lprod startSt w ≤ 17 * (xw (colPat w.length (decode w) (0 * 8)) * leftW 8 w.length 0 (decode w))

def RightSpec : Prop :=
  ∀ w : List Nat, Run startSt w →
    8 * rprod startSt w ≤
      17 * (xw (colPat w.length (decode w) (0 * 8 + 8)) * rightW 8 w.length 0 (decode w))

theorem decoderSpec_of_sides (hl : LeftSpec) (hr : RightSpec) : DecoderSpec := by
  intro w hw
  refine ⟨decode_valid hw, ?_⟩
  have h := Nat.mul_le_mul (hl w hw) (hr w hw)
  rw [wprod_split]
  unfold G stripWeight
  calc 64 * (lprod startSt w * rprod startSt w)
      = 8 * lprod startSt w * (8 * rprod startSt w) := by rw [Nat.mul_mul_mul_comm 8 _ 8 _]
    _ ≤ _ := h
    _ = 289 * (xw (colPat w.length (decode w) (0 * 8)) * leftW 8 w.length 0 (decode w) *
          (xw (colPat w.length (decode w) (0 * 8 + 8)) * rightW 8 w.length 0 (decode w))) := by
          rw [Nat.mul_mul_mul_comm 17 _ 17 _]
    _ = _ := by rw [Nat.mul_mul_mul_comm (xw _) (leftW _ _ _ _) (xw _) (rightW _ _ _ _)]

/-- **T1 from the two per-end inequalities** (validity is `decode_valid`). -/
theorem t1_of_sides (hl : LeftSpec) (hr : RightSpec) (n : Nat) (hn : 1 ≤ n) :
    8708 ^ n ≤ 39323 * dotVec (pats n) xw (matVec (pats n) (Aof (stripLists 8 n) 8 n 0) xw) :=
  t1_of_decoder (decoderSpec_of_sides hl hr) n hn

end AutoMath.TriangularStripNine
