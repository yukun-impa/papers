import AutoMath.TriangularStripNineReduce
import AutoMath.TriangularStripNineCharge
import AutoMath.TriangularStripNineNorm

/-!
# Width-9 decoder: the left column weight is exact

Along an accepted walk the left column weights `colW s 1` multiply to exactly
`xw (colPat n S 0)` (`xw_colPat_left`), so `LeftSpec` reduces to the pure
end-factor inequality `LeftESpec`:

  `8 * eprodL startSt w ≤ 17 * leftW 8 w.length 0 (decode w)`

(`leftSpec_of_E`).  Init only.  See research/notes/f0e65164b56e.md.
-/

namespace AutoMath.TriangularStripNine

open AutoMath.TriangularStripChain
open AutoMath.TriangularStripTransfer

def cprodL : List Nat → Nat
  | [] => 1
  | s :: w => colW s 1 * cprodL w

/-- Left end factors along a walk. -/
def eprodL : St → List Nat → Nat
  | _, [] => 1
  | q, s :: w => endFac q.m q.f q.h s 1 * eprodL (q.next s) w

theorem lprod_split : ∀ (q : St) (w : List Nat), lprod q w = cprodL w * eprodL q w
  | _, [] => rfl
  | q, s :: w => by
    show colW s 1 * endFac q.m q.f q.h s 1 * lprod (q.next s) w =
      colW s 1 * cprodL w * (endFac q.m q.f q.h s 1 * eprodL (q.next s) w)
    rw [lprod_split (q.next s) w]
    exact Nat.mul_mul_mul_comm _ _ _ _

theorem cprodL_eq : ∀ w : List Nat, cprodL w = 2 ^ numF (w.map fun s => s.testBit 0)
  | [] => rfl
  | s :: w => by
    simp only [cprodL, List.map_cons, colW_left]
    rw [cprodL_eq w]
    cases s.testBit 0
    · simp [numF, Nat.pow_succ, Nat.mul_comm]
    · simp [numF]

theorem noTT_of : ∀ l : List Bool,
    (∀ k, l.getD k false = true → l.getD (k + 1) false = true → False) → noTT l = true
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: l, h => by
    have h0 : (a && b) = false := by
      cases a <;> cases b
      · rfl
      · rfl
      · rfl
      · exact (h 0 rfl rfl).elim
    have ht := noTT_of (b :: l) (fun k h1 h2 => h (k + 1) h1 h2)
    simp only [noTT, h0, ht, Bool.not_false, Bool.true_and]

theorem colPat_getD (n : Nat) (S : Cell → Bool) (x k : Nat) :
    (colPat n S x).getD k false = (decide (k < n) && S (x, k)) := by
  unfold colPat
  by_cases hk : k < n
  · simp [List.getD_eq_getElem?_getD, hk]
  · simp [List.getD_eq_getElem?_getD, hk]

theorem range_map_getD (g : Nat → Bool) (w : List Nat) :
    (List.range w.length).map (fun k => g (w.getD k 0)) = w.map g := by
  apply List.ext_getElem (by simp)
  intro k h1 _
  have hk : k < w.length := by simpa using h1
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

theorem xw_colPat_left {w : List Nat} (hw : Run startSt w) :
    xw (colPat w.length (decode w) (0 * 8)) = cprodL w := by
  have hV := decode_valid hw
  have hnt : noTT (colPat w.length (decode w) (0 * 8)) = true := by
    apply noTT_of
    intro k h1 h2
    rw [colPat_getD, Bool.and_eq_true] at h1 h2
    exact hV.indep (0, k) (0, k + 1) h1.2 h2.2 ((adj_cell _ _ _ _).mpr (by omega))
  have hc : colPat w.length (decode w) (0 * 8) = w.map fun s => s.testBit 0 := by
    unfold colPat
    rw [← range_map_getD (fun s => s.testBit 0) w]
    apply List.map_congr_left
    intro k _
    exact decode_eq hw 0 k
  unfold xw
  rw [if_pos hnt, cprodL_eq, hc]

def LeftESpec : Prop :=
  ∀ w : List Nat, Run startSt w → 8 * eprodL startSt w ≤ 17 * leftW 8 w.length 0 (decode w)

theorem leftSpec_of_E (h : LeftESpec) : LeftSpec := by
  intro w hw
  rw [lprod_split, xw_colPat_left hw, Nat.mul_left_comm, Nat.mul_left_comm 17]
  exact Nat.mul_le_mul_left _ (h w hw)

end AutoMath.TriangularStripNine
