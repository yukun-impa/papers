import AutoMath.Schur44UTwoCheck

/-!
# Ordered two-value sums for (4,4,M+1)

Use the same board and arities as the unrestricted two-value proof.
The coefficient r always counts copies of the second value, even if
the values coincide. Colours 0 and 1 have arity 3, green (2) has arity M.
-/

namespace AutoMath.Schur44U.Ordered

open TwoFinite (board arity)

def target (M c a b r : Nat) := (arity M c - r) * a + r * b

def Triple (M : Nat) (f : Nat → Fin 3) (c a b r : Nat) : Prop :=
  1 ≤ a ∧ a ≤ b ∧ b ≤ board M ∧ 1 ≤ r ∧ r < arity M c ∧
  1 ≤ target M c a b r ∧ target M c a b r ≤ board M ∧
  (f a).val = c ∧ (f b).val = c ∧ (f (target M c a b r)).val = c

/-- Only sites in [1,11M+10] are read. No decidability or range
assumption on the predicate G is needed. -/
def Forces (M : Nat) (G : Nat → Prop) : Prop :=
  ∀ f : Nat → Fin 3, ∃ c a b r, Triple M f c a b r ∧ (c = 2 → G r)

theorem Forces.mono {M : Nat} {G H : Nat → Prop} (force : Forces M G)
    (le : ∀ r, G r → H r) : Forces M H := by
  intro f
  obtain ⟨c,a,b,r,hit,green⟩ := force f
  exact ⟨c,a,b,r,hit,fun hc => le r (green hc)⟩

/-- The equivalent formulation on exactly the finite board, with index
i representing the positive integer i+1. -/
def BoardForces (M : Nat) (G : Nat → Prop) : Prop :=
  ∀ f : Fin (board M) → Fin 3, ∃ (a b t : Fin (board M)) (r : Nat),
    a ≤ b ∧ 1 ≤ r ∧ r < arity M (f a).val ∧
    (arity M (f a).val - r) * (a.val + 1) + r * (b.val + 1) = t.val + 1 ∧
    f b = f a ∧ f t = f a ∧ (f a = 2 → G r)

theorem board_iff (M : Nat) (G : Nat → Prop) : BoardForces M G ↔ Forces M G := by
  constructor
  · intro force f
    obtain ⟨a,b,t,r,ab,pr,rh,eq,fb,ft,hg⟩ := force (fun i => f (i.val + 1))
    refine ⟨(f (a.val+1)).val,a.val+1,b.val+1,r,?_,fun h => hg (Fin.ext h)⟩
    unfold Triple target
    rw [eq]
    exact ⟨Nat.succ_pos _, Nat.succ_le_succ ab, b.isLt, pr, rh, Nat.succ_pos _, t.isLt,
      rfl, congrArg Fin.val fb, congrArg Fin.val ft⟩
  · intro force f
    let idx (x : Nat) : Fin (board M) :=
      ⟨(x - 1) % board M, Nat.mod_lt _ (by unfold board; omega)⟩
    have inv (x : Nat) (pos : 1 ≤ x) (le : x ≤ board M) : (idx x).val + 1 = x := by
      change (x - 1) % board M + 1 = x
      rw [Nat.mod_eq_of_lt (by omega), Nat.sub_add_cancel pos]
    obtain ⟨c,a,b,r,⟨pa,ab,bn,pr,rh,pt,tn,fa,fb,ft⟩,hg⟩ := force (fun x => f (idx x))
    have ia := inv a pa (Nat.le_trans ab bn)
    have ib := inv b (Nat.le_trans pa ab) bn
    refine ⟨idx a,idx b,idx (target M c a b r),r,?_,pr,?_,?_,
      Fin.ext (fb.trans fa.symm), Fin.ext (ft.trans fa.symm),?_⟩
    · exact Fin.le_def.mpr (by omega)
    · rwa [fa]
    · rw [fa, ia, ib, inv _ pt tn]
      rfl
    · intro h
      exact hg (fa.symm.trans (congrArg Fin.val h))

end AutoMath.Schur44U.Ordered
