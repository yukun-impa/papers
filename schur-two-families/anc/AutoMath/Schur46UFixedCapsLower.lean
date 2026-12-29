import AutoMath.Schur46UFixedCapsBase

/-!
# Lower controls for the fixed green caps

Enumerate the whole board, independently of which inputs survived proof
trimming. In a single-colour assignment the first site determines the
colour. Starting b at a is essential for sums with just one value.
-/

namespace AutoMath.Schur46U.FixedCaps

def search (M R : Nat) (f : Nat → Fin 3) : Bool :=
  (List.range' 1 (bound M)).any fun a =>
    let c := (f a).val
    (List.range' a (bound M + 1 - a)).any fun b =>
      decide ((f b).val = c) &&
      (List.range' 1 (arity M c - 1)).any fun r =>
        let t := target M c a b r
        decide (c = 2 → r ≤ R) && decide (1 ≤ t) && decide (t ≤ bound M) &&
          decide ((f t).val = c)

theorem search_iff (M R : Nat) (f : Nat → Fin 3) :
    search M R f = true ↔ Hit M R (ofColouring f) := by
  simp only [search, List.any_eq_true, List.mem_range'_1, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨a,⟨pa,an⟩,b,⟨ab,bn⟩,fb,r,⟨pr,rh⟩,⟨⟨cap,pt⟩,tn⟩,ft⟩
    exact ⟨(f a).val,a,b,r,⟨(f a).isLt,pa,ab,by omega,pr,by omega,pt,tn,rfl,fb,ft⟩,cap⟩
  · rintro ⟨c,a,b,r,⟨_,pa,ab,bn,pr,rh,pt,tn,fa,fb,ft⟩,cap⟩
    change (f a).val = c at fa
    subst fa
    exact ⟨a,⟨pa,by omega⟩,b,⟨ab,by omega⟩,fb,r,⟨pr,by omega⟩,⟨⟨cap,pt⟩,tn⟩,ft⟩

/-- The December 26 journal words, starting at site 1. -/
def word5 : List (Fin 3) :=
  [0,0,1,1,1,1,1,1,0,1,1,1,1,1,0,0,2,2,2,2,0,2,2,2,2,2,2,2,0,2,2,2,2,2,
   2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,0,2,2,2,2,2,2,2,2,2,2,2,0,2,2,0,2,2,2,
   2,2,2,2,2,2,0,2,2,0,2,2,2,2,2,2,0,0,1,1,2,1,1,1,1,1,1,1,1,1,0,0,1]

def word6 : List (Fin 3) :=
  [0,0,2,2,2,2,2,2,2,2,2,0,0,2,2,2,2,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,
   1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,
   1,0,1,1,1,1,1,1,1,1,1,1,1,0,1,1,0,1,1,0,1,1,1,1,1,1,0,1,1,1,1,2,2,0,
   0,2,2,2,2,2,2,0,2,2,2,2,0,0,2,2]

def readWord (w : List (Fin 3)) (i : Nat) : Fin 3 := w[i-1]?.getD 0

theorem lengths : word5.length = bound 5 ∧ word6.length = bound 6 := by
  decide +kernel

theorem lower5 : ¬ Hit 5 1 (ofColouring (readWord word5)) := by
  rw [← search_iff]
  decide +kernel

theorem lower6 : ¬ Hit 6 3 (ofColouring (readWord word6)) := by
  rw [← search_iff]
  decide +kernel

end AutoMath.Schur46U.FixedCaps
