import Init

/-!
# Two summand values on a fixed Schur board

Sites start at 1. Colour codes 0,1,2 mean red, blue, green. A cover may
put several colours on a site. Only the green multiplicity of the larger
summand is capped, even when both summand values are equal.
-/

namespace AutoMath.Schur46U.FixedCaps

abbrev Sites := Nat → Nat → Prop

def bound (M : Nat) := 17 * M + 16

def Cover (M : Nat) (C : Sites) : Prop :=
  ∀ i, 1 ≤ i → i ≤ bound M → ∃ c, c < 3 ∧ C i c

def arity (M : Nat) : Nat → Nat
  | 0 => 3
  | 1 => 5
  | _ => M

def target (M c a b r : Nat) := (arity M c - r) * a + r * b

def Triple (M : Nat) (C : Sites) (c a b r : Nat) : Prop :=
  c < 3 ∧ 1 ≤ a ∧ a ≤ b ∧ b ≤ bound M ∧ 1 ≤ r ∧ r < arity M c ∧
  1 ≤ target M c a b r ∧ target M c a b r ≤ bound M ∧
  C a c ∧ C b c ∧ C (target M c a b r) c

def Hit (M R : Nat) (C : Sites) : Prop :=
  ∃ c a b r, Triple M C c a b r ∧ (c = 2 → r ≤ R)

def ForcesSets (M R : Nat) : Prop := ∀ C, Cover M C → Hit M R C

def ofColouring (f : Nat → Fin 3) : Sites := fun i c => (f i).val = c

def Forces (M R : Nat) : Prop := ∀ f, Hit M R (ofColouring f)

/-- The fixed-board premise without a cap. -/
def Uncapped (M : Nat) : Prop :=
  ∀ C, Cover M C → ∃ c a b r, Triple M C c a b r

variable {M R S : Nat} {C : Sites}

theorem Hit.mono (h : Hit M R C) (le : R ≤ S) : Hit M S C := by
  obtain ⟨c,a,b,r,t,cap⟩ := h
  exact ⟨c,a,b,r,t,fun green => Nat.le_trans (cap green) le⟩

theorem ForcesSets.mono (h : ForcesSets M R) (le : R ≤ S) : ForcesSets M S :=
  fun C cover => (h C cover).mono le

theorem ForcesSets.colourings (h : ForcesSets M R) : Forces M R :=
  fun f => h (ofColouring f) (fun i _ _ => ⟨(f i).val, (f i).isLt, rfl⟩)

theorem ForcesSets.uncapped (h : ForcesSets M R) : Uncapped M := by
  intro C cover
  obtain ⟨c,a,b,r,t,_⟩ := h C cover
  exact ⟨c,a,b,r,t⟩

end AutoMath.Schur46U.FixedCaps
