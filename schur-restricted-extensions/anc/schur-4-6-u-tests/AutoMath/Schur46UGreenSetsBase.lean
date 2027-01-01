import AutoMath.Schur46UFixedCapsBase

namespace AutoMath.Schur46U.GreenSets

/-- A colouring is read only on [1,17M+16]. In (h−r)a + rb with a ≤ b,
h is 3,5,M in red, blue, green and 1 ≤ r < h. Even for a = b, the
green coefficient r must satisfy G. -/
def Forces (M : Nat) (G : Nat → Prop) : Prop :=
  ∀ f : Nat → Fin 3, ∃ c a b r,
    FixedCaps.Triple M (FixedCaps.ofColouring f) c a b r ∧ (c = 2 → G r)

theorem Forces.mono {M : Nat} {F G : Nat → Prop} (force : Forces M F)
    (incl : ∀ r, F r → G r) : Forces M G := by
  intro f
  obtain ⟨c,a,b,r,hit,hg⟩ := force f
  exact ⟨c,a,b,r,hit,fun green => incl r (hg green)⟩

end AutoMath.Schur46U.GreenSets
