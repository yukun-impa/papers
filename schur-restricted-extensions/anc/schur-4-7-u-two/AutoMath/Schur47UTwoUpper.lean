import AutoMath.Schur47U
import AutoMath.Schur47UTwoSites

/-! The two-value problem on arbitrary intervals, including the empty one. -/

namespace AutoMath.Schur47U

/-- Only summands are restricted to the two values. The target also has
colour c but need not be one of them. No order is required on the list. -/
def TwoSolution (M N : ℕ) (f : Coloring) : Prop :=
  ∃ (c : Fin 3) (t : ℕ) (xs : List ℕ) (a b : ℕ),
    0 < t ∧ t ≤ N ∧ f t = c ∧ xs.length = summands M c ∧ xs.sum = t ∧
    ∀ x ∈ xs, 0 < x ∧ x ≤ N ∧ f x = c ∧ (x = a ∨ x = b)

def ForcesTwo (M N : ℕ) : Prop := ∀ f, TwoSolution M N f

/-- Forget the support restriction without enlarging the board. -/
theorem TwoSolution.solution {M N : ℕ} {f : Coloring} (hit : TwoSolution M N f) :
    HasSolution M N f := by
  obtain ⟨c, t, xs, _, _, pos, le, ct, len, total, mem⟩ := hit
  exact ⟨c, t, pos, le, ct, xs, len, total, fun x hx => ⟨(mem x hx).1, (mem x hx).2.2.1⟩⟩

/-- Both blocks are nonempty. In particular their values are at most
the target, even if the two values coincide. -/
theorem TwoSites.HasTwo.toList {M N : ℕ} {f : Coloring}
    (hit : TwoSites.HasTwo M f) (bound : Board M ≤ N) : TwoSolution M N f := by
  obtain ⟨c, a, b, r, t, ha, hb, ht, le, ca, cb, ct, pos, lt, eq⟩ := hit
  have ar : TwoSites.arity M c.val = summands M c := by fin_cases c <;> rfl
  rw [ar] at lt eq
  have tn : t ≤ N := le.trans bound
  have an : a ≤ N := by
    have := Nat.le_mul_of_pos_left a (Nat.sub_pos_of_lt lt)
    omega
  have bn : b ≤ N := by
    have := Nat.le_mul_of_pos_left b pos
    omega
  refine ⟨c, t, List.replicate (summands M c - r) a ++ List.replicate r b,
    a, b, ht, tn, ct, ?_, ?_, ?_⟩
  · rw [List.length_append, List.length_replicate, List.length_replicate,
      Nat.sub_add_cancel (Nat.le_of_lt lt)]
  · simpa only [List.sum_append_nat, List.sum_replicate_nat] using eq
  · intro x hx
    simp only [List.mem_append, List.mem_replicate] at hx
    rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨ha, an, ca, Or.inl rfl⟩
    · exact ⟨hb, bn, cb, Or.inr rfl⟩

theorem forcesTwo_iff_of_upper {M : ℕ} (hM : 6 ≤ M) (upper : ∀ f, TwoSites.HasTwo M f)
    (N : ℕ) : ForcesTwo M N ↔ Board M ≤ N := by
  constructor
  · intro force
    exact Nat.le_of_not_lt fun small =>
      lower_bound hM small (fun f => (force f).solution)
  · exact fun le f => (upper f).toList le

end AutoMath.Schur47U
