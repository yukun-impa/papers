import AutoMath.TriangularStripNineValid

/-!
# Width-9 decoder: the left end charge as a function of the rows

Step (ii) of the decoder route (research/notes/a8c2f920f6ee.md) at the left
end (bit `0`).  Along an accepted walk `w` (`Run startSt w`), with
`R k = w.getD k 0` and `P k = (stAt startSt w k).r` (`P 0 = 0`, `P (k+1) = R k`):

* `endFac_left_eq`: the left end factor of edge `k` is
  `15` if `m₀ ∧ ¬R k[0] ∧ ¬R k[1]`, else `8` if
  `(R k[0] ∧ R k[2]) ∨ (f₀ ∧ R k[2]) ∨ (h₀ ∧ R k[1])`, else `17`,
  where `m₀, f₀, h₀` are bit `0` of the state;
* `m0_succ`, `f0_succ`, `h0_succ`: these bits are
  `m₀(k+1) = ¬(P k[0] ∨ R k[0] ∨ R k[1])`,
  `f₀(k+1) = R k[0] ∧ (P k[1] ∨ P k[2]) ∧ ¬R k[2]`,
  `h₀(k+1) = f₀(k) ∧ ¬R k[2]`, and `m₀ = f₀ = h₀ = false` at `k = 0`;
* `colW_left`: the left column weight of edge `k` is `2` if `R k[0]` is clear,
  else `1`.

With `decode_eq` (`decode w (x,k) = R k[x]`) these give every left charge in
terms of cells of rows `k-3..k`, which is what `redB_left8` and `uncovB_left8`
compare with.  Init only.  See research/notes/f0e65164b56e.md.
-/

namespace AutoMath.TriangularStripNine

open AutoMath.TriangularStripChain

theorem b1_ne (x : Nat) : (x &&& 1 != 0) = x.testBit 0 := by
  rw [Nat.and_one_is_mod, Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]

theorem b1_eq (x : Nat) : (x &&& 1 == 0) = !x.testBit 0 := by
  rw [Nat.and_one_is_mod, Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]

theorem endAt_bits_all : ∀ s, s < 512 →
    (endAt s 1).testBit 0 = s.testBit 1 ∧ (endAt s 2).testBit 0 = s.testBit 2 ∧
      (endAt s 1).testBit 8 = s.testBit 7 ∧ (endAt s 2).testBit 8 = s.testBit 6 := by
  decide +kernel

theorem down_b0_all : ∀ r, r < 512 → (down r).testBit 0 = r.testBit 0 := by
  decide +kernel

theorem sh_b0_all : ∀ s, s < 512 → (sh s).testBit 0 = (s.testBit 0 || s.testBit 1) := by
  decide +kernel

theorem endsM_b0 : endsM.testBit 0 = true := by decide

theorem endFac_left_eq {m f h s : Nat} (hs : s < 512) :
    endFac m f h s 1 =
      if (m.testBit 0 && !s.testBit 0 && !s.testBit 1) = true then 15
      else if ((s.testBit 0 && s.testBit 2) || (f.testBit 0 && s.testBit 2) ||
          (h.testBit 0 && s.testBit 1)) = true then 8
      else 17 := by
  obtain ⟨e1, e2, _, _⟩ := endAt_bits_all s hs
  simp only [endFac, b1_ne, b1_eq, Nat.testBit_and, Nat.testBit_or, e1, e2, Bool.not_or,
    Bool.and_assoc]

theorem colW_left {s : Nat} : colW s 1 = if s.testBit 0 = true then 1 else 2 := by
  unfold colW
  rw [Nat.and_one_is_mod, Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one s with h | h <;> simp [h]

theorem nM_b0 {r s : Nat} (hr : r < 512) (hs : s < 512) :
    (nM r s).testBit 0 = !(r.testBit 0 || s.testBit 0 || s.testBit 1) := by
  rw [nM_bit (by decide), down_b0_all r hr, sh_b0_all s hs, Bool.or_assoc]

theorem nF_b0 {r s : Nat} (hr : r < 512) (hs : s < 512) :
    (nF r s).testBit 0 = (s.testBit 0 && (r.testBit 1 || r.testBit 2) && !s.testBit 2) := by
  obtain ⟨e1, e2, _, _⟩ := endAt_bits_all r hr
  obtain ⟨_, e4, _, _⟩ := endAt_bits_all s hs
  simp only [nF, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, full_bit, endsM_b0, e1, e2, e4]
  cases s.testBit 0 <;> cases s.testBit 2 <;> cases r.testBit 1 <;> cases r.testBit 2 <;> decide

theorem nH_b0 {f s : Nat} (hs : s < 512) :
    (nH f s).testBit 0 = (f.testBit 0 && !s.testBit 2) := by
  obtain ⟨_, e2, _, _⟩ := endAt_bits_all s hs
  simp only [nH, Nat.testBit_and, Nat.testBit_xor, full_bit, e2]
  cases f.testBit 0 <;> cases s.testBit 2 <;> decide

section
variable {w : List Nat} (hw : Run startSt w)
include hw

theorem P_lt (k : Nat) (hk : k ≤ w.length) : (stAt startSt w k).r < 512 := by
  cases k with
  | zero => rw [stAt_zero]; decide
  | succ j => rw [P_succ (by omega)]; exact row_lt hw j

theorem m0_succ {k : Nat} (hk : k < w.length) :
    (stAt startSt w (k + 1)).m.testBit 0 =
      !((stAt startSt w k).r.testBit 0 || (w.getD k 0).testBit 0 || (w.getD k 0).testBit 1) := by
  rw [M_succ hk, nM_b0 (P_lt hw k (by omega)) (row_lt hw k)]

theorem f0_succ {k : Nat} (hk : k < w.length) :
    (stAt startSt w (k + 1)).f.testBit 0 =
      ((w.getD k 0).testBit 0 && ((stAt startSt w k).r.testBit 1 ||
        (stAt startSt w k).r.testBit 2) && !(w.getD k 0).testBit 2) := by
  have e : (stAt startSt w (k + 1)).f = nF (stAt startSt w k).r (w.getD k 0) := by
    rw [stAt_succ _ _ _ hk]; rfl
  rw [e, nF_b0 (P_lt hw k (by omega)) (row_lt hw k)]

theorem h0_succ {k : Nat} (hk : k < w.length) :
    (stAt startSt w (k + 1)).h.testBit 0 =
      ((stAt startSt w k).f.testBit 0 && !(w.getD k 0).testBit 2) := by
  have e : (stAt startSt w (k + 1)).h = nH (stAt startSt w k).f (w.getD k 0) := by
    rw [stAt_succ _ _ _ hk]; rfl
  rw [e, nH_b0 (row_lt hw k)]

omit hw in
theorem state0_b0 :
    (stAt startSt w 0).m.testBit 0 = false ∧ (stAt startSt w 0).f.testBit 0 = false ∧
      (stAt startSt w 0).h.testBit 0 = false := by
  rw [stAt_zero]; decide

/-- Edge factor at the left end along an accepted walk, in terms of the state bits. -/
theorem endFac_left_walk {k : Nat} (_hk : k < w.length) :
    endFac (stAt startSt w k).m (stAt startSt w k).f (stAt startSt w k).h (w.getD k 0) 1 =
      if ((stAt startSt w k).m.testBit 0 && !(w.getD k 0).testBit 0 &&
          !(w.getD k 0).testBit 1) = true then 15
      else if (((w.getD k 0).testBit 0 && (w.getD k 0).testBit 2) ||
          ((stAt startSt w k).f.testBit 0 && (w.getD k 0).testBit 2) ||
          ((stAt startSt w k).h.testBit 0 && (w.getD k 0).testBit 1)) = true then 8
      else 17 :=
  endFac_left_eq (row_lt hw k)

end

end AutoMath.TriangularStripNine
