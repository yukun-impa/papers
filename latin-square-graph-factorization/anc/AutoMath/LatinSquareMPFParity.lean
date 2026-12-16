import Init
import AutoMath.LatinSquareMPFCount
import AutoMath.LatinSquareMPFDefs

/-! # Step 5: an autotopism by three fixed-point-free involutions forces `4 ∣ m` (Init only)

Known (Stones–Vojtěchovský–Wanless 2012, Cor. 5.3; McKay–Meynert–Myrvold 2007, proof of
Lemma 4); formalized here by the label count in the paper. -/

namespace AutoMath.LatinSquareMPF
open AutoMath.QuadrangleMPF

theorem fsum_bij {N : Nat} (σ : Fin N → Fin N) (inj : ∀ x y, σ x = σ y → x = y)
    (surj : ∀ y, ∃ x, σ x = y) (F : Fin N → Nat) : fsum F = fsum (fun w => F (σ w)) := by
  have e1 : fsum (fun w => F (σ w)) = fsum (fun w => fsum (fun v => if v = σ w then F v else 0)) :=
    fsum_congr (fun w => (fsum_single F (σ w)).symm)
  rw [e1, fsum_comm]
  refine fsum_congr (fun v => ?_)
  obtain ⟨x, hx⟩ := surj v
  refine Eq.trans (fsum_single (fun _ => F v) x).symm (fsum_congr (fun w => ?_))
  by_cases h : w = x
  · subst h; simp [hx]
  · have : v ≠ σ w := fun e => h (inj _ _ (by rw [← e, hx]))
    simp [h, this]

/-- Double count over the cells. -/
def T {m : Nat} (P : Fin m → Fin m → Bool) : Nat := fsum (fun r => cnt (fun c => P r c))

theorem T_congr {m : Nat} {P Q : Fin m → Fin m → Bool} (h : ∀ r c, P r c = Q r c) : T P = T Q :=
  fsum_congr (fun r => cnt_congr (fun c => h r c))

theorem T_split {m : Nat} (P Q : Fin m → Fin m → Bool) :
    T P = T (fun r c => P r c && Q r c) + T (fun r c => P r c && !Q r c) := by
  unfold T; rw [← fsum_add]
  exact fsum_congr (fun r => cnt_split _ _)

theorem T_rows {m k : Nat} (α : Fin m → Bool) (Q : Fin m → Fin m → Bool)
    (hQ : ∀ r, cnt (fun c => Q r c) = k) : T (fun r c => α r && Q r c) = cnt α * k := by
  unfold T cnt
  rw [← fsum_mul_right]
  refine fsum_congr (fun r => ?_)
  show fsum (fun c => ind (α r && Q r c)) = ind (α r) * k
  cases α r
  · show fsum (fun c => ind (false && Q r c)) = 0 * k
    rw [Nat.zero_mul]; exact cnt_zero (fun _ => rfl)
  · show fsum (fun c => ind (true && Q r c)) = 1 * k
    rw [Nat.one_mul, ← hQ r]; rfl

theorem T_cols {m k : Nat} (β : Fin m → Bool) (Q : Fin m → Fin m → Bool)
    (hQ : ∀ c, cnt (fun r => Q r c) = k) : T (fun r c => β c && Q r c) = cnt β * k := by
  unfold T cnt
  rw [fsum_comm (fun r c => ind (β c && Q r c)), ← fsum_mul_right]
  refine fsum_congr (fun c => ?_)
  show fsum (fun r => ind (β c && Q r c)) = ind (β c) * k
  cases β c
  · show fsum (fun r => ind (false && Q r c)) = 0 * k
    rw [Nat.zero_mul]; exact cnt_zero (fun _ => rfl)
  · show fsum (fun r => ind (true && Q r c)) = 1 * k
    rw [Nat.one_mul, ← hQ c]; rfl

theorem half_beq {m : Nat} (f : Fin m → Fin m) (hf : FpfInvol f) (b : Bool) :
    2 * cnt (fun x => decide (x < f x) == b) = m := by
  have h := half_count f hf.1 hf.2
  have hc := cnt_compl (fun x => decide (x < f x))
  cases b
  · have : cnt (fun x => decide (x < f x) == false) = cnt (fun x => !decide (x < f x)) :=
      cnt_congr (fun x => by cases decide (x < f x) <;> rfl)
    rw [this]; omega
  · have : cnt (fun x => decide (x < f x) == true) = cnt (fun x => decide (x < f x)) :=
      cnt_congr (fun x => by cases decide (x < f x) <;> rfl)
    rw [this]; omega

theorem four_dvd_of_autotopism {m : Nat} {L : Fin m → Fin m → Fin m} (hL : IsLatin L)
    {f g e : Fin m → Fin m} (hA : FpfInvolAutotopism L f g e) : m % 4 = 0 := by
  obtain ⟨hf, hg, he, hat⟩ := hA
  let I : Fin m → Bool := fun r => decide (r < f r)
  let J : Fin m → Bool := fun c => decide (c < g c)
  let E : Fin m → Bool := fun s => decide (s < e s)
  let k := cnt (fun r => I r == false)
  have kI : ∀ b, cnt (fun r => I r == b) = k := fun b => by
    have h1 : 2 * cnt (fun r => I r == b) = m := half_beq f hf b
    have h2 : 2 * k = m := half_beq f hf false
    omega
  have kJ : ∀ b, cnt (fun c => J c == b) = k := fun b => by
    have h1 : 2 * cnt (fun c => J c == b) = m := half_beq g hg b
    have h2 : 2 * k = m := half_beq f hf false
    omega
  have kE : ∀ b, cnt (fun s => E s == b) = k := fun b => by
    have h1 : 2 * cnt (fun s => E s == b) = m := half_beq e he b
    have h2 : 2 * k = m := half_beq f hf false
    omega
  have hm : 2 * k = m := half_beq f hf false
  -- each row and each column meets each symbol class k times
  have rowE : ∀ b r, cnt (fun c => E (L r c) == b) = k := fun b r => by
    rw [← kE b]
    exact (cnt_bij (L r) (hL.2.1 r) (hL.1 r) (fun s => E s == b)).symm
  have colE : ∀ b c, cnt (fun r => E (L r c) == b) = k := fun b c => by
    rw [← kE b]
    exact (cnt_bij (fun r => L r c) (hL.2.2.2 c) (hL.2.2.1 c) (fun s => E s == b)).symm
  let n : Bool → Bool → Bool → Nat := fun a b c =>
    T (fun r s => (I r == a && J s == b) && E (L r s) == c)
  -- three marginal identities
  have s2 : n false false false + n false true false = k * k := by
    have h1 := T_split (fun r s => (I r == false) && E (L r s) == false) (fun _ s => J s == false)
    have h2 := T_rows (fun r => I r == false) (fun r s => E (L r s) == false) (rowE false)
    rw [kI] at h2
    rw [← h2, h1]
    congr 1
    all_goals exact T_congr (fun r s => by cases I r <;> cases J s <;> cases E (L r s) <;> rfl)
  have s1 : n false true false + n false true true = k * k := by
    have h1 := T_split (fun r s => (I r == false) && J s == true) (fun r s => E (L r s) == false)
    have h2 := T_rows (fun r => I r == false) (fun _ s => J s == true) (fun _ => kJ true)
    rw [kI] at h2
    rw [← h2, h1]
    congr 1
    all_goals exact T_congr (fun r s => by cases I r <;> cases J s <;> cases E (L r s) <;> rfl)
  have s3 : n false false false + n true false false = k * k := by
    have h1 := T_split (fun r s => (J s == false) && E (L r s) == false) (fun r _ => I r == false)
    have h2 := T_cols (fun s => J s == false) (fun r s => E (L r s) == false) (colE false)
    rw [kJ] at h2
    rw [← h2, h1]
    congr 1
    all_goals exact T_congr (fun r s => by cases I r <;> cases J s <;> cases E (L r s) <;> rfl)
  -- the autotopism exchanges label (0,1,1) with (1,0,0)
  have s4 : n false true true = n true false false := by
    have fI : ∀ r, I (f r) = !I r := flip_lt f hf.1 hf.2
    have gJ : ∀ c, J (g c) = !J c := flip_lt g hg.1 hg.2
    have eE : ∀ s, E (e s) = !E s := flip_lt e he.1 he.2
    have finj : ∀ x y, f x = f y → x = y := fun x y h => by rw [← hf.1 x, h, hf.1]
    have fsur : ∀ y, ∃ x, f x = y := fun y => ⟨f y, hf.1 y⟩
    show fsum _ = fsum _
    rw [fsum_bij f finj fsur]
    refine fsum_congr (fun r => ?_)
    rw [cnt_invol g hg.1]
    refine cnt_congr (fun s => ?_)
    show ((I (f r) == false && J (g s) == true) && E (L (f r) (g s)) == true)
      = ((I r == true && J s == false) && E (L r s) == false)
    rw [hat, fI, gJ, eE]
    all_goals (cases I r <;> cases J s <;> cases E (L r s) <;> rfl)
  have two : 2 * n false false false = k * k := by omega
  have kk : (k * k) % 2 = 0 := by omega
  rw [Nat.mul_mod] at kk
  have : k % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · exact h
    · rw [h] at kk; cases kk
  omega

end AutoMath.LatinSquareMPF
