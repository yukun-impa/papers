import Init
import AutoMath.LatinSquareMPFFactor
import AutoMath.LatinSquareMPFParity

/-! # Matrix product factorizations of Latin square graphs (Init only)

For a Latin square `L` of order `m` (`IsLatin`), `latinGraph L` is the Latin square graph Γ(L)
on the `m * m` cells, and `HasMPF` asks for simple graphs `H`, `K` with `A_Γ = A_H A_K`
(definitions in `AutoMath.LatinSquareMPFDefs` and `AutoMath.QuadrangleMPF`).

Main results:
* `latin_mpf_iff` (A): for `m ≥ 14` or `m ∈ {8, 10, 12}`, Γ(L) has an MPF iff `L` has an
  autotopism `(f, g, e)` by three fixed-point-free involutions;
* `latin_no_mpf` (B): for those `m`, if `4 ∤ m` then Γ(L) has no MPF;
* `latin_mpf_exists` (C): for every `m ≥ 4` with `4 ∣ m` some Latin square of order `m` has a
  graph with an MPF;
* `mpf_of_autotopism`: the "if" direction holds for every `m`;
* `four_dvd_of_autotopism` (in `LatinSquareMPFParity`): such an autotopism forces `4 ∣ m`. -/

namespace AutoMath.LatinSquareMPF
open AutoMath.QuadrangleMPF

/-! ### Cells -/

theorem cell_lt {m : Nat} (r c : Fin m) : r.val * m + c.val < m * m := by
  have h1 : r.val * m + c.val < r.val * m + m := Nat.add_lt_add_left c.isLt _
  have h2 : r.val * m + m ≤ m * m := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right m r.isLt
  omega

def cell {m : Nat} (r c : Fin m) : Fin (m * m) := ⟨r.val * m + c.val, cell_lt r c⟩

theorem row_cell {m : Nat} (r c : Fin m) : row (cell r c) = r := by
  apply Fin.ext
  show (r.val * m + c.val) / m = r.val
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt),
    Nat.div_eq_of_lt c.isLt, Nat.zero_add]

theorem col_cell {m : Nat} (r c : Fin m) : col (cell r c) = c := by
  apply Fin.ext
  show (r.val * m + c.val) % m = c.val
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c.isLt]

theorem cell_row_col {m : Nat} (x : Fin (m * m)) : cell (row x) (col x) = x := by
  apply Fin.ext
  show x.val / m * m + x.val % m = x.val
  rw [Nat.mul_comm]; exact Nat.div_add_mod x.val m

theorem eq_of_row_col {m : Nat} {x y : Fin (m * m)} (h1 : row x = row y) (h2 : col x = col y) :
    x = y := by
  rw [← cell_row_col x, ← cell_row_col y, h1, h2]

/-! ### The net of a Latin square -/

/-- Line classes: rows (0), columns (1), symbols (2). -/
def latinP {m : Nat} (L : Fin m → Fin m → Fin m) (k : Fin 3) (x : Fin (m * m)) : Fin m :=
  if k.val = 0 then row x else if k.val = 1 then col x else L (row x) (col x)

theorem latinP0 {m : Nat} (L : Fin m → Fin m → Fin m) (x) : latinP L 0 x = row x := rfl
theorem latinP1 {m : Nat} (L : Fin m → Fin m → Fin m) (x) : latinP L 1 x = col x := rfl
theorem latinP2 {m : Nat} (L : Fin m → Fin m → Fin m) (x) :
    latinP L 2 x = L (row x) (col x) := rfl

theorem fin3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide

def latinNet {m : Nat} (L : Fin m → Fin m → Fin m) (hL : IsLatin L) : Net3 (m * m) m where
  P := latinP L
  inj := by
    intro k k' x y hkk' h1 h2
    obtain ⟨hr, hri, hc, hci⟩ := hL
    rcases fin3 k with rfl | rfl | rfl <;> rcases fin3 k' with rfl | rfl | rfl <;>
      simp only [latinP0, latinP1, latinP2] at h1 h2
    all_goals first
      | exact absurd rfl hkk'
      | exact eq_of_row_col h1 h2
      | exact eq_of_row_col h2 h1
      | (have hcc := hri (row x) (col x) (col y) (by rw [h1] at h2 ⊢; exact h2)
         exact eq_of_row_col h1 hcc)
      | (have hcc := hri (row x) (col x) (col y) (by rw [h2] at h1 ⊢; exact h1)
         exact eq_of_row_col h2 hcc)
      | (have hrr := hci (col x) (row x) (row y) (by rw [h1] at h2 ⊢; exact h2)
         exact eq_of_row_col hrr h1)
      | (have hrr := hci (col x) (row x) (row y) (by rw [h2] at h1 ⊢; exact h1)
         exact eq_of_row_col hrr h2)
  surj := by
    intro k k' u v hkk'
    obtain ⟨hr, hri, hc, hci⟩ := hL
    rcases fin3 k with rfl | rfl | rfl <;> rcases fin3 k' with rfl | rfl | rfl <;>
      simp only [latinP0, latinP1, latinP2]
    · exact absurd rfl hkk'
    · exact ⟨cell u v, row_cell u v, col_cell u v⟩
    · obtain ⟨c, hc'⟩ := hr u v
      exact ⟨cell u c, row_cell u c, by rw [row_cell, col_cell]; exact hc'⟩
    · exact ⟨cell v u, col_cell v u, row_cell v u⟩
    · exact absurd rfl hkk'
    · obtain ⟨r, hr'⟩ := hc u v
      exact ⟨cell r u, col_cell r u, by rw [row_cell, col_cell]; exact hr'⟩
    · obtain ⟨c, hc'⟩ := hr v u
      exact ⟨cell v c, by rw [row_cell, col_cell]; exact hc', row_cell v c⟩
    · obtain ⟨r, hr'⟩ := hc v u
      exact ⟨cell r v, by rw [row_cell, col_cell]; exact hr', col_cell r v⟩
    · exact absurd rfl hkk'

theorem latinGraph_eq {m : Nat} (L : Fin m → Fin m → Fin m) (hL : IsLatin L) :
    latinGraph L = (latinNet L hL).adj := rfl

/-! ### Degree condition -/

theorem deg_cond {m : Nat} (hm : 14 ≤ m ∨ m = 8 ∨ m = 10 ∨ m = 12) :
    ∀ a b, a * b = 3 * (m - 1) → 2 ≤ b → b ≤ a → 7 ≤ a := by
  intro a b hab hb hba
  apply Classical.byContradiction; intro ha
  have ha6 : a ≤ 6 := by omega
  rcases hm with hm | hm | hm | hm
  · have : a * b ≤ 6 * 6 := Nat.mul_le_mul ha6 (by omega)
    omega
  all_goals
    subst hm
    have key : ∀ a, a < 7 → ∀ b, b < 7 → a * b ≠ 21 ∧ a * b ≠ 27 ∧ a * b ≠ 33 := by decide
    have := key a (by omega) b (by omega)
    omega

/-! ### (A), "if": every such autotopism gives a factorization -/

namespace Net3
variable {N m : Nat} (S : Net3 N m)

theorem good_of_classes {phi : Fin N → Fin N} {F : Fin 3 → Fin m → Fin m}
    (inv : ∀ x, phi (phi x) = x) (hF : ∀ k x, S.P k (phi x) = F k (S.P k x))
    (Finv : ∀ k u, F k (F k u) = u) (fp : ∀ k u, F k u ≠ u) : GoodInvolution S.adj phi := by
  have Finj : ∀ k u v, F k u = F k v → u = v := fun k u v h => by rw [← Finv k u, h, Finv]
  have pinj : ∀ a b, phi a = phi b → a = b := fun a b e => by rw [← inv a, e, inv]
  refine ⟨inv, fun x y => ?_, fun x => ⟨fun e => ?_, ?_⟩⟩
  · cases h1 : S.adj x y
    · cases h2 : S.adj (phi x) (phi y)
      · rfl
      · obtain ⟨n, k, hk⟩ := S.adj_iff.1 h2
        rw [hF, hF] at hk
        rw [S.adj_of k (fun e => n (by rw [e])) (Finj _ _ _ hk)] at h1; cases h1
    · obtain ⟨n, k, hk⟩ := S.adj_iff.1 h1
      exact S.adj_of k (fun e => n (pinj _ _ e)) (by rw [hF, hF, hk])
  · have := hF 0 x; rw [e] at this; exact fp 0 _ this.symm
  · cases h : S.adj x (phi x)
    · rfl
    · obtain ⟨_, k, hk⟩ := S.adj_iff.1 h
      rw [hF] at hk; exact absurd hk.symm (fp k _)

end Net3

/-- (A), "if", for every order `m`. -/
theorem mpf_of_autotopism {m : Nat} {L : Fin m → Fin m → Fin m} (hL : IsLatin L)
    {f g e : Fin m → Fin m} (hA : FpfInvolAutotopism L f g e) : HasMPF (latinGraph L) := by
  obtain ⟨hf, hg, he, hat⟩ := hA
  let S := latinNet L hL
  let phi : Fin (m * m) → Fin (m * m) := fun x => cell (f (row x)) (g (col x))
  let F : Fin 3 → Fin m → Fin m := fun k => if k.val = 0 then f else if k.val = 1 then g else e
  have inv : ∀ x, phi (phi x) = x := fun x => by
    show cell (f (row (cell (f (row x)) (g (col x))))) (g (col (cell (f (row x)) (g (col x))))) = x
    rw [row_cell, col_cell, hf.1, hg.1, cell_row_col]
  have hF : ∀ k x, S.P k (phi x) = F k (S.P k x) := by
    intro k x
    rcases fin3 k with rfl | rfl | rfl
    · show row (cell _ _) = f (row x); rw [row_cell]
    · show col (cell _ _) = g (col x); rw [col_cell]
    · show L (row (cell _ _)) (col (cell _ _)) = e (L (row x) (col x))
      rw [row_cell, col_cell, hat]
  have Finv : ∀ k u, F k (F k u) = u := by
    intro k u; rcases fin3 k with rfl | rfl | rfl
    · exact hf.1 u
    · exact hg.1 u
    · exact he.1 u
  have fp : ∀ k u, F k u ≠ u := by
    intro k u; rcases fin3 k with rfl | rfl | rfl
    · exact hf.2 u
    · exact hg.2 u
    · exact he.2 u
  rw [latinGraph_eq L hL]
  exact mpf_of_involution S.simple phi (S.good_of_classes inv hF Finv fp)

/-! ### (A), "only if" -/

theorem autotopism_of_mpf {m : Nat} {L : Fin m → Fin m → Fin m} (hL : IsLatin L)
    (hm : 14 ≤ m ∨ m = 8 ∨ m = 10 ∨ m = 12) (hM : HasMPF (latinGraph L)) :
    ∃ f g e, FpfInvolAutotopism L f g e := by
  let S := latinNet L hL
  rw [latinGraph_eq L hL] at hM
  have hm4 : 5 ≤ m := by omega
  have hN : 0 < m * m := Nat.mul_pos (by omega) (by omega)
  obtain ⟨phi, hphi⟩ := S.good_of_mpf (by omega) (deg_cond hm) hN hM
  obtain ⟨F, inv, fp, hF⟩ := S.classes_of_good hm4 hphi
  refine ⟨F 0, F 1, F 2, ⟨inv 0, fp 0⟩, ⟨inv 1, fp 1⟩, ⟨inv 2, fp 2⟩, fun r c => ?_⟩
  have h0 : row (phi (cell r c)) = F 0 (row (cell r c)) := hF 0 (cell r c)
  have h1 : col (phi (cell r c)) = F 1 (col (cell r c)) := hF 1 (cell r c)
  have h2 : L (row (phi (cell r c))) (col (phi (cell r c)))
      = F 2 (L (row (cell r c)) (col (cell r c))) := hF 2 (cell r c)
  rw [h0, h1, row_cell, col_cell] at h2
  exact h2

/-- **(A)** -/
theorem latin_mpf_iff {m : Nat} {L : Fin m → Fin m → Fin m} (hL : IsLatin L)
    (hm : 14 ≤ m ∨ m = 8 ∨ m = 10 ∨ m = 12) :
    HasMPF (latinGraph L) ↔ ∃ f g e, FpfInvolAutotopism L f g e :=
  ⟨autotopism_of_mpf hL hm, fun ⟨_, _, _, hA⟩ => mpf_of_autotopism hL hA⟩

/-- **(B)** -/
theorem latin_no_mpf {m : Nat} {L : Fin m → Fin m → Fin m} (hL : IsLatin L)
    (hm : 14 ≤ m ∨ m = 8 ∨ m = 10 ∨ m = 12) (h4 : m % 4 ≠ 0) : ¬ HasMPF (latinGraph L) := by
  intro hM
  obtain ⟨f, g, e, hA⟩ := autotopism_of_mpf hL hm hM
  exact h4 (four_dvd_of_autotopism hL hA)

/-! ### (C): the table of `Z₂ × Z_{m/2}` with the translations by `(1,0)`, `(0,m/4)`, `(1,m/4)` -/

/-- Addition modulo `n` of two residues. -/
def addm (n a b : Nat) : Nat := if a + b < n then a + b else a + b - n
/-- Subtraction modulo `n` of two residues. -/
def subm (n a b : Nat) : Nat := if b ≤ a then a - b else a + n - b

theorem addm_spec (n a b : Nat) :
    (a + b < n ∧ addm n a b = a + b) ∨ (n ≤ a + b ∧ addm n a b = a + b - n) := by
  unfold addm; split
  · exact Or.inl ⟨by assumption, rfl⟩
  · exact Or.inr ⟨by omega, rfl⟩

theorem subm_spec (n a b : Nat) :
    (b ≤ a ∧ subm n a b = a - b) ∨ (a < b ∧ subm n a b = a + n - b) := by
  unfold subm; split
  · exact Or.inl ⟨by assumption, rfl⟩
  · exact Or.inr ⟨by omega, rfl⟩

/-- Cell `(r, c)` of the table, with `x ↔ (x % 2, x / 2) ∈ Z₂ × Z_n`. -/
def symb (n r c : Nat) : Nat := (r % 2 + c % 2) % 2 + 2 * addm n (r / 2) (c / 2)
/-- Translation by `(α, β)`. -/
def transl (n α β x : Nat) : Nat := (x % 2 + α) % 2 + 2 * addm n (x / 2) β

theorem symb_lt {t r c : Nat} (hr : r < 4 * t) (hc : c < 4 * t) : symb (2 * t) r c < 4 * t := by
  unfold symb
  have := addm_spec (2 * t) (r / 2) (c / 2)
  omega

theorem transl_lt {t α β x : Nat} (hβ : β ≤ t) (hx : x < 4 * t) :
    transl (2 * t) α β x < 4 * t := by
  unfold transl
  have := addm_spec (2 * t) (x / 2) β
  omega

theorem transl_invol {t α β x : Nat} (_hα : α ≤ 1) (hβ : β = 0 ∨ 2 * β = 2 * t) (hx : x < 4 * t) :
    transl (2 * t) α β (transl (2 * t) α β x) = x := by
  have s1 := addm_spec (2 * t) (x / 2) β
  have s2 := addm_spec (2 * t) (transl (2 * t) α β x / 2) β
  unfold transl at *
  omega

theorem transl_ne {t α β x : Nat} (h : α = 1 ∨ (0 < β ∧ β < 2 * t)) (_hx : x < 4 * t) :
    transl (2 * t) α β x ≠ x := by
  have s1 := addm_spec (2 * t) (x / 2) β
  unfold transl
  omega

theorem symb_transl {t r c : Nat} (ht : 0 < t) (hr : r < 4 * t) (hc : c < 4 * t) :
    symb (2 * t) (transl (2 * t) 1 0 r) (transl (2 * t) 0 t c)
      = transl (2 * t) 1 t (symb (2 * t) r c) := by
  have s1 := addm_spec (2 * t) (r / 2) 0
  have s2 := addm_spec (2 * t) (c / 2) t
  have s3 := addm_spec (2 * t) (r / 2) (c / 2)
  have s4 := addm_spec (2 * t) (transl (2 * t) 1 0 r / 2) (transl (2 * t) 0 t c / 2)
  have s5 := addm_spec (2 * t) (symb (2 * t) r c / 2) t
  unfold symb transl at *
  omega

theorem symb_row_exists {t r s : Nat} (hr : r < 4 * t) (hs : s < 4 * t) :
    ∃ c, c < 4 * t ∧ symb (2 * t) r c = s := by
  have s1 := subm_spec (2 * t) (s / 2) (r / 2)
  refine ⟨(s % 2 + r % 2) % 2 + 2 * subm (2 * t) (s / 2) (r / 2), by omega, ?_⟩
  have s2 := addm_spec (2 * t) (r / 2) (((s % 2 + r % 2) % 2 + 2 * subm (2 * t) (s / 2) (r / 2)) / 2)
  unfold symb
  omega

theorem symb_col_exists {t c s : Nat} (hc : c < 4 * t) (hs : s < 4 * t) :
    ∃ r, r < 4 * t ∧ symb (2 * t) r c = s := by
  have s1 := subm_spec (2 * t) (s / 2) (c / 2)
  refine ⟨(s % 2 + c % 2) % 2 + 2 * subm (2 * t) (s / 2) (c / 2), by omega, ?_⟩
  have s2 := addm_spec (2 * t) (((s % 2 + c % 2) % 2 + 2 * subm (2 * t) (s / 2) (c / 2)) / 2) (c / 2)
  unfold symb
  omega

theorem symb_row_inj {t r c c' : Nat} (_hr : r < 4 * t) (hc : c < 4 * t) (hc' : c' < 4 * t)
    (h : symb (2 * t) r c = symb (2 * t) r c') : c = c' := by
  have s1 := addm_spec (2 * t) (r / 2) (c / 2)
  have s2 := addm_spec (2 * t) (r / 2) (c' / 2)
  unfold symb at h
  omega

theorem symb_col_inj {t r r' c : Nat} (hr : r < 4 * t) (hr' : r' < 4 * t) (_hc : c < 4 * t)
    (h : symb (2 * t) r c = symb (2 * t) r' c) : r = r' := by
  have s1 := addm_spec (2 * t) (r / 2) (c / 2)
  have s2 := addm_spec (2 * t) (r' / 2) (c / 2)
  unfold symb at h
  omega

/-- **(C)** -/
theorem latin_mpf_exists (m : Nat) (hm : 4 ≤ m) (h4 : m % 4 = 0) :
    ∃ L : Fin m → Fin m → Fin m, IsLatin L ∧ HasMPF (latinGraph L) := by
  obtain ⟨t, rfl⟩ : ∃ t, m = 4 * t := ⟨m / 4, by omega⟩
  have ht : 0 < t := by omega
  let L : Fin (4 * t) → Fin (4 * t) → Fin (4 * t) := fun r c =>
    ⟨symb (2 * t) r.val c.val, symb_lt r.isLt c.isLt⟩
  let tr : Nat → Nat → Fin (4 * t) → Fin (4 * t) := fun α β x =>
    if hβ : β ≤ t then ⟨transl (2 * t) α β x.val, transl_lt hβ x.isLt⟩ else x
  have trv : ∀ α β (hβ : β ≤ t) x, (tr α β x).val = transl (2 * t) α β x.val := by
    intro α β hβ x; simp [tr, hβ]
  have hL : IsLatin L := by
    refine ⟨fun r s => ?_, fun r c c' h => ?_, fun c s => ?_, fun c r r' h => ?_⟩
    · obtain ⟨c, hc, e⟩ := symb_row_exists r.isLt s.isLt
      exact ⟨⟨c, hc⟩, Fin.ext e⟩
    · exact Fin.ext (symb_row_inj r.isLt c.isLt c'.isLt (congrArg Fin.val h))
    · obtain ⟨r, hr, e⟩ := symb_col_exists c.isLt s.isLt
      exact ⟨⟨r, hr⟩, Fin.ext e⟩
    · exact Fin.ext (symb_col_inj r.isLt r'.isLt c.isLt (congrArg Fin.val h))
  have fpf : ∀ α β, β ≤ t → α ≤ 1 → (β = 0 ∨ 2 * β = 2 * t) → (α = 1 ∨ (0 < β ∧ β < 2 * t)) →
      FpfInvol (tr α β) := by
    intro α β hβ hα hβ2 hne
    refine ⟨fun x => Fin.ext ?_, fun x e => ?_⟩
    · rw [trv α β hβ, trv α β hβ]; exact transl_invol hα hβ2 x.isLt
    · have := congrArg Fin.val e; rw [trv α β hβ] at this
      exact transl_ne hne x.isLt this
  refine ⟨L, hL, mpf_of_autotopism hL (f := tr 1 0) (g := tr 0 t) (e := tr 1 t)
    ⟨fpf 1 0 (by omega) (by omega) (by omega) (by omega),
     fpf 0 t (by omega) (by omega) (by omega) (by omega),
     fpf 1 t (by omega) (by omega) (by omega) (by omega), fun r c => Fin.ext ?_⟩⟩
  show symb (2 * t) (tr 1 0 r).val (tr 0 t c).val = (tr 1 t (L r c)).val
  rw [trv 1 0 (by omega), trv 0 t (by omega), trv 1 t (by omega)]
  exact symb_transl ht r.isLt c.isLt

end AutoMath.LatinSquareMPF
