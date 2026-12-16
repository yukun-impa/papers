import AutoMath.LatinSquareMPF

/-! # Matrix product factorizations of abelian group tables

The table admits an autotopism by three fixed-point-free involutions iff the
group has two distinct elements of order two. This part has no size bound.
The graph conclusion for arbitrary simple factors uses `latin_mpf_iff`.

We use the affine form of autotopisms (Clavier, arXiv:1201.5655, Prop. 2.1).
The positive graph direction also follows from Herman and Miraftab,
arXiv:2512.17110, Cor. 2.13 on the Cayley graph of the direct square.
-/

namespace AutoMath.LatinAbelianMPF
open AutoMath.QuadrangleMPF AutoMath.LatinSquareMPF

variable {m : Nat} {L : Fin m → Fin m → Fin m} {z : Fin m}

local infixl:65 " ⊞ " => L

/-- The operation is supplied by the table, independently of addition on residues. -/
structure Laws (L : Fin m → Fin m → Fin m) (z : Fin m) : Prop where
  assoc : ∀ x y t, L (L x y) t = L x (L y t)
  comm : ∀ x y, L x y = L y x
  zero : ∀ x, L x z = x
  inv : ∀ x, ∃ y, L x y = z

namespace Laws

variable (G : Laws L z)
include G

theorem zero_left (x) : z ⊞ x = x := (G.comm _ _).trans (G.zero _)

theorem cancel {x y t} (h : x ⊞ t = y ⊞ t) : x = y := by
  obtain ⟨u, hu⟩ := G.inv t
  have he := congrArg (fun w => w ⊞ u) h
  simpa only [G.assoc, hu, G.zero] using he

theorem cancel_left {x y t} (h : t ⊞ x = t ⊞ y) : x = y := by
  rw [G.comm t x, G.comm t y] at h
  exact G.cancel h

theorem solve (t s) : ∃ x, x ⊞ t = s := by
  obtain ⟨u, hu⟩ := G.inv t
  exact ⟨s ⊞ u, by rw [G.assoc, G.comm u, hu, G.zero]⟩

theorem isLatin : IsLatin L := by
  refine ⟨fun r s => ?_, fun _ _ _ h => G.cancel_left h, G.solve, fun _ _ _ h => G.cancel h⟩
  obtain ⟨x, hx⟩ := G.solve r s
  exact ⟨x, (G.comm _ _).trans hx⟩

theorem interchange (x y u v) : x ⊞ y ⊞ (u ⊞ v) = x ⊞ u ⊞ (y ⊞ v) := by
  rw [G.assoc x, ← G.assoc y, G.comm y u, G.assoc u, ← G.assoc x]

theorem translate_count (t) (p : Fin m → Bool) :
    cnt p = cnt (fun x => p (x ⊞ t)) :=
  cnt_bij (fun x => x ⊞ t) (fun _ _ h => G.cancel h) (G.solve t) p

/-- Normalize the row map at zero. The involution law exhibits the inverse
of the common additive map, and both offsets are inverted by this map. -/
theorem affine {f g e : Fin m → Fin m} (h : FpfInvolAutotopism L f g e) :
    ∃ φ : Fin m → Fin m,
      (∀ x y, φ (x ⊞ y) = φ x ⊞ φ y) ∧ (∀ x, φ (φ x) = x) ∧
      φ (f z) ⊞ f z = z ∧ φ (g z) ⊞ g z = z ∧
      (∀ x, f x = φ x ⊞ f z) ∧ (∀ x, g x = φ x ⊞ g z) ∧
      (∀ x, e x = φ x ⊞ (f z ⊞ g z)) := by
  obtain ⟨hf, hg, _, hat⟩ := h
  obtain ⟨u, hu⟩ := G.inv (f z)
  let φ x := f x ⊞ u
  have F (x) : f x = φ x ⊞ f z := by
    unfold φ
    rw [G.assoc, G.comm u, hu, G.zero]
  have E (x) : e x = φ x ⊞ (f z ⊞ g z) := by
    rw [← G.assoc, ← F, hat, G.zero]
  have B (x) : g x = φ x ⊞ g z := by
    apply G.cancel_left (t := f z)
    rw [hat, G.zero_left, E, ← G.assoc, G.comm (φ x), G.assoc]
  have add (x y) : φ (x ⊞ y) = φ x ⊞ φ y := by
    apply G.cancel (t := f z ⊞ g z)
    rw [← E, ← hat, G.interchange (φ x) (φ y), ← F, ← B]
  have ha := (F (f z)).symm.trans (hf.1 z)
  have hb := (B (g z)).symm.trans (hg.1 z)
  refine ⟨φ, add, ?_, ha, hb, F, B, E⟩
  intro x
  have h2 := (F (f x)).symm.trans (hf.1 x)
  rw [F x, add, G.assoc, ha, G.zero] at h2
  exact h2

/-- Image of the subset `H` under doubling. -/
noncomputable def doubles (L : Fin m → Fin m → Fin m) (H : Fin m → Bool) (v : Fin m) :=
  bool (∃ x, H x = true ∧ L x x = v)

/-- Each nonempty fibre on `H` translates into the full kernel of doubling. -/
theorem fibre_bound (H : Fin m → Bool) :
    cnt H ≤ cnt (doubles L H) * cnt (fun x => decide (x ⊞ x = z)) := by
  let K x := decide (x ⊞ x = z)
  rw [cnt_fiber (fun x => x ⊞ x) H]
  change _ ≤ fsum (fun v => ind (doubles L H v)) * cnt K
  rw [← fsum_mul_right]
  apply fsum_le
  intro v
  change cnt (fun x => H x && decide (x ⊞ x = v)) ≤ ind (doubles L H v) * cnt K
  cases hv : doubles L H v with
  | false =>
    rw [ind_false, Nat.zero_mul]
    apply Nat.le_of_eq
    apply cnt_zero
    intro x
    apply Bool.eq_false_iff.mpr
    intro hx
    obtain ⟨h, he⟩ := Bool.and_eq_true_iff.mp hx
    have yes : doubles L H v = true := bool_of ⟨x, h, of_decide_eq_true he⟩
    rw [hv] at yes
    cases yes
  | true =>
    obtain ⟨y, _, hy⟩ := bool_iff.mp hv
    rw [ind_true, Nat.one_mul, G.translate_count y]
    apply cnt_le
    intro x hx
    have he := of_decide_eq_true (Bool.and_eq_true_iff.mp hx).2
    rw [G.interchange, hy] at he
    exact decide_eq_true (G.cancel (he.trans (G.zero_left v).symm))

/-- Counting a disjoint union of a subset and a translate. -/
private theorem pair_count (p : Fin m → Bool) (t : Fin m)
    (sep : ∀ x, p x = true → p (x ⊞ t) = true → False) :
    cnt (fun x => p x || p (x ⊞ t)) = 2 * cnt p := by
  rw [cnt_or_eq p (fun x => p (x ⊞ t)) (fun x hx => Bool.eq_false_iff.mpr (sep x hx)),
    ← G.translate_count, Nat.two_mul]

/-- Four disjoint cosets in `H`. Membership in `H` is invariant under
translation by its members. Write `P = 2H` and count the union of `P` and
`P - a`, then that union and its translate by `-b`. -/
theorem four_cosets (H : Fin m → Bool)
    (shift : ∀ x y, H y = true → (H (x ⊞ y) = true ↔ H x = true))
    {a b} (ha : H a = true) (hb : H b = true)
    (na : doubles L H a ≠ true) (nb : doubles L H b ≠ true)
    (nab : doubles L H (a ⊞ b) ≠ true) :
    4 * cnt (doubles L H) ≤ cnt H := by
  let P := doubles L H
  have sub {x} (hx : P x = true) : H x = true := by
    obtain ⟨u, hu, rfl⟩ := bool_iff.mp hx
    exact (shift u u hu).mpr hu
  have diff {x t} (hx : P x = true) (ht : P (x ⊞ t) = true) : P t = true := by
    obtain ⟨u, hu, eu⟩ := bool_iff.mp hx
    obtain ⟨v, hv, ev⟩ := bool_iff.mp ht
    obtain ⟨w, hw⟩ := G.solve u v
    refine bool_of ⟨w, (shift w u hu).mp (hw.symm ▸ hv), ?_⟩
    apply G.cancel (t := x)
    rw [← eu, G.interchange, hw, ev, eu, G.comm t]
  have add_two {x} (hx : P x = true) : P (x ⊞ (a ⊞ a)) = true := by
    obtain ⟨u, hu, eu⟩ := bool_iff.mp hx
    exact bool_of ⟨u ⊞ a, (shift u a ha).mpr hu, by rw [G.interchange, eu]⟩
  let Q x := P x || P (x ⊞ a)
  have countQ : cnt Q = 2 * cnt P :=
    G.pair_count P a (fun _ hx hy => na (diff hx hy))
  have subQ {x} (hx : Q x = true) : H x = true := by
    rcases Bool.or_eq_true_iff.mp hx with h | h
    · exact sub h
    · exact (shift x a ha).mp (sub h)
  have sep (x) (hx : Q x = true) (hy : Q (x ⊞ b) = true) : False := by
    rcases Bool.or_eq_true_iff.mp hx with h | h <;>
      rcases Bool.or_eq_true_iff.mp hy with k | k
    · exact nb (diff h k)
    · rw [G.assoc, G.comm b a] at k
      exact nab (diff h k)
    · -- From x + a and x + b in P, add 2a to the latter to get difference a + b.
      have hk := add_two k
      rw [G.interchange x b, G.comm b a] at hk
      exact nab (diff h hk)
    · rw [G.assoc, G.comm b a, ← G.assoc] at k
      exact nb (diff h k)
  have bound : cnt (fun x => Q x || Q (x ⊞ b)) ≤ cnt H := by
    apply cnt_le
    intro x hx
    rcases Bool.or_eq_true_iff.mp hx with h | h
    · exact subQ h
    · exact (shift x b hb).mp (subQ h)
  rw [G.pair_count Q b sep, countQ, ← Nat.mul_assoc] at bound
  exact bound

/-- Necessity, quantified as a bound on the size of the two-torsion subgroup. -/
theorem four_le_two_torsion {f g e : Fin m → Fin m} (h : FpfInvolAutotopism L f g e) :
    4 ≤ cnt (fun x => decide (x ⊞ x = z)) := by
  obtain ⟨φ, add, _, ha, hb, F, B, E⟩ := G.affine h
  let H x := decide (φ x ⊞ x = z)
  have shift (x y) (hy : H y = true) : H (x ⊞ y) = true ↔ H x = true := by
    simp only [H, decide_eq_true_eq] at hy ⊢
    rw [add, G.interchange, hy, G.zero]
  -- A fixed-point-free component excludes its offset from the image of
  -- 1 - φ, in particular from 2H since φ(x) + 2x = x for x in H.
  have miss {t} (free : ∀ x, φ x ⊞ t ≠ x) : doubles L H t ≠ true := by
    intro ht
    obtain ⟨x, hx, rfl⟩ := bool_iff.mp ht
    apply free x
    rw [← G.assoc, of_decide_eq_true hx, G.zero_left]
  have lower := G.four_cosets H shift (a := f z) (b := g z)
    (decide_eq_true ha) (decide_eq_true hb)
    (miss (fun x => by rw [← F]; exact h.1.2 x))
    (miss (fun x => by rw [← B]; exact h.2.1.2 x))
    (miss (fun x => by rw [← E]; exact h.2.2.1.2 x))
  have pos : 0 < cnt (doubles L H) :=
    cnt_pos (i := f z ⊞ f z) (bool_of ⟨f z, decide_eq_true ha, rfl⟩)
  rw [Nat.mul_comm] at lower
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans lower (G.fibre_bound H)) pos

/-- Extract two distinct nonidentity elements killed by doubling. -/
theorem two_involutions {f g e : Fin m → Fin m} (h : FpfInvolAutotopism L f g e) :
    ∃ u v, u ≠ z ∧ v ≠ z ∧ u ≠ v ∧ u ⊞ u = z ∧ v ⊞ v = z := by
  let K x := decide (x ⊞ x = z)
  have size : 4 ≤ cnt K := G.four_le_two_torsion h
  let P x := K x && !decide (x = z)
  have pos : 3 ≤ cnt P := by
    have bound : cnt K ≤ cnt P + 1 := cnt_remove K z
    omega
  obtain ⟨u, hu⟩ := exists_of_cnt_pos (p := P) (by omega)
  have bound := cnt_remove P u
  obtain ⟨v, hv⟩ := exists_of_cnt_pos (p := fun x => P x && !decide (x = u)) (by omega)
  simp [P, K] at hu hv
  exact ⟨u, v, hu.2, hv.1.2, Ne.symm hv.2, hu.1, hv.1.1⟩

/-- The three translations by `u`, `v` and `u + v` work in every order. -/
theorem translations {u v} (hu : u ≠ z) (hv : v ≠ z) (hne : u ≠ v)
    (du : u ⊞ u = z) (dv : v ⊞ v = z) :
    FpfInvolAutotopism L (fun x => x ⊞ u) (fun x => x ⊞ v) (fun x => x ⊞ (u ⊞ v)) := by
  have tr (t) (ht : t ≠ z) (dt : t ⊞ t = z) : FpfInvol (fun x => x ⊞ t) := by
    refine ⟨fun x => ?_, fun x hx => ht (G.cancel_left (hx.trans (G.zero x).symm))⟩
    change x ⊞ t ⊞ t = x
    rw [G.assoc, dt, G.zero]
  have huv : u ⊞ v ≠ z := fun he => hne (G.cancel (he.trans dv.symm))
  have d : u ⊞ v ⊞ (u ⊞ v) = z := by rw [G.interchange, du, dv, G.zero]
  exact ⟨tr u hu du, tr v hv dv, tr _ huv d, fun x y => G.interchange x u y v⟩

/-- Known Cayley construction, with no order restriction. -/
theorem mpf_of_two {u v} (hu : u ≠ z) (hv : v ≠ z) (hne : u ≠ v)
    (du : u ⊞ u = z) (dv : v ⊞ v = z) : HasMPF (latinGraph L) :=
  mpf_of_autotopism G.isLatin (G.translations hu hv hne du dv)

end Laws

/-- The group-table criterion, independent of any graph size hypothesis. -/
theorem abelian_autotopism_iff (L : Fin m → Fin m → Fin m) (z : Fin m)
    (assoc : ∀ x y t, L (L x y) t = L x (L y t)) (comm : ∀ x y, L x y = L y x)
    (zero : ∀ x, L x z = x) (inv : ∀ x, ∃ y, L x y = z) :
    (∃ f g e, FpfInvolAutotopism L f g e) ↔
      ∃ u v, u ≠ z ∧ v ≠ z ∧ u ≠ v ∧ L u u = z ∧ L v v = z := by
  let G : Laws L z := ⟨assoc, comm, zero, inv⟩
  constructor
  · rintro ⟨f, g, e, h⟩
    exact G.two_involutions h
  · rintro ⟨u, v, hu, hv, hne, du, dv⟩
    exact ⟨_, _, _, G.translations hu hv hne du dv⟩

/-- The Latin square graph of an abelian group table has an exact matrix
product factorization by arbitrary simple factors iff there are two
distinct elements of order two, in the range of `latin_mpf_iff`. -/
theorem abelian_mpf_iff (L : Fin m → Fin m → Fin m) (z : Fin m)
    (assoc : ∀ x y t, L (L x y) t = L x (L y t)) (comm : ∀ x y, L x y = L y x)
    (zero : ∀ x, L x z = x) (inv : ∀ x, ∃ y, L x y = z)
    (hm : 14 ≤ m ∨ m = 8 ∨ m = 10 ∨ m = 12) :
    HasMPF (latinGraph L) ↔
      ∃ u v, u ≠ z ∧ v ≠ z ∧ u ≠ v ∧ L u u = z ∧ L v v = z := by
  let G : Laws L z := ⟨assoc, comm, zero, inv⟩
  exact (latin_mpf_iff G.isLatin hm).trans (abelian_autotopism_iff L z assoc comm zero inv)

end AutoMath.LatinAbelianMPF
