import AutoMath.LatinSquareMPFSix
import AutoMath.LatinCyclicMPF

/-! # Order five (Init only)

For degree pair (2,6), each edge of the graph of two-step H walks
lies in a triangle that is a whole component. The key is to identify
the remaining six neighbours at two vertices with the same set. -/

namespace AutoMath.LatinSquareMPF
open AutoMath.QuadrangleMPF AutoMath.LatinCyclicMPF

/-- Handshaking for simple regular graphs on an odd number of vertices. -/
theorem odd_regular_even {N d : Nat} {H : Fin N → Fin N → Bool}
    (odd : N % 2 = 1) (hH : Simple H) (hd : ∀ i, cnt (H i) = d) : d % 2 = 0 := by
  let up (i j : Fin N) := if i < j then ind (H i j) else 0
  have split (i j) : ind (H i j) = up i j + up j i := by
    rcases Nat.lt_trichotomy i.val j.val with lt | eq | gt
    · simp [up, Fin.lt_def, lt, Nat.not_lt_of_ge (Nat.le_of_lt lt)]
    · have : i = j := Fin.ext eq
      subst j
      simp [up, hH.irrefl]
    · simp [up, Fin.lt_def, gt, Nat.not_lt_of_ge (Nat.le_of_lt gt), hH.symm j i]
  have rowSum (i : Fin N) : d = fsum (up i) + fsum (fun j => up j i) := by
    rw [← hd i, ← fsum_add]
    exact fsum_congr (split i)
  have total := fsum_congr rowSum
  rw [fsum_const, fsum_add, fsum_comm up] at total
  have even : (N * d) % 2 = 0 := by omega
  rwa [Nat.mul_mod, odd, Nat.one_mul, Nat.mod_mod] at even

namespace Five

variable {N : Nat} {G H K : Fin N → Fin N → Bool}

theorem other {p : Fin N → Bool} (two : cnt p = 2) {x} (hx : p x = true) :
    ∃ y, x ≠ y ∧ p y = true ∧ ∀ w, p w = true → w = x ∨ w = y := by
  have rem := cnt_remove_mem hx
  let q w := p w && !decide (w = x)
  have one : cnt q = 1 := by unfold q; omega
  obtain ⟨y, hy⟩ := exists_of_cnt_pos (p := q) (by omega)
  have eq (w) (hw : q w = true) := eq_of_cnt_le_one (Nat.le_of_eq one) hw hy
  simp [q] at hy
  refine ⟨y, Ne.symm hy.2, hy.1, fun w hw => ?_⟩
  by_cases e : w = x
  · exact Or.inl e
  · exact Or.inr (eq _ (by simp [q, hw, e]))

theorem two_only {p : Fin N → Bool} (two : cnt p = 2) {x y} (ne : x ≠ y)
    (hx : p x = true) (hy : p y = true) (w) (hw : p w = true) : w = x ∨ w = y := by
  obtain ⟨z, _, _, all⟩ := other two hx
  have := (all y hy).resolve_left (Ne.symm ne)
  rw [this]
  exact all w hw

/-- Equal K rows would also give equal target rows, which is impossible. -/
theorem no_twins (par : HasParameters G 12 5 6) (hp : IsProd G K H)
    {a b} (eq : ∀ w, K a w = K b w) : a = b := by
  apply Classical.byContradiction
  intro ne
  have le : cnt (G a) ≤ cnt (fun w => G a w && G b w) := by
    apply cnt_le
    intro w hw
    obtain ⟨i, hi, hiw⟩ := (hp a w).1 hw
    exact (Bool.and_eq_true _ _).mpr ⟨hw, path_adj hp ((eq i).symm.trans hi) hiw⟩
  rw [par.degree] at le
  cases e : G a b
  · rw [par.nonadjacent _ _ ne e] at le; contradiction
  · rw [par.adjacent _ _ e] at le; contradiction

/-- The two K rows partition G(x). Each is the full intersection
of G(x) with the row at the corresponding other H endpoint. -/
theorem pair_intersection (par : HasParameters G 12 5 6)
    (hp : IsProd G H K) (hb : ∀ t, cnt (K t) = 6)
    {x y i} (ne : x ≠ y) (hx : H x i = true) (hy : H y i = true) :
    ∀ w, G x w = true → G y w = true → K i w = true := by
  have sub (w) (hw : K i w = true) : (G x w && G y w) = true := by
    simp [path_adj hp hx hw, path_adj hp hy hw]
  have le : cnt (fun w => G x w && G y w) ≤ cnt (K i) := by
    rw [hb]
    cases e : G x y
    · exact Nat.le_of_eq (par.nonadjacent _ _ ne e)
    · rw [par.adjacent _ _ e]; decide
  exact fun w u v => sub_of_cnt sub le w (by simp [u, v])

variable (S : Net3 N 5)

/-- If x has two partners y,z through different middle vertices,
y and z are nonadjacent. Otherwise the line through y,z meets a
different-class line through x in a forbidden common neighbour. -/
theorem independent (par : HasParameters S.adj 12 5 6)
    (hH : Simple H) (hp : IsProd S.adj H K) (ha : ∀ t, cnt (H t) = 2)
    (hb : ∀ t, cnt (K t) = 6) {x y z i j}
    (ij : i ≠ j) (xy : x ≠ y) (xz : x ≠ z)
    (xi : H x i = true) (yi : H y i = true) (xj : H x j = true) (zj : H z j = true) :
    y ≠ z ∧ S.adj y z = false := by
  have dis (w) (wx : S.adj x w = true) (wy : S.adj y w = true) (wz : S.adj z w = true) : False :=
    ij ((hp x w).2.1 i j xi (pair_intersection par hp hb xy xi yi w wx wy)
      xj (pair_intersection par hp hb xz xj zj w wx wz))
  have yz : y ≠ z := by
    intro e
    subst z
    obtain ⟨w, hw⟩ := exists_of_cnt_pos (p := K i) (by rw [hb]; decide)
    exact dis w (path_adj hp xi hw) (path_adj hp yi hw) (path_adj hp yi hw)
  refine ⟨yz, ?_⟩
  cases e : S.adj y z
  · rfl
  obtain ⟨_, k, ek⟩ := S.adj_iff.mp e
  obtain ⟨l, _, kl, _, _⟩ := others k
  obtain ⟨w, wk, wl⟩ := S.surj k l (S.P k y) (S.P l x) kl
  have sep := @Net3.separate _ _ S H K 2 6 hH hp ha hb (by decide) (by decide)
  have p := sep ((hH.symm i x).trans xi) ((hH.symm i y).trans yi) xy
  have q := sep ((hH.symm j x).trans xj) ((hH.symm j z).trans zj) xz
  exact (dis w (S.adj_of l (by rintro rfl; exact p k wk) wl.symm)
    (S.adj_of k (by rintro rfl; exact p l wl.symm) wk.symm)
    (S.adj_of k (by rintro rfl; exact q l wl.symm) (wk.trans ek).symm)).elim

/-- Boolean support of H², including its diagonal. -/
noncomputable def block (H : Fin N → Fin N → Bool) (x w : Fin N) :=
  bool (∃ t, H x t = true ∧ H w t = true)

theorem block_eq (hH : Simple H) (ha : ∀ t, cnt (H t) = 2)
    {x y z i j} (ij : i ≠ j) (xy : x ≠ y) (xz : x ≠ z)
    (xi : H x i = true) (yi : H y i = true) (xj : H x j = true) (zj : H z j = true) (w) :
    block H x w = true ↔ w = x ∨ w = y ∨ w = z := by
  rw [block, bool_iff]
  constructor
  · rintro ⟨t, xt, wt⟩
    rcases two_only (ha x) ij xi xj _ xt with rfl | rfl
    · have := two_only (ha t) xy ((hH.symm _ _).trans xi) ((hH.symm _ _).trans yi)
        w ((hH.symm _ _).trans wt)
      grind
    · have := two_only (ha t) xz ((hH.symm _ _).trans xj) ((hH.symm _ _).trans zj)
        w ((hH.symm _ _).trans wt)
      grind
  · rintro (rfl | rfl | rfl)
    · exact ⟨i, xi, xi⟩
    · exact ⟨i, xi, yi⟩
    · exact ⟨j, xj, zj⟩

theorem triples (par : HasParameters S.adj 12 5 6) (hH : Simple H) (hK : Simple K)
    (hp : IsProd S.adj H K) (ha : ∀ t, cnt (H t) = 2) (hb : ∀ t, cnt (K t) = 6)
    (x : Fin N) :
    cnt (block H x) = 3 ∧ block H x x = true ∧ ∀ w, block H x w = true → block H w = block H x := by
  obtain ⟨i, j, ij, xi, xj⟩ := exists_two (Nat.le_of_eq (ha x).symm)
  obtain ⟨y, xy, iy, _⟩ := other (ha i) ((hH.symm _ _).trans xi)
  obtain ⟨z, xz, jz, _⟩ := other (ha j) ((hH.symm _ _).trans xj)
  have yi := (hH.symm y i).trans iy
  have zj := (hH.symm z j).trans jz
  obtain ⟨yz, off⟩ := independent S par hH hp ha hb ij xy xz xi yi xj zj
  obtain ⟨k, ik, yk, uy⟩ := other (ha y) yi
  obtain ⟨l, jl, zl, uz⟩ := other (ha z) zj
  let C w := S.adj y w && S.adj z w
  have common : cnt C = 6 := par.nonadjacent _ _ yz off
  have left (w) (hw : C w = true) : K k w = true := by
    obtain ⟨wy, wz⟩ := (Bool.and_eq_true _ _).mp hw
    obtain ⟨t, ht, htw⟩ := (hp y w).1 wy
    rcases uy t ht with rfl | rfl
    · exact (ij ((hp x w).2.1 _ _ xi htw xj
        (pair_intersection par hp hb xz xj zj w (path_adj hp xi htw) wz))).elim
    · exact htw
  have right (w) (hw : C w = true) : K l w = true := by
    obtain ⟨wy, wz⟩ := (Bool.and_eq_true _ _).mp hw
    obtain ⟨t, ht, htw⟩ := (hp z w).1 wz
    rcases uz t ht with rfl | rfl
    · exact (ij ((hp x w).2.1 _ _ xi
        (pair_intersection par hp hb xy xi yi w (path_adj hp xj htw) wy) xj htw)).elim
    · exact htw
  have kl : k = l := by
    apply no_twins par (prod_swap S.simple hH hK hp)
    intro w
    have u := sub_of_cnt left (by rw [common, hb]; decide) w
    have v := sub_of_cnt right (by rw [common, hb]; decide) w
    exact Bool.eq_iff_iff.mpr ⟨fun hw => right w (u hw), fun hw => left w (v hw)⟩
  subst l
  have bx := block_eq hH ha ij xy xz xi yi xj zj
  have by' := block_eq hH ha ik (Ne.symm xy) yz yi xi yk zl
  have bz := block_eq hH ha jl (Ne.symm xz) (Ne.symm yz) zj xj zl yk
  refine ⟨?_, (bx x).mpr (.inl rfl), ?_⟩
  · have a := cnt_remove_mem ((bx x).mpr (.inl rfl))
    have b := cnt_remove_mem (p := fun w => block H x w && !decide (w = x)) (c := y)
      (by simp [bx, Ne.symm xy])
    have c : cnt (fun w => (block H x w && !decide (w = x)) && !decide (w = y)) = 1 := by
      apply cnt_unique (c := z)
      · simp [bx, Ne.symm xz, Ne.symm yz]
      · intro w hw
        simp [bx] at hw
        grind
    omega
  · intro w hw
    rcases (bx w).mp hw with rfl | rfl | rfl
    · rfl
    · funext t
      have := bx t
      have := by' t
      grind
    · funext t
      have := bx t
      have := bz t
      grind

/-- Equal blocks choose the same representative. Its fibre has size three. -/
theorem divisible (R : Fin N → Fin N → Bool)
    (h : ∀ x, cnt (R x) = 3 ∧ R x x = true ∧ ∀ w, R x w = true → R w = R x) : N % 3 = 0 := by
  let rep (p : Fin N → Bool) (hp : cnt p = 3) :=
    Classical.choose (exists_of_cnt_pos (p := p) (by omega))
  let f x := rep (R x) (h x).1
  have mem (x) : R x (f x) = true :=
    Classical.choose_spec (exists_of_cnt_pos (p := R x) (by rw [(h x).1]; decide))
  have same {x y} (e : R x = R y) : f x = f y := by
    unfold f
    congr
    exact (h x).1
  let sel v := decide (f v = v)
  have count (v) : cnt (fun x => true && decide (f x = v)) = 3 * ind (sel v) := by
    have link (x) (ex : f x = v) : R v = R x := (h x).2.2 v (ex ▸ mem x)
    by_cases hv : f v = v
    · simp only [sel, hv, decide_true, ind_true, Nat.mul_one]
      rw [← (h v).1]
      apply cnt_congr
      intro x
      have a (e : f x = v) : R v x = true := (link x e).symm ▸ (h x).2.1
      have b (e : R v x = true) : f x = v := (same ((h v).2.2 x e)).trans hv
      simp
      grind
    · simp only [sel, hv, decide_false, ind_false, Nat.mul_zero]
      apply cnt_zero
      intro x
      have e : f x ≠ v := fun e => hv ((same (link x e)).trans e)
      simp [e]
  have total := cnt_fiber f (fun _ => true)
  rw [cnt_true, fsum_congr count, fsum_mul_left] at total
  omega

end Five

theorem latin_no_mpf_five {L : Fin 5 → Fin 5 → Fin 5} (hL : IsLatin L) :
    ¬ HasMPF (latinGraph L) := by
  intro h
  let S := latinNet L hL
  obtain ⟨H, K, a, b, hH, hK, hp, ha, hb, le, ab⟩ := S.ordered_factors (by decide) 0 h
  change a * b = 12 at ab
  have small : a < 4 := Nat.lt_of_not_ge fun ge => by
    have : 4 * 4 ≤ a * b := Nat.mul_le_mul ge (Nat.le_trans ge le)
    omega
  have even := odd_regular_even (by decide) hH ha
  have nz : a ≠ 0 := by intro e; simp [e] at ab
  have : a = 2 := by omega
  subst a
  have : b = 6 := by omega
  subst b
  have par : HasParameters S.adj 12 5 6 := latin_parameters (by decide) hL
  exact absurd (Five.divisible _ (Five.triples S par hH hK hp ha hb)) (by decide)

end AutoMath.LatinSquareMPF
