import Init
import AutoMath.LatinSquareMPFNet

/-! # Factorizations of three-class net graphs (Init only)

Lemmas for the collinearity graph `S.adj` of a
`Net3 N m`:
* `regular_net`: both factors of a factorization are regular;
* `nbr_line`: if the degrees satisfy `a ≥ 7`, `b ≥ 2`, both neighbourhoods of every vertex
  lie on one line;
* `no_both_ge_two`: this is impossible (a double count along one line);
* `good_of_mpf`: hence one factor is a perfect matching, i.e. a good involution;
* `class_pres`, `classes_of_good`: a good involution preserves each parallel class and
  induces a fixed-point-free involution on the lines of each class. -/

namespace AutoMath.LatinSquareMPF
open AutoMath.QuadrangleMPF

namespace Net3
variable {N m : Nat} (S : Net3 N m) {H K : Fin N → Fin N → Bool}

/-! ### Step 1 -/

theorem regular_net (hm : 2 ≤ m) (hH : Simple H) (hK : Simple K) (hP : IsProd S.adj H K)
    (x y : Fin N) : cnt (H x) = cnt (H y) ∧ cnt (K x) = cnt (K y) := by
  have hG := S.simple
  have hP' := prod_swap hG hH hK hP
  have hD : ∀ v, cnt (H v) * cnt (K v) = 3 * (m - 1) := fun v => by
    rw [← deg_mul hG hH hK hP, S.deg]
  have hpos : 0 < 3 * (m - 1) := by omega
  have hHe : ∀ u v, S.adj u v = true → cnt (H u) = cnt (H v) := by
    intro u v huv
    obtain ⟨h, h1, h2⟩ := (hP u v).1 huv
    have kk : cnt (K h) = cnt (K u) := degK_eq hG hH hK hP h1
    have hk : 0 < cnt (K u) := by
      apply Nat.pos_of_ne_zero; intro e; have := hD u; rw [e, Nat.mul_zero] at this; omega
    have e1 : cnt (H u) = cnt (H h) := by
      apply Nat.eq_of_mul_eq_mul_right hk
      rw [hD u, ← kk, hD h]
    have e2 : cnt (H v) = cnt (H h) := degK_eq hG hK hH hP' h2
    rw [e1, e2]
  have hHall : ∀ u v, cnt (H u) = cnt (H v) := by
    intro u v
    by_cases e : u = v
    · rw [e]
    cases huv : S.adj u v
    · obtain ⟨w, hw1, hw2⟩ := S.nonadj_common e huv
      rw [hHe u w hw1, ← hHe v w hw2]
    · exact hHe u v huv
  refine ⟨hHall x y, ?_⟩
  have hx := hD x; have hy := hD y
  rw [hHall x y] at hx
  have hh : 0 < cnt (H y) := by
    apply Nat.pos_of_ne_zero; intro e; rw [e, Nat.zero_mul] at hy; omega
  exact Nat.eq_of_mul_eq_mul_left hh (by rw [hx, hy])

/-! ### Step 2 -/

theorem nbr_line {a b : Nat} (hm : 4 ≤ m) (hH : Simple H) (_hK : Simple K)
    (hP : IsProd S.adj H K) (ha : ∀ h, cnt (H h) = a) (hb : ∀ h, cnt (K h) = b)
    (hab : a * b = 3 * (m - 1)) (ha7 : 7 ≤ a) (hb2 : 2 ≤ b) (h : Fin N) :
    ∃ k u, (∀ y, H h y = true → S.P k y = u) ∧ (∀ y, K h y = true → S.P k y = u) := by
  have hG := S.simple
  have pa : ∀ y z, H h y = true → K h z = true → S.adj y z = true := fun y z hy hz =>
    path_adj hP (by rw [hH.symm]; exact hy) hz
  have pa' : ∀ y z, H h y = true → K h z = true → S.adj z y = true := fun y z hy hz => by
    rw [hG.symm]; exact pa y z hy hz
  obtain ⟨v, v', hvv, hv, hv'⟩ := exists_two (p := K h) (by rw [hb]; exact hb2)
  -- N_K(h) is a clique
  have hadj : S.adj v v' = true := by
    cases e : S.adj v v'
    · exfalso
      have c := S.nonadj_cn hvv e
      have : cnt (H h) ≤ cnt (fun z => S.adj v z && S.adj v' z) :=
        cnt_le (fun y hy => by simp [pa' y v hy hv, pa' y v' hy hv'])
      rw [ha] at this; omega
    · rfl
  obtain ⟨_, k, hk⟩ := S.adj_iff.1 hadj
  let u := S.P k v
  let onL : Fin N → Bool := fun y => decide (S.P k y = u)
  -- at most two H-neighbours off the line
  have off2 : cnt (fun y => H h y && !onL y) ≤ 2 := by
    have := S.adj_cn_off k hvv hk
    refine Nat.le_trans (cnt_le (fun y hy => ?_)) this
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hy
    simp [pa' y v hy.1 hv, pa' y v' hy.1 hv', onL, u] at hy ⊢
    exact hy.2
  -- at most m-2 on the line
  have on_le : cnt (fun y => H h y && onL y) ≤ m - 2 := by
    let L1 : Fin N → Bool := fun y => decide (S.P k y = S.P k v) && !decide (y = v)
    let L2 : Fin N → Bool := fun y => L1 y && !decide (y = v')
    have c1 : cnt L1 = m - 1 := S.line_ne_cnt k v
    have c2 : cnt L1 = cnt L2 + 1 := cnt_remove_mem (p := L1) (c := v')
      (by simp [L1, hk]; exact fun e => hvv e.symm)
    have : cnt (fun y => H h y && onL y) ≤ cnt L2 := cnt_le (fun y hy => by
      simp only [Bool.and_eq_true] at hy
      have n1 : y ≠ v := fun e => by
        have := pa y v hy.1 hv; rw [e, hG.irrefl] at this; cases this
      have n2 : y ≠ v' := fun e => by
        have := pa y v' hy.1 hv'; rw [e, hG.irrefl] at this; cases this
      simp [L2, L1, n1, n2]
      simpa [onL, u] using hy.2)
    omega
  have hsplit := cnt_split (H h) onL
  rw [ha] at hsplit
  have am : a ≤ m := by omega
  have hb3 : 3 ≤ b := by
    apply Classical.byContradiction; intro hb3
    have : a * b ≤ m * 2 := Nat.mul_le_mul am (by omega)
    omega
  -- N_K(h) lies on the line
  have hKl : ∀ z, K h z = true → S.P k z = u := by
    intro z hz
    apply Classical.byContradiction; intro hzl
    have c := S.off_line_nbrs k u hzl
    have : cnt (fun y => H h y && onL y) ≤ cnt (fun y => decide (S.P k y = u) && S.adj z y) :=
      cnt_le (fun y hy => by
        simp only [Bool.and_eq_true] at hy
        simp only [Bool.and_eq_true]
        exact ⟨hy.2, pa' y z hy.1 hz⟩)
    omega
  -- N_H(h) lies on the line
  have hHl : ∀ y, H h y = true → S.P k y = u := by
    intro y hy
    apply Classical.byContradiction; intro hyl
    have c := S.off_line_nbrs k u hyl
    have : cnt (K h) ≤ cnt (fun z => decide (S.P k z = u) && S.adj y z) :=
      cnt_le (fun z hz => by
        simp only [Bool.and_eq_true]
        exact ⟨by simpa using hKl z hz, pa y z hy hz⟩)
    rw [hb] at this; omega
  exact ⟨k, u, hHl, hKl⟩

/-! ### Step 3 -/

theorem line_unique {k k0 : Fin 3} {u u0 : Fin m} {x z : Fin N} (hxz : x ≠ z)
    (h1 : S.P k x = u) (h2 : S.P k z = u) (h3 : S.P k0 x = u0) (h4 : S.P k0 z = u0) :
    k = k0 ∧ u = u0 := by
  by_cases e : k = k0
  · subst e; exact ⟨rfl, h1.symm.trans h3⟩
  · exact absurd (S.inj k k0 x z e (h1.trans h2.symm) (h3.trans h4.symm)) hxz

/-- The vertices whose two neighbourhoods lie on the line `u0` of class `k0`. -/
noncomputable def inR (H K : Fin N → Fin N → Bool) (k0 : Fin 3) (u0 : Fin m) (h : Fin N) : Bool :=
  bool ((∀ y, H h y = true → S.P k0 y = u0) ∧ (∀ y, K h y = true → S.P k0 y = u0))

theorem inR_swap (k0 : Fin 3) (u0 : Fin m) (h : Fin N) : S.inR H K k0 u0 h = S.inR K H k0 u0 h := by
  unfold inR
  cases e : bool ((∀ y, K h y = true → S.P k0 y = u0) ∧ (∀ y, H h y = true → S.P k0 y = u0))
  · have : ¬ ((∀ y, K h y = true → S.P k0 y = u0) ∧ (∀ y, H h y = true → S.P k0 y = u0)) :=
      fun hh => by rw [bool_of hh] at e; cases e
    exact bool_false (fun hh => this ⟨hh.2, hh.1⟩)
  · have := bool_iff.1 e
    exact bool_of ⟨this.2, this.1⟩

theorem cell_count {b : Nat} (hH : Simple H) (hP : IsProd S.adj H K)
    (hb : ∀ h, cnt (K h) = b)
    (hL : ∀ h, ∃ k u, (∀ y, H h y = true → S.P k y = u) ∧ (∀ y, K h y = true → S.P k y = u))
    (k0 : Fin 3) {x : Fin N} :
    m - 1 = b * cnt (fun h => H x h && S.inR H K k0 (S.P k0 x) h) := by
  let u0 := S.P k0 x
  rw [← S.line_ne_cnt k0 x]
  have pt : ∀ z, ind (decide (S.P k0 z = S.P k0 x) && !decide (z = x))
      = cnt (fun h => (H x h && S.inR H K k0 u0 h) && K h z) := by
    intro z
    cases ez : (decide (S.P k0 z = S.P k0 x) && !decide (z = x))
    · show 0 = _
      symm; apply cnt_zero; intro h
      cases e1 : H x h <;> cases e2 : S.inR H K k0 u0 h <;> cases e3 : K h z <;> try rfl
      exfalso
      have r := bool_iff.1 e2
      have hz := r.2 z e3
      have hg := path_adj hP e1 e3
      have hxz : z ≠ x := fun e => by rw [e, S.simple.irrefl] at hg; cases hg
      simp [hz, hxz, u0] at ez
    · show 1 = _
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not] at ez
      have hg : S.adj x z = true := S.adj_of k0 (fun e => ez.2 e.symm) ez.1.symm
      rw [← show ind (S.adj x z) = 1 by rw [hg]; rfl, ← cnt_prod hP x z]
      symm; apply cnt_congr; intro h
      cases e1 : H x h <;> cases e3 : K h z <;> simp
      obtain ⟨k, u, r1, r2⟩ := hL h
      have xh : S.P k x = u := r1 x (by rw [hH.symm]; exact e1)
      have zh : S.P k z = u := r2 z e3
      obtain ⟨rfl, rfl⟩ := S.line_unique (fun e => ez.2 e.symm) xh zh rfl ez.1
      exact bool_of ⟨r1, r2⟩
  unfold cnt
  rw [fsum_congr pt]
  unfold cnt
  rw [fsum_comm (fun z h => ind ((H x h && S.inR H K k0 u0 h) && K h z)), ← fsum_mul_left]
  refine fsum_congr (fun h => ?_)
  show fsum (fun z => ind ((H x h && S.inR H K k0 u0 h) && K h z))
    = b * ind (H x h && S.inR H K k0 u0 h)
  cases (H x h && S.inR H K k0 u0 h)
  · show fsum (fun z => ind (false && K h z)) = b * 0
    exact (cnt_zero (fun _ => rfl)).trans (Nat.mul_zero b).symm
  · show fsum (fun z => ind (true && K h z)) = b * 1
    rw [Nat.mul_one, ← hb h]; rfl

theorem row_count {a : Nat} (hH : Simple H) (ha : ∀ h, cnt (H h) = a) (k0 : Fin 3) (u0 : Fin m) :
    fsum (fun x => ind (decide (S.P k0 x = u0)) * cnt (fun h => H x h && S.inR H K k0 u0 h))
      = a * cnt (S.inR H K k0 u0) := by
  have e1 : ∀ x, ind (decide (S.P k0 x = u0)) * cnt (fun h => H x h && S.inR H K k0 u0 h)
      = fsum (fun h => ind ((decide (S.P k0 x = u0) && H x h) && S.inR H K k0 u0 h)) := by
    intro x
    unfold cnt
    cases decide (S.P k0 x = u0)
    · show 0 * _ = _; rw [Nat.zero_mul]; exact (cnt_zero (fun _ => rfl)).symm
    · show 1 * _ = _; rw [Nat.one_mul]; rfl
  rw [fsum_congr e1, fsum_comm]
  unfold cnt
  rw [← fsum_mul_left]
  refine fsum_congr (fun h => ?_)
  cases e : S.inR H K k0 u0 h
  · show fsum (fun x => ind ((decide (S.P k0 x = u0) && H x h) && false)) = a * 0
    rw [Nat.mul_zero]; exact cnt_zero (fun _ => by simp)
  · show fsum (fun x => ind ((decide (S.P k0 x = u0) && H x h) && true)) = a * 1
    rw [Nat.mul_one, ← ha h]
    have r := bool_iff.1 e
    exact cnt_congr (fun x => by
      cases e2 : H h x
      · have : H x h = false := by rw [hH.symm]; exact e2
        simp [this]
      · have : H x h = true := by rw [hH.symm]; exact e2
        simp [this, r.1 x e2])

theorem arith {a b p q n m : Nat} (hm : 2 ≤ m) (h1 : b * p = m - 1) (h2 : a * q = m - 1)
    (h3 : a * b = 3 * (m - 1)) (h4 : m * p = a * n) : False := by
  have hb : 0 < b := Nat.pos_of_ne_zero (fun e => by rw [e, Nat.zero_mul] at h1; omega)
  have hp : 0 < p := Nat.pos_of_ne_zero (fun e => by rw [e, Nat.mul_zero] at h1; omega)
  have ha : 0 < a := Nat.pos_of_ne_zero (fun e => by rw [e, Nat.zero_mul] at h2; omega)
  have ea : a = 3 * p := Nat.eq_of_mul_eq_mul_left hb (by
    rw [Nat.mul_comm b a, h3, ← h1, Nat.mul_left_comm])
  have eb : b = 3 * q := Nat.eq_of_mul_eq_mul_left ha (by
    rw [h3, ← h2, Nat.mul_left_comm])
  have em : m = 3 * n := Nat.eq_of_mul_eq_mul_left hp (by
    rw [Nat.mul_comm p m, h4, ea, Nat.mul_assoc, Nat.mul_left_comm])
  rw [eb, Nat.mul_assoc] at h1
  generalize q * p = t at h1
  omega

theorem no_both_ge_two {a b : Nat} (hm : 4 ≤ m) (x0 : Fin N) (hH : Simple H) (hK : Simple K)
    (hP : IsProd S.adj H K) (ha : ∀ h, cnt (H h) = a) (hb : ∀ h, cnt (K h) = b)
    (hab : a * b = 3 * (m - 1)) (ha7 : 7 ≤ a) (hb2 : 2 ≤ b) : False := by
  have hP' := prod_swap S.simple hH hK hP
  have hL := S.nbr_line hm hH hK hP ha hb hab ha7 hb2
  have hL' : ∀ h, ∃ k u, (∀ y, K h y = true → S.P k y = u) ∧ (∀ y, H h y = true → S.P k y = u) :=
    fun h => by obtain ⟨k, u, r1, r2⟩ := hL h; exact ⟨k, u, r2, r1⟩
  let u0 := S.P 0 x0
  have c1 := S.cell_count hH hP hb hL 0 (x := x0)
  have c2 := S.cell_count hK hP' ha hL' 0 (x := x0)
  have row := S.row_count (K := K) hH ha 0 u0
  have hpx : ∀ x, ind (decide (S.P 0 x = u0)) * cnt (fun h => H x h && S.inR H K 0 u0 h)
      = ind (decide (S.P 0 x = u0)) * cnt (fun h => H x0 h && S.inR H K 0 u0 h) := by
    intro x
    cases e : decide (S.P 0 x = u0)
    · show 0 * _ = 0 * _; rw [Nat.zero_mul, Nat.zero_mul]
    · have ex : S.P 0 x = u0 := by simpa using e
      have c3 := S.cell_count hH hP hb hL 0 (x := x)
      rw [ex] at c3
      have hb0 : 0 < b := by omega
      show 1 * _ = 1 * _
      rw [Nat.eq_of_mul_eq_mul_left hb0 (c3.symm.trans c1)]
  rw [fsum_congr hpx, fsum_mul_right] at row
  have lc : fsum (fun x => ind (decide (S.P 0 x = u0))) = m := S.line_cnt 0 u0
  rw [lc] at row
  exact arith (by omega) c1.symm c2.symm hab row

/-! ### One factor is a perfect matching -/

theorem good_of_mpf (hm4 : 4 ≤ m)
    (hdeg : ∀ a b, a * b = 3 * (m - 1) → 2 ≤ b → b ≤ a → 7 ≤ a) (hN : 0 < N)
    (hM : HasMPF S.adj) : ∃ phi, GoodInvolution S.adj phi := by
  obtain ⟨H, K, hH, hK, hP⟩ := hM
  have hG := S.simple
  have hP' := prod_swap hG hH hK hP
  let x0 : Fin N := ⟨0, hN⟩
  have reg := S.regular_net (by omega) hH hK hP
  have ha : ∀ h, cnt (H h) = cnt (H x0) := fun h => (reg h x0).1
  have hb : ∀ h, cnt (K h) = cnt (K x0) := fun h => (reg h x0).2
  have hab : cnt (H x0) * cnt (K x0) = 3 * (m - 1) := by rw [← deg_mul hG hH hK hP, S.deg]
  by_cases a1 : cnt (H x0) = 1
  · exact involution_of_matching hG hH hK hP (fun x => by rw [ha, a1])
  by_cases b1 : cnt (K x0) = 1
  · exact involution_of_matching hG hK hH hP' (fun x => by rw [hb, b1])
  exfalso
  have a0 : cnt (H x0) ≠ 0 := fun e => by rw [e, Nat.zero_mul] at hab; omega
  have b0 : cnt (K x0) ≠ 0 := fun e => by rw [e, Nat.mul_zero] at hab; omega
  by_cases hle : cnt (K x0) ≤ cnt (H x0)
  · exact S.no_both_ge_two hm4 x0 hH hK hP ha hb hab (hdeg _ _ hab (by omega) hle) (by omega)
  · have hab' : cnt (K x0) * cnt (H x0) = 3 * (m - 1) := by rw [Nat.mul_comm]; exact hab
    exact S.no_both_ge_two hm4 x0 hK hH hP' hb ha hab'
      (hdeg _ _ hab' (by omega) (by omega)) (by omega)

/-! ### Step 4: a good involution preserves the parallel classes -/

theorem cn3_inv {phi : Fin N → Fin N} (hphi : GoodInvolution S.adj phi) (x y z : Fin N) :
    cnt (fun w => (S.adj (phi x) w && S.adj (phi y) w) && S.adj (phi z) w)
      = cnt (fun w => (S.adj x w && S.adj y w) && S.adj z w) := by
  obtain ⟨inv, aut, _⟩ := hphi
  rw [cnt_invol phi inv]
  exact cnt_congr (fun w => by rw [aut, aut, aut])

theorem col_pres (hm5 : 5 ≤ m) {phi : Fin N → Fin N} (hphi : GoodInvolution S.adj phi)
    {x y z : Fin N} {k k' : Fin 3} (hxy : x ≠ y) (hy : S.P k y = S.P k x) (hz : S.P k z = S.P k x)
    (hk' : S.P k' (phi x) = S.P k' (phi y)) : S.P k' (phi z) = S.P k' (phi x) := by
  have inv := hphi.1
  have aut := hphi.2.1
  by_cases ezx : z = x
  · rw [ezx]
  by_cases ezy : z = y
  · rw [ezy]; exact hk'.symm
  have pinj : ∀ a b, phi a = phi b → a = b := fun a b e => by rw [← inv a, e, inv]
  apply Classical.byContradiction; intro hne
  have hc := S.col_cn k hxy (fun e => ezx e.symm) (fun e => ezy e.symm) hy hz
  rw [← S.cn3_inv hphi] at hc
  have a1 : S.adj (phi x) (phi y) = true := by rw [aut]; exact S.adj_of k hxy hy.symm
  have a2 : S.adj (phi y) (phi z) = true := by
    rw [aut]; exact S.adj_of k (fun e => ezy e.symm) (hy.trans hz.symm)
  have a3 : S.adj (phi x) (phi z) = true := by
    rw [aut]; exact S.adj_of k (fun e => ezx e.symm) hz.symm
  have hnc : ∀ j, S.P j (phi x) = S.P j (phi y) → S.P j (phi y) = S.P j (phi z) → False := by
    intro j e1 e2
    by_cases hj : j = k'
    · subst hj; exact hne (e2.symm.trans e1.symm)
    · exact hxy (pinj _ _ (S.inj j k' _ _ hj e1 hk'))
  have := S.noncol_cn a1 a2 a3 hnc
  omega

theorem class_pres (hm5 : 5 ≤ m) {phi : Fin N → Fin N} (hphi : GoodInvolution S.adj phi)
    (k : Fin 3) (x y : Fin N) (hxy : S.P k x = S.P k y) : S.P k (phi x) = S.P k (phi y) := by
  obtain ⟨inv, aut, fp⟩ := hphi
  have hphi : GoodInvolution S.adj phi := ⟨inv, aut, fp⟩
  by_cases e : x = y
  · rw [e]
  have a : S.adj (phi x) (phi y) = true := by rw [aut]; exact S.adj_of k e hxy
  obtain ⟨ne', k', hk'⟩ := S.adj_iff.1 a
  by_cases ek : k' = k
  · subst ek; exact hk'
  exfalso
  have A : ∀ z, S.P k z = S.P k x → S.P k' (phi z) = S.P k' (phi x) := fun z hz =>
    S.col_pres hm5 hphi e hxy.symm hz hk'
  have B : ∀ z, S.P k' z = S.P k' (phi x) → S.P k (phi z) = S.P k x := by
    intro z hz
    have := S.col_pres hm5 hphi (x := phi x) (y := phi y) (z := z) (k := k') (k' := k) ne'
      hk'.symm hz (by rw [inv, inv]; exact hxy)
    rwa [inv] at this
  obtain ⟨w, hw1, hw2⟩ := S.surj k k' (S.P k x) (S.P k' (phi x)) (fun h => ek h.symm)
  have b1 := B w hw2
  have b2 := A w hw1
  have := S.inj k k' (phi w) w (fun h => ek h.symm) (b1.trans hw1.symm) (b2.trans hw2.symm)
  exact (fp w).1 this

theorem exists_pt (k : Fin 3) (u : Fin m) : ∃ x : Fin N, S.P k x = u := by
  obtain ⟨k1, _, d1, _, _⟩ := others k
  obtain ⟨x, hx, _⟩ := S.surj k k1 u u d1
  exact ⟨x, hx⟩

/-- A good involution induces, on each parallel class, a fixed-point-free involution of the
lines with `P k (phi x) = F k (P k x)`. -/
theorem classes_of_good (hm5 : 5 ≤ m) {phi : Fin N → Fin N}
    (hphi : GoodInvolution S.adj phi) :
    ∃ F : Fin 3 → Fin m → Fin m, (∀ k u, F k (F k u) = u) ∧ (∀ k u, F k u ≠ u) ∧
      ∀ k x, S.P k (phi x) = F k (S.P k x) := by
  let pt : Fin 3 → Fin m → Fin N := fun k u => Classical.choose (S.exists_pt k u)
  have hpt : ∀ k u, S.P k (pt k u) = u := fun k u => Classical.choose_spec (S.exists_pt k u)
  let F : Fin 3 → Fin m → Fin m := fun k u => S.P k (phi (pt k u))
  have hF : ∀ k x, S.P k (phi x) = F k (S.P k x) := fun k x =>
    S.class_pres hm5 hphi k x _ (hpt k (S.P k x)).symm
  refine ⟨F, fun k u => ?_, fun k u e => ?_, hF⟩
  · show F k (S.P k (phi (pt k u))) = u
    rw [← hF, hphi.1, hpt]
  · have e' : S.P k (phi (pt k u)) = S.P k (pt k u) := by
      show F k u = _; rw [e, hpt]
    have hne : pt k u ≠ phi (pt k u) := fun h => (hphi.2.2 (pt k u)).1 h.symm
    have := (hphi.2.2 (pt k u)).2
    rw [S.adj_of k hne e'.symm] at this; cases this

end Net3
end AutoMath.LatinSquareMPF
