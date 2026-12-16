import AutoMath.LatinSquareMPF

/-! # Order six, by a local obstruction (Init only)

In degree pair (3,5) the three neighbours in the first factor give
three disjoint sets of five neighbours in the Latin square graph.
Each five-set is supported by five permutations of an independent
triple. The three omitted permutations force an impossible Latin entry. -/

namespace AutoMath.LatinSquareMPF
open AutoMath.QuadrangleMPF

namespace Net3
variable {N m : Nat} (S : Net3 N m) {H K : Fin N → Fin N → Bool}

/-- Take the smaller factor first. -/
theorem ordered_factors (hm : 2 ≤ m) (x : Fin N) (hmul : HasMPF S.adj) :
    ∃ (H K : Fin N → Fin N → Bool) (a b : Nat), Simple H ∧ Simple K ∧ IsProd S.adj H K ∧
      (∀ t, cnt (H t) = a) ∧ (∀ t, cnt (K t) = b) ∧ a ≤ b ∧ a * b = 3 * (m - 1) := by
  obtain ⟨H, K, hH, hK, hp⟩ := hmul
  have reg := S.regular_net hm hH hK hp
  have ab : cnt (H x) * cnt (K x) = 3 * (m - 1) := by
    rw [← deg_mul S.simple hH hK hp, S.deg]
  rcases Nat.le_total (cnt (H x)) (cnt (K x)) with le | le
  · exact ⟨H, K, _, _, hH, hK, hp, fun t => (reg t x).1, fun t => (reg t x).2, le, ab⟩
  · exact ⟨K, H, _, _, hK, hH, prod_swap S.simple hH hK hp,
      fun t => (reg t x).2, fun t => (reg t x).1, le, (Nat.mul_comm _ _).trans ab⟩

/-- For (3,5) at order six or (2,6) at order five the smaller side
of each rectangle is independent. -/
theorem separate {a b : Nat} (hH : Simple H) (hp : IsProd S.adj H K)
    (ha : ∀ t, cnt (H t) = a) (hb : ∀ t, cnt (K t) = b) (big : 5 ≤ b)
    (size : m + 2 < a + b ∨ (3 ≤ a ∧ m < a + b)) {h x y} (hx : H h x = true) (hy : H h y = true)
    (ne : x ≠ y) (k : Fin 3) : S.P k x ≠ S.P k y := by
  intro e
  let D z := decide (S.P k z = S.P k x)
  let W z := K h z && D z
  have see (u z) (hu : H h u = true) (hz : K h z = true) : S.adj u z = true :=
    path_adj hp ((hH.symm u h).trans hu) hz
  have off : cnt (fun z => K h z && !D z) ≤ 2 := by
    refine Nat.le_trans (cnt_le (fun z hz => ?_)) (S.adj_cn_off k ne e)
    simp only [Bool.and_eq_true] at hz ⊢
    exact ⟨⟨see _ _ hx hz.1, see _ _ hy hz.1⟩, hz.2⟩
  have bound : b ≤ cnt W + 2 := by
    have eq : b = cnt W + cnt (fun z => K h z && !D z) := (hb h).symm.trans (cnt_split _ _)
    omega
  have inside (u) (hu : H h u = true) : D u = true := by
    apply decide_eq_true
    apply Classical.byContradiction
    intro no
    have : cnt W ≤ 2 := by
      refine Nat.le_trans (cnt_le (fun z hz => ?_)) (S.off_line_nbrs k _ no)
      simp only [W, Bool.and_eq_true] at hz ⊢
      exact ⟨hz.2, see _ _ hu hz.1⟩
    omega
  have dis (u) (hu : H h u = true) : W u = false := by
    have no : K h u ≠ true := fun hku => by
      have := see _ _ hu hku
      rw [S.simple.irrefl] at this
      contradiction
    simp [W, no]
  have allOn : cnt (fun u => H h u || W u) ≤ cnt D := by
    apply cnt_le
    intro u hu
    rcases (Bool.or_eq_true _ _).mp hu with hh | hw
    · exact inside _ hh
    · exact ((Bool.and_eq_true _ _).mp hw).2
  rw [cnt_or_eq _ _ dis, ha, show cnt D = m from S.line_cnt k _] at allOn
  rcases size with small | more
  · omega
  have allK : cnt (K h) ≤ cnt W := by
    apply cnt_le
    intro z hz
    refine (Bool.and_eq_true _ _).mpr ⟨hz, decide_eq_true ?_⟩
    apply Classical.byContradiction
    intro no
    have : cnt (H h) ≤ 2 := by
      refine Nat.le_trans (cnt_le (fun u hu => ?_)) (S.off_line_nbrs k _ no)
      exact (Bool.and_eq_true _ _).mpr ⟨inside _ hu, (S.simple.symm z u).trans (see _ _ hu hz)⟩
    rw [ha] at this
    omega
  rw [hb] at allK
  omega

end Net3

namespace Six
variable {N : Nat} (S : Net3 N 6) {H K : Fin N → Fin N → Bool}

/-- On each of the three lines through x, one middle vertex accounts for
at most one of the five neighbours. -/
def Thin (K : Fin N → Fin N → Bool) (x h : Fin N) (k : Fin 3) :=
  cnt (fun w => K h w && decide (S.P k w = S.P k x)) ≤ 1

theorem thin_exists (hp : IsProd S.adj H K) (ha : ∀ t, cnt (H t) = 3)
    (x : Fin N) (k : Fin 3) : ∃ h, H x h = true ∧ Thin S K x h k := by
  apply Classical.byContradiction
  intro no
  let D w := decide (S.P k w = S.P k x)
  have low (h) : 2 * ind (H x h) ≤ cnt (fun w => (H x h && K h w) && D w) := by
    cases hh : H x h
    · exact Nat.zero_le _
    · simp only [Bool.true_and]
      exact Nat.lt_of_not_ge (fun ht : Thin S K x h k => no ⟨h, hh, ht⟩)
  have high (w) : cnt (fun h => (H x h && K h w) && D w) ≤
      ind (D w && !decide (w = x)) := by
    by_cases he : w = x
    · subst w
      rw [cnt_zero (fun h => by
        have := (hp x x).2.2 (S.simple.irrefl x) h
        simp at * <;> grind)]
      exact Nat.zero_le _
    cases hd : D w
    · simp only [Bool.and_false]
      rw [cnt_zero (fun _ => rfl)]
      exact Nat.zero_le _
    · simp only [Bool.and_true, he, decide_false, Bool.not_false, cnt_prod hp]
      exact ind_le_one _
  have le := fsum_le low
  unfold cnt at le high
  rw [fsum_comm (fun h w => ind ((H x h && K h w) && D w)), fsum_mul_left] at le
  have err : 2 * cnt (H x) ≤ 6 - 1 :=
    Nat.le_trans (Nat.le_trans le (fsum_le high)) (Nat.le_of_eq (S.line_ne_cnt k x))
  rw [ha] at err
  contradiction

/-- A slot prescribes the row of u, column of v and symbol of w. -/
def slot (Q : Fin N → Bool) (u v w z : Fin N) :=
  Q z && decide (S.P 0 z = S.P 0 u) && decide (S.P 1 z = S.P 1 v) &&
    decide (S.P 2 z = S.P 2 w)

def Hit (Q : Fin N → Bool) (u v w : Fin N) := 0 < cnt (slot S Q u v w)

theorem hit_witness {Q : Fin N → Bool} {u v w : Fin N} (hit : Hit S Q u v w) :
    ∃ z, Q z = true ∧ S.P 0 z = S.P 0 u ∧ S.P 1 z = S.P 1 v ∧ S.P 2 z = S.P 2 w := by
  obtain ⟨z, hz⟩ := exists_of_cnt_pos hit
  simp [slot] at hz
  exact ⟨z, hz.1.1.1, hz.1.1.2, hz.1.2, hz.2⟩

theorem almost_full {Q : Fin N → Bool} {x y z : Fin N}
    (xy : ∀ k, S.P k x ≠ S.P k y) (xz : ∀ k, S.P k x ≠ S.P k z)
    (yz : ∀ k, S.P k y ≠ S.P k z) (hq : cnt Q = 5)
    (see : ∀ w, Q w = true → S.adj x w = true ∧ S.adj y w = true ∧ S.adj z w = true) :
    let t := Hit S Q
    (t x z y ∧ t y x z ∧ t z x y ∧ t y z x ∧ t z y x) ∨
    (t x y z ∧ t y x z ∧ t z x y ∧ t y z x ∧ t z y x) ∨
    (t x y z ∧ t x z y ∧ t z x y ∧ t y z x ∧ t z y x) ∨
    (t x y z ∧ t x z y ∧ t y x z ∧ t y z x ∧ t z y x) ∨
    (t x y z ∧ t x z y ∧ t y x z ∧ t z x y ∧ t z y x) ∨
    (t x y z ∧ t x z y ∧ t y x z ∧ t z x y ∧ t y z x) := by
  let B := slot S Q
  have one (u v w) : cnt (B u v w) ≤ 1 := by
    apply cnt_le_one
    intro i j hi hj
    simp [B, slot] at hi hj
    exact S.inj 0 1 i j (by decide) (hi.1.1.2.trans hj.1.1.2.symm) (hi.1.2.trans hj.1.2.symm)
  have cov : cnt Q ≤ cnt (B x y z) + cnt (B x z y) + cnt (B y x z) +
      cnt (B z x y) + cnt (B y z x) + cnt (B z y x) := by
    unfold cnt
    simp only [← fsum_add]
    apply fsum_le
    intro w
    cases hw : Q w
    · exact Nat.zero_le _
    obtain ⟨a, b, c⟩ := see w hw
    obtain ⟨_, i, hi⟩ := S.adj_iff.mp a
    obtain ⟨_, j, hj⟩ := S.adj_iff.mp b
    obtain ⟨_, k, hk⟩ := S.adj_iff.mp c
    have ij : i ≠ j := by rintro rfl; exact xy _ (hi.trans hj.symm)
    have ik : i ≠ k := by rintro rfl; exact xz _ (hi.trans hk.symm)
    have jk : j ≠ k := by rintro rfl; exact yz _ (hj.trans hk.symm)
    rcases fin3 i with rfl | rfl | rfl <;> rcases fin3 j with rfl | rfl | rfl <;>
      rcases fin3 k with rfl | rfl | rfl <;> try contradiction
    all_goals simp [B, slot, hw, ← hi, ← hj, ← hk, ind] <;> omega
  have := one x y z
  have := one x z y
  have := one y x z
  have := one z x y
  have := one y z x
  have := one z y x
  dsimp only [Hit]
  unfold B at *
  omega

def Apart (x y z : Fin N) := ∀ k, S.P k x ≠ S.P k y ∧ S.P k x ≠ S.P k z ∧ S.P k y ≠ S.P k z

/-- The three possible shapes after ordering the two partners so that the
absent permutation is (x,y,z), (z,x,y) or (y,z,x), respectively. -/
def Shape (Q : Fin N → Bool) (x y z : Fin N) (k : Fin 3) :=
  let t := Hit S Q
  Apart S x y z ∧ t x z y ∧ t y x z ∧ t z y x ∧
    (k ≠ 0 → t x y z) ∧ (k ≠ 1 → t z x y) ∧ (k ≠ 2 → t y z x)

theorem shape_exists (hH : Simple H) (hp : IsProd S.adj H K)
    (ha : ∀ t, cnt (H t) = 3) (hb : ∀ t, cnt (K t) = 5)
    {x h} (hh : H x h = true) :
    ∃ k y z, Shape S (K h) x y z k := by
  have hx := (hH.symm h x).trans hh
  have two := cnt_remove_mem hx
  rw [ha] at two
  obtain ⟨y, z, ne, hy, hz⟩ := exists_two (p := fun i => H h i && !decide (i = x)) (by omega)
  simp at hy hz
  have sep := @Net3.separate _ _ S H K 3 5 hH hp ha hb (by decide) (by decide)
  have xy := sep hx hy.1 (Ne.symm hy.2)
  have xz := sep hx hz.1 (Ne.symm hz.2)
  have yz := sep hy.1 hz.1 ne
  have a : Apart S x y z := fun i => ⟨xy i, xz i, yz i⟩
  have b : Apart S x z y := fun i => ⟨xz i, xy i, Ne.symm (yz i)⟩
  have see (w) (hw : K h w = true) :=
    And.intro (path_adj hp hh hw) (And.intro (path_adj hp ((hH.symm y h).trans hy.1) hw)
      (path_adj hp ((hH.symm z h).trans hz.1) hw))
  rcases almost_full S xy xz yz (hb h) see with c | c | c | c | c | c
  · exact ⟨0, y, z, a, c.1, c.2.1, c.2.2.2.2, fun n => (n rfl).elim,
      fun _ => c.2.2.1, fun _ => c.2.2.2.1⟩
  · exact ⟨0, z, y, b, c.1, c.2.2.1, c.2.2.2.1, fun n => (n rfl).elim,
      fun _ => c.2.1, fun _ => c.2.2.2.2⟩
  · exact ⟨1, z, y, b, c.1, c.2.2.1, c.2.2.2.1, fun _ => c.2.1,
      fun n => (n rfl).elim, fun _ => c.2.2.2.2⟩
  · exact ⟨1, y, z, a, c.2.1, c.2.2.1, c.2.2.2.2, fun _ => c.1,
      fun n => (n rfl).elim, fun _ => c.2.2.2.1⟩
  · exact ⟨2, y, z, a, c.2.1, c.2.2.1, c.2.2.2.2, fun _ => c.1,
      fun _ => c.2.2.2.1, fun n => (n rfl).elim⟩
  · exact ⟨2, z, y, b, c.1, c.2.2.2.1, c.2.2.2.2, fun _ => c.2.1,
      fun _ => c.2.2.1, fun n => (n rfl).elim⟩

theorem thin_index {x h y z k j} (sh : Shape S (K h) x y z j)
    (thin : Thin S K x h k) : j = k := by
  obtain ⟨a, u, v, w, d, e, f⟩ := sh
  have uniq (p q : Fin N) (hp : K h p = true) (hq : K h q = true)
      (ep : S.P k p = S.P k x) (eq : S.P k q = S.P k x) : p = q :=
    eq_of_cnt_le_one thin (by simp [hp, ep]) (by simp [hq, eq])
  apply Classical.byContradiction
  intro ne
  rcases fin3 k with rfl | rfl | rfl
  · obtain ⟨p, hp, ep, _, sp⟩ := hit_witness S u
    obtain ⟨q, hq, eq, _, sq⟩ := hit_witness S (d ne)
    rw [uniq p q hp hq ep eq] at sp
    exact (a 2).2.2 (sp.symm.trans sq)
  · obtain ⟨p, hp, rp, ep, _⟩ := hit_witness S v
    obtain ⟨q, hq, rq, eq, _⟩ := hit_witness S (e ne)
    rw [uniq p q hp hq ep eq] at rp
    exact (a 0).2.2 (rp.symm.trans rq)
  · obtain ⟨p, hp, _, cp, ep⟩ := hit_witness S w
    obtain ⟨q, hq, _, cq, eq⟩ := hit_witness S (f ne)
    rw [uniq p q hp hq ep eq] at cp
    exact (a 1).2.2 (cp.symm.trans cq)

-- Five values on a punctured line exhaust the five labels other than o.
theorem exhaust {o a b c d e : Fin 6}
    (ha : o ≠ a) (hb : o ≠ b) (hc : o ≠ c) (hd : o ≠ d) (he : o ≠ e)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e)
    (w : Fin 6) : w = o ∨ w = a ∨ w = b ∨ w = c ∨ w = d ∨ w = e := by
  let p := [o,a,b,c,d,e]
  have nd : p.Nodup := by simp [p, ha, hb, hc, hd, he, ab, ac, ad, ae, bc, bd, be, cd, ce, de]
  have mem : w ∈ p := by
    apply Classical.byContradiction
    intro no
    have hn : (w :: p).Nodup := List.nodup_cons.mpr ⟨no, nd⟩
    have l := List.Nodup.length_le_of_subset hn (l₂ := List.finRange 6) (by intro i _; simp)
    simp [p] at l
  simpa [p] using mem

/-- Colour a neighbour of x by its unique middle vertex. On the line k
through x, use its coordinate i as its address. -/
theorem colours (hp : IsProd S.adj H K) (x : Fin N) (k i : Fin 3) (ne : k ≠ i) :
    ∃ F : Fin 6 → Fin N, ∀ h, H x h = true → ∀ w, K h w = true →
      S.P k w = S.P k x → F (S.P i w) = h := by
  have ex (v : Fin 6) : ∃ t, ∀ h, H x h = true → ∀ w, K h w = true →
      S.P k w = S.P k x → S.P i w = v → t = h := by
    by_cases ok : ∃ t z, H x t = true ∧ K t z = true ∧ S.P k z = S.P k x ∧ S.P i z = v
    · obtain ⟨t, z, ht, hz, ek, ei⟩ := ok
      refine ⟨t, fun h hh w hw fk fi => ?_⟩
      have eq := S.inj k i z w ne (ek.trans fk.symm) (ei.trans fi.symm)
      subst w
      exact (hp x z).2.1 _ _ ht hz hh hw
    · exact ⟨x, fun h hh w hw fk fi => (ok ⟨h, w, hh, hw, fk, fi⟩).elim⟩
  obtain ⟨F, hf⟩ := Classical.axiomOfChoice ex
  exact ⟨F, fun h hh w hw ek => hf _ h hh w hw ek rfl⟩

theorem impossible (hp : IsProd S.adj H K) {x a b c u v p q y z : Fin N}
    (ha : H x a = true) (hb : H x b = true) (hc : H x c = true)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (sa : Shape S (K a) x u v 0) (sb : Shape S (K b) x p q 1)
    (sc : Shape S (K c) x y z 2) : False := by
  obtain ⟨aa, a1, a2, a3, _, a4, a5⟩ := sa
  obtain ⟨bb, b1, b2, b3, b4, _, b5⟩ := sb
  obtain ⟨cc, c1, c2, c3, c4, c5, _⟩ := sc
  -- Coordinates in each class will be called 0,A,B,C,D,E. The partners
  -- u,v,p,q,y,z have the forms ADB, CED, BAD, DCE, DBA, EDC once the
  -- repeated labels D have been identified.
  obtain ⟨w0EB, ka1, ra1, ca1, ta1⟩ := hit_witness S a1
  obtain ⟨wA0D, ka2, ra2, ca2, ta2⟩ := hit_witness S a2
  obtain ⟨wCD0, ka3, ra3, ca3, ta3⟩ := hit_witness S a3
  obtain ⟨wC0B, ka4, ra4, ca4, ta4⟩ := hit_witness S (a4 (by decide))
  obtain ⟨wAE0, ka5, ra5, ca5, ta5⟩ := hit_witness S (a5 (by decide))
  obtain ⟨w0CD, kb1, rb1, cb1, tb1⟩ := hit_witness S b1
  obtain ⟨wB0E, kb2, rb2, cb2, tb2⟩ := hit_witness S b2
  obtain ⟨wDA0, kb3, rb3, cb3, tb3⟩ := hit_witness S b3
  obtain ⟨w0AE, kb4, rb4, cb4, tb4⟩ := hit_witness S (b4 (by decide))
  obtain ⟨wBC0, kb5, rb5, cb5, tb5⟩ := hit_witness S (b5 (by decide))
  obtain ⟨w0DA, kc1, rc1, cc1, tc1⟩ := hit_witness S c1
  obtain ⟨wD0C, kc2, rc2, cc2, tc2⟩ := hit_witness S c2
  obtain ⟨wEB0, kc3, rc3, cc3, tc3⟩ := hit_witness S c3
  obtain ⟨w0BC, kc4, rc4, cc4, tc4⟩ := hit_witness S (c4 (by decide))
  obtain ⟨wE0A, kc5, rc5, cc5, tc5⟩ := hit_witness S (c5 (by decide))
  obtain ⟨r, hr⟩ := colours S hp x 1 0 (by decide)
  obtain ⟨r', hr'⟩ := colours S hp x 2 0 (by decide)
  obtain ⟨d, hd⟩ := colours S hp x 0 1 (by decide)
  obtain ⟨s, hs⟩ := colours S hp x 0 2 (by decide)
  obtain ⟨s', hs'⟩ := colours S hp x 1 2 (by decide)
  have ra := aa 0
  have rb := bb 0
  have rc := cc 0
  have ra' := hr _ ha _ ka2 ca2
  have ra'' := hr _ ha _ ka4 ca4
  have rb' := hr _ hb _ kb2 cb2
  have rc' := hr _ hc _ kc2 cc2
  have rc'' := hr _ hc _ kc5 cc5
  have rows := exhaust (o := S.P 0 x) (a := S.P 0 u) (b := S.P 0 v) (c := S.P 0 p)
    (d := S.P 0 y) (e := S.P 0 z) ra.1 ra.2.1 rb.1 rc.1 rc.2.1 ra.2.2
    (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) rc.2.2
  have rowD : S.P 0 q = S.P 0 y := by
    have := hr' _ hb _ kb3 tb3
    have := hr' _ ha _ ka3 ta3
    have := hr' _ ha _ ka5 ta5
    have := hr' _ hc _ kc3 tc3
    have := rows (S.P 0 q)
    grind
  have sa' := aa 2
  have sb' := bb 2
  have sc' := cc 2
  have := hs _ ha _ ka1 ra1
  have := hs _ hb _ kb1 rb1
  have := hs _ hb _ kb4 rb4
  have := hs _ hc _ kc1 rc1
  have := hs _ hc _ kc4 rc4
  have syms := exhaust (o := S.P 2 x) (a := S.P 2 u) (b := S.P 2 p) (c := S.P 2 q)
    (d := S.P 2 y) (e := S.P 2 z) sa'.1 sb'.1 sb'.2.1 sc'.1 sc'.2.1
    (by grind) (by grind) (by grind) (by grind) sb'.2.2
    (by grind) (by grind) (by grind) (by grind) sc'.2.2
  have symD : S.P 2 v = S.P 2 p := by
    have := hs' _ ha _ ka2 ca2
    have := hs' _ hb _ kb2 cb2
    have := hs' _ hc _ kc2 cc2
    have := hs' _ hc _ kc5 cc5
    have := syms (S.P 2 v)
    grind
  -- Row D contains 0,A,C,E. Column E contains B,D elsewhere.
  obtain ⟨w, rwD, cwE⟩ := S.surj 0 1 (S.P 0 y) (S.P 1 v) (by decide)
  have da := aa 1
  have := hd _ ha _ ka1 ra1
  have := hd _ hb _ kb1 rb1
  have := hd _ hb _ kb4 rb4
  have := hd _ hc _ kc4 rc4
  have rowNe (t) (rt : S.P 0 t = S.P 0 y) (ct : S.P 1 t ≠ S.P 1 v) : S.P 2 w ≠ S.P 2 t := by
    intro h
    exact ct ((congrArg (S.P 1) (S.inj 0 2 t w (by decide) (rt.trans rwD.symm) h.symm)).trans cwE)
  have colNe (t) (ct : S.P 1 t = S.P 1 v) (rt : S.P 0 t ≠ S.P 0 y) : S.P 2 w ≠ S.P 2 t := by
    intro h
    exact rt ((congrArg (S.P 0) (S.inj 1 2 t w (by decide) (ct.trans cwE.symm) h.symm)).trans rwD)
  have n0 := rowNe wDA0 (rb3.trans rowD) (by grind)
  have nA := rowNe y rfl (by grind)
  have nC := rowNe wD0C rc2 (by grind)
  have nE := rowNe q rowD (by grind)
  have nB := colNe w0EB ca1 (by grind)
  have nD := colNe v rfl (by grind)
  have := syms (S.P 2 w)
  grind

theorem no_three_five (hH : Simple H) (hp : IsProd S.adj H K)
    (ha : ∀ t, cnt (H t) = 3) (hb : ∀ t, cnt (K t) = 5) (x : Fin N) : False := by
  have get (k) : ∃ h u v, H x h = true ∧ Thin S K x h k ∧ Shape S (K h) x u v k := by
    obtain ⟨h, hh, thin⟩ := thin_exists S hp ha x k
    obtain ⟨j, u, v, sh⟩ := shape_exists S hH hp ha hb hh
    exact ⟨h, u, v, hh, thin, (thin_index S sh thin) ▸ sh⟩
  obtain ⟨a, u, v, ea, ta, sa⟩ := get 0
  obtain ⟨b, p, q, eb, tb, sb⟩ := get 1
  obtain ⟨c, y, z, ec, tc, sc⟩ := get 2
  exact impossible S hp ea eb ec
    (fun e => absurd (thin_index S (e ▸ sa) tb) (by decide))
    (fun e => absurd (thin_index S (e ▸ sa) tc) (by decide))
    (fun e => absurd (thin_index S (e ▸ sb) tc) (by decide)) sa sb sc

end Six

/-- A matching factor gives an autotopism already from order five. -/
theorem autotopism_of_matching {m : Nat} {L : Fin m → Fin m → Fin m}
    (hL : IsLatin L) (hm : 5 ≤ m) {H K : Fin (m*m) → Fin (m*m) → Bool}
    (hH : Simple H) (hK : Simple K) (hp : IsProd (latinGraph L) H K)
    (ha : ∀ t, cnt (H t) = 1) : ∃ f g e, FpfInvolAutotopism L f g e := by
  let S := latinNet L hL
  obtain ⟨phi, hphi⟩ := involution_of_matching S.simple hH hK hp ha
  obtain ⟨F, inv, fp, hF⟩ := S.classes_of_good hm hphi
  refine ⟨F 0, F 1, F 2, ⟨inv 0, fp 0⟩, ⟨inv 1, fp 1⟩, ⟨inv 2, fp 2⟩, fun r c => ?_⟩
  have h0 : row (phi (cell r c)) = F 0 (row (cell r c)) := hF 0 (cell r c)
  have h1 : col (phi (cell r c)) = F 1 (col (cell r c)) := hF 1 (cell r c)
  have h2 : L (row (phi (cell r c))) (col (phi (cell r c)))
      = F 2 (L (row (cell r c)) (col (cell r c))) := hF 2 (cell r c)
  rwa [h0, h1, row_cell, col_cell] at h2

/-- No Latin square graph of order six factors. -/
theorem latin_no_mpf_six {L : Fin 6 → Fin 6 → Fin 6} (hL : IsLatin L) :
    ¬ HasMPF (latinGraph L) := by
  intro h
  let S := latinNet L hL
  obtain ⟨H, K, a, b, hH, hK, hp, ha, hb, le, ab⟩ := S.ordered_factors (by decide) 0 h
  change a * b = 15 at ab
  have small : a < 4 := Nat.lt_of_not_ge fun ge => by
    have : 4 * 4 ≤ a * b := Nat.mul_le_mul ge (Nat.le_trans ge le)
    omega
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl
  · simp at ab
  · obtain ⟨_, _, _, hA⟩ := autotopism_of_matching hL (by decide) hH hK hp ha
    exact absurd (four_dvd_of_autotopism hL hA) (by decide)
  · omega
  · have : b = 5 := by omega
    subst b
    exact Six.no_three_five S hH hp ha hb 0

end AutoMath.LatinSquareMPF
