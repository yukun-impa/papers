import AutoMath.ZarankiewiczK44SimplePacking

/-!
# Dense successive deletions, and coverage of the relabeling

At 36 triples a row deletion leaves at least 23 triples. Two more
deletions leave at least 14 and 7. Among the five quartets of the
last five points some quartet misses two triples. Label their common
pair 0,1 and the other two points 2,3. No other ordering is assumed.
-/

namespace AutoMath.K44Simple

open Finset

/-- A triple survives exactly |X| - 3 of the one-point deletions. -/
theorem deletion_sum {F : Family} (ht : F ⊆ level 3) (X : R) :
    ∑ i ∈ X, load F (X.erase i) = (X.card - 3) * load F X := by
  unfold load
  rw [card_filter, mul_sum]
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun t h => ?_
  rw [← card_filter]
  by_cases he : t ⊆ X
  · have eq : X.filter (fun i => t ⊆ X.erase i) = X \ t := by
      ext i
      simp [subset_erase, he]
    rw [eq, card_sdiff_of_subset he, (mem_powersetCard.mp (ht h)).2, ite_eq_left he, mul_one]
  · have eq : X.filter (fun i => t ⊆ X.erase i) = ∅ := by
      exact filter_eq_empty_iff.mpr fun i _ h => he (h.trans (erase_subset _ _))
    rw [eq, card_empty, ite_eq_right he, mul_zero]

private theorem dense {F : Family} (ht : F ⊆ level 3) (X : R) (n : ℕ)
    (h : X.card * (n-1) < (X.card - 3) * load F X) :
    ∃ i ∈ X, n ≤ load F (X.erase i) := by
  by_contra! hno
  have hh := sum_le_sum (s := X) (f := fun i => load F (X.erase i)) (g := fun _ => n-1)
    fun i hi => Nat.le_sub_one_of_lt (hno i hi)
  rw [deletion_sum ht, sum_const, smul_eq_mul] at hh
  exact h.not_ge hh

theorem five_bound {F : Family} (ht : F ⊆ level 3) (hf : Legal F) (X : R)
    (hx : X.card = 5) : load F X ≤ 7 := by
  by_contra! bad
  obtain ⟨i,hi,hl⟩ := dense ht X 4 (by rw [hx]; omega)
  have := hf (X.erase i) (mem_powersetCard.mpr ⟨subset_univ _, by rw [card_erase_of_mem hi, hx]⟩)
  omega

theorem six_bound {F : Family} (ht : F ⊆ level 3) (hf : Legal F) (X : R)
    (hx : X.card = 6) : load F X ≤ 14 := by
  by_contra! bad
  obtain ⟨i,hi,hl⟩ := dense ht X 8 (by rw [hx]; omega)
  have := five_bound ht hf (X.erase i) (by rw [card_erase_of_mem hi, hx])
  omega

private theorem two_missing {F : Family} (ht : F ⊆ level 3) (hf : Legal F) (X : R)
    (hx : X.card = 5) :
    ∃ a b c d e : Fin 8, X = {a,b,c,d,e} ∧ {a,b,c} ∉ F ∧ {a,b,d} ∉ F := by
  have hex : ∃ i ∈ X, load F (X.erase i) ≤ 2 := by
    by_contra! no
    have h := sum_le_sum (s := X) (f := fun _ => 3) (g := fun i => load F (X.erase i)) no
    rw [sum_const, smul_eq_mul, deletion_sum ht, hx] at h
    have := five_bound ht hf X hx
    omega
  obtain ⟨e, he, h⟩ := hex
  let Q := X.erase e
  have hq : Q.card = 4 := by rw [show Q = X.erase e from rfl, card_erase_of_mem he, hx]
  have h2 : 2 ≤ (Q.powersetCard 3 \ F).card := by
    have eq := card_sdiff_add_card_inter (Q.powersetCard 3) F
    rw [sublevel ht, card_powersetCard, hq, show (4 : ℕ).choose 3 = 4 by decide] at eq
    change load F Q ≤ 2 at h
    unfold load at h
    omega
  obtain ⟨S,hs,hc⟩ := exists_subset_card_eq h2
  obtain ⟨A,B,hne,rfl⟩ := card_eq_two.mp hc
  obtain ⟨ha,haF⟩ := mem_sdiff.mp (hs (show A ∈ ({A,B} : Family) by simp))
  obtain ⟨hb,hbF⟩ := mem_sdiff.mp (hs (show B ∈ ({A,B} : Family) by simp))
  obtain ⟨has,hac⟩ := mem_powersetCard.mp ha
  obtain ⟨hbs,hbc⟩ := mem_powersetCard.mp hb
  have hu : A ∪ B = Q := by
    have lt : A.card < (A ∪ B).card := card_lt_card ⟨subset_union_left, fun h' =>
      hne (eq_of_subset_of_card_le (subset_union_right.trans h') (by omega)).symm⟩
    exact eq_of_subset_of_card_le (union_subset has hbs) (by omega)
  have hi := card_inter_add_card_union A B
  rw [hu] at hi
  have htwo : (A ∩ B).card = 2 := by omega
  obtain ⟨a,b,_,hab⟩ := card_eq_two.mp htwo
  obtain ⟨c,hc⟩ := card_eq_one.mp (show (A \ B).card = 1 by
    have := card_sdiff_add_card_inter A B
    omega)
  obtain ⟨d,hd⟩ := card_eq_one.mp (show (B \ A).card = 1 by
    have := card_sdiff_add_card_inter B A
    rw [inter_comm] at this
    omega)
  have ae : A = {a,b,c} := by
    have e1 : A = A ∩ B ∪ (A \ B) := by ext; simp
    rw [e1,hab,hc]; ext; simp
  have be : B = {a,b,d} := by
    have e1 : B = A ∩ B ∪ (B \ A) := by ext; simp; tauto
    rw [e1,hab,hd]; ext; simp
  refine ⟨a,b,c,d,e,?_,ae ▸ haF,be ▸ hbF⟩
  calc
    X = insert e Q := (insert_erase he).symm
    _ = _ := by rw [← hu, ae, be]; ext; simp; tauto

/-- The same nested deletion order works with or without a mark.
Record the image of the common pair as well as the two omissions. -/
theorem label_chain {F : Family} {X7 X6 : R} {a b c d e u v w : Fin 8}
    (ew : insert w X7 = univ) (et : insert v X6 = X7) (hu : u ∈ X6)
    (eq : X6.erase u = {a,b,c,d,e}) (ha : {a,b,c} ∉ F) (hb : {a,b,d} ∉ F) :
    ∃ p : Equiv.Perm (Fin 8), p.finsetCongr {0,1} = {a,b} ∧
      p.finsetCongr V5 = X6.erase u ∧ p.finsetCongr V6 = X6 ∧ p.finsetCongr V7 = X7 ∧
      ∀ t ∈ P, p.finsetCongr t ∉ F := by
  let f := ![a,b,c,d,e,u,v,w]
  have es : insert u {a,b,c,d,e} = X6 := by rw [← eq, insert_erase hu]
  have surj : Function.Surjective f := by
    have img : (univ : R).image f = univ := by
      rw [show (univ : R) = {7,6,5,0,1,2,3,4} by decide]
      simp only [image_insert, image_singleton]
      change insert w (insert v (insert u {a,b,c,d,e})) = _
      rw [es, et, ew]
      decide
    intro x
    obtain ⟨y,_,h⟩ := mem_image.mp (show x ∈ (univ : R).image f by rw [img]; exact mem_univ _)
    exact ⟨y,h⟩
  let p := Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr surj, surj⟩
  have e5 : p.finsetCongr V5 = X6.erase u := by
    simp only [Equiv.finsetCongr_apply, V5, map_insert, map_singleton]
    exact eq.symm
  have e6 : p.finsetCongr V6 = X6 := by
    rw [show V6 = insert 5 V5 by decide, Equiv.finsetCongr_apply, map_insert,
        ← Equiv.finsetCongr_apply, e5]
    exact insert_erase hu
  have e7 : p.finsetCongr V7 = X7 := by
    rw [show V7 = insert 6 V6 by decide, Equiv.finsetCongr_apply, map_insert,
        ← Equiv.finsetCongr_apply, e6]
    exact et
  refine ⟨p, ?_, e5, e6, e7, ?_⟩
  · simp only [Equiv.finsetCongr_apply, map_insert, map_singleton]
    rfl
  intro t h
  simp only [P, mem_insert, mem_singleton] at h
  rcases h with rfl | rfl <;> simp only [Equiv.finsetCongr_apply, map_insert, map_singleton]
  · exact ha
  · exact hb

private theorem normalize {F : Family} (ht : F ⊆ level 3) (hf : Legal F) (hc : F.card = 36) :
    ∃ p : Equiv.Perm (Fin 8), (∀ t ∈ P, p.finsetCongr t ∉ F) ∧
      7 ≤ load F (p.finsetCongr V5) ∧ 14 ≤ load F (p.finsetCongr V6) ∧
      23 ≤ load F (p.finsetCongr V7) := by
  obtain ⟨w,hw,h7⟩ := dense ht univ 23 (by simp [load, hc])
  let X7 := (univ : R).erase w
  have c7 : X7.card = 7 := by simp [X7]
  change 23 ≤ load F X7 at h7
  obtain ⟨v,hv,h6⟩ := dense ht X7 14 (by rw [c7]; omega)
  let X6 := X7.erase v
  have c6 : X6.card = 6 := by rw [show X6 = X7.erase v from rfl, card_erase_of_mem hv, c7]
  change 14 ≤ load F X6 at h6
  obtain ⟨u,hu,h5⟩ := dense ht X6 7 (by rw [c6]; omega)
  obtain ⟨a,b,c,d,e,eq,ha,hb⟩ := two_missing ht hf (X6.erase u)
    (by rw [card_erase_of_mem hu, c6])
  obtain ⟨p,_,e5,e6,e7,hp⟩ := label_chain (insert_erase hw) (insert_erase hv) hu eq ha hb
  exact ⟨p, hp, by rw [e5]; exact h5, by rw [e6]; exact h6, by rw [e7]; exact h7⟩

/-- Relabel all members of a family, including any marked pair. -/
theorem load_map (p : Equiv.Perm (Fin 8)) (F : Family) (X : R) :
    load (F.map p.finsetCongr.symm.toEmbedding) X = load F (p.finsetCongr X) := by
  let e := p.finsetCongr
  unfold load
  rw [filter_map, card_map]
  congr 1
  refine filter_congr fun t _ => ?_
  change e.symm t ⊆ X ↔ t ⊆ e X
  have h : e (e.symm t) ⊆ e X ↔ e.symm t ⊆ X := map_subset_map
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- Transport by a permutation preserves each load and thus also the
number of choices for a distinct additional quartet. -/
theorem triple_bound (F : Family) (ht : F ⊆ level 3) (hf : Legal F) (hc : F.card = 36)
    (h7 : ∀ X : R, X.card = 7 → load F X ≤ 23) :
    ((level 4).filter fun Q => load F Q < 3).card ≤ 22 := by
  obtain ⟨p,hp,a,b,c⟩ := normalize ht hf hc
  let e := p.finsetCongr
  let G := F.map e.symm.toEmbedding
  have ce (X : R) : (e X).card = X.card := card_map _
  have cs (X : R) : (e.symm X).card = X.card := by simpa using (ce (e.symm X)).symm
  have he (X : R) : load G X = load F (e X) := load_map p F X
  have gt : G ⊆ level 3 := by
    intro t h
    have hh : e t ∈ F := mem_map_equiv.mp h
    exact mem_powersetCard.mpr ⟨subset_univ _, (ce t).symm.trans (mem_powersetCard.mp (ht hh)).2⟩
  have gf : Legal G := by
    intro q h
    rw [he]
    exact hf _ (mem_powersetCard.mpr ⟨subset_univ _, (ce q).trans (mem_powersetCard.mp h).2⟩)
  have gp : Disjoint P G := disjoint_left.mpr fun t h h' => hp t h (mem_map_equiv.mp h')
  have ub := normal_bound G gt gf (by rw [show G.card = F.card from card_map _, hc]) gp
    (by rw [he]; exact a) (by rw [he]; exact b) (by rw [he]; exact c)
    (by rw [he]; apply h7; rw [ce]; decide)
  refine le_trans (card_le_card_of_injOn e.symm ?_ e.symm.injective.injOn) ub
  intro q h
  obtain ⟨hq,hl⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨subset_univ _, (cs q).trans (mem_powersetCard.mp hq).2⟩,
    by rw [he, Equiv.apply_symm_apply]; exact hl⟩

end AutoMath.K44Simple
