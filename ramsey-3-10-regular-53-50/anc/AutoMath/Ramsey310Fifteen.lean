import AutoMath.Ramsey310InternalDegrees

/-!
# Excluding the fifteen-vertex low class at a failed 53/50 root

In the induced graph on L, deleting an independent set of total weight
two (internal degree minus one per vertex) leaves a matching and isolates.
Count the outside hits on these isolates, keeping just two rows of size
eight separate. Their traces on the internal twos need not be distinct.
-/

open Finset SimpleGraph

namespace AutoMath.Ramsey310Fifteen

open Ramsey310FiveRoots

section Local

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

def hits (S : Finset V) (x : V) := (H.neighborFinset x ∩ S).card
def iso (S : Finset V) := S.filter fun x => hits H S x = 0
def twos (S : Finset V) := S.filter fun x => hits H S x = 2

private theorem hits_zero (S : Finset V) (x : V) :
    hits H S x = 0 ↔ ∀ y ∈ S, ¬ H.Adj x y := by
  rw [hits, card_eq_zero, ← disjoint_iff_inter_eq_empty, Finset.disjoint_right]
  simp

private theorem hits_split {A S : Finset V} (ha : A ⊆ S) (x : V) :
    hits H (S \ A) x + hits H A x = hits H S x := by
  have he : H.neighborFinset x ∩ (S \ A) =
      (H.neighborFinset x ∩ S) \ (H.neighborFinset x ∩ A) := by
    ext
    simp only [mem_inter, mem_sdiff]
    tauto
  rw [hits, he, hits, hits]
  exact card_sdiff_add_card_eq_card (inter_subset_inter (Subset.refl _) ha)

theorem hits_comm (S T : Finset V) :
    ∑ x ∈ S, hits H T x = ∑ y ∈ T, hits H S y := by
  have h (A : Finset V) (x : V) : H.neighborFinset x ∩ A = A.filter (H.Adj x) := by
    ext
    simp [and_comm]
  simp_rw [hits, h, card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by simp only [H.adj_comm x y]

private theorem degree_eq (S : Finset V) (x : S) :
    (H.induce (S : Set V)).degree x = hits H S x := by
  have h := congrArg Finset.card (map_neighborFinset_induce (G := H) (s := (S : Set V)) x)
  simp at h
  exact (show (H.induce (S : Set V)).degree x = _ from by congr 1; apply Subsingleton.elim).trans h

theorem handshake (S : Finset V) :
    ∑ x ∈ S, hits H S x = 2 * (H.induce (S : Set V)).edgeFinset.card := by
  rw [← S.sum_coe_sort, ← sum_degrees_eq_twice_card_edges]
  exact sum_congr rfl fun x _ => (degree_eq H S x).symm

/-- Count deleted edges in ambient coordinates, so rows can be compared
before and after deletion without changing vertex types. -/
theorem delete_edges {A S : Finset V} (ha : A ⊆ S) (hi : H.IsIndepSet A) :
    (H.induce (↑(S \ A) : Set V)).edgeFinset.card + ∑ x ∈ A, hits H S x =
      (H.induce (S : Set V)).edgeFinset.card := by
  have h₁ : ∑ x ∈ A, hits H (S \ A) x = ∑ x ∈ A, hits H S x := by
    apply sum_congr rfl
    intro x hx
    have hz : hits H A x = 0 :=
      (hits_zero H A x).mpr fun y hy e => hi hx hy e.ne e
    simpa only [hz, add_zero] using hits_split H ha x
  have h₂ := sum_congr (s₁ := S \ A) rfl (fun x _ => hits_split H ha x)
  rw [sum_add_distrib, hits_comm H (S \ A) A, h₁, handshake] at h₂
  have h₃ := sum_sdiff ha (f := hits H S)
  rw [handshake] at h₃
  linarith only [h₂, h₃]

/-- Transfer the matching count from FiveRoots back to vertices of H. -/
theorem matching (hI : H.IndepSetFree 9) (R : Finset V)
    (he : (H.induce (R : Set V)).edgeFinset.card + 8 = R.card) :
    (iso H R).card + R.card = 16 := by
  let J := H.induce (R : Set V)
  have hi : J.IndepSetFree 9 := by
    intro S hs
    let emb : R ↪ V := Function.Embedding.subtype _
    refine hI (S.map emb) ⟨?_, by rw [card_map, hs.card_eq]⟩
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
    exact hs.isIndepSet ha hb (fun e => hxy (congrArg emb e))
  have hc : Fintype.card (R : Set V) = R.card := Fintype.card_coe R
  have hi' := count_isolates J hi (he.trans hc.symm)
  have eq : (iso H R).card = (univ.filter fun x : R => J.degree x = 0).card := by
    rw [iso, card_filter, ← R.sum_coe_sort, card_filter]
    exact sum_congr rfl fun x _ => by rw [← degree_eq H R x]
  rw [eq, ← hc]
  exact hi'

variable {L X : Finset V}

/-- All outside vertices hit residual isolates. An original isolate can
receive six hits, any new one at most five. Keep the rows in X separate. -/
theorem budget (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (h6 : ∀ z ∈ L, H.degree z = 6)
    (hx : X ⊆ univ \ L) {R : Finset V} (hr : R ⊆ L)
    (he : (H.induce (R : Set V)).edgeFinset.card + 8 = R.card) :
    let I := iso H R
    (univ \ L).card + ∑ x ∈ X, hits H I x ≤ X.card + 5 * I.card + (I ∩ iso H L).card := by
  intro I
  have lower : ∑ _x ∈ (univ \ L) \ X, 1 ≤ ∑ x ∈ (univ \ L) \ X, hits H I x := by
    apply sum_le_sum
    intro x hx'
    have hn : x ∉ L := (mem_sdiff.mp (mem_sdiff.mp hx').1).2
    obtain ⟨y, hy, ha⟩ := sees_isolate H R hT hI he x (fun h => hn (hr h))
    rw [degree_eq] at hy
    exact card_pos.mpr ⟨y, mem_inter.mpr ⟨(H.mem_neighborFinset _ _).mpr ha,
      mem_filter.mpr ⟨y.property, hy⟩⟩⟩
  have upper : ∑ z ∈ I, hits H (univ \ L) z ≤
      ∑ z ∈ I, (5 + if z ∈ iso H L then 1 else 0) := by
    apply sum_le_sum
    intro z hz
    have hl := hr (mem_filter.mp hz).1
    have h := hits_split H (subset_univ L) z
    rw [show hits H univ z = 6 by simp [hits, h6 z hl]] at h
    simp only [iso, mem_filter, hl, true_and]
    split <;> omega
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← card_filter, filter_mem_eq_inter] at upper
  rw [sum_const, smul_eq_mul, mul_one] at lower
  have hs := sum_sdiff hx (f := hits H I)
  rw [hits_comm H (univ \ L) I] at hs
  have hc := card_sdiff_add_card_eq_card hx
  omega

/-- A degree-three singleton would leave six edges and two isolates.
Their combined capacity is at most twelve. -/
private theorem degree_cap (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (hl : L.card = 15) (he : (H.induce (L : Set V)).edgeFinset.card = 9)
    (ho : (univ \ L).card = 15) (h6 : ∀ z ∈ L, H.degree z = 6) :
    ∀ x ∈ L, hits H L x ≤ 2 := by
  intro x hx
  have hs := singleton_subset_iff.mpr hx
  have hd := delete_edges H hs (by simp [isIndepSet_iff])
  rw [sum_singleton, he] at hd
  let R := L \ {x}
  have hc : R.card = 14 := by
    unfold R
    rw [card_sdiff_of_subset hs, card_singleton, hl]
  have hb := (Ramsey310SparseCover.induced_bounds H hT hI R).1
  by_contra! h
  have eq : (H.induce (R : Set V)).edgeFinset.card + 8 = R.card := by unfold R at *; omega
  have hi := matching H hI R eq
  have hu := budget H hT hI h6 (empty_subset _) (R := R) sdiff_subset eq
  simp only [ho, card_empty, sum_empty] at hu
  have := card_le_card (inter_subset_left (s₁ := iso H R) (s₂ := iso H L))
  omega

/-- With degrees at most two, the handshake identity fixes the number
of degree-two vertices in terms of the original isolates. -/
theorem count_twos (k : ℕ)
    (he : 2 * (H.induce (L : Set V)).edgeFinset.card = L.card + k)
    (hd : ∀ x ∈ L, hits H L x ≤ 2) :
    (twos H L).card = k + (iso H L).card := by
  have h : ∑ x ∈ L, (hits H L x + if hits H L x = 0 then 1 else 0) =
      ∑ x ∈ L, (1 + if hits H L x = 2 then 1 else 0) := by
    apply sum_congr rfl
    intro x hx
    have := hd x hx
    split_ifs <;> omega
  rw [sum_add_distrib, handshake, ← card_filter, sum_add_distrib, sum_const,
    smul_eq_mul, ← card_filter, he] at h
  unfold twos iso
  omega

omit [DecidableEq V] in
theorem row_indep (hT : H.CliqueFree 3) (x : V) :
    H.IsIndepSet (H.neighborFinset x) := by
  intro a ha b hb
  exact H.isIndepSet_neighborSet_of_triangleFree hT x
    ((H.mem_neighborFinset _ _).mp ha) ((H.mem_neighborFinset _ _).mp hb)

/-- A full eight-set in L already contains every original isolate. -/
private theorem row_original (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    {x : V} (hx : H.neighborFinset x ⊆ L) (h8 : H.degree x = 8) :
    iso H L ⊆ H.neighborFinset x := by
  intro z hz
  by_contra hn
  have hm := (hits_zero H L z).mp (mem_filter.mp hz).2
  refine hI (insert z (H.neighborFinset x)) ⟨?_, by
    rw [card_insert_of_notMem hn, card_neighborFinset_eq_degree, h8]⟩
  intro a ha b hb hab
  rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
  · exact H.irrefl
  · exact hm _ (hx hb')
  · exact fun e => hm _ (hx ha') e.symm
  · exact row_indep H hT x ha' hb' hab

/-- An independent row can take at most five nonisolated vertices from
the five-edge remainder, one per edge. -/
private theorem row_size (hT : H.CliqueFree 3) {A : Finset V} (ha : A ⊆ L)
    {x : V} (hx : H.neighborFinset x ⊆ L) (h8 : H.degree x = 8)
    (he : (H.induce (↑(L \ A) : Set V)).edgeFinset.card = 5) :
    3 ≤ hits H (iso H (L \ A)) x + hits H A x := by
  let R := L \ A
  let B := H.neighborFinset x ∩ (R \ iso H R)
  have hb : B ⊆ R := inter_subset_right.trans sdiff_subset
  have hd := delete_edges H hb (fun _ hy _ hz => row_indep H hT x
    (mem_inter.mp hy).1 (mem_inter.mp hz).1)
  have h : ∑ _y ∈ B, 1 ≤ ∑ y ∈ B, hits H R y := by
    apply sum_le_sum
    intro y hy
    exact Nat.one_le_iff_ne_zero.mpr fun h =>
      (mem_sdiff.mp (mem_inter.mp hy).2).2 (mem_filter.mpr ⟨hb hy, h⟩)
  rw [sum_const, smul_eq_mul, mul_one] at h
  change hits H (R \ iso H R) x ≤ _ at h
  have hr := hits_split H (show iso H R ⊆ R from filter_subset _ _) x
  have hl := hits_split H ha x
  rw [show hits H L x = 8 by
    rw [hits, inter_eq_left.mpr hx, card_neighborFinset_eq_degree, h8]] at hl
  change (H.induce (R : Set V)).edgeFinset.card = 5 at he
  change hits H R x + _ = _ at hl
  change 3 ≤ hits H (iso H R) x + _
  omega

/-- Deleting twos down to five edges on thirteen vertices leaves three
isolates. Bound the total hits from the selected rows, and record the
cost of each row. A row containing all of A needs an original isolate. -/
theorem tight_rows (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (h6 : ∀ z ∈ L, H.degree z = 6) (hx : X ⊆ univ \ L)
    (h8 : ∀ x ∈ X, H.neighborFinset x ⊆ L ∧ H.degree x = 8)
    {A : Finset V} (ha : A ⊆ twos H L) (hi : H.IsIndepSet A)
    (hl : L.card = 13 + A.card)
    (he : (H.induce (L : Set V)).edgeFinset.card = 5 + 2 * A.card) :
    let I := iso H (L \ A)
    (univ \ L).card + ∑ x ∈ X, hits H I x ≤ X.card + 15 + (iso H L).card ∧
    X.card * (iso H L).card ≤ ∑ x ∈ X, hits H I x ∧
    (∀ x ∈ X, 3 ≤ hits H I x + hits H A x) ∧
    (∀ x ∈ X, A ⊆ H.neighborFinset x → 0 < (iso H L).card) := by
  let R := L \ A
  let I := iso H R
  have hs : A ⊆ L := ha.trans (filter_subset _ _)
  have hR : R.card = 13 := by
    unfold R
    rw [card_sdiff_of_subset hs, hl, Nat.add_sub_cancel]
  have hs2 : ∑ a ∈ A, hits H L a = ∑ _a ∈ A, 2 :=
    sum_congr rfl fun _ h => (mem_filter.mp (ha h)).2
  have hd := delete_edges H hs hi
  rw [hs2, sum_const, smul_eq_mul, he] at hd
  have h5 : (H.induce (R : Set V)).edgeFinset.card = 5 := by unfold R; omega
  have eq : (H.induce (R : Set V)).edgeFinset.card + 8 = R.card := by omega
  have h3 : I.card = 3 := by have := matching H hI R eq; unfold I; omega
  have hold : iso H L ⊆ I := by
    intro z hz
    obtain ⟨hL, hz0⟩ := mem_filter.mp hz
    have hn : z ∉ A := fun h => by
      have : hits H L z = 2 := (mem_filter.mp (ha h)).2
      omega
    have := hits_split H hs z
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hL, hn⟩, show hits H (L \ A) z = 0 by omega⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := budget H hT hI h6 hx (R := R) sdiff_subset eq
    have hle : (I ∩ iso H L).card ≤ (iso H L).card := card_le_card inter_subset_right
    change (univ \ L).card + ∑ x ∈ X, hits H I x ≤ X.card + 5 * I.card + (I ∩ iso H L).card at h
    change (univ \ L).card + ∑ x ∈ X, hits H I x ≤ _
    omega
  · rw [← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro x h
    obtain ⟨hxl, hx8⟩ := h8 x h
    exact card_le_card (subset_inter (row_original H hT hI hxl hx8) hold)
  · intro x h
    obtain ⟨hxl, hx8⟩ := h8 x h
    exact row_size H hT hs hxl hx8 h5
  · intro x hX hax
    obtain ⟨z, hz, hxz⟩ := sees_isolate H R hT hI eq x
      (fun h => (mem_sdiff.mp (hx hX)).2 (mem_sdiff.mp h).1)
    rw [degree_eq] at hz
    have hzA : hits H A z = 0 := (hits_zero H A z).mpr fun y hy e =>
      row_indep H hT x ((H.mem_neighborFinset _ _).mpr hxz) (hax hy) e.ne e
    have hzL : hits H L z = 0 := by
      rw [← hits_split H hs, hzA, add_zero]
      exact hz
    have hm : (iso H L).Nonempty := ⟨z, mem_filter.mpr ⟨(mem_sdiff.mp z.property).1, hzL⟩⟩
    exact card_pos.mpr hm

omit [Fintype V] [DecidableRel H.Adj] in
theorem indep_pair {x y : V} (h : ¬ H.Adj x y) :
    H.IsIndepSet ({x, y} : Finset V) := by
  intro a ha b hb _
  simp only [mem_coe, mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact H.irrefl
  · exact h
  · exact fun e => h e.symm
  · exact H.irrefl

omit [Fintype V] [DecidableEq V] [DecidableRel H.Adj] in
theorem nonedge (hT : H.CliqueFree 3) {B : Finset V} (hb : 3 ≤ B.card) :
    ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ ¬ H.Adj x y := by
  by_contra! h
  obtain ⟨S, hs, hc⟩ := exists_subset_card_eq hb
  exact hT S ⟨fun _ hx _ hy hxy => h _ (hs hx) _ (hs hy) hxy, hc⟩

/-- On four vertices, if every nonedge has weight at least k, the total
is at least 2k. Otherwise an edge from each of the three pairings
would give a triangle or three neighbours of one vertex. -/
theorem four_pair_bound (hT : H.CliqueFree 3) {T C : Finset V}
    (hd : ∀ x ∈ T, hits H T x ≤ 2) (sub : C ⊆ T) (hc : C.card = 4)
    {r : V → ℕ} {k : ℕ}
    (pair : ∀ {x y}, x ∈ C → y ∈ C → x ≠ y → ¬ H.Adj x y → k ≤ r x + r y) :
    2 * k ≤ ∑ x ∈ C, r x := by
  have star {x u v w : V} (hx : x ∈ C) (hu : u ∈ C) (hv : v ∈ C) (hw : w ∈ C)
      (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
      (eu : H.Adj x u) (ev : H.Adj x v) (ew : H.Adj x w) : False := by
    have h : ({u, v, w} : Finset V) ⊆ H.neighborFinset x ∩ T := by
      simp [insert_subset_iff, eu, ev, ew, sub hu, sub hv, sub hw]
    have h3 : 3 ≤ hits H T x :=
      (card_eq_three.mpr ⟨u, v, w, huv, huw, hvw, rfl⟩).symm.le.trans (card_le_card h)
    exact (by decide : ¬ (3 : ℕ) ≤ 2) (h3.trans (hd _ (sub hx)))
  have tri {x u v : V} (eu : H.Adj x u) (ev : H.Adj x v) (e : H.Adj u v) : False :=
    H.isIndepSet_neighborSet_of_triangleFree hT x eu ev e.ne e
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hC⟩ := card_eq_four.mp hc
  have ha : a ∈ C := by simp [hC]
  have hb' : b ∈ C := by simp [hC]
  have hc' : c ∈ C := by simp [hC]
  have hd' : d ∈ C := by simp [hC]
  rw [hC, sum_insert (by simp [hab, hac, had]), sum_insert (by simp [hbc, hbd]),
    sum_insert (by simpa using hcd), sum_singleton]
  by_contra! h
  have h₁ : H.Adj a b ∨ H.Adj c d := by
    by_contra! e
    have := pair ha hb' hab e.1
    have := pair hc' hd' hcd e.2
    omega
  have h₂ : H.Adj a c ∨ H.Adj b d := by
    by_contra! e
    have := pair ha hc' hac e.1
    have := pair hb' hd' hbd e.2
    omega
  have h₃ : H.Adj a d ∨ H.Adj b c := by
    by_contra! e
    have := pair ha hd' had e.1
    have := pair hb' hc' hbc e.2
    omega
  rcases h₁ with ab | cd <;> rcases h₂ with ac | bd <;> rcases h₃ with ad | bc
  · exact star ha hb' hc' hd' hbc hbd hcd ab ac ad
  · exact tri ab ac bc
  · exact tri ab ad bd
  · exact star hb' ha hc' hd' hac had hcd ab.symm bc bd
  · exact tri ac ad cd
  · exact star hc' ha hb' hd' hab had hbd ac.symm bc.symm cd
  · exact star hd' ha hb' hc' hab hac hbc ad.symm bd.symm cd.symm
  · exact tri bc bd cd

/-- Delete a nonedge A among the twos. After the other thirteen outside
vertices have hit the residual isolates, our two rows have at most 2+i
hits left. Each spends at least i, so neither can miss A altogether. -/
private theorem two_row_pair (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (hl : L.card = 15) (he : (H.induce (L : Set V)).edgeFinset.card = 9)
    (ho : (univ \ L).card = 15) (h6 : ∀ z ∈ L, H.degree z = 6)
    (hx : X ⊆ univ \ L) (hc : X.card = 2)
    (h8 : ∀ x ∈ X, H.neighborFinset x ⊆ L ∧ H.degree x = 8)
    {a b : V} (ha : a ∈ twos H L) (hb : b ∈ twos H L) (hne : a ≠ b) (hn : ¬ H.Adj a b) :
    let i := (iso H L).card
    0 < i ∧ i ≤ 2 ∧ 4 ≤ i + hits H X a + hits H X b ∧
      ∀ x ∈ X, 0 < hits H {a, b} x := by
  let A : Finset V := {a, b}
  have hA : A ⊆ twos H L := insert_subset ha (singleton_subset_iff.mpr hb)
  have h2 : A.card = 2 := card_pair_eq_two_iff.mpr hne
  have rows (Y : Finset V) (hy : Y ⊆ X) :=
    tight_rows H hT hI h6 (hy.trans hx) (fun x h => h8 x (hy h)) hA
      (indep_pair H hn) (by rw [hl, h2]) (by rw [he, h2])
  obtain ⟨hu, hm, hs, horig⟩ := rows X (Subset.refl _)
  rw [ho, hc] at hu
  rw [hc] at hm
  have need := sum_le_sum hs
  rw [sum_const, smul_eq_mul, hc, sum_add_distrib] at need
  refine ⟨?_, by omega, ?_, ?_⟩
  · -- With no original isolate, neither row could contain A.
    by_contra! hz
    have small : ∑ x ∈ X, hits H A x ≤ ∑ _x ∈ X, 1 := by
      apply sum_le_sum
      intro x h
      by_contra! hge
      have eq : H.neighborFinset x ∩ A = A :=
        eq_of_subset_of_card_le inter_subset_right (h2.le.trans hge)
      exact hz.not_gt (horig x h (inter_eq_right.mp eq))
    rw [sum_const, smul_eq_mul, hc] at small
    omega
  · have wt : ∑ x ∈ X, hits H A x = hits H X a + hits H X b := by
      rw [hits_comm H X A, show A = {a, b} from rfl, sum_insert (by simpa using hne), sum_singleton]
    rw [wt] at need
    omega
  · intro x h
    have other := (rows (X.erase x) (erase_subset _ _)).2.1
    rw [card_erase_of_mem h, hc] at other
    have := add_sum_erase X (hits H (iso H (L \ A))) h
    have := hs x h
    change 0 < hits H A x
    omega

/-- In a triangle-free graph on 30 vertices with no independent nine,
fifteen vertices of degree six inducing nine edges cannot contain
the entire neighbourhoods of two distinct degree-eight vertices. -/
theorem no_fifteen_two (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (h30 : Fintype.card V = 30) (hl : L.card = 15)
    (he : (H.induce (L : Set V)).edgeFinset.card = 9)
    (h6 : ∀ z ∈ L, H.degree z = 6) (hc : X.card = 2)
    (h8 : ∀ x ∈ X, H.neighborFinset x ⊆ L ∧ H.degree x = 8) : False := by
  have ho : (univ \ L).card = 15 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, h30, hl]
  have hx : X ⊆ univ \ L := by
    intro x h
    refine mem_sdiff.mpr ⟨mem_univ _, fun hin => ?_⟩
    have := h6 x hin
    have := (h8 x h).2
    omega
  let P := twos H L
  have hd := degree_cap H hT hI hl he ho h6
  have hp : P.card = 3 + (iso H L).card := count_twos H 3 (by rw [hl, he]) hd
  have sub : P ⊆ L := filter_subset _ _
  -- Every independent subset of P has weight equal to its size.
  have trace (x : V) : hits H P x ≤ 2 := by
    let B := H.neighborFinset x ∩ P
    have hs : B ⊆ L := inter_subset_right.trans sub
    have del := delete_edges H hs (fun _ hy _ hz => row_indep H hT x
      (mem_inter.mp hy).1 (mem_inter.mp hz).1)
    have eq : ∑ y ∈ B, hits H L y = ∑ _y ∈ B, 2 :=
      sum_congr rfl fun _ h => (mem_filter.mp (mem_inter.mp h).2).2
    rw [eq, sum_const, smul_eq_mul, he] at del
    have floor := (Ramsey310SparseCover.induced_bounds H hT hI (L \ B)).1
    rw [card_sdiff_of_subset hs, hl] at floor
    change B.card ≤ 2
    omega
  have pair {a b : V} (ha : a ∈ P) (hb : b ∈ P) (hne : a ≠ b) (hn : ¬ H.Adj a b) :=
    two_row_pair H hT hI hl he ho h6 hx hc h8 ha hb hne hn
  obtain ⟨a, ha, b, hb, hab, e⟩ := nonedge H hT (B := P) (by omega)
  obtain ⟨pos, le, _, _⟩ := pair ha hb hab e
  -- With two isolates the three or more twos missed by a row form a clique.
  have one : (iso H L).card = 1 := by
    by_contra h
    obtain ⟨x, hX⟩ := card_pos.mp (show 0 < X.card by omega)
    have many : 3 ≤ (P \ H.neighborFinset x).card := by
      have size := card_sdiff_add_card_inter P (H.neighborFinset x)
      rw [inter_comm] at size
      have h2 := trace x
      unfold hits at h2
      omega
    obtain ⟨y, hy, z, hz, hyz, eyz⟩ := nonedge H hT many
    obtain ⟨hy', my⟩ := mem_sdiff.mp hy
    obtain ⟨hz', mz⟩ := mem_sdiff.mp hz
    have hit := (pair hy' hz' hyz eyz).2.2.2 x hX
    obtain ⟨v, hv⟩ := card_pos.mp hit
    obtain ⟨hv', hv⟩ := mem_inter.mp hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact my hv'
    · exact mz hv'
  -- Two disjoint nonedges need six hits. The two traces give at most four.
  have lower := four_pair_bound H hT hd sub (show P.card = 4 by omega)
    (r := hits H X) (k := 3) (fun hy hz hyz eyz => by
      have := (pair hy hz hyz eyz).2.2.1
      omega)
  have upper : ∑ x ∈ X, hits H P x ≤ ∑ _x ∈ X, 2 := sum_le_sum fun x _ => trace x
  rw [hits_comm, sum_const, smul_eq_mul, hc] at upper
  omega

/-- In a triangle-free graph on 30 vertices with no independent nine,
a set of fifteen vertices of degree six inducing nine edges cannot
contain the full neighbourhoods of three distinct degree-eight vertices. -/
theorem no_fifteen (hT : H.CliqueFree 3) (hI : H.IndepSetFree 9)
    (h30 : Fintype.card V = 30) (hl : L.card = 15)
    (he : (H.induce (L : Set V)).edgeFinset.card = 9)
    (h6 : ∀ z ∈ L, H.degree z = 6) (hc : X.card = 3)
    (h8 : ∀ x ∈ X, H.neighborFinset x ⊆ L ∧ H.degree x = 8) : False := by
  obtain ⟨Y, sub, hY⟩ := exists_subset_card_eq (s := X) (n := 2) (by omega)
  exact no_fifteen_two H hT hI h30 hl he h6 hY fun x hx => h8 x (sub hx)

end Local

open Ramsey310SecondRoot Ramsey310RegularExterior Ramsey310HighPairs
open Ramsey310FourRoots Ramsey310CappedCover

/-- The two surviving profiles under precisely the hypotheses of
`Ramsey310InternalDegrees.failed_root`. -/
theorem failed_root {G : SimpleGraph (Fin 40)} [DecidableRel G.Adj]
    (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9)
    {v : Fin 40} (hv : v ∉ high G) (hn : ¬ GoodRoot G v) :
    let H := core G v
    let e := (H.induce (low H : Set (exterior G v))).edgeFinset.card
    ((low H).card = 16 ∧ (seven H).card = 10 ∧ (eight H).card = 4 ∧ (e = 11 ∨ e = 12)) ∨
    ((low H).card = 17 ∧ (seven H).card = 8 ∧ (eight H).card = 5) := by
  intro H e
  rcases Ramsey310InternalDegrees.failed_root hG hr hv hn with ⟨hl, _, hc, he⟩ | h
  · have ht : H.CliqueFree 3 := core_triangleFree G hG.1 v
    have hi : H.IndepSetFree 9 := core_indepSetFree G hG.2 v
    have h30 : Fintype.card (exterior G v) = 30 := by
      rw [card_exterior, Fintype.card_fin, hr v]
    have hm : H.edgeFinset.card = 99 := first_core_edges hG hr v
    have h6 (x : exterior G v) : 6 ≤ H.degree x := by
      have := cap hv ((mem_exterior G).mp x.property).1.symm
      have := degree_add_codegree hr v x
      unfold H
      omega
    have h8 := (missed_ceilings hG hr hn).2
    exact (no_fifteen H ht hi h30 hl he
      (fun z hz => le_antisymm (mem_filter.mp hz).2 (h6 z)) hc
      (fun x hx => ⟨(eight_neighbors H ht hm h6 h8 x hx).1, (mem_filter.mp hx).2⟩)).elim
  · exact h

end AutoMath.Ramsey310Fifteen
