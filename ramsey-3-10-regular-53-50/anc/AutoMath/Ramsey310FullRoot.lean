import AutoMath.Ramsey310Frame

/-!
# Covering the order-40 Ramsey problem using only degree-nine roots

The input from Goedgebeur and Radziszowski is isolated in the final corollary.
We minimize the sum of degree deficits over the neighbourhood of a full
(degree-nine) vertex. The deficit on the other vertices pays for incidences
with full vertices, but some of this budget must be spent internally.
-/

open Finset SimpleGraph Ramsey310Frame

namespace AutoMath.Ramsey310FullRoot

abbrev V := Fin 40

variable (G : SimpleGraph V) [DecidableRel G.Adj]

def full : Finset V := univ.filter fun x => G.degree x = 9
def short : Finset V := univ \ full G
def loss (x : V) : ℕ := 9 - G.degree x
def mass : ℕ := ∑ x ∈ short G, loss G x
def links (X : Finset V) (x : V) : Finset V := G.neighborFinset x ∩ X
def load (x : V) : ℕ := ∑ y ∈ links G (short G) x, loss G y

variable {G}

@[simp] theorem mem_full {x : V} : x ∈ full G ↔ G.degree x = 9 := by simp [full]
@[simp] theorem mem_short {x : V} : x ∈ short G ↔ G.degree x ≠ 9 := by simp [short]

@[simp] theorem mem_links {x y : V} {X : Finset V} :
    y ∈ links G X x ↔ G.Adj x y ∧ y ∈ X := by simp [links]

theorem part_total : (full G).card + (short G).card = 40 := by
  rw [add_comm, short, card_sdiff_add_card_eq_card (subset_univ _), card_univ,
      Fintype.card_fin]

theorem links_add (x : V) :
    (links G (full G) x).card + (links G (short G) x).card = G.degree x := by
  rw [← card_union_of_disjoint (show Disjoint (links G (full G) x) (links G (short G) x)
    from disjoint_left.mpr fun z hz hz' =>
      (mem_short.mp (mem_links.mp hz').2) (mem_full.mp (mem_links.mp hz).2))]
  have h : links G (full G) x ∪ links G (short G) x = G.neighborFinset x := by
    ext z
    simp
    tauto
  rw [h, card_neighborFinset_eq_degree]

theorem loss_pos (hG : IsRamsey310 G) {x : V} (hx : x ∈ short G) :
    1 ≤ loss G x := by
  have := degree_le_nine hG x
  rw [mem_short] at hx
  unfold loss
  omega

theorem mass_balance (hG : IsRamsey310 G) :
    mass G + 2 * G.edgeFinset.card = 360 := by
  have he : mass G = ∑ x, loss G x := by
    exact sum_subset (subset_univ _) fun x _ hx => by
      simp only [mem_short, not_not] at hx
      simp [loss, hx]
  rw [he, ← G.sum_degrees_eq_twice_card_edges, ← sum_add_distrib]
  have h (x : V) : loss G x + G.degree x = 9 :=
    Nat.sub_add_cancel (degree_le_nine hG x)
  simp [h]

theorem short_le_mass (hG : IsRamsey310 G) : (short G).card ≤ mass G := by
  simpa [mass] using (sum_le_sum (s := short G) (f := fun _ => 1) (g := loss G)
    fun _ hx => loss_pos hG hx)

theorem core_balance (hG : IsRamsey310 G) {x : V} (hx : x ∈ full G) :
    (coreEdges G x).card + 81 = G.edgeFinset.card + load G x := by
  have h : load G x = ∑ y ∈ G.neighborFinset x, loss G y := by
    unfold load links
    apply sum_subset inter_subset_left
    intro y hy h
    have he : G.degree y = 9 := by
      by_contra hn
      exact h (mem_inter.mpr ⟨hy, mem_short.mpr hn⟩)
    simp [loss, he]
  have hz : load G x + ∑ y ∈ G.neighborFinset x, G.degree y = 81 := by
    rw [h, ← sum_add_distrib]
    have ht (y : V) : loss G y + G.degree y = 9 :=
      Nat.sub_add_cancel (degree_le_nine hG y)
    simp [ht, mem_full.mp hx]
  rw [← coreEdges_card_add_sum_degree hG.1 x, ← hz]
  ac_rfl

/-! ## Internally spent incidences -/

def stable (G : SimpleGraph V) (X : Finset V) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y

omit [DecidableRel G.Adj] in
theorem stable_bound (hG : IsRamsey310 G) {X : Finset V} (hi : stable G X) :
    X.card ≤ 9 := by
  by_contra! h
  obtain ⟨Y, hy, hc⟩ := exists_subset_card_eq (s := X) (n := 10) (by omega)
  exact hG.2 Y ⟨fun x hx y hy' _ => hi x (hy hx) y (hy hy'), hc⟩

omit [DecidableRel G.Adj] in
theorem extend {T X : Finset V} (sub : T ⊆ X) (hi : stable G T) :
    ∃ I ⊆ X, T ⊆ I ∧ stable G I ∧ ∀ x ∈ X \ I, ∃ y ∈ I, G.Adj x y := by
  classical
  let F := X.powerset.filter fun I => T ⊆ I ∧ stable G I
  obtain ⟨I, hI, hmax⟩ := F.exists_max_image card
    ⟨T, mem_filter.mpr ⟨mem_powerset.mpr sub, Subset.rfl, hi⟩⟩
  obtain ⟨hs, ht, hind⟩ := mem_filter.mp hI
  refine ⟨I, mem_powerset.mp hs, ht, hind, ?_⟩
  intro x hx
  obtain ⟨hxX, hxI⟩ := mem_sdiff.mp hx
  by_contra! hn
  have hadd : stable G (insert x I) := by
    intro u hu v hv
    rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hv with rfl | hv'
    · exact G.loopless.irrefl _
    · exact hn v hv'
    · exact fun e => hn u hu' e.symm
    · exact hind u hu' v hv'
  have hc := hmax (insert x I) (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hxX (mem_powerset.mp hs)),
      ht.trans (subset_insert _ _), hadd⟩)
  rw [card_insert_of_notMem hxI] at hc
  omega

theorem swap_links (X Y : Finset V) (f : V → ℕ) :
    (∑ x ∈ X, ∑ y ∈ links G Y x, f y) = ∑ y ∈ Y, f y * (links G X y).card := by
  have he (Z : Finset V) (x : V) : links G Z x = Z.filter (G.Adj x) := by
    ext
    simp [and_comm]
  simp_rw [he, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  simp_rw [show ∀ x, G.Adj x y ↔ G.Adj y x from fun x => G.adj_comm x y]
  rw [← sum_filter, sum_const, smul_eq_mul, Nat.mul_comm]

theorem swap_cards (X Y : Finset V) :
    (∑ x ∈ X, (links G Y x).card) = ∑ y ∈ Y, (links G X y).card := by
  simpa using swap_links (G := G) X Y (fun _ => 1)

/-- Counting both ends of edges between a maximal independent set and its complement. -/
theorem internal_cost (hG : IsRamsey310 G) (X : Finset V) :
    2 * X.card ≤ (∑ x ∈ X, (links G X x).card) + 18 := by
  obtain ⟨I, hs, _, hi, hit⟩ := extend (G := G) (empty_subset X) (by simp [stable])
  let J := X \ I
  have hj : J.card + I.card = X.card := card_sdiff_add_card_eq_card hs
  have hI := stable_bound hG hi
  have h1 : J.card ≤ ∑ x ∈ J, (links G I x).card := by
    rw [show J.card = ∑ _x ∈ J, 1 by simp]
    apply sum_le_sum
    intro x hx
    obtain ⟨y, hy, e⟩ := hit x hx
    exact card_pos.mpr ⟨y, mem_links.mpr ⟨e, hy⟩⟩
  have h2 : J.card ≤ ∑ x ∈ J, (links G X x).card :=
    h1.trans (sum_le_sum fun _ _ => card_le_card (inter_subset_inter_left hs))
  rw [swap_cards] at h1
  have h3 : J.card ≤ ∑ x ∈ I, (links G X x).card :=
    h1.trans (sum_le_sum fun _ _ => card_le_card (inter_subset_inter_left sdiff_subset))
  have h4 := sum_sdiff hs (f := fun x => (links G X x).card)
  change (∑ x ∈ J, _) + _ = _ at h4
  omega

/-- Each unit of deficit can be seen from at most eight full vertices.
The second bound charges the edges inside the deficient set, and the last
one uses the fact that excess units are seen from at most seven vertices. -/
theorem budgets (hG : IsRamsey310 G) {k : ℕ} (hk : ∀ x ∈ full G, k ≤ load G x) :
    (full G).card * k ≤ 8 * mass G ∧
    (full G).card * k ≤ 6 * mass G + 18 ∧
    (full G).card * k + 7 * (short G).card ≤ 9 * (full G).card + 7 * mass G := by
  let inc := fun x => loss G x * (links G (full G) x).card
  have hl : (full G).card * k ≤ ∑ x ∈ short G, inc x := by
    have h := sum_le_sum hk
    unfold load at h
    rw [sum_const, smul_eq_mul, swap_links] at h
    exact h
  have hc : (∑ x ∈ short G, (links G (full G) x).card) ≤ 9 * (full G).card := by
    rw [swap_cards, show 9 * (full G).card = ∑ _x ∈ full G, 9 by simp [Nat.mul_comm]]
    apply sum_le_sum
    intro x hx
    have := links_add (G := G) x
    rw [mem_full.mp hx] at this
    omega
  have localBounds (x : V) (hx : x ∈ short G) :
      inc x ≤ 8 * loss G x ∧
      inc x + (links G (short G) x).card ≤ 6 * loss G x + 2 ∧
      inc x + 7 ≤ (links G (full G) x).card + 7 * loss G x := by
    have hp := loss_pos hG hx
    have he : loss G x + G.degree x = 9 := Nat.sub_add_cancel (degree_le_nine hG x)
    have hd := links_add (G := G) x
    have ht : inc x + 7 ≤ (links G (full G) x).card + 7 * loss G x := by
      unfold inc
      by_cases h : loss G x = 1
      · simp [h]
      · have h1 := Nat.mul_le_mul_left (loss G x - 1)
          (show (links G (full G) x).card ≤ 7 by omega)
        rw [Nat.sub_mul, Nat.sub_mul, one_mul, one_mul] at h1
        omega
    refine ⟨?_, by omega, ht⟩
    unfold inc
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨?_, ?_, ?_⟩
  · unfold mass
    rw [mul_sum]
    exact hl.trans (sum_le_sum fun x hx => (localBounds x hx).1)
  · have h := sum_le_sum (s := short G) fun x hx => (localBounds x hx).2.1
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at h
    have hi := internal_cost hG (short G)
    unfold mass
    omega
  · have h := sum_le_sum (s := short G) fun x hx => (localBounds x hx).2.2
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at h
    unfold mass
    omega

/-! ## Two full roots on an edge -/

omit [DecidableRel G.Adj] in
theorem no_tri (hG : IsRamsey310 G) {x y z : V}
    (e : G.Adj x y) (a : G.Adj x z) (b : G.Adj y z) : False :=
  hG.1 {x,y,z} (is3Clique_triple_iff.mpr ⟨e, a, b⟩)

/-- With at least 18 full vertices and a vertex outside, some full edge
has at least four full incidences at its ends. Extend the full neighbours
of an outside vertex to a maximal independent set of full vertices.
The remaining full vertices cannot all be independent. -/
theorem full_edge (hG : IsRamsey310 G) (hq : 10 ≤ (full G).card)
    (hlt : (full G).card < 40) :
    ∃ x ∈ full G, ∃ y ∈ full G, G.Adj x y ∧
      (if 18 ≤ (full G).card then 4 else 2) ≤
        (links G (full G) x).card + (links G (full G) y).card := by
  split_ifs with h
  · have hc := part_total (G := G)
    obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (short G).card by omega)
    have hi : stable G (links G (full G) z) :=
      fun _ hu _ hv e => no_tri hG e (mem_links.mp hu).1.symm (mem_links.mp hv).1.symm
    obtain ⟨I, hs, ht, hI, hit⟩ := extend (X := full G) (T := links G (full G) z)
      inter_subset_right hi
    let J := full G \ I
    have hn : z ∉ full G := fun hh => mem_short.mp hz (mem_full.mp hh)
    have hJ : ¬ stable G J := by
      intro hj
      have hmiss (x : V) (hx : x ∈ J) : ¬ G.Adj z x := fun e =>
        (mem_sdiff.mp hx).2 (ht (mem_links.mpr ⟨e, (mem_sdiff.mp hx).1⟩))
      have hplus : stable G (insert z J) := by
        intro u hu v hv
        rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hv with rfl | hv'
        · exact G.loopless.irrefl _
        · exact hmiss v hv'
        · exact fun e => hmiss u hu' e.symm
        · exact hj u hu' v hv'
      have h1 := stable_bound hG hI
      have h2 := stable_bound hG hplus
      rw [card_insert_of_notMem (fun hm => hn (mem_sdiff.mp hm).1)] at h2
      have h3 := card_sdiff_add_card_eq_card hs
      change (full G \ I).card + 1 ≤ 9 at h2
      omega
    unfold stable at hJ
    push Not at hJ
    obtain ⟨x, hx, y, hy, e⟩ := hJ
    have two {a b : V} (ha : a ∈ J) (hb : b ∈ J) (hab : G.Adj a b) :
        2 ≤ (links G (full G) a).card := by
      obtain ⟨c, hci, hac⟩ := hit a ha
      have hbc : b ≠ c := fun heq => (mem_sdiff.mp hb).2 (heq ▸ hci)
      have hsub : {b,c} ⊆ links G (full G) a :=
        insert_subset (mem_links.mpr ⟨hab, (mem_sdiff.mp hb).1⟩)
          (singleton_subset_iff.mpr (mem_links.mpr ⟨hac, hs hci⟩))
      simpa [hbc] using card_le_card hsub
    exact ⟨x, (mem_sdiff.mp hx).1, y, (mem_sdiff.mp hy).1, e,
      Nat.add_le_add (two hx hy e) (two hy hx e.symm)⟩
  · have hi : ¬ stable G (full G) := fun hh => by
      have := stable_bound hG hh
      omega
    unfold stable at hi
    push Not at hi
    obtain ⟨x, hx, y, hy, e⟩ := hi
    have one {a b : V} (hb : b ∈ full G) (hab : G.Adj a b) :
        1 ≤ (links G (full G) a).card := card_pos.mpr ⟨b, mem_links.mpr ⟨hab, hb⟩⟩
    exact ⟨x, hx, y, hy, e, Nat.add_le_add (one hy e) (one hx e.symm)⟩

theorem pair_budget (hG : IsRamsey310 G) {k : ℕ} (hk : ∀ x ∈ full G, k ≤ load G x)
    (hq : 10 ≤ (full G).card) (hlt : (full G).card < 40) :
    2 * k + (short G).card + (if 18 ≤ (full G).card then 4 else 2) ≤ mass G + 18 := by
  obtain ⟨x, hx, y, hy, e, hxy⟩ := full_edge hG hq hlt
  let X := links G (short G) x
  let Y := links G (short G) y
  have hd : Disjoint X Y := disjoint_left.mpr fun _ ha hb =>
    no_tri hG e (mem_links.mp ha).1 (mem_links.mp hb).1
  have hs : X ∪ Y ⊆ short G := union_subset inter_subset_right inter_subset_right
  have hcost : (short G \ (X ∪ Y)).card ≤ ∑ z ∈ short G \ (X ∪ Y), loss G z := by
    rw [show (short G \ (X ∪ Y)).card = ∑ _z ∈ short G \ (X ∪ Y), 1 by simp]
    exact sum_le_sum fun _ hz => loss_pos hG (mem_sdiff.mp hz).1
  have he := sum_sdiff hs (f := loss G)
  rw [sum_union hd] at he
  change _ + (load G x + load G y) = mass G at he
  have hcard := card_sdiff_add_card_eq_card hs
  rw [card_union_of_disjoint hd] at hcard
  have h1 := links_add (G := G) x
  have h2 := links_add (G := G) y
  rw [mem_full.mp hx] at h1
  rw [mem_full.mp hy] at h2
  have h3 := hk x hx
  have h4 := hk y hy
  unfold X Y at hcost he hcard
  omega

/-- Upper bound on the edge count of the selected 30-vertex core. -/
def ceiling (e : ℕ) : ℕ :=
  if e ≤ 173 then 95 else if e ≤ 175 then 96 else if e ≤ 178 then 97
  else if e = 179 then 98 else 99

theorem numerical {e q b w k : ℕ} (hmin : 161 ≤ e) (hp : q + b = 40)
    (hw : w + 2 * e = 360) (hb : b ≤ w)
    (h1 : q*k ≤ 8*w) (h2 : q*k ≤ 6*w + 18) (h3 : q*k + 7*b ≤ 9*q + 7*w)
    (hedge : 10 ≤ q → q < 40 → 2*k + b + (if 18 ≤ q then 4 else 2) ≤ w + 18) :
    e + k ≤ ceiling e + 81 := by
  by_cases he : e ≤ 173
  · simp only [ceiling, he, ↓reduceIte]
    by_contra! hk
    by_cases hq : q ≤ 9
    · have hu := Nat.mul_le_mul_left q (show 177 ≤ e+k by omega)
      obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hmin
      have ht := Nat.mul_le_mul_right a hq
      rw [Nat.mul_add, Nat.mul_add] at hu
      omega
    by_cases hm : q < 20
    · have hh := hedge (by omega) (by omega)
      split_ifs at hh <;> omega
    have ht : 20 ≤ q := by omega
    by_cases hlow : e ≤ 170
    · have hu := Nat.mul_le_mul_left k ht
      rw [Nat.mul_comm k q] at hu
      omega
    have hlow' : 171 ≤ e := by omega
    interval_cases e
    · have := Nat.mul_le_mul_left q (show 6 ≤ k by omega)
      omega
    · have := Nat.mul_le_mul_left q (show 5 ≤ k by omega)
      omega
    · have := Nat.mul_le_mul_left q (show 4 ≤ k by omega)
      omega
  · have ht := Nat.mul_le_mul_right k (show 40 - w ≤ q by omega)
    have hr : e ≤ 180 := by omega
    have hl : 174 ≤ e := by omega
    rw [show w = 360 - 2*e by omega] at ht
    interval_cases e <;> norm_num [ceiling] at ht ⊢ <;> omega

/-- The covering, with the numerical floor as a local assumption.
Every other degree-nine root has at least as large a deficit load. -/
theorem full_root_of_floor (hG : IsRamsey310 G) (hmin : 161 ≤ G.edgeFinset.card) :
    ∃ v, G.degree v = 9 ∧ (coreEdges G v).card ≤ ceiling G.edgeFinset.card ∧
      ∀ u, G.degree u = 9 → load G v ≤ load G u := by
  have hp := part_total (G := G)
  have hw := mass_balance hG
  have hb := short_le_mass hG
  obtain ⟨v, hv, hk⟩ := (full G).exists_min_image (load G) (card_pos.mp (by omega))
  obtain ⟨h1, h2, h3⟩ := budgets hG hk
  have h := numerical hmin hp hw hb h1 h2 h3 (pair_budget hG hk)
  have hc := core_balance hG hv
  exact ⟨v, mem_full.mp hv, by omega, fun u hu => hk u (mem_full.mpr hu)⟩

/-- Goedgebeur and Radziszowski, *New computational upper bounds for Ramsey
numbers R(3,k)*, EJC 20(1) P30 (2013), Table 5, p. 12 of arXiv:1210.5826v4,
row n = 40. A lower bound, supplied only as an explicit hypothesis. -/
def GRTable5Floor : Prop :=
  ∀ (H : SimpleGraph V) [DecidableRel H.Adj], IsRamsey310 H → 161 ≤ H.edgeFinset.card

theorem covering (gr : GRTable5Floor) (hG : IsRamsey310 G) :
    ∃ v, G.degree v = 9 ∧ (coreEdges G v).card ≤ ceiling G.edgeFinset.card ∧
      ∀ u, G.degree u = 9 → load G v ≤ load G u :=
  full_root_of_floor hG (gr G hG)

def outside (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  univ \ insert v (G.neighborFinset v)

@[simp] theorem mem_outside {x v : V} :
    x ∈ outside G v ↔ x ≠ v ∧ ¬ G.Adj v x := by simp [outside, not_or]

/-- All root neighbours together are an independent nine. Each exterior vertex
therefore has a nonempty trace, including in the nonregular case. -/
theorem core_properties (hG : IsRamsey310 G) {v : V} (hv : G.degree v = 9) :
    (outside G v).card = 30 ∧
    (∀ x ∈ outside G v, ∃ y, G.Adj v y ∧ G.Adj x y) ∧
    (∀ I ⊆ outside G v, stable G I → I.card ≤ 8) := by
  constructor
  · rw [outside, card_sdiff_of_subset (subset_univ _),
        card_insert_of_notMem (by simp), card_neighborFinset_eq_degree, hv]
    simp
  constructor
  · intro x hx
    by_contra! h
    have hmiss (y : V) (hy : y ∈ G.neighborFinset v) : ¬ G.Adj x y :=
      h y (by simpa using hy)
    have hi : stable G (insert x (G.neighborFinset v)) := by
      intro a ha b hb
      rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
      · exact G.irrefl
      · exact hmiss b hb'
      · exact fun e => hmiss a ha' e.symm
      · exact fun e => no_tri hG e ((G.mem_neighborFinset _ _).mp ha').symm
          ((G.mem_neighborFinset _ _).mp hb').symm
    have hc := stable_bound hG hi
    rw [card_insert_of_notMem (by simpa using (mem_outside.mp hx).2),
        card_neighborFinset_eq_degree, hv] at hc
    omega
  · intro I hI hi
    have hmiss (x : V) (hx : x ∈ I) := (mem_outside.mp (hI hx)).2
    have hj : stable G (insert v I) := by
      intro a ha b hb
      rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
      · exact G.irrefl
      · exact hmiss b hb'
      · exact fun e => hmiss a ha' e.symm
      · exact hi a ha' b hb'
    have hc := stable_bound hG hj
    rw [card_insert_of_notMem (fun hm => (mem_outside.mp (hI hm)).1 rfl)] at hc
    omega

theorem regular_core (hG : IsRamsey310 G) (hr : G.IsRegularOfDegree 9) (v : V) :
    (coreEdges G v).card = 99 ∧ ∀ x ∈ outside G v, ∃ y, G.Adj v y ∧ G.Adj x y := by
  have he := G.sum_degrees_eq_twice_card_edges
  have hd : ∀ x, G.degree x = 9 := hr
  simp [hd] at he
  have hc := coreEdges_card_add_sum_degree hG.1 v
  simp [hd] at hc
  exact ⟨by omega, (core_properties hG (hd v)).2.1⟩

/-- At either of the top two core levels, all nine gluing rows must have
size eight. At level 99 the whole graph must be regular. -/
theorem top_layers (hG : IsRamsey310 G) {v : V} (hv : G.degree v = 9)
    (hub : (coreEdges G v).card ≤ ceiling G.edgeFinset.card)
    (hlb : 98 ≤ (coreEdges G v).card) :
    (∀ x ∈ G.neighborFinset v, G.degree x = 9) ∧
    ((coreEdges G v).card = 99 ↔ G.IsRegularOfDegree 9) := by
  have he := card_edgeFinset_le hG
  have hc := core_balance hG (mem_full.mpr hv)
  unfold ceiling at hub
  have hl : load G v = 0 := by split_ifs at hub <;> omega
  constructor
  · intro x hx
    by_contra hn
    have hj : loss G x ≤ load G v := single_le_sum (f := loss G) (fun _ _ => Nat.zero_le _)
      (mem_inter.mpr ⟨hx, mem_short.mpr hn⟩)
    have := loss_pos hG (mem_short.mpr hn)
    omega
  · refine ⟨fun h x => ?_, fun hr => (regular_core hG hr v).1⟩
    by_contra hn
    have hj : loss G x ≤ mass G := single_le_sum (f := loss G) (fun _ _ => Nat.zero_le _)
      (mem_short.mpr hn)
    have := loss_pos hG (mem_short.mpr hn)
    have hw := mass_balance hG
    omega

end AutoMath.Ramsey310FullRoot
