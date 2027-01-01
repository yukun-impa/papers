import AutoMath.Cwc2066Translations
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A common pencil line from a five-set

The ten pair sums label the edges of K₅. If two incident edges occurred
on one line through zero, translating by the shared endpoint would put
three points of X on a line. Thus the five pencil lines carry matchings
of size two. The sums of the matched edge values identify the five
omitted vertices, so it suffices to check three choices at each vertex.
-/

namespace AutoMath.Cwc2066CommonLine

open Finset AutoMath.Cwc2066SixLines AutoMath.Cwc2066Translations

abbrev Vertex := Fin 5
abbrev Edge := Fin 10
abbrev Choices := Vertex → Fin 3

/-- Edges in lexicographic order. -/
def ends : Edge → Finset Vertex :=
  ![{0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {3, 4}]

/-- Row i pairs the least remaining vertex with each of the other three. -/
def partners : Vertex → Fin 3 → Edge × Edge :=
  ![![(4, 9), (5, 8), (6, 7)], ![(1, 9), (2, 8), (3, 7)], ![(0, 9), (2, 6), (3, 5)],
    ![(0, 8), (1, 6), (3, 4)], ![(0, 7), (1, 5), (2, 4)]]

def matching (i : Vertex) (k : Fin 3) : Finset Edge :=
  {(partners i k).1, (partners i k).2}

lemma edge_size : ∀ e, (ends e).card = 2 := by decide +kernel

lemma ends_injective : Function.Injective ends := by
  exact show ∀ a b, ends a = ends b → a = b by decide +kernel

lemma partition : ∀ i k,
    let a := (partners i k).1
    let b := (partners i k).2
    a ≠ b ∧ Disjoint (ends a) (ends b) ∧ i ∉ ends a ∪ ends b ∧
      insert i (ends a ∪ ends b) = univ := by decide +kernel

lemma all_matchings : ∀ a b, Disjoint (ends a) (ends b) →
    ∃ i k, matching i k = {a, b} := by decide +kernel

lemma distinct_matchings : ∀ i j k l, matching i k = matching j l → i = j ∧ k = l := by
  decide +kernel

def multiplicity (c : Choices) (e : Edge) : ℕ :=
  (univ.filter fun i => e ∈ matching i (c i)).card

def Exact (c : Choices) : Prop := ∀ e, multiplicity c e = 1

instance : DecidablePred Exact := fun c => inferInstanceAs (Decidable (∀ e, multiplicity c e = 1))

def decompositions : Finset Choices := univ.filter Exact

def agreements (c d : Choices) : ℕ := (univ.filter fun i => c i = d i).card

set_option maxHeartbeats 2000000 in
/-- Check all 3⁵ choices, then just the pairs of exact covers. -/
theorem six_decompositions :
    decompositions.card = 6 ∧
    ∀ c ∈ decompositions, ∀ d ∈ decompositions, c ≠ d → agreements c d = 1 := by
  decide +kernel

/-- With repetitions allowed, even a genuine cover can have no agreement
with the other selection. Edges 4 and 9 are doubled in place of 6 and 7. -/
theorem repetition_control :
    let c : Choices := ![0, 1, 2, 1, 0]
    let d : Choices := ![1, 0, 0, 2, 2]
    Exact c ∧ multiplicity d 4 = 2 ∧ multiplicity d 9 = 2 ∧
    multiplicity d 6 = 0 ∧ multiplicity d 7 = 0 ∧ agreements c d = 0 := by
  decide +kernel

variable {X : Line} {D E : Finset Line} {L : Line}

/-- An indexing of the five points, with the two sum hypotheses. -/
structure Labels (X : Line) where
  pt : Vertex → Point
  inj : Function.Injective pt
  image : univ.image pt = X
  total : (∑ i, pt i) = 0
  distinct : Function.Injective (fun e => ∑ i ∈ ends e, pt i)

lemma label_exists (hx : X.card = 5) (hz : (∑ x ∈ X, x) = 0)
    (hp : ((X.powersetCard 2).image (fun s => ∑ x ∈ s, x)).card = 10) :
    Nonempty (Labels X) := by
  let v := (equivFinOfCardEq hx).symm
  let f : Vertex → Point := fun i => (v i).val
  have hf : Function.Injective f := Subtype.val_injective.comp v.injective
  have he : univ.image f = X := by
    ext x
    constructor
    · intro h
      obtain ⟨i, _, rfl⟩ := mem_image.mp h
      exact (v i).property
    · intro h
      obtain ⟨i, hi⟩ := v.surjective ⟨x, h⟩
      exact mem_image.mpr ⟨i, mem_univ _, congrArg Subtype.val hi⟩
  refine ⟨⟨f, hf, he, ?_, ?_⟩⟩
  · rw [← he, sum_image hf.injOn] at hz
    exact hz
  have hpair : Set.InjOn (fun s : Line => ∑ x ∈ s, x) (X.powersetCard 2) := by
    apply card_image_iff.mp
    rw [hp, card_powersetCard, hx]
    decide
  have hm (e : Edge) : (ends e).image f ∈ X.powersetCard 2 := by
    rw [mem_powersetCard, card_image_of_injective _ hf, edge_size, ← he]
    exact ⟨image_subset_image (subset_univ _), rfl⟩
  intro a b hab
  apply ends_injective
  apply image_injective hf
  apply hpair (hm a) (hm b)
  simpa only [sum_image hf.injOn] using hab

namespace Labels

variable (x : Labels X)

def value (e : Edge) := ∑ i ∈ ends e, x.pt i

lemma value_ne (e : Edge) : x.value e ≠ 0 := by
  obtain ⟨u, v, huv, h⟩ := card_eq_two.mp (edge_size e)
  rw [value, h, sum_pair huv]
  exact fun he => huv (x.inj (CharTwo.add_eq_zero.mp he))

/-- The omitted point is the sum of the two edge values. -/
lemma omitted (i : Vertex) (k : Fin 3) :
    x.pt i = x.value (partners i k).1 + x.value (partners i k).2 := by
  obtain ⟨_, hd, hi, he⟩ := partition i k
  have ht := x.total
  rw [← he, sum_insert hi, sum_union hd, CharTwo.add_eq_zero] at ht
  exact ht

lemma pt_ne (i : Vertex) : x.pt i ≠ 0 := by
  rw [x.omitted i 0]
  exact fun h => (partition i 0).1 (x.distinct (CharTwo.add_eq_zero.mp h))

def onLine (L : Line) : Finset Edge := univ.filter fun e => x.value e ∈ L

@[simp] lemma mem_onLine (e : Edge) : e ∈ x.onLine L ↔ x.value e ∈ L := by
  simp [onLine]

/-- If an edge value lies on L, shifting L by one endpoint puts both
endpoints on the shifted line. The intersection bound leaves no room
for any further point of X. -/
lemma translate_inter (hd : IsDesign D) (hz : ∀ M ∈ D, (∑ y ∈ M, y) = 0)
    (hs : ∀ M ∈ D, (M ∩ X).card ≤ 2) (hL : L ∈ through D 0)
    {e : Edge} (he : e ∈ x.onLine L) {i : Vertex} (hi : i ∈ ends e) :
    (ends e).image x.pt = translate (x.pt i) L ∩ X := by
  obtain ⟨hl, h0⟩ := mem_filter.mp hL
  have ht : translate (x.pt i) L ∈ parallelClass D L := by
    rw [parallelClass_eq_translates hd hz hl]
    exact mem_image.mpr ⟨x.pt i, mem_univ _, rfl⟩
  apply eq_of_subset_of_card_le
  · have sub : (ends e).image x.pt ⊆ X := calc
      _ ⊆ univ.image x.pt := image_subset_image (subset_univ _)
      _ = X := x.image
    apply subset_inter _ sub
    obtain ⟨u, v, huv, h⟩ := card_eq_two.mp (edge_size e)
    have hv := (x.mem_onLine e).mp he
    rw [value, h, sum_pair huv] at hv
    have self (j : Vertex) : x.pt j ∈ translate (x.pt j) L :=
      mem_image.mpr ⟨0, h0, add_zero _⟩
    rw [h, image_insert, image_singleton, insert_subset_iff, singleton_subset_iff]
    rw [h, mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact ⟨self _, mem_image.mpr ⟨_, hv, CharTwo.add_cancel_left _ _⟩⟩
    · exact ⟨mem_image.mpr ⟨_, hv, by rw [add_comm (x.pt u), CharTwo.add_cancel_left]⟩, self _⟩
  · rw [card_image_of_injective _ x.inj, edge_size]
    exact hs _ (mem_filter.mp ht).1

lemma disjoint_edges (hd : IsDesign D) (hz : ∀ M ∈ D, (∑ y ∈ M, y) = 0)
    (hs : ∀ M ∈ D, (M ∩ X).card ≤ 2) (hL : L ∈ through D 0) :
    (x.onLine L : Set Edge).PairwiseDisjoint ends := by
  intro a ha b hb hne
  apply disjoint_left.mpr
  intro i hi hj
  exact hne (ends_injective (image_injective x.inj
    ((x.translate_inter hd hz hs hL ha hi).trans (x.translate_inter hd hz hs hL hb hj).symm)))

/-- The disjoint endpoints use at most five vertices. Thus each line
carries at most two edges, and the ten incidences force equality. -/
lemma two_edges (hd : IsDesign D) (hz : ∀ M ∈ D, (∑ y ∈ M, y) = 0)
    (hs : ∀ M ∈ D, (M ∩ X).card ≤ 2) :
    ∀ L ∈ through D 0, (x.onLine L).card = 2 := by
  have bound (M : Line) (hm : M ∈ through D 0) : (x.onLine M).card ≤ 2 := by
    have ht := card_le_univ ((x.onLine M).biUnion ends)
    rw [card_biUnion (x.disjoint_edges hd hz hs hm), Fintype.card_fin] at ht
    simp only [edge_size, sum_const, Nat.nsmul_eq_mul] at ht
    omega
  apply (sum_eq_sum_iff_of_le bound).mp
  calc
    _ = ∑ e : Edge, (through (through D 0) (x.value e)).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := through D 0) (t := univ) (fun M e => x.value e ∈ M)
    _ = ∑ _e : Edge, 1 := sum_congr rfl fun e _ => hd.card_pair (x.value_ne e).symm
    _ = _ := by rw [sum_const, sum_const, card_univ, Fintype.card_fin, hd.five_through]; decide

/-- The line determined by the matching at i. -/
def block (i : Vertex) (k : Fin 3) : Line :=
  {x.pt i, 0, x.value (partners i k).1, x.value (partners i k).2}

/-- Zero and the two edge values determine the fourth point by the
line sum. By the sum on X, this point is precisely the omitted label. -/
lemma block_eq (hd : IsDesign D) (hz : ∀ M ∈ D, (∑ y ∈ M, y) = 0)
    (hL : L ∈ through D 0) {i : Vertex} {k : Fin 3}
    (he : x.onLine L = matching i k) : L = x.block i k := by
  obtain ⟨hl, h0⟩ := mem_filter.mp hL
  let a := (partners i k).1
  let b := (partners i k).2
  have ha : x.value a ∈ L := (x.mem_onLine a).mp (by rw [he]; exact mem_insert_self _ _)
  have hb : x.value b ∈ L :=
    (x.mem_onLine b).mp (by rw [he]; exact mem_insert_of_mem (mem_singleton_self _))
  have hab : x.value a ≠ x.value b := fun h => (partition i k).1 (x.distinct h)
  have h0a := (x.value_ne a).symm
  have h0b := (x.value_ne b).symm
  have sub : {0, x.value a, x.value b} ⊆ L := by
    simp [insert_subset_iff, singleton_subset_iff, h0, ha, hb]
  obtain ⟨z, hz'⟩ := card_eq_one.mp (show (L \ {0, x.value a, x.value b}).card = 1 by
    rw [card_sdiff_of_subset sub, hd.size L hl]
    simp [h0a, h0b, hab])
  have h := hz L hl
  rw [← sum_sdiff sub, hz', sum_singleton, CharTwo.add_eq_zero] at h
  have hzi : z = x.pt i := by
    rw [x.omitted i k]
    simpa [h0a, h0b, hab] using h
  rw [← sdiff_union_of_subset sub, hz', hzi, singleton_union]
  rfl

lemma line_matching (hd : IsDesign D) (hz : ∀ M ∈ D, (∑ y ∈ M, y) = 0)
    (hs : ∀ M ∈ D, (M ∩ X).card ≤ 2) (hL : L ∈ through D 0) :
    ∃ i k, L = x.block i k ∧ x.onLine L = matching i k := by
  obtain ⟨a, b, hab, he⟩ := card_eq_two.mp (x.two_edges hd hz hs L hL)
  have hdj := (x.disjoint_edges hd hz hs hL).disjoint_of_ne (i := a) (j := b)
    (by simp [he]) (by simp [he]) hab
  obtain ⟨i, k, hik⟩ := all_matchings a b hdj
  exact ⟨i, k, x.block_eq hd hz hL (he.trans hik.symm), he.trans hik.symm⟩

/-- Indexing the pencil by omitted labels is bijective. The line through
zero and each label is unique, and every line is obtained this way.
The edge multiplicities are therefore the pencil incidence counts. -/
theorem pencil (hd : IsDesign D) (hz : ∀ M ∈ D, (∑ y ∈ M, y) = 0)
    (hs : ∀ M ∈ D, (M ∩ X).card ≤ 2) :
    ∃ c ∈ decompositions, Function.Injective (fun i => x.block i (c i)) ∧
      univ.image (fun i => x.block i (c i)) = through D 0 ∧
      ∀ i, x.onLine (x.block i (c i)) = matching i (c i) := by
  have exists_line (i : Vertex) : ∃ M ∈ through D 0, x.pt i ∈ M := by
    obtain ⟨M, ⟨hm, h0, hi⟩, _⟩ := hd.pair 0 _ (x.pt_ne i).symm
    exact ⟨M, mem_filter.mpr ⟨hm, h0⟩, hi⟩
  choose g hg hp using exists_line
  have index (M : Line) (hm : M ∈ through D 0) (i : Vertex) (k : Fin 3)
      (h : M = x.block i k) : g i = M := by
    obtain ⟨hgi, h0⟩ := mem_filter.mp (hg i)
    obtain ⟨hm', h0'⟩ := mem_filter.mp hm
    exact (hd.pair 0 _ (x.pt_ne i).symm).unique ⟨hgi, h0, hp i⟩
      ⟨hm', h0', by rw [h]; exact mem_insert_self _ _⟩
  have cover : univ.image g = through D 0 := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun i _ => hg i
    apply card_le_card
    intro M hm
    obtain ⟨i, k, h, _⟩ := x.line_matching hd hz hs hm
    exact mem_image.mpr ⟨i, mem_univ _, index M hm i k h⟩
  have inj : Function.Injective g := by
    have he : (univ.image g).card = (univ : Finset Vertex).card := by
      rw [cover, hd.five_through, card_univ, Fintype.card_fin]
    exact fun i j h => card_image_iff.mp he (mem_univ i) (mem_univ j) h
  have each (i : Vertex) : ∃ k, g i = x.block i k ∧ x.onLine (g i) = matching i k := by
    obtain ⟨j, k, h, he⟩ := x.line_matching hd hz hs (hg i)
    have hij := inj (index _ (hg i) j k h)
    subst j
    exact ⟨k, h, he⟩
  choose c hc hon using each
  have hex : Exact c := by
    intro e
    have he := hd.card_pair (x.value_ne e).symm
    rw [← cover, through, filter_image, card_image_of_injective _ inj] at he
    simp_rw [← x.mem_onLine, hon] at he
    exact he
  refine ⟨c, mem_filter.mpr ⟨mem_univ _, hex⟩, ?_⟩
  simp_rw [← hc]
  exact ⟨inj, cover, hon⟩

end Labels

/-- The common pencil members are exactly the blocks at agreeing labels.
Equality of blocks gives equality of the two edge sets, which recovers
both the omitted label and the matching in its row. -/
lemma common_blocks (x : Labels X) {c d : Choices}
    (hc : ∀ i, x.onLine (x.block i (c i)) = matching i (c i))
    (hd : ∀ i, x.onLine (x.block i (d i)) = matching i (d i)) :
    (univ.image fun i => x.block i (c i)) ∩ (univ.image fun i => x.block i (d i)) =
      (univ.filter fun i => c i = d i).image fun i => x.block i (c i) := by
  ext M
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := mem_inter.mp h
    obtain ⟨i, _, hi⟩ := mem_image.mp h₁
    obtain ⟨j, _, hj⟩ := mem_image.mp h₂
    have he : matching i (c i) = matching j (d j) := by
      rw [← hc, ← hd, hi, hj]
    obtain ⟨hij, hc'⟩ := distinct_matchings i j _ _ he
    subst j
    exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hc'⟩, hi⟩
  · intro h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    refine mem_inter.mpr ⟨mem_image_of_mem _ (mem_univ i), ?_⟩
    rw [(mem_filter.mp hi).2]
    exact mem_image_of_mem _ (mem_univ i)

/-- Distinct eligible designs share exactly one line through zero. -/
theorem pencil_dichotomy (hx : X.card = 5) (hx0 : (∑ x ∈ X, x) = 0)
    (hp : ((X.powersetCard 2).image (fun s => ∑ x ∈ s, x)).card = 10)
    (hd : IsDesign D) (hz : ∀ M ∈ D, (∑ y ∈ M, y) = 0)
    (hs : ∀ M ∈ D, (M ∩ X).card ≤ 2)
    (he : IsDesign E) (hw : ∀ M ∈ E, (∑ y ∈ M, y) = 0)
    (ht : ∀ M ∈ E, (M ∩ X).card ≤ 2) :
    D = E ∨ (through D 0 ∩ through E 0).card = 1 := by
  obtain ⟨x⟩ := label_exists hx hx0 hp
  obtain ⟨c, hc, inj, hcD, hc'⟩ := x.pencil hd hz hs
  obtain ⟨d, hd', _, hdE, hd''⟩ := x.pencil he hw ht
  by_cases h : c = d
  · subst d
    exact Or.inl (eq_of_same_pencil hd hz he hw (hcD.symm.trans hdE))
  right
  rw [← hcD, ← hdE, common_blocks x hc' hd'', card_image_of_injective _ inj]
  exact six_decompositions.2 c hc d hd' h

/-- Two zero-sum 2-(16, 4, 1) designs avoiding triples of the same
zero-sum five-set with ten distinct pair sums share a line through zero. -/
theorem common_line (hx : X.card = 5) (hx0 : (∑ x ∈ X, x) = 0)
    (hp : ((X.powersetCard 2).image (fun s => ∑ x ∈ s, x)).card = 10)
    (hd : IsDesign D) (hz : ∀ M ∈ D, (∑ y ∈ M, y) = 0)
    (hs : ∀ M ∈ D, (M ∩ X).card ≤ 2)
    (he : IsDesign E) (hw : ∀ M ∈ E, (∑ y ∈ M, y) = 0)
    (ht : ∀ M ∈ E, (M ∩ X).card ≤ 2) :
    ∃ L, L ∈ D ∧ L ∈ E ∧ (0 : Point) ∈ L := by
  have pos : 0 < (through D 0 ∩ through E 0).card := by
    rcases pencil_dichotomy hx hx0 hp hd hz hs he hw ht with h | h
    · rw [← h, inter_self, hd.five_through]; decide
    rw [h]; decide
  obtain ⟨L, hL⟩ := card_pos.mp pos
  obtain ⟨hD, hE⟩ := mem_inter.mp hL
  exact ⟨L, (mem_filter.mp hD).1, (mem_filter.mp hE).1, (mem_filter.mp hD).2⟩

end AutoMath.Cwc2066CommonLine
