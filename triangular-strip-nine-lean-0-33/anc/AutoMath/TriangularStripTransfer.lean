import AutoMath.TriangularStripChain

/-!
Column-to-column transfer identity for strip chains on the plain patch.

A column pattern is a `List Bool` of length `n` (row `k` is entry `k`); `pats n`
lists all `2^n` of them without duplicates. `colPat n S x` is the pattern that
`S` shows on column `x`. Fix lists `L j σ τ` (duplicate-free) of exactly the
valid strips `S` of index `j` with left column `j*d` showing `σ` and right column
`j*d+d` showing `τ`, and put `A j σ τ = Σ_{S ∈ L j σ τ} stripWeight d n j S`.

Main theorem `chain_transfer`: for every `d`, `n`, `m ≥ 1` and every
duplicate-free list of exactly the valid chains,

  Σ chainWeight d n m = Σ_{(σ₀,…,σ_m) ∈ tuples n (m+1)} ∏_{j<m} A j σ_j σ_{j+1}.

`tuples n k` lists every length-`k` tuple of patterns exactly once
(`mem_tuples`, `tuples_nodup`). The proof groups chains on their end columns:
`chainsEnding m τ` is built from `chainsEnding (m-1) σ` by appending a strip of
`L (m-1) σ τ`; it is duplicate-free and holds exactly the valid chains whose
last column shows `τ`. Sums over duplicate-free lists with the same members are
equal (`sumOver_perm`), so `A` and the left side do not depend on the lists.
`exists_strip_lists` shows such lists exist.

Init-only. Not an entropy bound; no symmetry, no power step, no certificate.
-/

namespace AutoMath.TriangularStripTransfer

open AutoMath.TriangularCompletionFibre
open AutoMath.TriangularStripChain

/-! ### Generic list sums -/

theorem sumOver_perm {α : Type} (f : α → Nat) {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    sumOver f l₁ = sumOver f l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [sumOver, ih]
  | swap x y l => simp only [sumOver]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Sums over two duplicate-free lists with the same members agree. -/
theorem sumOver_eq_of_mem_iff {α : Type} (f : α → Nat) {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (h : ∀ a, a ∈ l₁ ↔ a ∈ l₂) :
    sumOver f l₁ = sumOver f l₂ :=
  sumOver_perm f ((List.perm_ext_iff_of_nodup h₁ h₂).mpr h)

theorem sumOver_append {α : Type} (f : α → Nat) :
    ∀ (l₁ l₂ : List α), sumOver f (l₁ ++ l₂) = sumOver f l₁ + sumOver f l₂
  | [], _ => by simp [sumOver]
  | x :: xs, l₂ => by
      simp only [List.cons_append, sumOver, sumOver_append f xs l₂]; omega

theorem sumOver_flatMap {α β : Type} (f : β → Nat) (g : α → List β) :
    ∀ (l : List α), sumOver f (l.flatMap g) = sumOver (fun a => sumOver f (g a)) l
  | [] => rfl
  | x :: xs => by
      simp only [List.flatMap_cons, sumOver_append, sumOver, sumOver_flatMap f g xs]

theorem sumOver_congr {α : Type} {f g : α → Nat} :
    ∀ (l : List α), (∀ x, x ∈ l → f x = g x) → sumOver f l = sumOver g l
  | [], _ => rfl
  | x :: xs, h => by
      simp only [sumOver]
      rw [h x List.mem_cons_self,
        sumOver_congr xs fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem sumOver_mul_const {α : Type} (c : Nat) (f : α → Nat) (l : List α) :
    sumOver (fun x => f x * c) l = sumOver f l * c := by
  rw [Nat.mul_comm, ← sumOver_const_mul]
  exact sumOver_congr l fun x _ => Nat.mul_comm _ _

theorem sumOver_add' {β : Type} (f g : β → Nat) :
    ∀ (l : List β), sumOver (fun b => f b + g b) l = sumOver f l + sumOver g l
  | [] => rfl
  | x :: l => by
      simp only [sumOver, sumOver_add' f g l]; omega

theorem sumOver_comm {α β : Type} (f : α → β → Nat) (l₁ : List α) :
    ∀ (l₂ : List β), sumOver (fun a => sumOver (f a) l₂) l₁ =
      sumOver (fun b => sumOver (fun a => f a b) l₁) l₂
  | [] => by
      simp only [sumOver]
      induction l₁ with
      | nil => rfl
      | cons x xs ih => simp only [sumOver, ih]
  | y :: ys => by
      simp only [sumOver]
      rw [sumOver_add', sumOver_comm f l₁ ys]

theorem nodup_flatMap_of {α β : Type} (g : α → List β) :
    ∀ (l : List α), l.Nodup → (∀ a, a ∈ l → (g a).Nodup) →
      (∀ a b x, a ∈ l → b ∈ l → x ∈ g a → x ∈ g b → a = b) → (l.flatMap g).Nodup
  | [], _, _, _ => List.nodup_nil
  | a :: l, hl, hg, hdis => by
      have hc := List.nodup_cons.mp hl
      rw [List.flatMap_cons]
      refine List.nodup_append.mpr ⟨hg a List.mem_cons_self,
        nodup_flatMap_of g l hc.2 (fun b hb => hg b (List.mem_cons_of_mem _ hb))
          (fun b b' x hb hb' => hdis b b' x (List.mem_cons_of_mem _ hb)
            (List.mem_cons_of_mem _ hb')), ?_⟩
      intro x hx y hy hxy
      subst hxy
      rcases List.mem_flatMap.mp hy with ⟨b, hb, hxb⟩
      have := hdis a b x List.mem_cons_self (List.mem_cons_of_mem _ hb) hx hxb
      subst this
      exact hc.1 hb

/-! ### Column patterns and tuples -/

abbrev Pat := List Bool

/-- All `2^n` column patterns of height `n`. -/
def pats : Nat → List Pat
  | 0 => [[]]
  | k + 1 => (pats k).flatMap fun p => [false :: p, true :: p]

theorem mem_pats : ∀ (n : Nat) (p : Pat), p ∈ pats n ↔ p.length = n
  | 0, p => by cases p <;> simp [pats]
  | k + 1, p => by
      simp only [pats, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false]
      constructor
      · rintro ⟨q, hq, h | h⟩ <;> subst h <;> simp [(mem_pats k q).mp hq]
      · intro h
        cases p with
        | nil => simp at h
        | cons b q =>
            refine ⟨q, (mem_pats k q).mpr (by simpa using h), ?_⟩
            cases b <;> simp

theorem pats_nodup : ∀ (n : Nat), (pats n).Nodup
  | 0 => by simp [pats]
  | k + 1 => by
      refine nodup_flatMap_of _ _ (pats_nodup k) (fun _ _ => by simp) ?_
      intro a b x _ _ hxa hxb
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hxa hxb
      rcases hxa with rfl | rfl <;> rcases hxb with h | h <;> simp_all

/-- All tuples of `k` patterns of height `n`, each exactly once. -/
def tuples (n : Nat) : Nat → List (List Pat)
  | 0 => [[]]
  | k + 1 => (tuples n k).flatMap fun t => (pats n).map fun σ => t ++ [σ]

theorem mem_tuples (n : Nat) : ∀ (k : Nat) (t : List Pat),
    t ∈ tuples n k ↔ t.length = k ∧ ∀ σ, σ ∈ t → σ.length = n
  | 0, t => by cases t <;> simp [tuples]
  | k + 1, t => by
      simp only [tuples, List.mem_flatMap, List.mem_map]
      constructor
      · rintro ⟨u, hu, σ, hσ, rfl⟩
        have hu := (mem_tuples n k u).mp hu
        refine ⟨by simp [hu.1], fun τ hτ => ?_⟩
        rcases List.mem_append.mp hτ with h | h
        · exact hu.2 τ h
        · simp at h; subst h; exact (mem_pats n _).mp hσ
      · rintro ⟨hlen, hall⟩
        have hne : t ≠ [] := by intro h; subst h; simp at hlen
        refine ⟨t.dropLast, (mem_tuples n k _).mpr ⟨by simp [hlen], fun σ hσ =>
          hall σ (List.dropLast_subset _ hσ)⟩, t.getLast hne,
          (mem_pats n _).mpr (hall _ (List.getLast_mem hne)), List.dropLast_concat_getLast hne⟩

theorem tuples_nodup (n : Nat) : ∀ (k : Nat), (tuples n k).Nodup
  | 0 => by simp [tuples]
  | k + 1 => by
      refine nodup_flatMap_of _ _ (tuples_nodup n k) ?_ ?_
      · intro t _
        exact map_nodup_of_injOn _ _ (pats_nodup n) fun x _ y _ h => by simpa using h
      · intro a b x _ _ hxa hxb
        rcases List.mem_map.mp hxa with ⟨σ, _, rfl⟩
        rcases List.mem_map.mp hxb with ⟨τ, _, h⟩
        have := congrArg List.dropLast h
        simp at this
        exact this.symm

/-- `∏_{j<k} A j (t j) (t (j+1))` for a tuple `t` of length `k+1`. -/
def pathProd (A : Nat → Pat → Pat → Nat) (t : List Pat) : Nat :=
  prodOver (fun j => A j (t.getD j []) (t.getD (j + 1) [])) (List.range (t.length - 1))

theorem prodOver_append {α : Type} (f : α → Nat) :
    ∀ (l₁ l₂ : List α), prodOver f (l₁ ++ l₂) = prodOver f l₁ * prodOver f l₂
  | [], _ => by simp [prodOver]
  | x :: xs, l₂ => by
      simp only [List.cons_append, prodOver, prodOver_append f xs l₂, Nat.mul_assoc]

theorem prodOver_congr {α : Type} {f g : α → Nat} :
    ∀ (l : List α), (∀ x, x ∈ l → f x = g x) → prodOver f l = prodOver g l
  | [], _ => rfl
  | x :: xs, h => by
      simp only [prodOver]
      rw [h x List.mem_cons_self,
        prodOver_congr xs fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem getD_append_left {l l' : List Pat} {j : Nat} (h : j < l.length) :
    (l ++ l').getD j [] = l.getD j [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem pathProd_snoc (A : Nat → Pat → Pat → Nat) (t : List Pat) (σ τ : Pat) :
    pathProd A (t ++ [σ] ++ [τ]) = pathProd A (t ++ [σ]) * A t.length σ τ := by
  unfold pathProd
  have h1 : (t ++ [σ] ++ [τ]).length - 1 = t.length + 1 := by simp
  have h2 : (t ++ [σ]).length - 1 = t.length := by simp
  rw [h1, h2, List.range_succ, prodOver_append]
  congr 1
  · apply prodOver_congr
    intro j hj
    have hj := List.mem_range.mp hj
    rw [getD_append_left (l := t ++ [σ]) (l' := [τ]) (j := j) (by simp; omega),
      getD_append_left (l := t ++ [σ]) (l' := [τ]) (j := j + 1) (by simp; omega)]
  · have e1 : (t ++ [σ] ++ [τ]).getD t.length [] = σ := by
      simp [List.getD_eq_getElem?_getD]
    have e2 : (t ++ [σ] ++ [τ]).getD (t.length + 1) [] = τ := by
      simp [List.getD_eq_getElem?_getD]
    simp only [prodOver, e1, e2, Nat.mul_one]

/-- Path sums ending at `τ`: `Vend A n k τ = Σ_{σ₀..σ_{k-1}} ∏ A j σ_j σ_{j+1}` with `σ_k = τ`. -/
def Vend (A : Nat → Pat → Pat → Nat) (n : Nat) : Nat → Pat → Nat
  | 0, _ => 1
  | k + 1, τ => sumOver (fun σ => Vend A n k σ * A k σ τ) (pats n)

theorem tuples_snoc_sum (A : Nat → Pat → Pat → Nat) (n : Nat) :
    ∀ (k : Nat) (τ : Pat),
      sumOver (fun t => pathProd A (t ++ [τ])) (tuples n k) = Vend A n k τ
  | 0, τ => by simp [tuples, sumOver, pathProd, prodOver, Vend]
  | k + 1, τ => by
      rw [tuples, sumOver_flatMap]
      have hin : ∀ t, t ∈ tuples n k →
          sumOver (fun t => pathProd A (t ++ [τ])) ((pats n).map fun σ => t ++ [σ]) =
            sumOver (fun σ => pathProd A (t ++ [σ]) * A k σ τ) (pats n) := by
        intro t ht
        rw [sumOver_map]
        apply sumOver_congr
        intro σ _
        rw [pathProd_snoc, ((mem_tuples n k t).mp ht).1]
      rw [sumOver_congr _ hin, sumOver_comm, Vend]
      apply sumOver_congr
      intro σ _
      rw [sumOver_mul_const, tuples_snoc_sum A n k σ]

theorem tuples_sum (A : Nat → Pat → Pat → Nat) (n m : Nat) :
    sumOver (pathProd A) (tuples n (m + 1)) = sumOver (Vend A n m) (pats n) := by
  rw [tuples, sumOver_flatMap]
  have hin : ∀ t, t ∈ tuples n m →
      sumOver (pathProd A) ((pats n).map fun σ => t ++ [σ]) =
        sumOver (fun σ => pathProd A (t ++ [σ])) (pats n) := fun t _ => sumOver_map _ _ _
  rw [sumOver_congr _ hin, sumOver_comm]
  exact sumOver_congr _ fun τ _ => tuples_snoc_sum A n m τ

/-! ### Column patterns of strips -/

/-- The pattern that `S` shows on column `x`, rows `0..n-1`. -/
def colPat (n : Nat) (S : Cell → Bool) (x : Nat) : Pat := (List.range n).map fun k => S (x, k)

theorem colPat_mem_pats (n : Nat) (S : Cell → Bool) (x : Nat) : colPat n S x ∈ pats n :=
  (mem_pats n _).mpr (by simp [colPat])

theorem colPat_agree {d n j j' : Nat} {S S' : Cell → Bool} (hS : StripValid d n j S)
    (hS' : StripValid d n j' S') {x : Nat} (h : colPat n S x = colPat n S' x) :
    ∀ p : Cell, p.1 = x → S p = S' p := by
  intro p hp
  rcases p with ⟨px, k⟩
  simp only at hp
  subst hp
  by_cases hk : k < n
  · have := List.map_inj_left.mp h k (List.mem_range.mpr hk)
    exact this
  · have h1 : S (px, k) = false := by
      cases e : S (px, k)
      · rfl
      · exact absurd (hS.supp _ e).2.2 hk
    have h2 : S' (px, k) = false := by
      cases e : S' (px, k)
      · rfl
      · exact absurd (hS'.supp _ e).2.2 hk
    rw [h1, h2]

/-! ### Chains grouped by their last column -/

abbrev Chain := Nat → Cell → Bool

def emptyChain : Chain := fun _ _ => false

/-- Put strip `S` at index `m`. -/
def ext (c : Chain) (m : Nat) (S : Cell → Bool) : Chain := fun j => if j = m then S else c j

/-- The last column of a chain of `k` strips shows `σ` (vacuous for `k = 0`). -/
def endOK (d n : Nat) : Nat → Chain → Pat → Prop
  | 0, _, _ => True
  | k + 1, c, σ => colPat n (c k) (k * d + d) = σ

section Transfer

variable {d n : Nat} (L : Nat → Pat → Pat → List (Cell → Bool))

/-- Chains of `m` strips whose last column shows `τ`, built strip by strip. -/
def chainsEnding : Nat → Pat → List Chain
  | 0, _ => [emptyChain]
  | m + 1, τ => (pats n).flatMap fun σ =>
      (chainsEnding m σ).flatMap fun c => (L m σ τ).map (ext c m)

variable {L}

theorem chainValid_zero_iff (c : Chain) : ChainValid d n 0 c ↔ c = emptyChain := by
  constructor
  · intro h; funext j p; exact h.vanish j (Nat.zero_le _) p
  · rintro rfl
    exact ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (by omega),
      fun _ _ _ => rfl⟩

theorem mem_chainsEnding
    (hL : ∀ j σ τ S, S ∈ L j σ τ ↔
      StripValid d n j S ∧ colPat n S (j * d) = σ ∧ colPat n S (j * d + d) = τ) :
    ∀ (m : Nat) (τ : Pat) (c : Chain),
      c ∈ chainsEnding (n := n) L m τ ↔ ChainValid d n m c ∧ endOK d n m c τ
  | 0, τ, c => by
      simp only [chainsEnding, List.mem_cons, List.mem_nil_iff, or_false, endOK, and_true]
      exact (chainValid_zero_iff c).symm
  | m + 1, τ, a => by
      simp only [chainsEnding, List.mem_flatMap, List.mem_map]
      constructor
      · rintro ⟨σ, _, c, hc, S, hS, rfl⟩
        have hc := (mem_chainsEnding hL m σ c).mp hc
        have hS := (hL m σ τ S).mp hS
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · intro j hj
          by_cases hjm : j = m
          · subst hjm; simp only [ext]; exact hS.1
          · simp only [ext, ifNeg hjm]; exact hc.1.strip j (by omega)
        · intro j hj p hp
          have hjm : j ≠ m := by omega
          simp only [ext, ifNeg hjm]
          by_cases hj1 : j + 1 = m
          · simp only [ifPos hj1]
            subst hj1
            have hend : colPat n (c j) (j * d + d) = σ := hc.2
            have hcol : (j + 1) * d = j * d + d := Nat.succ_mul j d
            rw [hcol] at hS
            exact colPat_agree (hc.1.strip j (by omega)) hS.1 (hend.trans hS.2.1.symm) p hp
          · simp only [ifNeg hj1]; exact hc.1.agree j (by omega) p hp
        · intro j hj p
          simp only [ext, ifNeg (show j ≠ m by omega)]
          exact hc.1.vanish j (by omega) p
        · show colPat n (ext c m S m) (m * d + d) = τ
          simp only [ext]; exact hS.2.2
      · rintro ⟨hv, hend⟩
        let c : Chain := fun j => if j < m then a j else fun _ => false
        refine ⟨colPat n (a m) (m * d), colPat_mem_pats _ _ _, c, ?_, a m, ?_, ?_⟩
        · refine (mem_chainsEnding hL m _ c).mpr ⟨⟨?_, ?_, ?_⟩, ?_⟩
          · intro j hj
            simp only [c, ifPos hj]; exact hv.strip j (by omega)
          · intro j hj p hp
            simp only [c, ifPos hj, ifPos (show j < m by omega)]
            exact hv.agree j (by omega) p hp
          · intro j hj p
            simp only [c, ifNeg (show ¬ j < m by omega)]
          · cases m with
            | zero => trivial
            | succ k =>
                show colPat n (c k) (k * d + d) = colPat n (a (k + 1)) ((k + 1) * d)
                simp only [c, ifPos (show k < k + 1 by omega)]
                rw [Nat.succ_mul]
                unfold colPat
                apply List.map_congr_left
                intro r _
                exact hv.agree k (by omega) (k * d + d, r) rfl
        · exact (hL m _ τ (a m)).mpr ⟨hv.strip m (by omega), rfl, hend⟩
        · funext j
          simp only [ext]
          by_cases hjm : j = m
          · subst hjm; simp
          · simp only [ifNeg hjm, c]
            by_cases hj : j < m
            · simp only [ifPos hj]
            · simp only [ifNeg hj]
              funext p
              exact (hv.vanish j (by omega) p).symm

theorem chainsEnding_nodup
    (hL : ∀ j σ τ S, S ∈ L j σ τ ↔
      StripValid d n j S ∧ colPat n S (j * d) = σ ∧ colPat n S (j * d + d) = τ)
    (hLnd : ∀ j σ τ, (L j σ τ).Nodup) :
    ∀ (m : Nat) (τ : Pat), (chainsEnding (n := n) L m τ).Nodup
  | 0, _ => by simp [chainsEnding]
  | m + 1, τ => by
      simp only [chainsEnding]
      refine nodup_flatMap_of _ _ (pats_nodup n) ?_ ?_
      · intro σ _
        refine nodup_flatMap_of _ _ (chainsEnding_nodup hL hLnd m σ) ?_ ?_
        · intro c _
          refine map_nodup_of_injOn _ _ (hLnd m σ τ) fun S _ S' _ h => ?_
          have := congrFun h m
          simpa [ext] using this
        · intro c c' x hc hc' hx hx'
          rcases List.mem_map.mp hx with ⟨S, _, rfl⟩
          rcases List.mem_map.mp hx' with ⟨S', _, h⟩
          have hv := ((mem_chainsEnding hL m σ c).mp hc).1
          have hv' := ((mem_chainsEnding hL m σ c').mp hc').1
          funext j p
          by_cases hj : j < m
          · have := congrFun (congrFun h j) p
            simp only [ext, ifNeg (show j ≠ m by omega)] at this
            exact this.symm
          · rw [hv.vanish j (by omega) p, hv'.vanish j (by omega) p]
      · intro σ σ' x _ _ hx hx'
        have key : ∀ s, x ∈ (chainsEnding (n := n) L m s).flatMap
            (fun c => (L m s τ).map (ext c m)) → colPat n (x m) (m * d) = s := by
          intro s hs
          rcases List.mem_flatMap.mp hs with ⟨c, _, hcS⟩
          rcases List.mem_map.mp hcS with ⟨S, hSL, hx⟩
          subst hx
          simp only [ext]
          exact ((hL m s τ S).mp hSL).2.1
        exact (key σ hx).symm.trans (key σ' hx')

theorem chainWeightUpTo_congr {c c' : Chain} :
    ∀ k, (∀ j, j < k → c j = c' j) → chainWeightUpTo d n c k = chainWeightUpTo d n c' k
  | 0, _ => rfl
  | k + 1, h => by
      simp only [chainWeightUpTo]
      rw [chainWeightUpTo_congr k fun j hj => h j (by omega), h k (by omega)]

theorem chainWeight_ext (c : Chain) (m : Nat) (S : Cell → Bool) :
    chainWeight d n (m + 1) (ext c m S) = chainWeight d n m c * stripWeight d n m S := by
  simp only [chainWeight, chainWeightUpTo]
  rw [chainWeightUpTo_congr (c := ext c m S) (c' := c) m
    fun j hj => by simp [ext, show j ≠ m by omega]]
  simp [ext]

/-- The transfer entry: weighted count of strips `j` with end columns `σ`, `τ`. -/
def Aof (L : Nat → Pat → Pat → List (Cell → Bool)) (d n : Nat) (j : Nat) (σ τ : Pat) : Nat :=
  sumOver (stripWeight d n j) (L j σ τ)

theorem chainsEnding_sum : ∀ (m : Nat) (τ : Pat),
    sumOver (chainWeight d n m) (chainsEnding (n := n) L m τ) = Vend (Aof L d n) n m τ
  | 0, _ => by simp [chainsEnding, sumOver, chainWeight, chainWeightUpTo, Vend]
  | m + 1, τ => by
      simp only [chainsEnding, Vend, sumOver_flatMap]
      apply sumOver_congr
      intro σ _
      rw [← chainsEnding_sum m σ, ← sumOver_mul_const]
      apply sumOver_congr
      intro c _
      rw [sumOver_map, Aof, ← sumOver_const_mul]
      exact sumOver_congr _ fun S _ => chainWeight_ext c m S

end Transfer

section Main

variable {d n : Nat} (L : Nat → Pat → Pat → List (Cell → Bool))

/-- All chains of `m ≥ 1` strips, grouped by the pattern of the last column. -/
def allChains (m : Nat) : List Chain := (pats n).flatMap (chainsEnding (n := n) L m)

variable {L}

theorem mem_allChains
    (hL : ∀ j σ τ S, S ∈ L j σ τ ↔
      StripValid d n j S ∧ colPat n S (j * d) = σ ∧ colPat n S (j * d + d) = τ)
    (k : Nat) (c : Chain) : c ∈ allChains (n := n) L (k + 1) ↔ ChainValid d n (k + 1) c := by
  simp only [allChains, List.mem_flatMap]
  constructor
  · rintro ⟨τ, _, hc⟩
    exact ((mem_chainsEnding hL (k + 1) τ c).mp hc).1
  · intro hc
    exact ⟨colPat n (c k) (k * d + d), colPat_mem_pats _ _ _,
      (mem_chainsEnding hL (k + 1) _ c).mpr ⟨hc, rfl⟩⟩

theorem allChains_nodup
    (hL : ∀ j σ τ S, S ∈ L j σ τ ↔
      StripValid d n j S ∧ colPat n S (j * d) = σ ∧ colPat n S (j * d + d) = τ)
    (hLnd : ∀ j σ τ, (L j σ τ).Nodup) (k : Nat) : (allChains (n := n) L (k + 1)).Nodup := by
  refine nodup_flatMap_of _ _ (pats_nodup n) (fun τ _ => chainsEnding_nodup hL hLnd _ τ) ?_
  intro τ τ' c _ _ hc hc'
  have h1 : colPat n (c k) (k * d + d) = τ := ((mem_chainsEnding hL (k + 1) τ c).mp hc).2
  have h2 : colPat n (c k) (k * d + d) = τ' := ((mem_chainsEnding hL (k + 1) τ' c).mp hc').2
  exact h1.symm.trans h2

/-- **Column transfer identity.** For every `d`, `n` and `m ≥ 1`: if `L j σ τ` is a
duplicate-free list of exactly the valid strips `j` whose left column `j*d` shows `σ`
and right column `j*d+d` shows `τ`, and `chains` is a duplicate-free list of exactly
the valid chains of `m` strips, then

  Σ_{c ∈ chains} chainWeight d n m c = Σ_{(σ₀,…,σ_m)} ∏_{j<m} A j σ_j σ_{j+1},

where `A j σ τ = Σ_{S ∈ L j σ τ} stripWeight d n j S` and the right sum runs over
`tuples n (m+1)`, every `(m+1)`-tuple of height-`n` patterns once. -/
theorem chain_transfer {d n m : Nat} (hm : 1 ≤ m)
    (L : Nat → Pat → Pat → List (Cell → Bool))
    (hLnd : ∀ j σ τ, (L j σ τ).Nodup)
    (hL : ∀ j σ τ S, S ∈ L j σ τ ↔
      StripValid d n j S ∧ colPat n S (j * d) = σ ∧ colPat n S (j * d + d) = τ)
    (chains : List Chain) (hnd : chains.Nodup)
    (hmem : ∀ c, c ∈ chains ↔ ChainValid d n m c) :
    sumOver (chainWeight d n m) chains =
      sumOver (pathProd (Aof L d n)) (tuples n (m + 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [sumOver_eq_of_mem_iff _ hnd (allChains_nodup hL hLnd k)
      (fun c => (hmem c).trans (mem_allChains hL k c).symm),
    tuples_sum, allChains, sumOver_flatMap]
  exact sumOver_congr _ fun τ _ => chainsEnding_sum (k + 1) τ

/-- `A` does not depend on the choice of the lists. -/
theorem Aof_eq {d n : Nat} {L L' : Nat → Pat → Pat → List (Cell → Bool)}
    (hLnd : ∀ j σ τ, (L j σ τ).Nodup) (hL'nd : ∀ j σ τ, (L' j σ τ).Nodup)
    (h : ∀ j σ τ S, S ∈ L j σ τ ↔ S ∈ L' j σ τ) (j : Nat) (σ τ : Pat) :
    Aof L d n j σ τ = Aof L' d n j σ τ :=
  sumOver_eq_of_mem_iff _ (hLnd j σ τ) (hL'nd j σ τ) (h j σ τ)

/-! ### The lists exist -/

/-- All Boolean functions supported in `cs`. -/
def subsets : List Cell → List (Cell → Bool)
  | [] => [fun _ => false]
  | p :: cs => (subsets cs).flatMap fun f => [f, fun q => if q = p then true else f q]

theorem mem_subsets : ∀ (cs : List Cell), cs.Nodup → ∀ f : Cell → Bool,
    f ∈ subsets cs ↔ ∀ q, f q = true → q ∈ cs
  | [], _, f => by
      simp only [subsets, List.mem_cons, List.mem_nil_iff, or_false]
      constructor
      · rintro rfl q h; cases h
      · intro h; funext q
        cases e : f q
        · rfl
        · exact absurd (h q e) (by simp)
  | p :: cs, hcs, f => by
      have hc := List.nodup_cons.mp hcs
      simp only [subsets, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false]
      constructor
      · rintro ⟨g, hg, hfg | hfg⟩ q hq <;> rw [hfg] at hq
        · exact Or.inr ((mem_subsets cs hc.2 g).mp hg q hq)
        · by_cases hqp : q = p
          · exact Or.inl hqp
          · simp only [ifNeg hqp] at hq
            exact Or.inr ((mem_subsets cs hc.2 g).mp hg q hq)
      · intro h
        let g : Cell → Bool := fun q => if q = p then false else f q
        refine ⟨g, (mem_subsets cs hc.2 g).mpr ?_, ?_⟩
        · intro q hq
          by_cases hqp : q = p
          · simp [g, hqp] at hq
          · simp only [g, ifNeg hqp] at hq
            rcases h q hq with h' | h'
            · exact absurd h' hqp
            · exact h'
        · cases e : f p
          · left; funext q
            by_cases hqp : q = p
            · subst hqp; simp [g, e]
            · simp [g, hqp]
          · right; funext q
            by_cases hqp : q = p
            · subst hqp; simp [e]
            · simp [g, hqp]

theorem subsets_nodup : ∀ (cs : List Cell), cs.Nodup → (subsets cs).Nodup
  | [], _ => by simp [subsets]
  | p :: cs, hcs => by
      have hc := List.nodup_cons.mp hcs
      have hfp : ∀ f, f ∈ subsets cs → f p = false := by
        intro f hf
        cases e : f p
        · rfl
        · exact absurd ((mem_subsets cs hc.2 f).mp hf p e) hc.1
      refine nodup_flatMap_of _ _ (subsets_nodup cs hc.2) ?_ ?_
      · intro f hf
        refine List.nodup_cons.mpr ⟨?_, by simp⟩
        intro h
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
        have := congrFun h p
        simp [hfp f hf] at this
      · intro f g x hf hg hx hx'
        have key : ∀ h, h ∈ subsets cs → x ∈ [h, fun q => if q = p then true else h q] →
            h = fun q => if q = p then false else x q := by
          intro h hh hx
          funext q
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
          by_cases hqp : q = p
          · subst hqp; simp [hfp h hh]
          · rcases hx with rfl | rfl <;> simp [hqp]
        exact (key f hf hx).trans (key g hg hx').symm

/-- Cells with column `< X` and row `< n`. -/
def boxCells (X n : Nat) : List Cell := (List.range X).flatMap fun x => colCells n x

theorem mem_boxCells {X n : Nat} {p : Cell} : p ∈ boxCells X n ↔ p.1 < X ∧ p.2 < n := by
  simp only [boxCells, List.mem_flatMap, List.mem_range, mem_colCells]
  constructor
  · rintro ⟨x, hx, rfl, h⟩; exact ⟨hx, h⟩
  · rintro ⟨h1, h2⟩; exact ⟨p.1, h1, rfl, h2⟩

theorem boxCells_nodup (X n : Nat) : (boxCells X n).Nodup :=
  nodup_flatMap_of _ _ List.nodup_range (fun x _ => nodup_colCells n x)
    fun _ _ _ _ _ h1 h2 => (mem_colCells.mp h1).1.symm.trans (mem_colCells.mp h2).1

/-- A concrete choice of the strip lists `L j σ τ`. -/
noncomputable def stripLists (d n : Nat) (j : Nat) (σ τ : Pat) : List (Cell → Bool) :=
  (subsets (boxCells (j * d + d + 1) n)).filter fun S =>
    @decide (StripValid d n j S ∧ colPat n S (j * d) = σ ∧ colPat n S (j * d + d) = τ)
      (Classical.propDecidable _)

theorem stripLists_nodup (d n j : Nat) (σ τ : Pat) : (stripLists d n j σ τ).Nodup :=
  (subsets_nodup _ (boxCells_nodup _ _)).filter _

theorem mem_stripLists (d n j : Nat) (σ τ : Pat) (S : Cell → Bool) :
    S ∈ stripLists d n j σ τ ↔
      StripValid d n j S ∧ colPat n S (j * d) = σ ∧ colPat n S (j * d + d) = τ := by
  unfold stripLists
  rw [List.mem_filter, mem_subsets _ (boxCells_nodup _ _)]
  simp only [decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun q hq => mem_boxCells.mpr ?_, h⟩
    have := h.1.supp q hq
    omega

/-- Unconditional form: with the concrete lists `stripLists`, the chain list
`allChains` holds every valid chain once and its weight equals the tuple sum. -/
theorem chain_transfer_concrete {d n m : Nat} (hm : 1 ≤ m) :
    (allChains (n := n) (stripLists d n) m).Nodup ∧
    (∀ c, c ∈ allChains (n := n) (stripLists d n) m ↔ ChainValid d n m c) ∧
    sumOver (chainWeight d n m) (allChains (n := n) (stripLists d n) m) =
      sumOver (pathProd (Aof (stripLists d n) d n)) (tuples n (m + 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hnd := allChains_nodup (mem_stripLists d n) (stripLists_nodup d n) k
  have hmem := mem_allChains (mem_stripLists d n) k
  exact ⟨hnd, hmem, chain_transfer hm _ (stripLists_nodup d n) (mem_stripLists d n) _ hnd hmem⟩

end Main

end AutoMath.TriangularStripTransfer
