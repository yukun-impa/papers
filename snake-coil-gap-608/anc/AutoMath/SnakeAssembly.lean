import AutoMath.SnakeSecondCover

/-!
Edge count, windows that are not intact, and the conditional assembly for the proposed
theorem project snake-coil-gap-608 (task e180ffb162ab).  This is a CONDITIONAL result: it
does not prove the 608 bound.  The final theorem `assembly` assumes two named hypotheses,
`FirstCover` (the weighted first cover, cost at most 420t) and `IntactCount` (at most 28t
intact windows), and derives `n z + 1216 (n-1) z ≤ 608 n 2^n + 10 n` for every snake and
every coil `l` (as a list) in the n-cube, n ≥ 2.

Setting (arXiv:2612.22880v1 §2, eqs. (3)–(5); research/notes/1d10a07de47a.md §3):
* Step 1 `edge_identity`, `edge_count`: `Σ_i t_i + 2nz = n 2^n + σ`, `σ ≤ 2z`, so some
  direction has `n t + 2 n z ≤ n 2^n + 2 z` (any S with S-degrees ≤ 2, any n ≥ 1).
* Step 2 `Tset`, `Zset`, `TY`, `Zdef`, `degZ`.
* Step 3 `Snake`, `Coil`, `nxt`, `coil_window`, `snake_window`, `starts`: z ≤ M + 9.
  `Window`, `Intact` and `iter` are verbatim copies of those of `AutoMath.SnakeWindow`
  (task 7c62d82bba4f), which is not on main yet.
* Step 4 `X0`, `elig_X0`, `bad_of_not_intact`, `window_split`: at most
  `10 |D ∩ S| + 8 |R|` windows are not intact, with R from `SnakeSecondCover.cover_interface`.
* Step 5 `FirstCover`, `IntactCount`, `windows_le_608`, `assembly`.
* Controls: `control_tight`, `control_no_degS`, `control_snake`, `control_coil`.

Only `Init` and the modules on main are used.
-/

namespace SnakeAssembly
open SnakeReturnArm SnakeSecondCover

noncomputable section
open Classical

/-! ### Indicators and list counting -/

/-- The indicator of a proposition. -/
def ind (P : Prop) : Nat := if P then 1 else 0

theorem ind_pos {P : Prop} (h : P) : ind P = 1 := if_pos h
theorem ind_neg {P : Prop} (h : ¬ P) : ind P = 0 := if_neg h
theorem ind_le (P : Prop) : ind P ≤ 1 := by
  unfold ind; split <;> omega
theorem ind_congr {P Q : Prop} (h : P ↔ Q) : ind P = ind Q := by
  by_cases hp : P
  · rw [ind_pos hp, ind_pos (h.1 hp)]
  · rw [ind_neg hp, ind_neg (fun hq => hp (h.2 hq))]

section lists
variable {α β : Type}

theorem len_eq_lsum (l : List α) : l.length = lsum l (fun _ => 1) := by
  rw [lsum_const]; simp

theorem lsum_ind_filter (l : List α) (P : α → Prop) :
    lsum l (fun x => ind (P x)) = (l.filter (fun x => decide (P x))).length := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    by_cases h : P y
    · rw [lsum_cons, ih, ind_pos h, List.filter_cons_of_pos (by simpa using h)]
      simp; omega
    · rw [lsum_cons, ih, ind_neg h, List.filter_cons_of_neg (by simpa using h)]
      simp

/-- At most one element of a duplicate-free list satisfies a predicate with at most one
solution. -/
theorem lsum_ind_le_one {l : List α} (hl : l.Nodup) {Q : α → Prop}
    (h : ∀ a b, Q a → Q b → a = b) : lsum l (fun x => ind (Q x)) ≤ 1 := by
  induction l with
  | nil => simp
  | cons y l ih =>
    rw [lsum_cons]
    have hy := (List.nodup_cons.1 hl).1
    by_cases hq : Q y
    · have : lsum l (fun x => ind (Q x)) = 0 := lsum_eq_zero fun x hx =>
        ind_neg fun hx' => hy (h x y hx' hq ▸ hx)
      rw [ind_pos hq]; omega
    · rw [ind_neg hq]; have := ih (List.nodup_cons.1 hl).2; omega

/-- At most two elements satisfy a predicate whose solutions pairwise coincide among any three. -/
theorem lsum_ind_le_two {l : List α} (hl : l.Nodup) {Q : α → Prop}
    (h : ∀ a b c, Q a → Q b → Q c → a = b ∨ a = c ∨ b = c) :
    lsum l (fun x => ind (Q x)) ≤ 2 := by
  induction l with
  | nil => simp
  | cons y l ih =>
    rw [lsum_cons]
    have hy := (List.nodup_cons.1 hl).1
    by_cases hq : Q y
    · have e : lsum l (fun x => ind (Q x)) = lsum l (fun x => ind (Q x ∧ x ≠ y)) :=
        lsum_congr fun x hx => ind_congr ⟨fun h1 => ⟨h1, fun e => hy (e ▸ hx)⟩, And.left⟩
      have := lsum_ind_le_one (List.nodup_cons.1 hl).2 (Q := fun x => Q x ∧ x ≠ y)
        (fun a b ha hb => by
          rcases h a b y ha.1 hb.1 hq with e | e | e
          · exact e
          · exact absurd e ha.2
          · exact absurd e hb.2)
      rw [ind_pos hq]; omega
    · rw [ind_neg hq]; have := ih (List.nodup_cons.1 hl).2; omega

/-- A duplicate-free list meets any list `l2` in at most `|l2|` places (no condition on `l2`). -/
theorem lsum_ind_mem_le {l1 : List α} (h1 : l1.Nodup) (l2 : List α) :
    lsum l1 (fun x => ind (x ∈ l2)) ≤ l2.length := by
  induction l2 with
  | nil => rw [lsum_eq_zero fun x _ => ind_neg (by simp)]; simp
  | cons w l2 ih =>
    have k1 : lsum l1 (fun x => ind (x ∈ w :: l2)) ≤
        lsum l1 (fun x => ind (x = w) + ind (x ∈ l2)) := lsum_le fun x _ => by
      by_cases e : x = w
      · rw [ind_pos (by simp [e]), ind_pos e]; omega
      · by_cases hm : x ∈ l2
        · rw [ind_pos (by simp [hm]), ind_pos hm]; omega
        · rw [ind_neg (by simp [e, hm])]; omega
    rw [lsum_add] at k1
    have k2 := lsum_ind_le_one h1 (Q := fun x => x = w) (fun a b ha hb => ha.trans hb.symm)
    simp only [List.length_cons]
    omega

/-- Injective images: a duplicate-free list `U` has at most `|R|` entries `u` with `g u ∈ R`. -/
theorem inj_count {U : List α} (hU : U.Nodup) {g : α → β} (hg : ∀ a b, g a = g b → a = b)
    (R : List β) : lsum U (fun u => ind (g u ∈ R)) ≤ R.length := by
  rw [← lsum_map U g (fun x => ind (x ∈ R))]
  exact lsum_ind_mem_le (nodup_map_inj hg hU) R

/-- Two duplicate-free lists with one inside the other. -/
theorem len_le_of_sub {l1 l2 : List α} (h1 : l1.Nodup) (h : ∀ x ∈ l1, x ∈ l2) :
    l1.length ≤ l2.length := by
  have := lsum_ind_mem_le h1 l2
  rw [lsum_congr (g := fun _ => 1) (fun x hx => ind_pos (h x hx)), ← len_eq_lsum] at this
  exact this

theorem len_eq_of_mem {l1 l2 : List α} (h1 : l1.Nodup) (h2 : l2.Nodup)
    (h : ∀ x, x ∈ l1 ↔ x ∈ l2) : l1.length = l2.length :=
  Nat.le_antisymm (len_le_of_sub h1 fun x hx => (h x).1 hx)
    (len_le_of_sub h2 fun x hx => (h x).2 hx)

end lists

/-- The number of entries of a list satisfying a predicate (the `overlap` of
`AutoMath.SnakeFirstCover`, for a predicate). -/
def cfilter {α : Type} (D : List α) (P : α → Prop) : List α := D.filter (fun v => decide (P v))

/-- The number of entries of a list satisfying a predicate. -/
def ccount {α : Type} (D : List α) (P : α → Prop) : Nat := (cfilter D P).length

/-! ### The vertices of the cube -/

variable {n : Nat}

/-- Prepend a coordinate. -/
def vcons (b : Bool) (v : Vtx n) : Vtx (n + 1) :=
  fun i => if h : i.val = 0 then b else v ⟨i.val - 1, by have := i.isLt; omega⟩

/-- A duplicate-free list of all `2^n` vertices. -/
def allV : (n : Nat) → List (Vtx n)
  | 0 => [fun i => i.elim0]
  | n + 1 => (allV n).map (vcons false) ++ (allV n).map (vcons true)

theorem vcons_inj {b b' : Bool} {v w : Vtx n} (h : vcons b v = vcons b' w) : b = b' ∧ v = w := by
  constructor
  · have := congrFun h ⟨0, by omega⟩
    simpa [vcons] using this
  · funext i
    have := congrFun h ⟨i.val + 1, by omega⟩
    simpa [vcons] using this

theorem vcons_surj (v : Vtx (n + 1)) :
    v = vcons (v ⟨0, by omega⟩) (fun i => v ⟨i.val + 1, by omega⟩) := by
  funext i
  unfold vcons
  by_cases h : i.val = 0
  · rw [dif_pos h]; congr 1; exact Fin.ext h
  · rw [dif_neg h]; congr 1; apply Fin.ext; show i.val = i.val - 1 + 1; omega

theorem mem_allV : ∀ {n : Nat} (v : Vtx n), v ∈ allV n
  | 0, v => by
    have : v = fun i => i.elim0 := funext fun i => i.elim0
    simp [allV, this]
  | n + 1, v => by
    obtain ⟨b, w, rfl⟩ : ∃ b w, v = vcons b w := ⟨_, _, vcons_surj v⟩
    cases b
    · exact List.mem_append.2 (Or.inl (List.mem_map.2 ⟨w, mem_allV w, rfl⟩))
    · exact List.mem_append.2 (Or.inr (List.mem_map.2 ⟨w, mem_allV w, rfl⟩))

theorem nodup_allV : ∀ n : Nat, (allV n).Nodup
  | 0 => by simp [allV]
  | n + 1 => by
    refine List.nodup_append.2 ⟨nodup_map_inj (fun a b e => (vcons_inj e).2) (nodup_allV n),
      nodup_map_inj (fun a b e => (vcons_inj e).2) (nodup_allV n), ?_⟩
    intro a ha b hb e
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hb
    exact absurd (vcons_inj e).1 (by decide)

theorem length_allV : ∀ n : Nat, (allV n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by simp [allV, length_allV n, Nat.pow_succ]; omega

/-- The number of vertices satisfying `P`. -/
def cnt (P : Vtx n → Prop) : Nat := lsum (allV n) (fun v => ind (P v))

theorem cnt_congr {P Q : Vtx n → Prop} (h : ∀ v, P v ↔ Q v) : cnt P = cnt Q :=
  lsum_congr fun v _ => ind_congr (h v)

/-- A duplicate-free list of exactly the `P`-vertices has length `cnt P`. -/
theorem card {P : Vtx n → Prop} {l : List (Vtx n)} (hl : l.Nodup) (h : ∀ v, P v ↔ v ∈ l) :
    l.length = cnt P := by
  have e : lsum (allV n) (fun v => ind (P v)) = lsum (allV n) (fun v => ind (v ∈ l)) :=
    lsum_congr fun v _ => ind_congr (h v)
  unfold cnt; rw [e, lsum_ind_filter]
  apply len_eq_of_mem hl (List.Nodup.sublist List.filter_sublist (nodup_allV n))
  intro v; simp [mem_allV]

theorem exists_list (P : Vtx n → Prop) : ∃ l : List (Vtx n), l.Nodup ∧ ∀ v, P v ↔ v ∈ l :=
  ⟨(allV n).filter (fun v => decide (P v)), List.Nodup.sublist List.filter_sublist (nodup_allV n),
    fun v => by simp [mem_allV]⟩

/-- Counting is invariant under the translation `v ↦ flip v i`. -/
theorem cnt_flip (P : Vtx n → Prop) (i : Fin n) : cnt (fun v => P (flip v i)) = cnt P := by
  obtain ⟨l, hl, hm⟩ := exists_list P
  have hl' : (l.map (fun v => flip v i)).Nodup := nodup_map_inj (fun a b e => flip_inj e) hl
  rw [← card hl hm, ← card hl' (fun w => ?_), List.length_map]
  constructor
  · intro h; exact List.mem_map.2 ⟨flip w i, (hm _).1 h, SnakeSecondCover.flip_flip w i⟩
  · intro h
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 h
    rw [SnakeSecondCover.flip_flip]; exact (hm v).2 hv


/-! ### Step 1: the edge count -/

/-- `t_i`: vertices `v` with `v` and `flip v i` both outside S. -/
def tdir (S : Vtx n → Prop) (i : Fin n) : Nat := cnt (fun v => ¬ S v ∧ ¬ S (flip v i))

/-- `σ = Σ_{v ∈ S} deg_S v`, as a sum over directions. -/
def sig (S : Vtx n → Prop) : Nat := fs (fun i => cnt (fun v => S v ∧ S (flip v i)))

/-- A vertex with at most two `P`-neighbours has `P`-degree at most two. -/
theorem deg_le_two {P : Vtx n → Prop} {v : Vtx n} (h : AtMostTwo P v) :
    fs (fun c => ind (P (flip v c))) ≤ 2 :=
  lsum_ind_le_two fin_nodup (Q := fun c => P (flip v c)) (fun a b c ha hb hc => h a b c ha hb hc)

/-- The double count, for every `S` and every `n`:
`Σ_i t_i + 2 n z = n 2^n + σ`. -/
theorem edge_identity (S : Vtx n → Prop) :
    fs (tdir S) + 2 * n * cnt S = n * 2 ^ n + sig S := by
  -- per direction: z + b_i + t_i = 2^n, and b_i + e_i = z
  have part : ∀ i : Fin n, cnt S + cnt (fun v => ¬ S v ∧ S (flip v i)) + tdir S i = 2 ^ n := by
    intro i
    unfold tdir cnt
    rw [← lsum_add, ← lsum_add, ← length_allV n, len_eq_lsum]
    apply lsum_congr
    intro v _
    by_cases h1 : S v <;> by_cases h2 : S (flip v i) <;> simp [ind, h1, h2]
  have flipb : ∀ i : Fin n, cnt (fun v => ¬ S v ∧ S (flip v i)) =
      cnt (fun v => S v ∧ ¬ S (flip v i)) := by
    intro i
    rw [← cnt_flip (fun v => S v ∧ ¬ S (flip v i)) i]
    apply cnt_congr
    intro v
    rw [SnakeSecondCover.flip_flip]
    exact ⟨fun ⟨a, b⟩ => ⟨b, a⟩, fun ⟨a, b⟩ => ⟨b, a⟩⟩
  have splitz : ∀ i : Fin n, cnt (fun v => S v ∧ ¬ S (flip v i)) +
      cnt (fun v => S v ∧ S (flip v i)) = cnt S := by
    intro i
    unfold cnt
    rw [← lsum_add]
    apply lsum_congr
    intro v _
    by_cases h1 : S v <;> by_cases h2 : S (flip v i) <;> simp [ind, h1, h2]
  have A : fs (fun i => cnt S + cnt (fun v => ¬ S v ∧ S (flip v i)) + tdir S i) = n * 2 ^ n := by
    rw [fs_congr part, fs_const]
  have B : fs (fun i => cnt (fun v => S v ∧ ¬ S (flip v i)) +
      cnt (fun v => S v ∧ S (flip v i))) = n * cnt S := by
    rw [fs_congr splitz, fs_const]
  rw [fs_add, fs_add, fs_const, fs_congr flipb] at A
  rw [fs_add] at B
  unfold sig
  rw [Nat.mul_assoc]
  omega

/-- With the degree bound, `σ ≤ 2 z`. -/
theorem sig_le (S : Vtx n → Prop) (degS : ∀ v, S v → AtMostTwo S v) : sig S ≤ 2 * cnt S := by
  unfold sig fs cnt
  rw [lsum_comm (List.finRange n) (allV n) (fun i v => ind (S v ∧ S (flip v i))),
    ← lsum_mul]
  apply lsum_le
  intro v _
  by_cases hv : S v
  · rw [ind_pos hv,
      lsum_congr (g := fun i => ind (S (flip v i))) (fun i _ => ind_congr ⟨And.right, fun h => ⟨hv, h⟩⟩)]
    exact deg_le_two (degS v hv)
  · rw [lsum_eq_zero fun i _ => ind_neg fun h => hv h.1]; omega

/-- **Step 1.** For `n ≥ 1` and any `S` with S-degrees at most two there is a direction `i`
with `n t_i + 2 n z ≤ n 2^n + 2 z`, where `z = cnt S`. -/
theorem edge_count (hn : 1 ≤ n) (S : Vtx n → Prop) (degS : ∀ v, S v → AtMostTwo S v) :
    ∃ i : Fin n, n * tdir S i + 2 * n * cnt S ≤ n * 2 ^ n + 2 * cnt S := by
  obtain ⟨i, -, hi⟩ := exists_min (fun _ : Fin n => True) (tdir S) ⟨⟨0, hn⟩, trivial⟩
  refine ⟨i, ?_⟩
  have h1 : n * tdir S i ≤ fs (tdir S) := by
    rw [← fs_const]; exact fs_le fun j => hi j trivial
  have := edge_identity S
  have := sig_le S degS
  omega

/-- Step 1 for a duplicate-free list `l` of exactly the vertices of `S`. -/
theorem edge_count_list (hn : 1 ≤ n) {S : Vtx n → Prop} {l : List (Vtx n)} (hl : l.Nodup)
    (hS : ∀ v, S v ↔ v ∈ l) (degS : ∀ v, S v → AtMostTwo S v) :
    ∃ i : Fin n, n * tdir S i + 2 * n * l.length ≤ n * 2 ^ n + 2 * l.length := by
  rw [card hl hS]; exact edge_count hn S degS

/-! ### Step 2: the sets T and Z for a direction i -/

/-- `T`: v and `flip v i` both outside S. -/
def Tset (S : Vtx n → Prop) (i : Fin n) (v : Vtx n) : Prop := ¬ S v ∧ ¬ S (flip v i)
/-- `Z`: v outside S and `flip v i` in S. -/
def Zset (S : Vtx n → Prop) (i : Fin n) (v : Vtx n) : Prop := ¬ S v ∧ S (flip v i)

theorem tdir_eq (S : Vtx n → Prop) (i : Fin n) : tdir S i = cnt (Tset S i) := rfl

theorem TY (S : Vtx n → Prop) (i : Fin n) : ∀ v, Tset S i v → ¬ S v := fun _ h => h.1

theorem Zdef (S : Vtx n → Prop) (i : Fin n) : ∀ v, Zset S i v ↔ (¬ S v ∧ ¬ Tset S i v) := by
  intro v
  constructor
  · intro h; exact ⟨h.1, fun ht => ht.2 h.2⟩
  · intro ⟨h1, h2⟩
    exact ⟨h1, Classical.byContradiction fun h3 => h2 ⟨h1, h3⟩⟩

/-- Three Z-neighbours of `v` give three S-neighbours of `flip v i`. -/
theorem degZ (S : Vtx n → Prop) (i : Fin n) (degS : ∀ v, S v → AtMostTwo S v) :
    ∀ v, Zset S i v → AtMostTwo (Zset S i) v := by
  intro v hv a b c ha hb hc
  have e : ∀ d, flip (flip v d) i = flip (flip v i) d := fun d => by flipeq
  have ha' := ha.2; have hb' := hb.2; have hc' := hc.2
  rw [e] at ha' hb' hc'
  exact degS _ hv.2 a b c ha' hb' hc'


/-! ### Step 3: snakes, coils and windows -/

/-- Adjacency in the cube. -/
def Adj (v w : Vtx n) : Prop := ∃ c, w = flip v c

instance (v w : Vtx n) : Decidable (Adj v w) := by unfold Adj; infer_instance

/-- A default vertex. -/
def d0 : Vtx n := fun _ => false

/-- The `i`-th entry of a list of vertices (`l[i]` for `i < l.length`). -/
def nth (l : List (Vtx n)) (i : Nat) : Vtx n := l.getD i d0

/-- A snake: a duplicate-free list whose entries are adjacent iff consecutive. -/
structure Snake (l : List (Vtx n)) : Prop where
  nodup : l.Nodup
  adj : ∀ i j, i < l.length → j < l.length → (Adj (nth l i) (nth l j) ↔ (i + 1 = j ∨ j + 1 = i))

/-- A coil: a duplicate-free list of length at least 3 whose entries are adjacent iff
cyclically consecutive. -/
structure Coil (l : List (Vtx n)) : Prop where
  nodup : l.Nodup
  three : 3 ≤ l.length
  adj : ∀ i j, i < l.length → j < l.length →
    (Adj (nth l i) (nth l j) ↔ ((i + 1) % l.length = j ∨ (j + 1) % l.length = i))

theorem nth_cons_zero (a : Vtx n) (l : List (Vtx n)) : nth (a :: l) 0 = a := rfl
theorem nth_cons_succ (a : Vtx n) (l : List (Vtx n)) (i : Nat) : nth (a :: l) (i + 1) = nth l i := rfl

theorem nth_mem : ∀ {l : List (Vtx n)} {i : Nat}, i < l.length → nth l i ∈ l
  | [], _, h => by simp at h
  | a :: l, 0, _ => by rw [nth_cons_zero]; exact List.mem_cons_self
  | a :: l, i + 1, h => by
    rw [nth_cons_succ]; exact List.mem_cons_of_mem _ (nth_mem (by simp at h; omega))

theorem mem_nth : ∀ {l : List (Vtx n)} {v : Vtx n}, v ∈ l → ∃ i, i < l.length ∧ nth l i = v
  | [], _, h => by simp at h
  | a :: l, v, h => by
    rcases List.mem_cons.1 h with e | e
    · exact ⟨0, by simp, by rw [nth_cons_zero, e]⟩
    · obtain ⟨i, hi, e'⟩ := mem_nth e
      exact ⟨i + 1, by simp; omega, by rw [nth_cons_succ, e']⟩

theorem nth_inj : ∀ {l : List (Vtx n)}, l.Nodup → ∀ {i j : Nat}, i < l.length → j < l.length →
    nth l i = nth l j → i = j
  | [], _, _, _, h, _, _ => by simp at h
  | a :: l, hl, i, j, hi, hj, e => by
    have ha := (List.nodup_cons.1 hl).1
    match i, j with
    | 0, 0 => rfl
    | 0, j + 1 =>
      rw [nth_cons_zero, nth_cons_succ] at e
      exact absurd (e ▸ nth_mem (by simp at hj; omega)) ha
    | i + 1, 0 =>
      rw [nth_cons_zero, nth_cons_succ] at e
      exact absurd (e ▸ nth_mem (by simp at hi; omega)) ha
    | i + 1, j + 1 =>
      rw [nth_cons_succ, nth_cons_succ] at e
      have := nth_inj (List.nodup_cons.1 hl).2 (by simp at hi; omega) (by simp at hj; omega) e
      omega

theorem nth_take : ∀ {l : List (Vtx n)} {m i : Nat}, i < m → nth (l.take m) i = nth l i
  | [], m, i, _ => by cases m <;> rfl
  | a :: l, 0, i, h => by omega
  | a :: l, m + 1, 0, _ => rfl
  | a :: l, m + 1, i + 1, h => by
    rw [List.take_succ_cons, nth_cons_succ, nth_cons_succ]; exact nth_take (by omega)

/-- `(i+1) % z` without `%`, for indices below `z`. -/
theorem succ_mod_eq {z i j : Nat} (hi : i < z) :
    (i + 1) % z = j ↔ (i + 1 = j ∧ i + 1 < z) ∨ (i + 1 = z ∧ j = 0) := by
  by_cases e : i + 1 = z
  · rw [e, Nat.mod_self]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem mod_lt_two {x z : Nat} (h : x < 2 * z) : (x < z ∧ x % z = x) ∨ (z ≤ x ∧ x % z = x - z) := by
  by_cases hx : x < z
  · exact Or.inl ⟨hx, Nat.mod_eq_of_lt hx⟩
  · refine Or.inr ⟨by omega, ?_⟩
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- A vertex whose neighbours in `l` have indices in a set with at most two elements
has at most two neighbours in `l`. -/
theorem atMostTwo_of_idx {l : List (Vtx n)} (hl : l.Nodup) {v : Vtx n} (R : Nat → Prop)
    (hR : ∀ j, j < l.length → Adj v (nth l j) → R j)
    (h3 : ∀ x y w, R x → R y → R w → x = y ∨ x = w ∨ y = w) :
    AtMostTwo (fun u => u ∈ l) v := by
  intro a b c ha hb hc
  obtain ⟨ja, hja, ea⟩ := mem_nth ha
  obtain ⟨jb, hjb, eb⟩ := mem_nth hb
  obtain ⟨jc, hjc, ec⟩ := mem_nth hc
  have Ra := hR ja hja ⟨a, ea⟩
  have Rb := hR jb hjb ⟨b, eb⟩
  have Rc := hR jc hjc ⟨c, ec⟩
  rcases h3 ja jb jc Ra Rb Rc with e | e | e
  · left; apply flip_dir_inj (v := v); rw [← ea, ← eb, e]
  · right; left; apply flip_dir_inj (v := v); rw [← ea, ← ec, e]
  · right; right; apply flip_dir_inj (v := v); rw [← eb, ← ec, e]

theorem Snake.degS {l : List (Vtx n)} (h : Snake l) : ∀ v, v ∈ l → AtMostTwo (fun u => u ∈ l) v := by
  intro v hv
  obtain ⟨k, hk, rfl⟩ := mem_nth hv
  exact atMostTwo_of_idx h.nodup (fun j => k + 1 = j ∨ j + 1 = k)
    (fun j hj ha => (h.adj k j hk hj).1 ha) (fun x y w hx hy hw => by omega)

theorem Coil.adj' {l : List (Vtx n)} (h : Coil l) {i j : Nat} (hi : i < l.length) (hj : j < l.length) :
    Adj (nth l i) (nth l j) ↔ ((i + 1 = j ∧ i + 1 < l.length) ∨ (i + 1 = l.length ∧ j = 0)) ∨
      ((j + 1 = i ∧ j + 1 < l.length) ∨ (j + 1 = l.length ∧ i = 0)) := by
  rw [h.adj i j hi hj, succ_mod_eq hi, succ_mod_eq hj]

theorem Coil.degS {l : List (Vtx n)} (h : Coil l) : ∀ v, v ∈ l → AtMostTwo (fun u => u ∈ l) v := by
  intro v hv
  obtain ⟨k, hk, rfl⟩ := mem_nth hv
  have h3 := h.three
  exact atMostTwo_of_idx h.nodup (fun j => j < l.length ∧
      (((k + 1 = j ∧ k + 1 < l.length) ∨ (k + 1 = l.length ∧ j = 0)) ∨
      ((j + 1 = k ∧ j + 1 < l.length) ∨ (j + 1 = l.length ∧ k = 0))))
    (fun j hj ha => ⟨hj, (h.adj' hk hj).1 ha⟩) (fun x y w hx hy hw => by omega)

/-- The successor map: `l[i] ↦ l[(i+1) % z]`, identity off `l`. -/
def nxt (l : List (Vtx n)) (v : Vtx n) : Vtx n :=
  if h : ∃ i, i < l.length ∧ nth l i = v then nth l ((Classical.choose h + 1) % l.length) else v

theorem nxt_nth {l : List (Vtx n)} (hl : l.Nodup) {i : Nat} (hi : i < l.length) :
    nxt l (nth l i) = nth l ((i + 1) % l.length) := by
  have h : ∃ j, j < l.length ∧ nth l j = nth l i := ⟨i, hi, rfl⟩
  unfold nxt
  rw [dif_pos h]
  have hs := Classical.choose_spec h
  rw [nth_inj hl hs.1 hi hs.2]

theorem nxt_out {l : List (Vtx n)} {v : Vtx n} (hv : v ∉ l) : nxt l v = v := by
  unfold nxt
  rw [dif_neg]
  intro ⟨i, hi, e⟩
  exact hv (e ▸ nth_mem hi)

theorem nxt_mem {l : List (Vtx n)} (hl : l.Nodup) {v : Vtx n} (hv : v ∈ l) : nxt l v ∈ l := by
  obtain ⟨i, hi, rfl⟩ := mem_nth hv
  rw [nxt_nth hl hi]; exact nth_mem (Nat.mod_lt _ (by omega))

/-- `nxt` is injective. -/
theorem nxt_inj {l : List (Vtx n)} (hl : l.Nodup) : ∀ x y, nxt l x = nxt l y → x = y := by
  intro x y e
  by_cases hx : x ∈ l <;> by_cases hy : y ∈ l
  · obtain ⟨i, hi, rfl⟩ := mem_nth hx
    obtain ⟨j, hj, rfl⟩ := mem_nth hy
    rw [nxt_nth hl hi, nxt_nth hl hj] at e
    have e2 := nth_inj hl (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) e
    have k1 := (succ_mod_eq (j := (j + 1) % l.length) hi).1 e2
    have k2 := (succ_mod_eq (j := (j + 1) % l.length) hj).1 rfl
    have : i = j := by omega
    rw [this]
  · rw [nxt_out hy] at e; exact absurd (e ▸ nxt_mem hl hx) hy
  · rw [nxt_out hx] at e; exact absurd (e ▸ nxt_mem hl hy) hx
  · rw [nxt_out hx, nxt_out hy] at e; exact e

/-- Iteration (as in `AutoMath.SnakeWindow`). -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iter f k x)

theorem iter_inj {α : Type} {f : α → α} (hf : ∀ x y, f x = f y → x = y) :
    ∀ k x y, iter f k x = iter f k y → x = y
  | 0, _, _, e => e
  | k + 1, x, y, e => iter_inj hf k x y (hf _ _ e)

theorem iter_nth {l : List (Vtx n)} (hl : l.Nodup) {i : Nat} (hi : i < l.length) :
    ∀ k, iter (nxt l) k (nth l i) = nth l ((i + k) % l.length)
  | 0 => by rw [Nat.add_zero, Nat.mod_eq_of_lt hi]; rfl
  | k + 1 => by
    show nxt l (iter (nxt l) k (nth l i)) = _
    rw [iter_nth hl hi k, nxt_nth hl (Nat.mod_lt _ (by omega)), Nat.mod_add_mod, Nat.add_assoc]

/-- A window (copy of `SnakeWindow.Window`, task 7c62d82bba4f, which is not yet on main):
`v 0, …, v 9` on S joined by edges with labels `w 0, …, w 8`, injective, and each of
`v 1, …, v 8` has exactly the two S-neighbours `v (j-1)`, `v (j+1)`. -/
structure Window (S : Vtx n → Prop) (v : Nat → Vtx n) (w : Nat → Fin n) : Prop where
  step : ∀ i, i ≤ 8 → v (i + 1) = flip (v i) (w i)
  inj : ∀ i j, i ≤ 9 → j ≤ 9 → v i = v j → i = j
  inS : ∀ i, i ≤ 9 → S (v i)
  nbr : ∀ j c, 1 ≤ j → j ≤ 8 → (S (flip (v j) c) ↔ c = w (j - 1) ∨ c = w j)

/-- The window proper `v 1, …, v 8` lies in X (copy of `SnakeWindow.Intact`). -/
def Intact (X : Vtx n → Prop) (v : Nat → Vtx n) : Prop := ∀ i, 1 ≤ i → i ≤ 8 → X (v i)

theorem Window.back {S : Vtx n → Prop} {v : Nat → Vtx n} {w : Nat → Fin n} (W : Window S v w)
    {j : Nat} (h1 : 1 ≤ j) (h9 : j ≤ 9) : flip (v j) (w (j - 1)) = v (j - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel, W.step m (by omega), SnakeSecondCover.flip_flip]

theorem Window.two {S : Vtx n → Prop} {v : Nat → Vtx n} {w : Nat → Fin n} (W : Window S v w)
    {j : Nat} (h1 : 1 ≤ j) (h8 : j ≤ 8) : w (j - 1) ≠ w j := by
  intro e
  have k1 := W.back h1 (by omega)
  have k2 := W.step j h8
  rw [e, ← k2] at k1
  have := W.inj _ _ (by omega) (by omega) k1
  omega

/-- A window from a path of ten distinct vertices of S, by the degree bound. -/
theorem window_of {S : Vtx n → Prop} (degS : ∀ v, S v → AtMostTwo S v) {v : Nat → Vtx n}
    (hS : ∀ i, i ≤ 9 → S (v i)) (hadj : ∀ i, i ≤ 8 → Adj (v i) (v (i + 1)))
    (hinj : ∀ i j, i ≤ 9 → j ≤ 9 → v i = v j → i = j) : ∃ w, Window S v w := by
  obtain ⟨c0, -⟩ := hadj 0 (by omega)
  have hc : ∀ i, ∃ c : Fin n, i ≤ 8 → v (i + 1) = flip (v i) c := by
    intro i
    by_cases hi : i ≤ 8
    · obtain ⟨c, hc⟩ := hadj i hi; exact ⟨c, fun _ => hc⟩
    · exact ⟨c0, fun h => absurd h hi⟩
  let w : Nat → Fin n := fun i => Classical.choose (hc i)
  have step : ∀ i, i ≤ 8 → v (i + 1) = flip (v i) (w i) := fun i hi => Classical.choose_spec (hc i) hi
  have W0 : ∀ j c, 1 ≤ j → j ≤ 8 → (S (flip (v j) c) ↔ c = w (j - 1) ∨ c = w j) := by
    intro j c h1 h8
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    have eb : flip (v (m + 1)) (w m) = v m := by rw [step m (by omega), SnakeSecondCover.flip_flip]
    have ef : flip (v (m + 1)) (w (m + 1)) = v (m + 2) := (step (m + 1) h8).symm
    have hne : w m ≠ w (m + 1) := by
      intro e
      rw [e, ef] at eb
      have := hinj _ _ (by omega) (by omega) eb
      omega
    constructor
    · intro hc'
      exact dir_of_two (degS _ (hS _ (by omega))) hne (by rw [eb]; exact hS m (by omega))
        (by rw [ef]; exact hS _ (by omega)) hc'
    · rintro (e | e)
      · rw [e, eb]; exact hS m (by omega)
      · rw [e, ef]; exact hS _ (by omega)
  exact ⟨w, step, hinj, hS, W0⟩

/-- **Step 3, coils.** A coil with `z ≥ 10` has a window at every vertex `l[k]`. -/
theorem coil_window {l : List (Vtx n)} (h : Coil l) (hz : 10 ≤ l.length) {k : Nat} (hk : k < l.length) :
    ∃ w, Window (fun u => u ∈ l) (fun i => iter (nxt l) i (nth l k)) w := by
  apply window_of h.degS
  · intro i _; rw [iter_nth h.nodup hk]; exact nth_mem (Nat.mod_lt _ (by omega))
  · intro i _
    show Adj (iter (nxt l) i (nth l k)) (nxt l (iter (nxt l) i (nth l k)))
    rw [iter_nth h.nodup hk, nxt_nth h.nodup (Nat.mod_lt _ (by omega))]
    exact (h.adj _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))).2 (Or.inl rfl)
  · intro i j hi hj e
    rw [iter_nth h.nodup hk, iter_nth h.nodup hk] at e
    have e2 := nth_inj h.nodup (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) e
    have m1 := mod_lt_two (x := k + i) (z := l.length) (by omega)
    have m2 := mod_lt_two (x := k + j) (z := l.length) (by omega)
    omega

/-- **Step 3, snakes.** A snake has a window at `l[k]` whenever `k + 10 ≤ z`. -/
theorem snake_window {l : List (Vtx n)} (h : Snake l) {k : Nat} (hk : k + 10 ≤ l.length) :
    ∃ w, Window (fun u => u ∈ l) (fun i => iter (nxt l) i (nth l k)) w := by
  have hk' : k < l.length := by omega
  have e : ∀ i, i ≤ 9 → iter (nxt l) i (nth l k) = nth l (k + i) := by
    intro i hi; rw [iter_nth h.nodup hk', Nat.mod_eq_of_lt (by omega)]
  apply window_of h.degS
  · intro i hi; rw [e i hi]; exact nth_mem (by omega)
  · intro i hi
    rw [e i (by omega), e (i + 1) (by omega)]
    exact (h.adj _ _ (by omega) (by omega)).2 (Or.inl (by omega))
  · intro i j hi hj e'
    rw [e i hi, e j hj] at e'
    have := nth_inj h.nodup (by omega) (by omega) e'
    omega

/-- **Step 3, starts.** For a snake or a coil there is a duplicate-free list `U` of window
starts with `z ≤ |U| + 9` (`U = l` for coils with `z ≥ 10`, the first `z - 9` entries for
snakes, and `[]` for coils with `z ≤ 9`). -/
theorem starts {l : List (Vtx n)} (h : Snake l ∨ Coil l) :
    ∃ U : List (Vtx n), U.Nodup ∧ l.length ≤ U.length + 9 ∧
      ∀ u ∈ U, ∃ w, Window (fun x => x ∈ l) (fun i => iter (nxt l) i u) w := by
  rcases h with hs | hc
  · refine ⟨l.take (l.length - 9), List.Nodup.sublist (List.take_sublist _ _) hs.nodup,
      by rw [List.length_take]; omega, ?_⟩
    intro u hu
    obtain ⟨k, hk, rfl⟩ := mem_nth hu
    rw [List.length_take] at hk
    rw [nth_take (by omega)]
    exact snake_window hs (by omega)
  · by_cases hz : 10 ≤ l.length
    · refine ⟨l, hc.nodup, by omega, ?_⟩
      intro u hu
      obtain ⟨k, hk, rfl⟩ := mem_nth hu
      exact coil_window hc hz hk
    · exact ⟨[], List.nodup_nil, by simp; omega, by simp⟩


/-! ### Step 4: windows that are not intact -/

/-- The eligible vertices before the second cover: in S, two distinct S-directions, not in
D, and no S-neighbour in D. -/
def X0 (S D : Vtx n → Prop) (v : Vtx n) : Prop :=
  S v ∧ (∃ a b, a ≠ b ∧ S (flip v a) ∧ S (flip v b)) ∧ ¬ D v ∧ ∀ a, S (flip v a) → ¬ D (flip v a)

theorem elig_X0 {S T Z D : Vtx n → Prop} (degS : ∀ v, S v → AtMostTwo S v)
    (degZ : ∀ v, Z v → AtMostTwo Z v) (TY : ∀ v, T v → ¬ S v) (Zdef : ∀ v, Z v ↔ (¬ S v ∧ ¬ T v))
    (cover1 : ∀ L a b, T L → S (flip L a) → Z (flip L b) → D (flip L a) ∨ D (flip L b)) :
    Elig S T Z D (X0 S D) :=
  ⟨fun _ h => h.1, fun _ h => h.2.1, fun v h => degS v h.1, TY, Zdef, cover1,
    fun _ h => h.2.2.1, fun v a h => h.2.2.2 a, degZ⟩

/-- A window that is not intact for `X = X0 \ R` has some `v k ∈ D ∩ S` (`k ≤ 9`) or some
`v j ∈ R` (`1 ≤ j ≤ 8`). -/
theorem bad_of_not_intact {S D : Vtx n → Prop} {R : List (Vtx n)} {v : Nat → Vtx n}
    {w : Nat → Fin n} (W : Window S v w)
    (hni : ¬ Intact (fun x => X0 S D x ∧ x ∉ R) v) :
    (∃ k, k ≤ 9 ∧ S (v k) ∧ D (v k)) ∨ (∃ j, 1 ≤ j ∧ j ≤ 8 ∧ v j ∈ R) := by
  by_cases h1 : ∃ k, k ≤ 9 ∧ S (v k) ∧ D (v k)
  · exact Or.inl h1
  by_cases h2 : ∃ j, 1 ≤ j ∧ j ≤ 8 ∧ v j ∈ R
  · exact Or.inr h2
  exfalso
  apply hni
  intro j hj1 hj8
  have sb : S (flip (v j) (w (j - 1))) := (W.nbr j _ hj1 hj8).2 (Or.inl rfl)
  have sf : S (flip (v j) (w j)) := (W.nbr j _ hj1 hj8).2 (Or.inr rfl)
  refine ⟨⟨W.inS j (by omega), ⟨w (j - 1), w j, W.two hj1 hj8, sb, sf⟩,
    fun hD => h1 ⟨j, by omega, W.inS j (by omega), hD⟩, ?_⟩, fun hR => h2 ⟨j, hj1, hj8, hR⟩⟩
  intro a ha hD
  rcases (W.nbr j a hj1 hj8).1 ha with e | e
  · rw [e, W.back hj1 (by omega)] at hD
    exact h1 ⟨j - 1, by omega, W.inS _ (by omega), hD⟩
  · rw [e, ← W.step j hj8] at hD
    exact h1 ⟨j + 1, by omega, W.inS _ (by omega), hD⟩

/-- **Step 4, the count.** If every start in `U` that is not intact has `nxt^k u ∈ DS` for some
`k ≤ 9` or `nxt^j u ∈ R` for some `1 ≤ j ≤ 8`, then `|U| ≤ |intact starts| + 10 |DS| + 8 |R|`.
Only injectivity of `nxt` is used. -/
theorem window_split {nxt : Vtx n → Vtx n} (hinj : ∀ x y, nxt x = nxt y → x = y)
    {U : List (Vtx n)} (hU : U.Nodup) (I : Vtx n → Prop) (DS R : List (Vtx n))
    (hbad : ∀ u ∈ U, ¬ I u →
      (∃ k, k ≤ 9 ∧ iter nxt k u ∈ DS) ∨ (∃ j, 1 ≤ j ∧ j ≤ 8 ∧ iter nxt j u ∈ R)) :
    U.length ≤ (cfilter U I).length + 10 * DS.length + 8 * R.length := by
  let f : Vtx n → Nat := fun u => ind (I u) +
    (lsum (List.range 10) (fun k => ind (iter nxt k u ∈ DS)) +
      lsum (List.range 8) (fun j => ind (iter nxt (j + 1) u ∈ R)))
  have k1 : lsum U (fun _ => 1) ≤ lsum U f := by
    apply lsum_le
    intro u hu
    by_cases hI : I u
    · simp only [f, ind_pos hI]; omega
    · rcases hbad u hu hI with ⟨k, hk, hm⟩ | ⟨j, hj1, hj8, hm⟩
      · have := le_lsum (f := fun k => ind (iter nxt k u ∈ DS)) (List.mem_range.2 (show k < 10 by omega))
        simp only [ind_pos hm] at this
        simp only [f]; omega
      · have := le_lsum (f := fun j => ind (iter nxt (j + 1) u ∈ R))
          (List.mem_range.2 (show j - 1 < 8 by omega))
        simp only [show j - 1 + 1 = j by omega, ind_pos hm] at this
        simp only [f]; omega
  have k2 : lsum U (fun u => lsum (List.range 10) (fun k => ind (iter nxt k u ∈ DS))) ≤
      10 * DS.length := by
    rw [lsum_comm U (List.range 10) (fun u k => ind (iter nxt k u ∈ DS))]
    calc lsum (List.range 10) (fun k => lsum U (fun u => ind (iter nxt k u ∈ DS)))
        ≤ lsum (List.range 10) (fun _ => DS.length) :=
          lsum_le fun k _ => inj_count hU (iter_inj hinj k) DS
      _ = 10 * DS.length := by rw [lsum_const]; simp
  have k3 : lsum U (fun u => lsum (List.range 8) (fun j => ind (iter nxt (j + 1) u ∈ R))) ≤
      8 * R.length := by
    rw [lsum_comm U (List.range 8) (fun u j => ind (iter nxt (j + 1) u ∈ R))]
    calc lsum (List.range 8) (fun j => lsum U (fun u => ind (iter nxt (j + 1) u ∈ R)))
        ≤ lsum (List.range 8) (fun _ => R.length) :=
          lsum_le fun j _ => inj_count hU (iter_inj hinj (j + 1)) R
      _ = 8 * R.length := by rw [lsum_const]; simp
  have k4 : lsum U f = lsum U (fun u => ind (I u)) +
      (lsum U (fun u => lsum (List.range 10) (fun k => ind (iter nxt k u ∈ DS))) +
        lsum U (fun u => lsum (List.range 8) (fun j => ind (iter nxt (j + 1) u ∈ R)))) := by
    simp only [f]; rw [lsum_add, lsum_add]
  rw [← len_eq_lsum] at k1
  rw [lsum_ind_filter] at k4
  unfold cfilter
  omega

/-! ### Step 5: the two hypotheses and the conditional theorem -/

/-- **Hypothesis FirstCover (420t).**  For every `S, T, Z` with the degree bounds, `TY`, `Zdef`
(and, as an extra premise the route may use, `T = {v : v, v + e_i ∉ S}` for a direction `i`),
given duplicate-free lists of exactly S, T and Z, there is a duplicate-free list `D` with the
cover implication of `Hyp.cover1` and `10 |D ∩ S| + 160 |D ∩ Z| ≤ 420 |T|`.
This is the shape of `SnakeFirstCover.first_cover_of_bound` (task 214dfa6cc258) once its
matching bound `≤ 42 t` is supplied. -/
def FirstCover : Prop :=
  ∀ (n : Nat) (S T Z : Vtx n → Prop) (Sl Tl Zl : List (Vtx n)) (i : Fin n),
    Sl.Nodup → (∀ v, S v ↔ v ∈ Sl) → Tl.Nodup → (∀ v, T v ↔ v ∈ Tl) →
    Zl.Nodup → (∀ v, Z v ↔ v ∈ Zl) →
    (∀ v, S v → AtMostTwo S v) → (∀ v, Z v → AtMostTwo Z v) →
    (∀ v, T v → ¬ S v) → (∀ v, Z v ↔ (¬ S v ∧ ¬ T v)) →
    (∀ v, T v ↔ (¬ S v ∧ ¬ S (flip v i))) →
    ∃ D : List (Vtx n), D.Nodup ∧
      (∀ L a b, T L → S (flip L a) → Z (flip L b) → flip L a ∈ D ∨ flip L b ∈ D) ∧
      10 * ccount D S + 160 * ccount D Z ≤ 420 * Tl.length

/-- **Hypothesis IntactCount (28t).**  For every `S, T, Z, D, X` with `Hyp` and the S-degree
bound, every injective `nxt` and every duplicate-free list `W` of starts of intact windows,
`|W| ≤ 28 |T|`.  This is the shape of `SnakeWindow.intact_windows_le_28'` (task 7c62d82bba4f),
which assumes less (no `Tl.Nodup`, only `T ⊆ Tl`). -/
def IntactCount : Prop :=
  ∀ (n : Nat) (S T Z D X : Vtx n → Prop), (∀ v, S v → AtMostTwo S v) → Hyp S T Z D X →
    ∀ (nxt : Vtx n → Vtx n), (∀ x y, nxt x = nxt y → x = y) →
    ∀ (W : List (Vtx n)), W.Nodup →
      (∀ u ∈ W, ∃ w, Window S (fun i => iter nxt i u) w ∧ Intact X (fun i => iter nxt i u)) →
    ∀ (Tl : List (Vtx n)), Tl.Nodup → (∀ v, T v ↔ v ∈ Tl) → W.length ≤ 28 * Tl.length

theorem ccount_mem {α : Type} {D : List α} {P : α → Prop} {v : α} :
    v ∈ cfilter D P ↔ v ∈ D ∧ P v := by simp [cfilter]

theorem cfilter_nodup {α : Type} {D : List α} (h : D.Nodup) (P : α → Prop) : (cfilter D P).Nodup :=
  List.Nodup.sublist List.filter_sublist h

/-- **Steps 4 and 5, the window bound.** Under the two hypotheses, for a snake or coil `l`
and any direction `i`, every duplicate-free list `U` of window starts has
`|U| ≤ 608 t_i`. -/
theorem windows_le_608 (hFC : FirstCover) (hIC : IntactCount) {l : List (Vtx n)} (hl : l.Nodup)
    (degS : ∀ v, v ∈ l → AtMostTwo (fun u => u ∈ l) v) (i : Fin n)
    {U : List (Vtx n)} (hU : U.Nodup)
    (hwin : ∀ u ∈ U, ∃ w, Window (fun x => x ∈ l) (fun k => iter (nxt l) k u) w) :
    U.length ≤ 608 * tdir (fun u => u ∈ l) i := by
  let S : Vtx n → Prop := fun u => u ∈ l
  let T := Tset S i
  let Z := Zset S i
  obtain ⟨Tl, hTn, hTm⟩ := exists_list T
  obtain ⟨Zl, hZn, hZm⟩ := exists_list Z
  have ht : Tl.length = tdir S i := card hTn hTm
  have dZ := degZ S i degS
  obtain ⟨D, hDn, hcov, hcost⟩ := hFC n S T Z l Tl Zl i hl (fun _ => Iff.rfl) hTn hTm hZn hZm
    degS dZ (TY S i) (Zdef S i) (fun _ => Iff.rfl)
  let Dp : Vtx n → Prop := fun v => v ∈ D
  let DS := cfilter D S
  let DZ := cfilter D Z
  have hel : Elig S T Z Dp (X0 S Dp) := elig_X0 degS dZ (TY S i) (Zdef S i) hcov
  -- the list of K = T ∪ (D ∩ Z)
  have hKn : (Tl ++ DZ).Nodup := by
    refine List.nodup_append.2 ⟨hTn, cfilter_nodup hDn Z, ?_⟩
    intro a ha b hb e
    subst e
    have hz : Z a := (ccount_mem.1 hb).2
    exact ((Zdef S i a).1 hz).2 ((hTm a).2 ha)
  have hKm : ∀ v, K T Z Dp v ↔ v ∈ Tl ++ DZ := by
    intro v
    rw [List.mem_append, ccount_mem, ← hTm]
    exact ⟨fun h => h.elim Or.inl (fun h => Or.inr ⟨h.1, h.2⟩),
      fun h => h.elim Or.inl (fun h => Or.inr ⟨h.1, h.2⟩)⟩
  obtain ⟨R, hR, hyp⟩ := cover_interface hel degS (Tl ++ DZ) hKn hKm
  rw [List.length_append] at hR
  -- split the starts
  let X : Vtx n → Prop := fun v => X0 S Dp v ∧ v ∉ R
  let I : Vtx n → Prop := fun u => Intact X (fun k => iter (nxt l) k u)
  have split := window_split (nxt_inj hl) hU I DS R (by
    intro u hu hI
    obtain ⟨w, W⟩ := hwin u hu
    rcases bad_of_not_intact W hI with ⟨k, hk, hS, hD⟩ | h
    · exact Or.inl ⟨k, hk, ccount_mem.2 ⟨hD, hS⟩⟩
    · exact Or.inr h)
  have hW := hIC n S T Z Dp X degS hyp (nxt l) (nxt_inj hl) (cfilter U I)
    (cfilter_nodup hU I) (by
      intro u hu
      obtain ⟨hu, hI⟩ := ccount_mem.1 hu
      obtain ⟨w, W⟩ := hwin u hu
      exact ⟨w, W, hI⟩) Tl hTn hTm
  have hc : 10 * DS.length + 160 * DZ.length ≤ 420 * Tl.length := hcost
  rw [← ht]
  omega

/-- **Step 5, the conditional theorem.** If `FirstCover` and `IntactCount` hold, then every
snake and every coil `l` in the `n`-cube, `n ≥ 2`, with `z = |l|`, satisfies
`n z + 1216 (n - 1) z ≤ 608 n 2^n + 10 n`. -/
theorem assembly (hFC : FirstCover) (hIC : IntactCount) {n : Nat} (hn : 2 ≤ n)
    (l : List (Vtx n)) (hl : Snake l ∨ Coil l) :
    n * l.length + 1216 * (n - 1) * l.length ≤ 608 * n * 2 ^ n + 10 * n := by
  have nd : l.Nodup := hl.elim (·.nodup) (·.nodup)
  have degS : ∀ v, v ∈ l → AtMostTwo (fun u => u ∈ l) v := hl.elim (·.degS) (·.degS)
  obtain ⟨i, hi⟩ := edge_count_list (by omega) nd (fun _ => Iff.rfl) degS
  obtain ⟨U, hU, hz, hwin⟩ := starts hl
  have hM := windows_le_608 hFC hIC nd degS i hU hwin
  generalize l.length = z at hi hz ⊢
  generalize tdir (fun u => u ∈ l) i = t at hi hM
  generalize U.length = M at hz hM
  have a : n * z ≤ n * M + 9 * n := by
    have := Nat.mul_le_mul_left n hz; rw [Nat.mul_add, Nat.mul_comm n 9] at this; exact this
  have b : n * M ≤ 608 * (n * t) := by
    have := Nat.mul_le_mul_left n hM; rw [Nat.mul_left_comm] at this; exact this
  have c : n * t + 2 * (n * z) ≤ n * 2 ^ n + 2 * z := by rw [Nat.mul_assoc] at hi; exact hi
  have d : (n - 1) * z + z = n * z := by
    rw [Nat.sub_mul, Nat.one_mul]
    have : z ≤ n * z := Nat.le_mul_of_pos_left z (by omega)
    omega
  rw [Nat.mul_assoc 1216, Nat.mul_assoc 608]
  omega


end

/-! ### Controls

Outside the classical section, so that `decide` uses the computable instances. -/

noncomputable section

/-- A decidable check for `Snake`. -/
theorem snake_of_check {n : Nat} {l : List (Vtx n)} (hnd : l.Nodup)
    (h : ∀ i ∈ List.range l.length, ∀ j ∈ List.range l.length,
      (Adj (nth l i) (nth l j) ↔ (i + 1 = j ∨ j + 1 = i))) : Snake l :=
  ⟨hnd, fun i j hi hj => h i (List.mem_range.2 hi) j (List.mem_range.2 hj)⟩

/-- A decidable check for `Coil`. -/
theorem coil_of_check {n : Nat} {l : List (Vtx n)} (hnd : l.Nodup) (h3 : 3 ≤ l.length)
    (h : ∀ i ∈ List.range l.length, ∀ j ∈ List.range l.length,
      (Adj (nth l i) (nth l j) ↔ ((i + 1) % l.length = j ∨ (j + 1) % l.length = i))) : Coil l :=
  ⟨hnd, h3, fun i j hi hj => h i (List.mem_range.2 hi) j (List.mem_range.2 hj)⟩

/-- The induced 6-cycle in `Q_3`: all vertices except `000` and `111`. -/
def cyc6 : List Nat := [1, 3, 2, 6, 4, 5]

/-- **Control (i).** Step 1 is tight on the induced 6-cycle of `Q_3`, which is a coil:
every `t_i = 0` and `3·0 + 2·3·6 = 36 = 24 + 12 = 3·2^3 + 2·6`. -/
theorem control_tight :
    Coil (cyc6.map (mk (n := 3))) ∧ (∀ v, inL (n := 3) cyc6 v → AtMostTwo (inL cyc6) v) ∧
    cnt (inL (n := 3) cyc6) = 6 ∧
    ∀ i : Fin 3, tdir (inL (n := 3) cyc6) i = 0 ∧
      3 * tdir (inL (n := 3) cyc6) i + 2 * 3 * cnt (inL (n := 3) cyc6) =
        3 * 2 ^ 3 + 2 * cnt (inL (n := 3) cyc6) := by
  have hc : Coil (cyc6.map (mk (n := 3))) := coil_of_check (by decide) (by decide) (by decide +kernel)
  have hz : cnt (inL (n := 3) cyc6) = 6 := (card hc.nodup (fun _ => Iff.rfl)).symm
  have ht : ∀ i : Fin 3, tdir (inL (n := 3) cyc6) i = 0 := by
    intro i
    have hall : ∀ v ∈ allV 3, ∀ i : Fin 3, ¬ (¬ inL cyc6 v ∧ ¬ inL cyc6 (flip v i)) := by
      decide +kernel
    exact lsum_eq_zero fun v hv => ind_neg (hall v hv i)
  have hd : ∀ v ∈ cyc6.map (mk (n := 3)), AtMostTwo (inL cyc6) v := by decide +kernel
  refine ⟨hc, fun v hv => hd v hv, hz, fun i => ⟨ht i, ?_⟩⟩
  rw [ht i, hz]

/-- **Control (ii).** Without the degree bound Step 1 fails: for `S` = all of `Q_3`,
every `t_i = 0` and `3·0 + 2·3·8 = 48 > 40 = 3·2^3 + 2·8`.  (The identity
`edge_identity` still holds; it is `σ ≤ 2 z` that fails.) -/
theorem control_no_degS :
    ¬ (∀ v, (fun _ : Vtx 3 => True) v → AtMostTwo (fun _ : Vtx 3 => True) v) ∧
    ∀ i : Fin 3, ¬ (3 * tdir (fun _ : Vtx 3 => True) i + 2 * 3 * cnt (fun _ : Vtx 3 => True) ≤
      3 * 2 ^ 3 + 2 * cnt (fun _ : Vtx 3 => True)) := by
  have hz : cnt (fun _ : Vtx 3 => True) = 8 := by
    rw [← card (nodup_allV 3) (fun v => ⟨fun _ => mem_allV v, fun _ => trivial⟩), length_allV]
  have ht : ∀ i : Fin 3, tdir (fun _ : Vtx 3 => True) i = 0 := fun i =>
    lsum_eq_zero fun v _ => ind_neg fun h => h.1 trivial
  refine ⟨fun h => ?_, fun i => by rw [ht i, hz]; decide⟩
  rcases h (mk 0) trivial 0 1 2 trivial trivial trivial with e | e | e <;> exact absurd e (by decide)

/-- A ten-vertex induced path in `Q_5` (the path of `SnakeWindow.pathC`). -/
def path10 : List Nat := [0, 1, 3, 7, 6, 14, 12, 28, 20, 21]

/-- A ten-vertex induced cycle in `Q_5`. -/
def coil10 : List Nat := [0, 1, 3, 7, 15, 31, 30, 28, 24, 16]

/-- **Control (iii), snake.** An explicit snake with `z = 10`: Step 3 gives the window at
`l[0]`, and with `D = R = ∅` Step 4 shows it is intact. -/
theorem control_snake :
    Snake (path10.map (mk (n := 5))) ∧ (path10.map (mk (n := 5))).length = 10 ∧
    ∃ w, Window (fun x => x ∈ path10.map (mk (n := 5)))
        (fun i => iter (nxt (path10.map mk)) i (nth (path10.map mk) 0)) w ∧
      Intact (fun x => X0 (fun x => x ∈ path10.map (mk (n := 5))) (fun _ => False) x ∧
          x ∉ ([] : List (Vtx 5)))
        (fun i => iter (nxt (path10.map mk)) i (nth (path10.map mk) 0)) := by
  have hs : Snake (path10.map (mk (n := 5))) := snake_of_check (by decide) (by decide +kernel)
  obtain ⟨w, W⟩ := snake_window hs (k := 0) (by decide)
  refine ⟨hs, by decide, w, W, Classical.byContradiction fun hni => ?_⟩
  rcases bad_of_not_intact W hni with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
  · exact h
  · simp at h

/-- **Control (iii), coil.** An explicit coil with `z = 10` (no parity argument needed): Step 3
gives a window at every vertex, so the list of starts is the whole coil, and with `D = R = ∅`
every window is intact. -/
theorem control_coil :
    Coil (coil10.map (mk (n := 5))) ∧ (coil10.map (mk (n := 5))).length = 10 ∧
    ∀ k, k < 10 → ∃ w, Window (fun x => x ∈ coil10.map (mk (n := 5)))
        (fun i => iter (nxt (coil10.map mk)) i (nth (coil10.map mk) k)) w ∧
      Intact (fun x => X0 (fun x => x ∈ coil10.map (mk (n := 5))) (fun _ => False) x ∧
          x ∉ ([] : List (Vtx 5)))
        (fun i => iter (nxt (coil10.map mk)) i (nth (coil10.map mk) k)) := by
  have hc : Coil (coil10.map (mk (n := 5))) := coil_of_check (by decide) (by decide) (by decide +kernel)
  have hl : (coil10.map (mk (n := 5))).length = 10 := by decide
  refine ⟨hc, hl, fun k hk => ?_⟩
  obtain ⟨w, W⟩ := coil_window hc (by rw [hl]; omega) (k := k) (by rw [hl]; exact hk)
  refine ⟨w, W, Classical.byContradiction fun hni => ?_⟩
  rcases bad_of_not_intact W hni with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
  · exact h
  · simp at h

end
end SnakeAssembly
