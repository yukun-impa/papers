import AutoMath.SnakeReturnArm

/-!
Second cover of the proposed theorem project snake-coil-gap-608
(task e44e2af7debb).  This is ONE lemma of an open formalization; it does not
prove the 608 bound, the weighted first cover, the window lemma or the assembly.

Setting as in `AutoMath.SnakeReturnArm` (arXiv:2612.22880v1 §§2–5,
research/notes/1d10a07de47a.md §3 "Second cover").  `Elig S T Z D X0` is every
field of `SnakeReturnArm.Hyp` except `sameType`; `degS` bounds S-degrees by two.

* `step1` (Step 1): the local inequality `L ≤ 10 B + 4 n` at one site.
* `control_no_type_cap` (control (i)): Step 1 fails without the type-mass cap.
* `Elig.corner_in_K`: the merged corner lemma, reproved from `Elig`.
* `move`, `site_bound`, `count_with_sites`, `second_cover` (Step 2): a list of
  disjoint pairs of `X0`-vertices of different types meeting in K has at most
  `10 |K|` pairs, for every dimension `n`.
* `cover_interface` (Step 3): removing the endpoints `R` of a longest list,
  `|R| ≤ 20 |K|`, gives `Hyp S T Z D (X0 \ R)`, so `two_translations` and
  `arm_pairs_le_four` apply (`arm_pairs_after_cover`).
* `instance_nonvacuous` (control (ii)).

Only `Init` is used beyond the merged file.
-/

namespace SnakeSecondCover
open SnakeReturnArm
open Classical

noncomputable section

/-! ### Finite sums over lists, without Mathlib -/

/-- `lsum l f` is the sum of `f` over the entries of `l`. -/
def lsum {α : Type} : List α → (α → Nat) → Nat
  | [], _ => 0
  | x :: l, f => f x + lsum l f

section sums
variable {α β : Type}

@[simp] theorem lsum_nil (f : α → Nat) : lsum [] f = 0 := rfl
@[simp] theorem lsum_cons (x : α) (l : List α) (f : α → Nat) :
    lsum (x :: l) f = f x + lsum l f := rfl

theorem lsum_add (l : List α) (f g : α → Nat) :
    lsum l (fun x => f x + g x) = lsum l f + lsum l g := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [lsum_cons, ih]; omega

theorem lsum_congr {l : List α} {f g : α → Nat} (h : ∀ x ∈ l, f x = g x) :
    lsum l f = lsum l g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [lsum_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem lsum_le {l : List α} {f g : α → Nat} (h : ∀ x ∈ l, f x ≤ g x) :
    lsum l f ≤ lsum l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    simp only [lsum_cons]
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem lsum_mul (l : List α) (c : Nat) (f : α → Nat) :
    lsum l (fun x => c * f x) = c * lsum l f := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [lsum_cons, ih, Nat.mul_add]

theorem lsum_const (l : List α) (c : Nat) : lsum l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [lsum_cons, ih, List.length_cons, Nat.succ_mul]; omega

theorem lsum_comm (l1 : List α) (l2 : List β) (f : α → β → Nat) :
    lsum l1 (fun a => lsum l2 (fun b => f a b)) = lsum l2 (fun b => lsum l1 (fun a => f a b)) := by
  induction l1 with
  | nil => simp [lsum_const]
  | cons x l ih => simp only [lsum_cons]; rw [ih, lsum_add]

theorem le_lsum {l : List α} {f : α → Nat} {x : α} (hx : x ∈ l) : f x ≤ lsum l f := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    simp only [lsum_cons]
    rcases List.mem_cons.1 hx with rfl | h
    · omega
    · have := ih h; omega

theorem lsum_eq_zero {l : List α} {f : α → Nat} (h : ∀ x ∈ l, f x = 0) : lsum l f = 0 := by
  rw [lsum_congr (g := fun _ => 0) h, lsum_const]; simp

theorem exists_of_lsum_ne_zero {l : List α} {f : α → Nat} (h : lsum l f ≠ 0) :
    ∃ x ∈ l, f x ≠ 0 :=
  Classical.byContradiction fun hn => h (lsum_eq_zero fun x hx =>
    Classical.byContradiction fun hfx => hn ⟨x, hx, hfx⟩)

theorem lsum_single_le {l : List α} (hl : l.Nodup) {f : α → Nat} {a : α}
    (h : ∀ x ∈ l, x ≠ a → f x = 0) : lsum l f ≤ f a := by
  induction l with
  | nil => simp
  | cons y l ih =>
    simp only [lsum_cons]
    have hy : y ∉ l := (List.nodup_cons.1 hl).1
    by_cases e : y = a
    · subst e
      have : lsum l f = 0 :=
        lsum_eq_zero fun x hx => h x (by simp [hx]) (fun e => hy (e ▸ hx))
      omega
    · have := ih (List.nodup_cons.1 hl).2 (fun x hx => h x (by simp [hx]))
      have := h y (by simp) e
      omega

theorem lsum_single {l : List α} (hl : l.Nodup) {f : α → Nat} {a : α} (ha : a ∈ l)
    (h : ∀ x ∈ l, x ≠ a → f x = 0) : lsum l f = f a :=
  Nat.le_antisymm (lsum_single_le hl h) (le_lsum ha)

/-- Removing one point: `f` and `g` agree off `w`. -/
theorem lsum_le_update {l : List α} (hl : l.Nodup) (f g : α → Nat) (w : α)
    (hfg : ∀ x, x ≠ w → f x = g x) : lsum l f ≤ lsum l g + f w := by
  induction l with
  | nil => simp
  | cons y l ih =>
    simp only [lsum_cons]
    have hy := (List.nodup_cons.1 hl).1
    by_cases e : y = w
    · subst e
      have : lsum l f = lsum l g := lsum_congr fun x hx => hfg x (fun e => hy (e ▸ hx))
      omega
    · have := ih (List.nodup_cons.1 hl).2
      have := hfg y e
      omega

/-- Sum over a duplicate-free list whose support (within it) lies in another
duplicate-free list. -/
theorem lsum_le_of_sub {l1 l2 : List α} (h1 : l1.Nodup) (h2 : l2.Nodup) (f : α → Nat)
    (h : ∀ x ∈ l1, f x ≠ 0 → x ∈ l2) : lsum l1 f ≤ lsum l2 f := by
  induction l2 generalizing f with
  | nil =>
    have : lsum l1 f = 0 := lsum_eq_zero fun x hx =>
      Classical.byContradiction fun hf => by simpa using h x hx hf
    omega
  | cons w l2 ih =>
    simp only [lsum_cons]
    have hw := (List.nodup_cons.1 h2).1
    let g : α → Nat := fun x => if x = w then 0 else f x
    have k1 := lsum_le_update h1 f g w (fun x hx => by simp [g, hx])
    have k2 := ih (List.nodup_cons.1 h2).2 g (by
      intro x hx hg
      have hxw : x ≠ w := fun e => hg (by simp [g, e])
      have hf : f x ≠ 0 := by simpa [g, hxw] using hg
      rcases List.mem_cons.1 (h x hx hf) with e | e
      · exact absurd e hxw
      · exact e)
    have k3 : lsum l2 g = lsum l2 f := lsum_congr fun x hx => by
      have : x ≠ w := fun e => hw (e ▸ hx)
      simp [g, this]
    omega

theorem lsum_split [DecidableEq α] {l : List α} (hl : l.Nodup) {a : α} (ha : a ∈ l) (f : α → Nat) :
    lsum l f = f a + lsum l (fun x => if x = a then 0 else f x) := by
  induction l with
  | nil => simp at ha
  | cons y l ih =>
    simp only [lsum_cons]
    have hy := (List.nodup_cons.1 hl).1
    by_cases e : y = a
    · subst e
      have : lsum l (fun x => if x = y then 0 else f x) = lsum l f := lsum_congr fun x hx => by
        have : x ≠ y := fun e => hy (e ▸ hx)
        simp [this]
      rw [this]; simp
    · have ha' : a ∈ l := by
        rcases List.mem_cons.1 ha with h | h
        · exact absurd h.symm e
        · exact h
      rw [ih (List.nodup_cons.1 hl).2 ha']
      simp [e]; omega

theorem lsum_map (l : List β) (g : β → α) (f : α → Nat) :
    lsum (l.map g) f = lsum l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

end sums

/-! ### Sums over directions -/

/-- Sum over all directions `Fin n`. -/
def fs {n : Nat} (f : Fin n → Nat) : Nat := lsum (List.finRange n) f

section fsums
variable {n : Nat}

theorem fin_nodup : (List.finRange n).Nodup := List.nodup_finRange n
theorem fin_mem (a : Fin n) : a ∈ List.finRange n := List.mem_finRange a

theorem fs_add (f g : Fin n → Nat) : fs (fun x => f x + g x) = fs f + fs g := lsum_add _ f g
theorem fs_le {f g : Fin n → Nat} (h : ∀ x, f x ≤ g x) : fs f ≤ fs g :=
  lsum_le fun x _ => h x
theorem fs_congr {f g : Fin n → Nat} (h : ∀ x, f x = g x) : fs f = fs g :=
  lsum_congr fun x _ => h x
theorem fs_mul (c : Nat) (f : Fin n → Nat) : fs (fun x => c * f x) = c * fs f := lsum_mul _ c f
theorem fs_const (c : Nat) : fs (fun _ : Fin n => c) = n * c := by
  unfold fs; rw [lsum_const, List.length_finRange]
theorem fs_comm (f : Fin n → Fin n → Nat) :
    fs (fun a => fs (fun b => f a b)) = fs (fun b => fs (fun a => f a b)) := lsum_comm _ _ f
theorem le_fs (f : Fin n → Nat) (a : Fin n) : f a ≤ fs f := le_lsum (fin_mem a)
theorem fs_single {f : Fin n → Nat} (a : Fin n) (h : ∀ x, x ≠ a → f x = 0) : fs f = f a :=
  lsum_single fin_nodup (fin_mem a) fun x _ => h x
theorem fs_split (f : Fin n → Nat) (a : Fin n) :
    fs f = f a + fs (fun x => if x = a then 0 else f x) := lsum_split fin_nodup (fin_mem a) f

/-- An indicator concentrated at one direction. -/
theorem fs_ind (P : Prop) [Decidable P] (d : Fin n) (g : Fin n → Nat) :
    fs (fun c => g c * (if P ∧ c = d then 1 else 0)) = if P then g d else 0 := by
  rw [fs_single d (fun x hx => by simp [hx])]
  by_cases hP : P <;> simp [hP]

theorem fs_eq_count (w : Fin n) : fs (fun c => if c = w then 1 else 0) = 1 := by
  rw [fs_single w (fun x hx => by simp [hx])]; simp

end fsums

/-! ### Step 1: the local inequality at one site -/

theorem mul_charge {r s u v : Nat} (h : r + s ≤ u + v + 2) : r * s ≤ r * u + s * v + r + s := by
  by_cases hs : s ≤ u + 1
  · have := Nat.mul_le_mul_left r hs
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  · have hr : r ≤ v + 1 := by omega
    have := Nat.mul_le_mul_right s hr
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm v s] at this
    omega

section step1
variable {n : Nat} {τ : Type}

/-- Mass of type `σ` at the site: the sum of `r a` over directions `a` of type `σ`. -/
def tm (t : Fin n → τ) (r : Fin n → Nat) (σ : τ) : Nat := fs (fun a => if t a = σ then r a else 0)

/-- **Step 1.** The local inequality at one site. -/
theorem step1 (r : Fin n → Nat) (u : Fin n → Fin n → Nat) (t : Fin n → τ)
    (F : Fin n → Fin n → Prop) (B L : Nat) (τ0 : τ)
    (hrow : ∀ a, r a + fs (fun b => if b = a then 0 else u a b) ≤ B)
    (hF : ∀ a, fs (fun b => if F a b then 1 else 0) ≤ 4)
    (hsum : fs r = 2 * L)
    (hcap : ∀ σ, tm t r σ ≤ L)
    (hτ0 : (∀ σ, tm t r σ ≠ L) ∨ tm t r τ0 = L)
    (hex : ∀ a b, t a ≠ t b → 0 < r a → 0 < r b →
      ((∀ σ, tm t r σ ≠ L) ∨ t a = τ0 ∨ t b = τ0) → ¬ F a b → ¬ F b a →
      r a + r b ≤ u a b + u b a + 2) :
    L ≤ 10 * B + 4 * n := by
  let C : Fin n → Fin n → Prop := fun a b =>
    t a ≠ t b ∧ ((∀ σ, tm t r σ ≠ L) ∨ t a = τ0 ∨ t b = τ0)
  have split : ∀ σ : τ, fs r = tm t r σ + fs (fun b => if t b = σ then 0 else r b) := by
    intro σ; unfold tm; rw [← fs_add]; apply fs_congr; intro b
    by_cases e : t b = σ <;> simp [e]
  -- every direction sees compared mass at least L
  have lower : ∀ a, L ≤ fs (fun b => if C a b then r b else 0) := by
    intro a
    rcases hτ0 with hno | htight
    · have := split (t a); have := hcap (t a)
      have : fs (fun b => if t b = t a then 0 else r b) ≤
          fs (fun b => if C a b then r b else 0) := by
        apply fs_le; intro b
        by_cases e : t b = t a
        · simp [e]
        · have hc : C a b := ⟨fun h => e h.symm, Or.inl hno⟩
          simp [e, hc]
      omega
    · by_cases ha : t a = τ0
      · have := split τ0
        have : fs (fun b => if t b = τ0 then 0 else r b) ≤
            fs (fun b => if C a b then r b else 0) := by
          apply fs_le; intro b
          by_cases e : t b = τ0
          · simp [e]
          · have hc : C a b := ⟨by rw [ha]; exact fun h => e h.symm, Or.inr (Or.inl ha)⟩
            simp [e, hc]
        omega
      · have : tm t r τ0 ≤ fs (fun b => if C a b then r b else 0) := by
          unfold tm; apply fs_le; intro b
          by_cases e : t b = τ0
          · have hc : C a b := ⟨by rw [e]; exact ha, Or.inr (Or.inr e)⟩
            simp [e, hc]
          · simp [e]
        omega
  have hrB : ∀ a, r a ≤ B := fun a => by have := hrow a; omega
  -- the charge owned by direction a for the ordered pair (a, b)
  let G : Fin n → Fin n → Nat := fun a b =>
    B * r a * (if F a b then 1 else 0) + r a * (if b = a then 0 else u a b) + r a
  have point : ∀ a b, r a * (if C a b then r b else 0) ≤ G a b + G b a := by
    intro a b
    by_cases hC : C a b
    · rw [if_pos hC]
      have hab : a ≠ b := fun e => hC.1 (e ▸ rfl)
      by_cases f1 : F a b
      · have := Nat.mul_le_mul_left (r a) (hrB b)
        simp only [G, if_pos f1, Nat.mul_one]
        rw [Nat.mul_comm B (r a)]; omega
      by_cases f2 : F b a
      · have := Nat.mul_le_mul_right (r b) (hrB a)
        simp only [G, if_pos f2, Nat.mul_one]; omega
      by_cases ra : r a = 0
      · simp [ra]
      by_cases rb : r b = 0
      · simp [rb]
      have := mul_charge (hex a b hC.1 (by omega) (by omega) hC.2 f1 f2)
      simp only [G, if_neg f1, if_neg f2, if_neg (Ne.symm hab), if_neg hab, Nat.mul_zero]
      omega
    · simp [hC]
  have rowG : ∀ a, fs (fun b => G a b) ≤ 5 * (B * r a) + n * r a := by
    intro a
    have e : fs (fun b => G a b) = B * r a * fs (fun b => if F a b then 1 else 0) +
        r a * fs (fun b => if b = a then 0 else u a b) + n * r a := by
      simp only [G]; rw [fs_add, fs_add, fs_mul, fs_mul, fs_const]
    rw [e]
    have k1 := Nat.mul_le_mul_left (B * r a) (hF a)
    have k2 := Nat.mul_le_mul_left (r a) (show fs (fun b => if b = a then 0 else u a b) ≤ B by
      have := hrow a; omega)
    rw [Nat.mul_comm (r a) B] at k2
    omega
  have up : fs (fun a => fs (fun b => r a * (if C a b then r b else 0))) ≤
      2 * (5 * (B * fs r) + n * fs r) := by
    calc fs (fun a => fs (fun b => r a * (if C a b then r b else 0)))
        ≤ fs (fun a => fs (fun b => G a b + G b a)) := fs_le fun a => fs_le fun b => point a b
      _ = fs (fun a => fs (fun b => G a b)) + fs (fun a => fs (fun b => G b a)) := by
          rw [← fs_add]; apply fs_congr; intro a; rw [fs_add]
      _ = 2 * fs (fun a => fs (fun b => G a b)) := by
          rw [fs_comm (fun a b => G b a)]; omega
      _ ≤ 2 * fs (fun a => 5 * (B * r a) + n * r a) := Nat.mul_le_mul_left 2 (fs_le rowG)
      _ = 2 * (5 * (B * fs r) + n * fs r) := by rw [fs_add, fs_mul, fs_mul, fs_mul]
  have low : L * fs r ≤ fs (fun a => fs (fun b => r a * (if C a b then r b else 0))) := by
    rw [← fs_mul]
    apply fs_le; intro a
    rw [fs_mul, Nat.mul_comm L (r a)]
    exact Nat.mul_le_mul_left (r a) (lower a)
  rw [hsum] at up low
  by_cases hL : L = 0
  · omega
  have key : L * (2 * L) ≤ (2 * (5 * B + n)) * (2 * L) := by
    have : 2 * (5 * (B * (2 * L)) + n * (2 * L)) = (2 * (5 * B + n)) * (2 * L) := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
    omega
  have := Nat.le_of_mul_le_mul_right key (by omega)
  omega

end step1

/-- **Control (i).** Without the cap on type mass Step 1 fails: n = 40, B = 17,
one type, every `r a = 17`, `u = 0`, no forbidden labels, so `L = 340 > 330`. -/
theorem control_no_type_cap :
    ∃ (r : Fin 40 → Nat) (u : Fin 40 → Fin 40 → Nat) (t : Fin 40 → Unit)
      (F : Fin 40 → Fin 40 → Prop) (B L : Nat) (τ0 : Unit),
      (∀ a, r a + fs (fun b => if b = a then 0 else u a b) ≤ B) ∧
      (∀ a, fs (fun b => if F a b then 1 else 0) ≤ 4) ∧
      fs r = 2 * L ∧
      ((∀ σ, tm t r σ ≠ L) ∨ tm t r τ0 = L) ∧
      (∀ a b, t a ≠ t b → 0 < r a → 0 < r b →
        ((∀ σ, tm t r σ ≠ L) ∨ t a = τ0 ∨ t b = τ0) → ¬ F a b → ¬ F b a →
        r a + r b ≤ u a b + u b a + 2) ∧
      ¬ (∀ σ, tm t r σ ≤ L) ∧
      ¬ (L ≤ 10 * B + 4 * 40) := by
  have h680 : fs (fun _ : Fin 40 => 17) = 680 := by rw [fs_const]
  have htm : ∀ σ : Unit, tm (fun _ : Fin 40 => ()) (fun _ => 17) σ = 680 := by
    intro σ; unfold tm; simp only [if_pos (Subsingleton.elim _ _)]; exact h680
  refine ⟨fun _ => 17, fun _ _ => 0, fun _ => (), fun _ _ => False, 17, 340, (), ?_, ?_, ?_, ?_,
    ?_, ?_, by decide⟩
  · intro a; simp [fs_const]
  · intro a; simp [fs_const]
  · exact h680
  · left; intro σ; rw [htm]; decide
  · intro a b h; exact absurd rfl h
  · intro h; have := h (); rw [htm] at this; omega

/-! ### Eligibility without `sameType`

`Elig` has every field of `SnakeReturnArm.Hyp` except `sameType`, which is the
conclusion wanted here.  The two lemmas below are the merged proofs of
`leaf_forces_D` and `corner_in_K` with `Hyp` replaced by `Elig`; they never used
`sameType`. -/

structure Elig {n : Nat} (S T Z D X : Vtx n → Prop) : Prop where
  XS : ∀ v, X v → S v
  Xtwo : ∀ v, X v → ∃ a b, a ≠ b ∧ S (flip v a) ∧ S (flip v b)
  Xle : ∀ v, X v → AtMostTwo S v
  TY : ∀ v, T v → ¬ S v
  Zdef : ∀ v, Z v ↔ (¬ S v ∧ ¬ T v)
  cover1 : ∀ L a b, T L → S (flip L a) → Z (flip L b) → D (flip L a) ∨ D (flip L b)
  XD : ∀ v, X v → ¬ D v
  XnbD : ∀ v a, X v → S (flip v a) → ¬ D (flip v a)
  degZ : ∀ v, Z v → AtMostTwo Z v

section corner
variable {n : Nat} {S T Z D X : Vtx n → Prop}

theorem Elig.split (h : Elig S T Z D X) (v : Vtx n) (hv : ¬ S v) : T v ∨ Z v := by
  by_cases ht : T v
  · exact Or.inl ht
  · exact Or.inr ((h.Zdef v).2 ⟨hv, ht⟩)

/-- Leaf step of the paper's proof of (7): if `A ∈ X`, `y = A + e ∈ Z` and the
leaf `y + c` lies in `T` with `A + c ∈ S`, then `y ∈ D`. -/
theorem Elig.leaf_forces_D (h : Elig S T Z D X) {A : Vtx n} {e c : Fin n} (hA : X A)
    (hc : S (flip A c)) (hy : Z (flip A e)) (hL : T (flip (flip A e) c)) : D (flip A e) := by
  have h1 := h.cover1 (flip (flip A e) c) e c hL (by
    have : flip (flip (flip A e) c) e = flip A c := by flipeq
    rw [this]; exact hc) (by
    have : flip (flip (flip A e) c) c = flip A e := by flipeq
    rw [this]; exact hy)
  have e1 : flip (flip (flip A e) c) e = flip A c := by flipeq
  have e2 : flip (flip (flip A e) c) c = flip A e := by flipeq
  rw [e1, e2] at h1
  rcases h1 with h1 | h1
  · exact absurd h1 (h.XnbD A c hA hc)
  · exact h1

/-- **(A)** Implication (7) of arXiv:2612.22880v1 with `K = T ∪ (D ∩ Z)`:
two vertices `A = x + a`, `B = x + b` of X with different types, `b ∉ F(A)`,
`a ∉ F(B)`, have their second common neighbour `x + a + b` in K. -/
theorem Elig.corner_in_K (h : Elig S T Z D X) {x : Vtx n} {a b : Fin n}
    (hA : X (flip x a)) (hB : X (flip x b))
    (hdiff : ¬ ∀ c, (S (flip (flip x a) c) ↔ S (flip (flip x b) c)))
    (hbA : ¬ F S (flip x a) b) (haB : ¬ F S (flip x b) a) :
    K T Z D (flip (flip x a) b) := by
  -- y = A + b = B + a
  have hyB : flip (flip x a) b = flip (flip x b) a := by flipeq
  -- a direction is "good" if its leaf at y is in Y, and a T-leaf forces y ∈ D
  let good : Fin n → Prop := fun c =>
    ¬ S (flip (flip (flip x a) b) c) ∧
      (T (flip (flip (flip x a) b) c) → Z (flip (flip x a) b) → D (flip (flip x a) b))
  have goodA : ∀ c, S (flip (flip x a) c) → good c := by
    intro c hc
    refine ⟨?_, fun hL hy => Elig.leaf_forces_D h hA hc hy hL⟩
    have : flip (flip (flip x a) b) c = flip (flip (flip x a) c) b := by flipeq
    rw [this]
    exact fun hs => hbA (Or.inr ⟨c, hc, hs⟩)
  have goodB : ∀ c, S (flip (flip x b) c) → good c := by
    intro c hc
    show ¬ S (flip (flip (flip x a) b) c) ∧
      (T (flip (flip (flip x a) b) c) → Z (flip (flip x a) b) → D (flip (flip x a) b))
    rw [hyB]
    refine ⟨?_, fun hL hy => Elig.leaf_forces_D h hB hc hy hL⟩
    have : flip (flip (flip x b) a) c = flip (flip (flip x b) c) a := by flipeq
    rw [this]
    exact fun hs => haB (Or.inr ⟨c, hc, hs⟩)
  -- three distinct good directions
  have three : ∃ c1 c2 c3, c1 ≠ c2 ∧ c1 ≠ c3 ∧ c2 ≠ c3 ∧ good c1 ∧ good c2 ∧ good c3 := by
    obtain ⟨a1, a2, ha12, ha1, ha2⟩ := h.Xtwo _ hA
    obtain ⟨b1, b2, hb12, hb1, hb2⟩ := h.Xtwo _ hB
    apply Classical.byContradiction
    intro hno
    apply hdiff
    intro c
    constructor
    · intro hc
      apply Classical.byContradiction
      intro hc'
      apply hno
      refine ⟨c, b1, b2, ?_, ?_, hb12, goodA c hc, goodB b1 hb1, goodB b2 hb2⟩
      · intro e; subst e; exact hc' hb1
      · intro e; subst e; exact hc' hb2
    · intro hc
      apply Classical.byContradiction
      intro hc'
      apply hno
      refine ⟨a1, a2, c, ha12, ?_, ?_, goodA a1 ha1, goodA a2 ha2, goodB c hc⟩
      · intro e; subst e; exact hc' ha1
      · intro e; subst e; exact hc' ha2
  obtain ⟨c1, c2, c3, h12, h13, h23, g1, g2, g3⟩ := three
  have hyS : ¬ S (flip (flip x a) b) := fun hs => hbA (Or.inl hs)
  rcases h.split _ hyS with hT | hZ
  · exact Or.inl hT
  · -- y ∈ Z: some leaf is not in Z, hence in T
    refine Or.inr ⟨?_, hZ⟩
    have leafT : ∀ c, good c → ¬ Z (flip (flip (flip x a) b) c) → D (flip (flip x a) b) := by
      intro c gc hz
      rcases h.split _ gc.1 with hT' | hZ'
      · exact gc.2 hT' hZ
      · exact absurd hZ' hz
    by_cases z1 : Z (flip (flip (flip x a) b) c1)
    · by_cases z2 : Z (flip (flip (flip x a) b) c2)
      · by_cases z3 : Z (flip (flip (flip x a) b) c3)
        · rcases h.degZ _ hZ c1 c2 c3 z1 z2 z3 with e | e | e
          · exact absurd e h12
          · exact absurd e h13
          · exact absurd e h23
        · exact leafT c3 g3 z3
      · exact leafT c2 g2 z2
    · exact leafT c1 g1 z1

end corner

/-! ### Step 2: the exchange argument on the whole cube -/

section global
variable {n : Nat}

/-- The type of a vertex: its set of S-directions. -/
def ty (S : Vtx n → Prop) (v : Vtx n) : Fin n → Prop := fun c => S (flip v c)

theorem ty_ne_iff {S : Vtx n → Prop} {v w : Vtx n} :
    ty S v ≠ ty S w ↔ ¬ ∀ c, (S (flip v c) ↔ S (flip w c)) := by
  constructor
  · intro h hall; exact h (funext fun c => propext (hall c))
  · intro h e; apply h; intro c
    have := congrFun e c
    simp only [ty] at this; rw [this]

theorem flip_flip (v : Vtx n) (c : Fin n) : flip (flip v c) c = v := by flipeq
theorem flip_inj {u w : Vtx n} {c : Fin n} (h : flip u c = flip w c) : u = w := by
  rw [← flip_flip u c, h, flip_flip]
theorem flip_dir_inj {v : Vtx n} {c d : Fin n} (h : flip v c = flip v d) : c = d :=
  Classical.byContradiction fun hne => flip_ne v hne h
theorem flip_two_ne {x : Vtx n} {a b : Fin n} (hab : a ≠ b) : flip (flip x a) b ≠ x := by
  intro e
  have := congrFun e a
  simp [SnakeReturnArm.flip, hab] at this

/-- Load at site `x`, each row `x + c` weighted by `w (x + c)`. -/
def wmass (w : Vtx n → Nat) (p : Vtx n → Fin n → Nat) (x : Vtx n) : Nat :=
  fs (fun c => w (flip x c) * p (flip x c) c)

/-- Unit weight. -/
def one : Vtx n → Nat := fun _ => 1

/-- Indicator of the rows of type `σ`. -/
def tind (S : Vtx n → Prop) (σ : Fin n → Prop) (v : Vtx n) : Nat := if ty S v = σ then 1 else 0

/-- Sum of squares of the array over the rows `E`. -/
def pot (E : List (Vtx n)) (p : Vtx n → Fin n → Nat) : Nat :=
  lsum E (fun v => fs (fun c => p v c * p v c))

/-- Feasible arrays: `p v c` is the load that row `v` puts on site `v + c`. Rows
are the endpoints `E`, sites lie in K, every row carries `B`, every site carries an
even total `2 L_x`, and each type carries at most `L_x` there. -/
structure Feas (S T Z D : Vtx n → Prop) (E : List (Vtx n)) (B : Nat)
    (p : Vtx n → Fin n → Nat) : Prop where
  supp : ∀ v c, p v c ≠ 0 → v ∈ E ∧ K T Z D (flip v c)
  row : ∀ v ∈ E, fs (p v) = B
  even : ∀ x, ∃ L, wmass one p x = 2 * L
  cap : ∀ x σ, 2 * wmass (tind S σ) p x ≤ wmass one p x

theorem wmass_lin (w : Vtx n → Nat) {p q d i : Vtx n → Fin n → Nat}
    (h : ∀ v c, q v c + d v c = p v c + i v c) (x : Vtx n) :
    wmass w q x + wmass w d x = wmass w p x + wmass w i x := by
  unfold wmass; rw [← fs_add, ← fs_add]; apply fs_congr; intro c
  rw [← Nat.mul_add, ← Nat.mul_add, h]

theorem wmass_add (w : Vtx n → Nat) (p q : Vtx n → Fin n → Nat) (x : Vtx n) :
    wmass w (fun v c => p v c + q v c) x = wmass w p x + wmass w q x := by
  unfold wmass; rw [← fs_add]; apply fs_congr; intro c; rw [Nat.mul_add]

/-- The load of a single unit entry `(V, d)` seen from site `x'`. -/
theorem wmass_pt (w : Vtx n → Nat) {x V : Vtx n} {d : Fin n} (hV : V = flip x d) (x' : Vtx n) :
    wmass w (fun v c => if v = V ∧ c = d then 1 else 0) x' = if x' = x then w V else 0 := by
  unfold wmass
  rw [fs_single d (fun c hc => by simp [hc])]
  by_cases e : x' = x
  · subst e; simp [hV]
  · have : flip x' d ≠ V := fun h => e (flip_inj (h.trans hV))
    simp [e, this]

theorem fs_ind' (P : Prop) [Decidable P] (d : Fin n) (k : Nat) :
    fs (fun c => if P ∧ c = d then k else 0) = if P then k else 0 := by
  rw [fs_single d (fun x hx => by simp [hx])]
  by_cases hP : P <;> simp [hP]

/-- Total of `f` over rows `E` and all directions. -/
def tot (E : List (Vtx n)) (f : Vtx n → Fin n → Nat) : Nat := lsum E (fun v => fs (f v))

theorem tot_add (E : List (Vtx n)) (f g : Vtx n → Fin n → Nat) :
    tot E (fun v c => f v c + g v c) = tot E f + tot E g := by
  unfold tot; rw [← lsum_add]; apply lsum_congr; intro v _; exact fs_add _ _

theorem tot_mul (E : List (Vtx n)) (k : Nat) (f : Vtx n → Fin n → Nat) :
    tot E (fun v c => k * f v c) = k * tot E f := by
  unfold tot; rw [← lsum_mul]; apply lsum_congr; intro v _; exact fs_mul _ _

theorem tot_congr (E : List (Vtx n)) {f g : Vtx n → Fin n → Nat} (h : ∀ v c, f v c = g v c) :
    tot E f = tot E g := by
  unfold tot; apply lsum_congr; intro v _; exact fs_congr (h v)

theorem tot_pt {E : List (Vtx n)} (hE : E.Nodup) {V : Vtx n} (hV : V ∈ E) (d : Fin n)
    (g : Vtx n → Fin n → Nat) :
    tot E (fun v c => g v c * (if v = V ∧ c = d then 1 else 0)) = g V d := by
  unfold tot
  rw [lsum_congr (g := fun v => if v = V then g v d else 0) (fun v _ => fs_ind _ d _)]
  rw [lsum_single hE hV (fun v _ hv => by simp [hv])]
  simp

/-- **The move.** At site `x`, rows `A = x + a` and `B' = x + b` of different
types each shift one unit to the corner `y = x + a + b ∈ K`.  If no type other than
theirs is tight at `x`, the array stays feasible; if `r + s > u + v + 2` the sum of
squares drops. -/
theorem move {S T Z D : Vtx n → Prop} {E : List (Vtx n)} {B : Nat} {p : Vtx n → Fin n → Nat}
    (hp : Feas S T Z D E B p) (hE : E.Nodup) {x : Vtx n} {a b : Fin n} (hab : a ≠ b)
    (ra : p (flip x a) a ≠ 0) (rb : p (flip x b) b ≠ 0)
    (hty : ty S (flip x a) ≠ ty S (flip x b))
    (hK : K T Z D (flip (flip x a) b))
    (hcmp : ∀ σ, σ ≠ ty S (flip x a) → σ ≠ ty S (flip x b) →
      2 * wmass (tind S σ) p x ≠ wmass one p x)
    (hgt : p (flip x a) b + p (flip x b) a + 2 < p (flip x a) a + p (flip x b) b) :
    ∃ q, Feas S T Z D E B q ∧ pot E q < pot E p := by
  have hy : flip (flip x b) a = flip (flip x a) b := by flipeq
  have hxy : flip (flip x a) b ≠ x := flip_two_ne hab
  have eA : flip x a = flip (flip (flip x a) b) b := (flip_flip _ b).symm
  have eB : flip x b = flip (flip (flip x a) b) a := by rw [← hy, flip_flip]
  generalize flip (flip x a) b = y at hK hxy eA eB hy
  generalize hA : flip x a = A at *
  generalize hB : flip x b = Bv at *
  have hAB : A ≠ Bv := fun e => hab (flip_dir_inj (hA.trans (e.trans hB.symm)))
  have hAE : A ∈ E := (hp.supp _ _ ra).1
  have hBE : Bv ∈ E := (hp.supp _ _ rb).1
  let I1 : Vtx n → Fin n → Nat := fun v c => if v = A ∧ c = a then 1 else 0
  let I2 : Vtx n → Fin n → Nat := fun v c => if v = Bv ∧ c = b then 1 else 0
  let J1 : Vtx n → Fin n → Nat := fun v c => if v = A ∧ c = b then 1 else 0
  let J2 : Vtx n → Fin n → Nat := fun v c => if v = Bv ∧ c = a then 1 else 0
  let q : Vtx n → Fin n → Nat := fun v c => p v c + (J1 v c + J2 v c) - (I1 v c + I2 v c)
  have cases3 : ∀ v c, (I1 v c + I2 v c = 0 ∧ J1 v c + J2 v c = 0) ∨
      (I1 v c + I2 v c = 1 ∧ J1 v c + J2 v c = 0 ∧ 1 ≤ p v c) ∨
      (I1 v c + I2 v c = 0 ∧ J1 v c + J2 v c = 1) := by
    intro v c
    by_cases hvA : v = A
    · subst hvA
      by_cases hca : c = a
      · subst hca; right; left
        simp [I1, I2, J1, J2, hAB, hab]; omega
      · by_cases hcb : c = b
        · subst hcb; right; right; simp [I1, I2, J1, J2, hAB, hca]
        · left; simp [I1, I2, J1, J2, hAB, hca, hcb]
    · by_cases hvB : v = Bv
      · subst hvB
        by_cases hcb : c = b
        · subst hcb; right; left
          simp [I1, I2, J1, J2, hvA, Ne.symm hab]; omega
        · by_cases hca : c = a
          · subst hca; right; right; simp [I1, I2, J1, J2, hvA, hcb]
          · left; simp [I1, I2, J1, J2, hvA, hca, hcb]
      · left; simp [I1, I2, J1, J2, hvA, hvB]
  have pt : ∀ v c, q v c + (I1 v c + I2 v c) = p v c + (J1 v c + J2 v c) := by
    intro v c
    rcases cases3 v c with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ <;> simp only [q] <;> omega
  have sq : ∀ v c, q v c * q v c + 2 * (p v c * (I1 v c + I2 v c)) =
      p v c * p v c + (I1 v c + I2 v c) + 2 * (p v c * (J1 v c + J2 v c)) + (J1 v c + J2 v c) := by
    intro v c
    rcases cases3 v c with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · simp only [q, h1, h2]; simp
    · obtain ⟨m, hm⟩ : ∃ m, p v c = m + 1 := ⟨p v c - 1, by omega⟩
      have hq : q v c = m := by simp only [q]; omega
      rw [hq, h1, h2, hm]
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_zero]; omega
    · have hq : q v c = p v c + 1 := by simp only [q]; omega
      rw [hq, h1, h2]
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_zero]; omega
  -- unit sums along rows
  have rowI : ∀ v, fs (fun c => I1 v c + I2 v c) = (if v = A then 1 else 0) + (if v = Bv then 1 else 0) := by
    intro v; rw [fs_add]; simp only [I1, I2]; rw [fs_ind', fs_ind']
  have rowJ : ∀ v, fs (fun c => J1 v c + J2 v c) = (if v = A then 1 else 0) + (if v = Bv then 1 else 0) := by
    intro v; rw [fs_add]; simp only [J1, J2]; rw [fs_ind', fs_ind']
  -- unit sums at sites
  have siteI : ∀ w x', wmass w (fun v c => I1 v c + I2 v c) x' =
      (if x' = x then w A else 0) + (if x' = x then w Bv else 0) := by
    intro w x'; rw [wmass_add]; simp only [I1, I2]
    rw [wmass_pt w hA.symm, wmass_pt w hB.symm]
  have siteJ : ∀ w x', wmass w (fun v c => J1 v c + J2 v c) x' =
      (if x' = y then w A else 0) + (if x' = y then w Bv else 0) := by
    intro w x'; rw [wmass_add]; simp only [J1, J2]
    rw [wmass_pt w eA, wmass_pt w eB]
  refine ⟨q, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · -- support
    intro v c hq
    have := pt v c
    by_cases hp0 : p v c = 0
    · have hJ : J1 v c + J2 v c ≠ 0 := by omega
      by_cases h1 : v = A ∧ c = b
      · rcases h1 with ⟨h1, h2⟩
        rw [h1, h2]; refine ⟨hAE, ?_⟩; rw [eA, flip_flip]; exact hK
      · by_cases h2 : v = Bv ∧ c = a
        · rcases h2 with ⟨h1, h2⟩
          rw [h1, h2]; refine ⟨hBE, ?_⟩; rw [eB, flip_flip]; exact hK
        · simp [J1, J2, h1, h2] at hJ
    · exact hp.supp v c hp0
  · -- rows
    intro v hv
    have e := fs_add (q v) (fun c => I1 v c + I2 v c)
    rw [fs_congr (pt v), fs_add, rowI, rowJ] at e
    have := hp.row v hv
    omega
  · -- parity
    intro x'
    obtain ⟨L, hL⟩ := hp.even x'
    have e := wmass_lin one pt x'
    rw [siteI, siteJ] at e
    simp only [one] at e
    refine ⟨L + (if x' = y then 1 else 0) - (if x' = x then 1 else 0), ?_⟩
    by_cases h1 : x' = x
    · subst h1; simp [hxy.symm] at e ⊢; omega
    · by_cases h2 : x' = y
      · subst h2; simp [h1] at e ⊢; omega
      · simp [h1, h2] at e ⊢; omega
  · -- type caps
    intro x' σ
    have em := wmass_lin one pt x'
    have et := wmass_lin (tind S σ) pt x'
    rw [siteI, siteJ] at em et
    simp only [one] at em
    have c0 := hp.cap x' σ
    obtain ⟨L, hL⟩ := hp.even x'
    have hle : tind S σ A + tind S σ Bv ≤ 1 := by
      unfold tind
      by_cases e1 : ty S A = σ
      · have : ¬ ty S Bv = σ := fun e2 => hty (e1.trans e2.symm)
        simp [e1, this]
      · by_cases e2 : ty S Bv = σ <;> simp [e1, e2]
    by_cases h1 : x' = x
    · subst h1
      simp [hxy.symm] at em et
      by_cases h0 : tind S σ A + tind S σ Bv = 0
      · have n1 : σ ≠ ty S A := by
          intro e; subst e; simp [tind] at h0
        have n2 : σ ≠ ty S Bv := by
          intro e; subst e; simp [tind] at h0
        have := hcmp σ n1 n2
        omega
      · omega
    · by_cases h2 : x' = y
      · subst h2; simp [h1] at em et; omega
      · simp [h1, h2] at em et; omega
  · -- potential
    have key : tot E (fun v c => q v c * q v c) + 2 * tot E (fun v c => p v c * (I1 v c + I2 v c)) =
        tot E (fun v c => p v c * p v c) + tot E (fun v c => I1 v c + I2 v c) +
        2 * tot E (fun v c => p v c * (J1 v c + J2 v c)) + tot E (fun v c => J1 v c + J2 v c) := by
      rw [← tot_mul, ← tot_mul, ← tot_add, ← tot_add, ← tot_add, ← tot_add]
      exact tot_congr E sq
    have d1 : tot E (fun v c => p v c * (I1 v c + I2 v c)) = p A a + p Bv b := by
      simp only [Nat.mul_add]; rw [tot_add]; simp only [I1, I2]
      rw [tot_pt hE hAE, tot_pt hE hBE]
    have d2 : tot E (fun v c => p v c * (J1 v c + J2 v c)) = p A b + p Bv a := by
      simp only [Nat.mul_add]; rw [tot_add]; simp only [J1, J2]
      rw [tot_pt hE hAE, tot_pt hE hBE]
    have d3 : tot E (fun v c => I1 v c + I2 v c) = 2 := by
      rw [tot_add]; simp only [I1, I2]
      have h1 := tot_pt hE hAE a (fun _ _ => 1)
      have h2 := tot_pt hE hBE b (fun _ _ => 1)
      simp only [Nat.one_mul] at h1 h2
      rw [h1, h2]
    have d4 : tot E (fun v c => J1 v c + J2 v c) = 2 := by
      rw [tot_add]; simp only [J1, J2]
      have h1 := tot_pt hE hAE b (fun _ _ => 1)
      have h2 := tot_pt hE hBE a (fun _ _ => 1)
      simp only [Nat.one_mul] at h1 h2
      rw [h1, h2]
    rw [d1, d2, d3, d4] at key
    show tot E (fun v c => q v c * q v c) < tot E (fun v c => p v c * p v c)
    omega

/-- A minimizer exists by induction on the value. -/
theorem exists_min {α : Type} (P : α → Prop) (f : α → Nat) (h : ∃ a, P a) :
    ∃ a, P a ∧ ∀ b, P b → f a ≤ f b := by
  obtain ⟨a, ha⟩ := h
  suffices ∀ N, ∀ a, P a → f a ≤ N → ∃ m, P m ∧ ∀ b, P b → f m ≤ f b from
    this (f a) a ha (Nat.le_refl _)
  intro N
  induction N with
  | zero => intro a ha h0; exact ⟨a, ha, fun b _ => by omega⟩
  | succ N ih =>
    intro a ha hle
    by_cases hc : ∃ b, P b ∧ f b < f a
    · obtain ⟨b, hb, hlt⟩ := hc; exact ih b hb (by omega)
    · exact ⟨a, ha, fun b hb => Nat.le_of_not_lt fun hlt => hc ⟨b, hb, hlt⟩⟩


/-- At most four forbidden labels at a vertex of `X0`, from the S-degree bound at
`A` and at its two S-neighbours. -/
theorem F_count {S T Z D X0 : Vtx n → Prop} (h : Elig S T Z D X0)
    (degS : ∀ v, S v → AtMostTwo S v) {A : Vtx n} (hA : X0 A) :
    fs (fun c => if F S A c then 1 else 0) ≤ 4 := by
  obtain ⟨a1, a2, h12, s1, s2⟩ := h.Xtwo A hA
  let other : Fin n → Fin n := fun d =>
    if hh : ∃ c, c ≠ d ∧ S (flip (flip A d) c) then Classical.choose hh else d
  have oth : ∀ d c, S (flip A d) → S (flip (flip A d) c) → c = d ∨ c = other d := by
    intro d c hd hc
    by_cases e : c = d
    · exact Or.inl e
    · have hh : ∃ c, c ≠ d ∧ S (flip (flip A d) c) := ⟨c, e, hc⟩
      have spec := Classical.choose_spec hh
      have hback : S (flip (flip A d) d) := by rw [flip_flip]; exact h.XS A hA
      rcases degS _ hd d (Classical.choose hh) c hback spec.2 hc with e1 | e1 | e1
      · exact absurd e1.symm spec.1
      · exact absurd e1.symm e
      · right; simp only [other, dif_pos hh]; exact e1.symm
  have four : ∀ c, F S A c → c = a1 ∨ c = a2 ∨ c = other a1 ∨ c = other a2 := by
    intro c hc
    rcases hc with hc | ⟨d, hd, hdc⟩
    · rcases dir_of_two (h.Xle A hA) h12 s1 s2 hc with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
    · rcases dir_of_two (h.Xle A hA) h12 s1 s2 hd with e | e
      · subst e
        rcases oth d c hd hdc with e | e
        · exact Or.inl e
        · exact Or.inr (Or.inr (Or.inl e))
      · subst e
        rcases oth d c hd hdc with e | e
        · exact Or.inr (Or.inl e)
        · exact Or.inr (Or.inr (Or.inr e))
  have hle : fs (fun c => if F S A c then 1 else 0) ≤
      fs (fun c => (if c = a1 then 1 else 0) + (if c = a2 then 1 else 0) +
        (if c = other a1 then 1 else 0) + (if c = other a2 then 1 else 0)) := by
    apply fs_le; intro c
    by_cases hc : F S A c
    · rw [if_pos hc]
      rcases four c hc with e | e | e | e
      · have : (if c = a1 then 1 else 0) = 1 := if_pos e
        omega
      · have : (if c = a2 then 1 else 0) = 1 := if_pos e
        omega
      · have : (if c = other a1 then 1 else 0) = 1 := if_pos e
        omega
      · have : (if c = other a2 then 1 else 0) = 1 := if_pos e
        omega
    · simp [hc]
  rw [fs_add, fs_add, fs_add, fs_eq_count, fs_eq_count, fs_eq_count, fs_eq_count] at hle
  exact hle

/-- Three distinct types carry at most the total mass. -/
theorem tm_three {τ : Type} (t : Fin n → τ) (r : Fin n → Nat) {σ1 σ2 σ3 : τ}
    (h12 : σ1 ≠ σ2) (h13 : σ1 ≠ σ3) (h23 : σ2 ≠ σ3) :
    tm t r σ1 + tm t r σ2 + tm t r σ3 ≤ fs r := by
  unfold tm; rw [← fs_add, ← fs_add]; apply fs_le; intro c
  by_cases e1 : t c = σ1
  · have : ¬ t c = σ2 := fun e => h12 (e1.symm.trans e)
    have : ¬ t c = σ3 := fun e => h13 (e1.symm.trans e)
    simp [*]
  · by_cases e2 : t c = σ2
    · have : ¬ t c = σ3 := fun e => h23 (e2.symm.trans e)
      simp [*, Ne.symm h12]
    · by_cases e3 : t c = σ3 <;> simp [*, Ne.symm h13, Ne.symm h23]

theorem tm_ge {τ : Type} (t : Fin n → τ) (r : Fin n → Nat) (b : Fin n) : r b ≤ tm t r (t b) := by
  have := le_fs (fun a => if t a = t b then r a else 0) b
  simp only [if_pos rfl] at this
  exact this

/-- **Per-site bound.** At an array of least sum of squares, every site carries at
most `2 (10 B + 4 n)`. -/
theorem site_bound {S T Z D X0 : Vtx n → Prop} (h : Elig S T Z D X0)
    (degS : ∀ v, S v → AtMostTwo S v) {E : List (Vtx n)} (hE : E.Nodup)
    (hEX : ∀ v ∈ E, X0 v) {B : Nat} {p : Vtx n → Fin n → Nat} (hp : Feas S T Z D E B p)
    (hmin : ∀ q, Feas S T Z D E B q → pot E p ≤ pot E q) (x : Vtx n) :
    wmass one p x ≤ 2 * (10 * B + 4 * n) := by
  obtain ⟨L, hL⟩ := hp.even x
  let r : Fin n → Nat := fun c => p (flip x c) c
  let u : Fin n → Fin n → Nat := fun a b => p (flip x a) b
  let t : Fin n → (Fin n → Prop) := fun c => ty S (flip x c)
  let Fr : Fin n → Fin n → Prop := fun a b => 0 < r a ∧ F S (flip x a) b
  have tm_eq : ∀ σ, tm t r σ = wmass (tind S σ) p x := by
    intro σ; unfold tm wmass; apply fs_congr; intro c
    by_cases e : ty S (flip x c) = σ <;> simp [tind, e, r, t]
  have hsum : fs r = 2 * L := by
    rw [← hL]; unfold wmass; apply fs_congr; intro c; simp [one, r]
  let τ0 : Fin n → Prop :=
    if hh : ∃ σ, tm t r σ = L then Classical.choose hh else fun _ => False
  have hτ0 : (∀ σ, tm t r σ ≠ L) ∨ tm t r τ0 = L := by
    by_cases hh : ∃ σ, tm t r σ = L
    · right; simp only [τ0, dif_pos hh]; exact Classical.choose_spec hh
    · left; intro σ e; exact hh ⟨σ, e⟩
  have rowle : ∀ v, fs (p v) ≤ B := by
    intro v
    by_cases hv : v ∈ E
    · rw [hp.row v hv]; exact Nat.le_refl _
    · have : fs (p v) = 0 := lsum_eq_zero fun c _ =>
        Classical.byContradiction fun hc => hv (hp.supp v c hc).1
      omega
  have hrow : ∀ a, r a + fs (fun b => if b = a then 0 else u a b) ≤ B := by
    intro a
    have := fs_split (p (flip x a)) a
    have := rowle (flip x a)
    simp only [r, u]; omega
  have hF : ∀ a, fs (fun b => @ite Nat (Fr a b) (Classical.propDecidable _) 1 0) ≤ 4 := by
    intro a
    by_cases ra : r a = 0
    · have : fs (fun b => @ite Nat (Fr a b) (Classical.propDecidable _) 1 0) = 0 := lsum_eq_zero fun b _ => by
        have : ¬ Fr a b := fun hf => by have := hf.1; omega
        simp [this]
      omega
    · have hX : X0 (flip x a) := hEX _ (hp.supp _ _ ra).1
      have := F_count h degS hX
      refine Nat.le_trans (fs_le fun b => ?_) this
      by_cases hb : F S (flip x a) b
      · by_cases hf : Fr a b <;> simp [hf, hb]
      · have : ¬ Fr a b := fun hf => hb hf.2
        simp [this, hb]
  have hcap : ∀ σ, tm t r σ ≤ L := by
    intro σ; rw [tm_eq]; have := hp.cap x σ; omega
  have hex : ∀ a b, t a ≠ t b → 0 < r a → 0 < r b →
      ((∀ σ, tm t r σ ≠ L) ∨ t a = τ0 ∨ t b = τ0) → ¬ Fr a b → ¬ Fr b a →
      r a + r b ≤ u a b + u b a + 2 := by
    intro a b hne ra rb cmp nF1 nF2
    apply Classical.byContradiction
    intro hlt
    have hab : a ≠ b := fun e => hne (e ▸ rfl)
    have ra' : p (flip x a) a ≠ 0 := by simp only [r] at ra; omega
    have rb' : p (flip x b) b ≠ 0 := by simp only [r] at rb; omega
    have hA0 : X0 (flip x a) := hEX _ (hp.supp _ _ ra').1
    have hB0 : X0 (flip x b) := hEX _ (hp.supp _ _ rb').1
    have hK := h.corner_in_K hA0 hB0 (ty_ne_iff.1 hne) (fun hf => nF1 ⟨ra, hf⟩)
      (fun hf => nF2 ⟨rb, hf⟩)
    have hcmp : ∀ σ, σ ≠ ty S (flip x a) → σ ≠ ty S (flip x b) →
        2 * wmass (tind S σ) p x ≠ wmass one p x := by
      intro σ h1 h2 e
      rw [hL, ← tm_eq] at e
      have hσ : tm t r σ = L := by omega
      have hτ : tm t r τ0 = L := by
        simp only [τ0, dif_pos (⟨σ, hσ⟩ : ∃ σ, tm t r σ = L)]
        exact Classical.choose_spec (⟨σ, hσ⟩ : ∃ σ, tm t r σ = L)
      rcases cmp with hno | h3 | h3
      · exact hno σ hσ
      · have three : tm t r σ + tm t r (t a) + tm t r (t b) ≤ fs r := tm_three t r h1 h2 hne
        have := tm_ge t r b
        rw [h3] at three
        omega
      · have three : tm t r σ + tm t r (t a) + tm t r (t b) ≤ fs r := tm_three t r h1 h2 hne
        have := tm_ge t r a
        rw [h3] at three
        omega
    obtain ⟨q, hq, hlt'⟩ := move hp hE hab ra' rb' hne hK hcmp (by simp only [r, u] at hlt; omega)
    have := hmin q hq
    omega
  have := step1 r u t Fr B L τ0 hrow hF hsum hcap hτ0 hex
  omega

/-! ### The initial array and the global count -/

/-- Endpoints of a list of pairs. -/
def ends {α : Type} : List (α × α) → List α
  | [] => []
  | e :: P => e.1 :: e.2 :: ends P

theorem ends_length {α : Type} (P : List (α × α)) : (ends P).length = 2 * P.length := by
  induction P with
  | nil => rfl
  | cons e P ih => simp [ends, ih]; omega

theorem mem_ends {α : Type} {P : List (α × α)} {e : α × α} (he : e ∈ P) :
    e.1 ∈ ends P ∧ e.2 ∈ ends P := by
  induction P with
  | nil => simp at he
  | cons f P ih =>
    rcases List.mem_cons.1 he with rfl | h
    · simp [ends]
    · have := ih h; simp [ends, this]

theorem mem_ends_iff {α : Type} {P : List (α × α)} {v : α} :
    v ∈ ends P ↔ ∃ e ∈ P, v = e.1 ∨ v = e.2 := by
  induction P with
  | nil => simp [ends]
  | cons f P ih =>
    simp only [ends, List.mem_cons, ih]
    constructor
    · rintro (h | h | ⟨e, he, h⟩)
      · exact ⟨f, Or.inl rfl, Or.inl h⟩
      · exact ⟨f, Or.inl rfl, Or.inr h⟩
      · exact ⟨e, Or.inr he, h⟩
    · rintro ⟨e, he | he, h⟩
      · subst he; rcases h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨e, he, h⟩)

theorem lsum_ends {α : Type} (P : List (α × α)) (g : α → Nat) :
    lsum (ends P) g = lsum P (fun e => g e.1 + g e.2) := by
  induction P with
  | nil => rfl
  | cons e P ih => simp only [ends, lsum_cons, ih]; omega

theorem nodup_map_inj {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => by simp
  | a :: l, h => by
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_inj hf (List.nodup_cons.1 h).2⟩
    obtain ⟨b, hb, e⟩ := List.mem_map.1 hm
    exact (List.nodup_cons.1 h).1 (hf _ _ e ▸ hb)

/-- The initial array: each pair sends all `B` units of both endpoints to its
meeting site. -/
def init (P : List (Vtx n × Vtx n)) (site : Vtx n × Vtx n → Vtx n) (B : Nat)
    (v : Vtx n) (c : Fin n) : Nat :=
  lsum P (fun e => (if v = e.1 ∧ flip v c = site e then B else 0) +
    (if v = e.2 ∧ flip v c = site e then B else 0))

theorem row_count {v w s : Vtx n} {d : Fin n} (hw : w = flip s d) (B : Nat) :
    fs (fun c => if v = w ∧ flip v c = s then B else 0) = if v = w then B else 0 := by
  have hs : s = flip w d := by rw [hw, flip_flip]
  by_cases e : v = w
  · subst e
    rw [fs_single d (fun c hc => by
      have : flip v c ≠ s := fun h => hc (flip_dir_inj (h.trans hs))
      simp [this])]
    simp [hs]
  · rw [fs_single d (fun c _ => by simp [e])]; simp [e]

theorem site_count (w : Vtx n → Nat) {x V s : Vtx n} {d : Fin n} (hV : V = flip s d) (B : Nat) :
    fs (fun c => w (flip x c) * (if flip x c = V ∧ x = s then B else 0)) =
      if x = s then w V * B else 0 := by
  by_cases e : x = s
  · subst e
    rw [fs_single d (fun c hc => by
      have : flip x c ≠ V := fun h => hc (flip_dir_inj (h.trans hV))
      simp [this])]
    simp [hV]
  · rw [fs_single d (fun c _ => by simp [e])]; simp [e]

theorem wmass_init (w : Vtx n → Nat) {P : List (Vtx n × Vtx n)} {site : Vtx n × Vtx n → Vtx n}
    (hadj : ∀ e ∈ P, (∃ a, e.1 = flip (site e) a) ∧ (∃ b, e.2 = flip (site e) b))
    (B : Nat) (x : Vtx n) :
    wmass w (init P site B) x = lsum P (fun e => if x = site e then (w e.1 + w e.2) * B else 0) := by
  unfold wmass init
  have : ∀ c, w (flip x c) * lsum P (fun e => (if flip x c = e.1 ∧ flip (flip x c) c = site e
      then B else 0) + (if flip x c = e.2 ∧ flip (flip x c) c = site e then B else 0)) =
      lsum P (fun e => w (flip x c) * (if flip x c = e.1 ∧ x = site e then B else 0) +
        w (flip x c) * (if flip x c = e.2 ∧ x = site e then B else 0)) := by
    intro c; rw [← lsum_mul]; apply lsum_congr; intro e _; rw [flip_flip, Nat.mul_add]
  rw [fs_congr this]
  unfold fs; rw [lsum_comm]
  apply lsum_congr; intro e he
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hadj e he
  rw [lsum_add]
  have k1 := site_count w ha B (x := x)
  have k2 := site_count w hb B (x := x)
  unfold fs at k1 k2
  rw [k1, k2]
  by_cases e' : x = site e <;> simp [e', Nat.add_mul]

/-- **The global count** from an explicit meeting site for each pair. -/
theorem count_with_sites {S T Z D X0 : Vtx n → Prop} (h : Elig S T Z D X0)
    (degS : ∀ v, S v → AtMostTwo S v) (Ks : List (Vtx n)) (hKs : Ks.Nodup)
    (hK : ∀ v, K T Z D v → v ∈ Ks) (P : List (Vtx n × Vtx n)) (hnd : (ends P).Nodup)
    (site : Vtx n × Vtx n → Vtx n)
    (hgood : ∀ e ∈ P, X0 e.1 ∧ X0 e.2 ∧ ty S e.1 ≠ ty S e.2 ∧ K T Z D (site e) ∧
      (∃ a, e.1 = flip (site e) a) ∧ (∃ b, e.2 = flip (site e) b)) :
    P.length ≤ 10 * Ks.length := by
  let k := Ks.length
  let B := 4 * n * k + 1
  let E := ends P
  have hadj : ∀ e ∈ P, (∃ a, e.1 = flip (site e) a) ∧ (∃ b, e.2 = flip (site e) b) :=
    fun e he => (hgood e he).2.2.2.2
  have hEX : ∀ v ∈ E, X0 v := by
    intro v hv
    obtain ⟨e, he, h1 | h1⟩ := mem_ends_iff.1 hv
    · rw [h1]; exact (hgood e he).1
    · rw [h1]; exact (hgood e he).2.1
  -- the initial array is feasible
  have f0 : Feas S T Z D E B (init P site B) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v c hc
      obtain ⟨e, he, hne⟩ := exists_of_lsum_ne_zero hc
      have hKe := (hgood e he).2.2.2.1
      by_cases h1 : v = e.1 ∧ flip v c = site e
      · refine ⟨?_, by rw [h1.2]; exact hKe⟩
        rw [h1.1]; exact (mem_ends he).1
      · by_cases h2 : v = e.2 ∧ flip v c = site e
        · refine ⟨?_, by rw [h2.2]; exact hKe⟩
          rw [h2.1]; exact (mem_ends he).2
        · simp [h1, h2] at hne
    · intro v hv
      unfold init fs
      rw [lsum_comm]
      rw [lsum_congr (g := fun e => (if v = e.1 then B else 0) + (if v = e.2 then B else 0))]
      · rw [← lsum_ends P (fun w => if v = w then B else 0)]
        rw [lsum_single hnd hv (fun w _ hw => by simp [Ne.symm hw])]
        simp
      · intro e he
        obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hadj e he
        rw [lsum_add]
        have k1 := row_count (v := v) ha B
        have k2 := row_count (v := v) hb B
        unfold fs at k1 k2
        rw [k1, k2]
    · intro x
      refine ⟨lsum P (fun e => if x = site e then B else 0), ?_⟩
      rw [wmass_init one hadj, ← lsum_mul]
      apply lsum_congr; intro e _
      by_cases e' : x = site e <;> simp [e', one] <;> omega
    · intro x σ
      rw [wmass_init one hadj, wmass_init (tind S σ) hadj, ← lsum_mul]
      apply lsum_le; intro e he
      have hty := (hgood e he).2.2.1
      have hle : tind S σ e.1 + tind S σ e.2 ≤ 1 := by
        unfold tind
        by_cases e1 : ty S e.1 = σ
        · have : ¬ ty S e.2 = σ := fun e2 => hty (e1.trans e2.symm)
          simp [e1, this]
        · by_cases e2 : ty S e.2 = σ <;> simp [e1, e2]
      by_cases e' : x = site e
      · simp only [e', if_true, one, Nat.add_mul, Nat.one_mul]
        have := Nat.mul_le_mul_right B hle
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
      · simp [e']
  obtain ⟨p, hp, hmin⟩ := exists_min (Feas S T Z D E B) (pot E) ⟨_, f0⟩
  have hsite := site_bound h degS hnd hEX hp hmin
  -- double counting
  have rows : lsum E (fun v => fs (p v)) = E.length * B := by
    rw [lsum_congr (fun v hv => hp.row v hv), lsum_const]
  have c1 : lsum E (fun v => fs (p v)) ≤ lsum Ks (fun x => wmass one p x) := by
    unfold fs
    rw [lsum_comm]
    have : ∀ c : Fin n, lsum E (fun v => p v c) ≤ lsum Ks (fun x => p (flip x c) c) := by
      intro c
      rw [← lsum_map Ks (fun x => flip x c) (fun v => p v c)]
      apply lsum_le_of_sub hnd
      · exact nodup_map_inj (fun u w e => flip_inj e) hKs
      · intro v _ hv
        have hk := hK _ (hp.supp v c hv).2
        exact List.mem_map.2 ⟨flip v c, hk, flip_flip v c⟩
    refine Nat.le_trans (lsum_le fun c _ => this c) ?_
    rw [← lsum_comm]
    apply Nat.le_of_eq; apply lsum_congr; intro x _
    unfold wmass fs; apply lsum_congr; intro c _; simp [one]
  have c2 : lsum Ks (fun x => wmass one p x) ≤ k * (2 * (10 * B + 4 * n)) := by
    rw [← lsum_const]; exact lsum_le fun x _ => hsite x
  have hlen : E.length = 2 * P.length := ends_length P
  rw [rows, hlen] at c1
  have key : P.length * B ≤ k * (10 * B + 4 * n) := by
    have : 2 * P.length * B ≤ 2 * (k * (10 * B + 4 * n)) := by
      have e2 : k * (2 * (10 * B + 4 * n)) = 2 * (k * (10 * B + 4 * n)) := by
        rw [Nat.mul_left_comm]
      omega
    rw [Nat.mul_assoc] at this
    omega
  apply Classical.byContradiction
  intro hgt
  have hm : (10 * k + 1) * B ≤ P.length * B := Nat.mul_le_mul_right B (by omega)
  have e3 : k * (10 * B + 4 * n) + 1 = (10 * k + 1) * B := by
    simp only [B, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_assoc,
      Nat.mul_comm, Nat.mul_left_comm]
    omega
  omega

/-! ### The list statement of the second cover and Step 3 -/

/-- A list of pairs of `X0`-vertices, all `2 · length` endpoints distinct, where
the two vertices of a pair have different S-direction sets and a common neighbour
in K. -/
def PairList (S T Z D X0 : Vtx n → Prop) (P : List (Vtx n × Vtx n)) : Prop :=
  (ends P).Nodup ∧ ∀ e ∈ P, X0 e.1 ∧ X0 e.2 ∧ (¬ ∀ c, (S (flip e.1 c) ↔ S (flip e.2 c))) ∧
    ∃ x a b, K T Z D x ∧ e.1 = flip x a ∧ e.2 = flip x b

/-- **The second cover (Step 2).** For every dimension `n`, if `Ks` lists the
sites of `K = T ∪ (D ∩ Z)` without repetition, every list of disjoint pairs of
different types meeting in K has at most `10 |K|` pairs. -/
theorem second_cover {S T Z D X0 : Vtx n → Prop} (h : Elig S T Z D X0)
    (degS : ∀ v, S v → AtMostTwo S v) (Ks : List (Vtx n)) (hKs : Ks.Nodup)
    (hK : ∀ v, K T Z D v ↔ v ∈ Ks) (P : List (Vtx n × Vtx n)) (hP : PairList S T Z D X0 P) :
    P.length ≤ 10 * Ks.length := by
  let site : Vtx n × Vtx n → Vtx n := fun e =>
    if hh : ∃ x, K T Z D x ∧ (∃ a, e.1 = flip x a) ∧ (∃ b, e.2 = flip x b) then
      Classical.choose hh else e.1
  apply count_with_sites h degS Ks hKs (fun v hv => (hK v).1 hv) P hP.1 site
  intro e he
  obtain ⟨h1, h2, h3, x, a, b, hx, ha, hb⟩ := hP.2 e he
  have hh : ∃ x, K T Z D x ∧ (∃ a, e.1 = flip x a) ∧ (∃ b, e.2 = flip x b) :=
    ⟨x, hx, ⟨a, ha⟩, ⟨b, hb⟩⟩
  have spec := Classical.choose_spec hh
  have hs : site e = Classical.choose hh := by simp only [site, dif_pos hh]
  rw [hs]
  exact ⟨h1, h2, ty_ne_iff.2 h3, spec.1, spec.2.1, spec.2.2⟩

/-- **Step 3, the interface.** Remove the endpoints `R` of a longest list of
pairs. Then `|R| ≤ 20 |K|` and the retained set `X0 \ R` satisfies every field of
`SnakeReturnArm.Hyp`, including `sameType`. -/
theorem cover_interface {S T Z D X0 : Vtx n → Prop} (h : Elig S T Z D X0)
    (degS : ∀ v, S v → AtMostTwo S v) (Ks : List (Vtx n)) (hKs : Ks.Nodup)
    (hK : ∀ v, K T Z D v ↔ v ∈ Ks) :
    ∃ R : List (Vtx n), R.length ≤ 20 * Ks.length ∧ Hyp S T Z D (fun v => X0 v ∧ v ∉ R) := by
  obtain ⟨P, hP, hmax⟩ := exists_min (PairList S T Z D X0)
    (fun P => 10 * Ks.length - P.length) ⟨[], by simp [PairList, ends]⟩
  have hb := second_cover h degS Ks hKs hK P hP
  refine ⟨ends P, by rw [ends_length]; omega, ?_⟩
  refine ⟨fun v hv => h.XS v hv.1, fun v hv => h.Xtwo v hv.1, fun v hv => h.Xle v hv.1, h.TY,
    h.Zdef, h.cover1, fun v hv => h.XD v hv.1, fun v a hv => h.XnbD v a hv.1, ?_, h.degZ⟩
  intro x a b c hKx hA hB
  apply Classical.byContradiction
  intro hne
  have hdiff : ¬ ∀ c, (S (flip (flip x a) c) ↔ S (flip (flip x b) c)) := fun hall => hne (hall c)
  have hAB : flip x a ≠ flip x b := by
    intro e; apply hdiff; intro c; rw [e]
  have hP' : PairList S T Z D X0 ((flip x a, flip x b) :: P) := by
    refine ⟨?_, ?_⟩
    · show (flip x a :: flip x b :: ends P).Nodup
      rw [List.nodup_cons, List.nodup_cons]
      refine ⟨?_, hB.2, hP.1⟩
      intro hm
      rcases List.mem_cons.1 hm with e | e
      · exact hAB e
      · exact hA.2 e
    · intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨hA.1, hB.1, hdiff, x, a, b, hKx, rfl, rfl⟩
      · exact hP.2 e he
  have h1 := hmax _ hP'
  have h2 := second_cover h degS Ks hKs hK _ hP'
  simp only [List.length_cons] at h1 h2
  omega

/-- With the retained set of Step 3, the merged return-arm bound applies directly:
at most four pairs `(p, ν)` per start `s`. -/
theorem arm_pairs_after_cover {S T Z D X0 : Vtx n → Prop} (h : Elig S T Z D X0)
    (degS : ∀ v, S v → AtMostTwo S v) (Ks : List (Vtx n)) (hKs : Ks.Nodup)
    (hK : ∀ v, K T Z D v ↔ v ∈ Ks) :
    ∃ R : List (Vtx n), R.length ≤ 20 * Ks.length ∧
      (∀ (s : Vtx n) (l : List (Fin n × Fin n)), l.Nodup →
        (∀ e ∈ l, Arm S T (fun v => X0 v ∧ v ∉ R) s e.1 e.2) → l.length ≤ 4) ∧
      (∀ (s : Vtx n) (p ν1 ν2 ν3 : Fin n), Arm S T (fun v => X0 v ∧ v ∉ R) s p ν1 →
        Arm S T (fun v => X0 v ∧ v ∉ R) s p ν2 → Arm S T (fun v => X0 v ∧ v ∉ R) s p ν3 →
        ν1 = ν2 ∨ ν1 = ν3 ∨ ν2 = ν3) := by
  obtain ⟨R, hR, hH⟩ := cover_interface h degS Ks hKs hK
  exact ⟨R, hR, fun s l hl harm => arm_pairs_le_four hH degS s l hl harm,
    fun s p ν1 ν2 ν3 a1 a2 a3 => two_translations hH degS a1 a2 a3⟩

end global

/-! ### Control (ii): a nonvacuous instance -/

/-- A decidable certificate for every field of `Elig` (the merged `Cert` without
its `sameType` clause). -/
def EligCert (n : Nat) (Sl Xl Zl Dl : List Nat) : Prop :=
  let S := inL (n := n) Sl
  let Z := inL (n := n) Zl
  let D := inL (n := n) Dl
  (∀ v ∈ Xl.map mk, S v ∧ ¬ D v ∧ AtMostTwo S v ∧
      (∃ a b : Fin n, a ≠ b ∧ S (flip v a) ∧ S (flip v b)) ∧
      (∀ a, S (flip v a) → ¬ D (flip v a))) ∧
  (∀ z ∈ Zl.map mk, ¬ S z ∧ AtMostTwo Z z ∧
      ∀ b a : Fin n, Tof Sl Zl (flip z b) → S (flip (flip z b) a) → D (flip (flip z b) a) ∨ D z)

theorem elig_of_cert {n : Nat} {Sl Xl Zl Dl : List Nat} (c : EligCert n Sl Xl Zl Dl) :
    Elig (inL Sl) (Tof Sl Zl) (inL Zl) (inL Dl) (inL (n := n) Xl) := by
  obtain ⟨cX, cZ⟩ := c
  refine ⟨fun v hv => (cX v hv).1, fun v hv => (cX v hv).2.2.2.1,
    fun v hv => (cX v hv).2.2.1, fun v hv => hv.1, ?_, ?_, fun v hv => (cX v hv).2.1,
    fun v a hv => (cX v hv).2.2.2.2 a, fun v hv => (cZ v hv).2.1⟩
  · intro v
    constructor
    · intro hz; exact ⟨(cZ v hz).1, fun ht => ht.2 hz⟩
    · intro ⟨hs, ht⟩
      exact Classical.byContradiction fun hz => ht ⟨hs, hz⟩
  · intro L a b hT hS hZ
    have key := (cZ (flip L b) hZ).2.2 b a
    have e : flip (flip L b) b = L := by flipeq
    rw [e] at key
    exact key hT hS

/-- The 3-cube instance: S is the induced path 5–1–3–2–6, X0 = {1, 2, 3},
Z = {4, 7}, D = {4}, T = {0}.  Vertices 1 and 2 of X0 have S-direction sets
{1, 2} and {0, 2} and meet at 0 ∈ T ⊆ K. -/
def nvS : List Nat := [1, 2, 3, 5, 6]
def nvX : List Nat := [1, 2, 3]
def nvZ : List Nat := [4, 7]
def nvD : List Nat := [4]

theorem nv_cert : EligCert 3 nvS nvX nvZ nvD := by
  unfold EligCert; decide +kernel

/-- **Control (ii).** `Elig`, `degS` and the list conditions hold with a nonempty
list of pairs, so `second_cover` and `cover_interface` are not vacuous. -/
theorem instance_nonvacuous :
    ∃ (S T Z D X0 : Vtx 3 → Prop) (P : List (Vtx 3 × Vtx 3)),
      Elig S T Z D X0 ∧ (∀ v, S v → AtMostTwo S v) ∧ P ≠ [] ∧ PairList S T Z D X0 P := by
  refine ⟨inL nvS, Tof nvS nvZ, inL nvZ, inL nvD, inL nvX, [(mk 1, mk 2)],
    elig_of_cert nv_cert, ?_, by simp, ?_, ?_⟩
  · have hall : ∀ v ∈ nvS.map (mk (n := 3)), AtMostTwo (inL nvS) v := by decide +kernel
    exact fun v hv => hall v hv
  · show [mk 1, mk 2].Nodup
    decide
  · intro e he
    simp only [List.mem_singleton] at he
    subst he
    refine ⟨by decide, by decide, by decide, mk 0, 0, 1, Or.inl (by decide), by decide, by decide⟩

end

end SnakeSecondCover
