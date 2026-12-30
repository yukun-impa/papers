import AutoMath.SnakeAssembly
import AutoMath.SnakeWindow
import AutoMath.SnakeFirstGeometry
import AutoMath.SnakeFirstArray

/-!
The unconditional list form of the snake-coil-gap-608 bound (task 6bcf42a189d5).

`SnakeAssembly.assembly` (task e180ffb162ab) proves `n z + 1216 (n-1) z ≤ 608 n 2^n + 10 n`
for every snake and coil `l` in `Q_n`, `n ≥ 2`, from two named hypotheses.  This file
discharges both:
* `intactCount : SnakeAssembly.IntactCount` from `SnakeWindow.intact_windows_le_28'`;
* `firstCover : SnakeAssembly.FirstCover` from `SnakeFirstGeometry.first_cover_of_arrays`
  with the arrays of `SnakeFirstArray.exists_array`.

The overall strategy and the eight-position window lemma are from Byrnes, Harley and Spinu
(arXiv:2612.22880v1); the constant 608 (in place of 2736) is the project's refinement.
Only `Init` and AutoMath modules are imported.
-/

namespace SnakeGap608Core
open SnakeReturnArm SnakeSecondCover SnakeFirstCover SnakeAssembly

/-! ### IntactCount -/

theorem iter_eq {α : Type} (f : α → α) : ∀ k x, SnakeAssembly.iter f k x = SnakeWindow.iter f k x
  | 0, _ => rfl
  | k + 1, x => by show f _ = f _; rw [iter_eq f k x]

theorem intactCount : IntactCount := by
  intro n S T Z D X degS hyp nxt hinj W hW hwin Tl _ hTl
  apply SnakeWindow.intact_windows_le_28' hyp degS nxt hinj W hW _ Tl (fun x hx => (hTl x).1 hx)
  intro u hu
  obtain ⟨w, Wn, hI⟩ := hwin u hu
  have e : (fun i => SnakeAssembly.iter nxt i u) = (fun i => SnakeWindow.iter nxt i u) :=
    funext fun i => iter_eq nxt i u
  rw [e] at Wn hI
  exact ⟨w, ⟨Wn.step, Wn.inj, Wn.inS, Wn.nbr⟩, hI⟩

/-! ### FirstCover -/

/-- The two `dirs` have the same body; they differ only in the decidability instance. -/
theorem dirs_eq {n : Nat} (V : List (Vtx n)) (x : Vtx n) :
    SnakeFirstGeometry.dirs V x = SnakeFirstArray.dirs V x := by
  unfold SnakeFirstGeometry.dirs SnakeFirstArray.dirs
  apply List.filter_congr
  intro c _
  exact decide_eq_decide.mpr Iff.rfl

/-- The array lemma in the shape required by the first-cover geometry. -/
theorem arrays {n : Nat} {S Z T : List (Vtx n)} (hs : S.Nodup) (hz : Z.Nodup) (ht : T.Nodup)
    (disj : ∀ v ∈ S, v ∉ Z) (M : List (Vtx n × Vtx n))
    (hm : Matching (Meet (fun x => x ∈ T)) S Z (fun _ => 16) M) :
    ∃ p L, SnakeFirstGeometry.Balanced S Z T (5 * n * T.length + 1) M.length p L ∧
      SnakeFirstGeometry.Exchange S Z T p := by
  obtain ⟨p, L, h⟩ := SnakeFirstArray.exists_array hs hz ht disj hm
  refine ⟨p, L, ⟨h.capS, h.capZ, fun x _ => ?_, fun x _ => ?_, ?_⟩, ?_⟩
  · rw [dirs_eq]; exact h.sumS x
  · rw [dirs_eq]; exact h.sumZ x
  · rw [← SnakeFirstGeometry.sum_map_eq_lsum]; exact h.mass
  · intro x hx a ha b hb hy hr hs'
    exact h.exchange x hx a b (SnakeFirstGeometry.mem_dirs.mp ha)
      (SnakeFirstGeometry.mem_dirs.mp hb) hy hr hs'

theorem firstCover : FirstCover := by
  intro n S T Z Sl Tl Zl i hs hS ht hT hz hZ dS dZ TY Zd _
  have eS : S = fun v => v ∈ Sl := funext fun v => propext (hS v)
  have eT : T = fun v => v ∈ Tl := funext fun v => propext (hT v)
  have eZ : Z = fun v => v ∈ Zl := funext fun v => propext (hZ v)
  subst eS eT eZ
  have disj : ∀ v ∈ Sl, v ∉ Zl := fun v hv hv' => ((Zd v).1 hv').1 hv
  have full : ∀ y, y ∈ Sl ∨ y ∈ Zl ∨ y ∈ Tl := by
    intro y
    by_cases h1 : y ∈ Sl
    · exact Or.inl h1
    · by_cases h2 : y ∈ Tl
      · exact Or.inr (Or.inr h2)
      · exact Or.inr (Or.inl ((Zd y).2 ⟨h1, h2⟩))
  have g : SnakeFirstGeometry.Geometry Sl Zl Tl := ⟨full, dS, dZ⟩
  obtain ⟨D, nd, -, cov, cost⟩ :=
    SnakeFirstGeometry.first_cover_of_arrays g hs hz disj (arrays hs hz ht disj)
  refine ⟨D, nd, fun L a b hL ha hb => cov L a b hL ha hb, ?_⟩
  have e1 : ccount D (fun v => v ∈ Sl) = overlap D Sl := by
    unfold ccount cfilter overlap
    congr 1; apply List.filter_congr; intro v _; exact decide_eq_decide.mpr Iff.rfl
  have e2 : ccount D (fun v => v ∈ Zl) = overlap D Zl := by
    unfold ccount cfilter overlap
    congr 1; apply List.filter_congr; intro v _; exact decide_eq_decide.mpr Iff.rfl
  rw [e1, e2]; exact cost

/-! ### The unconditional list form -/

/-- **Snakes and coils, list form.**  For every `n ≥ 2` and every snake or coil `l` of `Q_n`,
`n z + 1216 (n-1) z ≤ 608 n 2^n + 10 n` with `z = l.length`.  No hypothesis is left. -/
theorem snake_coil_608 {n : Nat} (hn : 2 ≤ n) (l : List (Vtx n)) (hl : Snake l ∨ Coil l) :
    n * l.length + 1216 * (n - 1) * l.length ≤ 608 * n * 2 ^ n + 10 * n :=
  assembly firstCover intactCount hn l hl

/-! ### Controls -/

/-- **Control (i).** The bound applies to the explicit coil and snake of `SnakeAssembly`. -/
theorem control_coil10 :
    5 * (coil10.map (mk (n := 5))).length + 1216 * (5 - 1) * (coil10.map (mk (n := 5))).length
      ≤ 608 * 5 * 2 ^ 5 + 10 * 5 :=
  snake_coil_608 (by decide) _ (Or.inr control_coil.1)

theorem control_path10 :
    5 * (path10.map (mk (n := 5))).length + 1216 * (5 - 1) * (path10.map (mk (n := 5))).length
      ≤ 608 * 5 * 2 ^ 5 + 10 * 5 :=
  snake_coil_608 (by decide) _ (Or.inl control_snake.1)

/-- The Hamiltonian 8-cycle `0,1,3,2,6,7,5,4` (Gray code) of `Q_3`. -/
def ham8 : List (Vtx 3) := [0, 1, 3, 2, 6, 7, 5, 4].map mk

/-- **Control (ii).** Inducedness is needed: the Gray-code 8-cycle of `Q_3` is duplicate-free
with cyclically consecutive entries adjacent, it is not a `Coil` (entries 0 and 3, i.e. `000`
and `010`, are adjacent), and the inequality fails for it: `19480 > 14622`. -/
theorem control_ham8 :
    ham8.Nodup ∧ ham8.length = 8 ∧
    (∀ i, i < 8 → Adj (nth ham8 i) (nth ham8 ((i + 1) % 8))) ∧
    ¬ Coil ham8 ∧ ¬ Snake ham8 ∧
    3 * ham8.length + 1216 * (3 - 1) * ham8.length = 19480 ∧
    608 * 3 * 2 ^ 3 + 10 * 3 = 14622 ∧
    ¬ (3 * ham8.length + 1216 * (3 - 1) * ham8.length ≤ 608 * 3 * 2 ^ 3 + 10 * 3) := by
  have hadj : Adj (nth ham8 0) (nth ham8 3) := by decide +kernel
  refine ⟨by decide, by decide, ?_, fun hc => ?_, fun hs => ?_, by decide, by decide, by decide⟩
  · have h : ∀ i ∈ List.range 8, Adj (nth ham8 i) (nth ham8 ((i + 1) % 8)) := by decide +kernel
    exact fun i hi => h i (List.mem_range.2 hi)
  · have := (hc.adj 0 3 (by decide) (by decide)).1 hadj
    simp [show ham8.length = 8 from by decide] at this
  · have := (hs.adj 0 3 (by decide) (by decide)).1 hadj
    simp at this

end SnakeGap608Core
