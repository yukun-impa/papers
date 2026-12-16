import AutoMath.LatinSquareMPFFour

/-! # Relabelling Latin squares of order four (Init only)

First normalize one row and one column, then classify the remaining
nine entries. All maps used to transfer a factorization or autotopism
are proved bijective. -/

namespace AutoMath.LatinSquareMPF.Four
open AutoMath.QuadrangleMPF

abbrev I := Fin 4
abbrev Table := I → I → I

def Perm (f : I → I) := (∀ i j, f i = f j → i = j) ∧ ∀ i, ∃ j, f j = i

theorem Perm.comp {f g : I → I} (hf : Perm f) (hg : Perm g) : Perm (fun i => f (g i)) := by
  refine ⟨fun i j h => hg.1 _ _ (hf.1 _ _ h), fun i => ?_⟩
  obtain ⟨j, rfl⟩ := hf.2 i
  obtain ⟨k, rfl⟩ := hg.2 j
  exact ⟨k, rfl⟩

theorem perm_invol {f : I → I} (inv : ∀ i, f (f i) = i) : Perm f :=
  ⟨fun i j eq => by rw [← inv i, eq, inv], fun i => ⟨_, inv i⟩⟩

def swap (a b i : I) := if i = a then b else if i = b then a else i
theorem swap_inv : ∀ a b i, swap a b (swap a b i) = i := by decide +kernel

def klein (i j : I) : I := ⟨(i.val ^^^ j.val) % 4, Nat.mod_lt _ (by decide)⟩

def diff (a b c d : I) := a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

theorem diff_of_inj {f : I → I} (inj : ∀ i j, f i = f j → i = j) :
    diff (f 0) (f 1) (f 2) (f 3) := by
  have ne (i j) (h : i ≠ j) : f i ≠ f j := fun e => h (inj _ _ e)
  exact ⟨ne 0 1 (by decide), ne 0 2 (by decide), ne 0 3 (by decide),
    ne 1 2 (by decide), ne 1 3 (by decide), ne 2 3 (by decide)⟩

set_option synthInstance.maxSize 4096 in
/-- Filter on each row before branching on the next one. -/
theorem alternatives :
    ∀ a b c : I, diff 1 a b c →
    ∀ d e f : I, diff 2 d e f →
    ∀ g h i : I, diff 3 g h i →
    diff 1 a d g → diff 2 b e h → diff 3 c f i →
    (a = 0 ∧ b = 3 ∧ c = 2 ∧ d = 3 ∧ e = 0 ∧ f = 1 ∧ g = 2 ∧ h = 1 ∧ i = 0) ∨
    (a = 2 ∧ b = 3 ∧ c = 0 ∧ d = 3 ∧ e = 0 ∧ f = 1 ∧ g = 0 ∧ h = 1 ∧ i = 2) ∨
    (a = 3 ∧ b = 0 ∧ c = 2 ∧ d = 0 ∧ e = 3 ∧ f = 1 ∧ g = 2 ∧ h = 1 ∧ i = 0) ∨
    (a = 0 ∧ b = 3 ∧ c = 2 ∧ d = 3 ∧ e = 1 ∧ f = 0 ∧ g = 2 ∧ h = 0 ∧ i = 1) := by
  unfold diff
  decide +kernel

theorem cases4 : ∀ i : I, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide +kernel

theorem reduced (T : Table) (left : ∀ i, T i 0 = i) (top : ∀ j, T 0 j = j)
    (ri : ∀ i j k, T i j = T i k → j = k) (ci : ∀ j i k, T i j = T k j → i = k) :
    ∃ (B : Table) (t : I → I), (B = klein ∨ B = cyc) ∧ Perm t ∧
      ∀ i j, T (t i) (t j) = t (B i j) := by
  have rr (i) : diff i (T i 1) (T i 2) (T i 3) := by
    simpa only [left] using diff_of_inj (ri i)
  have cc (j) : diff j (T 1 j) (T 2 j) (T 3 j) := by
    simpa only [top] using diff_of_inj (f := fun i => T i j) (ci j)
  have a := alternatives _ _ _ (rr 1) _ _ _ (rr 2) _ _ _ (rr 3) (cc 1) (cc 2) (cc 3)
  rcases a with a | a | a | a
  refine ⟨klein, id, .inl rfl, perm_invol (fun _ => rfl), ?_⟩
  rotate_left; refine ⟨cyc, id, .inr rfl, perm_invol (fun _ => rfl), ?_⟩
  rotate_left; refine ⟨cyc, swap 2 3, .inr rfl, perm_invol (swap_inv _ _), ?_⟩
  rotate_left; refine ⟨cyc, swap 1 2, .inr rfl, perm_invol (swap_inv _ _), ?_⟩
  all_goals
    obtain ⟨h11,h12,h13,h21,h22,h23,h31,h32,h33⟩ := a
    intro i j
    rcases cases4 i with rfl|rfl|rfl|rfl <;> rcases cases4 j with rfl|rfl|rfl|rfl
    all_goals first
      | exact left _
      | exact top _
      | exact h11
      | exact h12
      | exact h13
      | exact h21
      | exact h22
      | exact h23
      | exact h31
      | exact h32
      | exact h33

def Copy (L B : Table) (r c e : I → I) :=
  Perm r ∧ Perm c ∧ Perm e ∧ ∀ i j, L (r i) (c j) = e (B i j)

theorem normalize {L : Table} (hL : IsLatin L) :
    ∃ B r c e, (B = klein ∨ B = cyc) ∧ Copy L B r c e := by
  obtain ⟨rs, ri, cs, ci⟩ := hL
  let s := swap 0 (L 0 0)
  have inv : ∀ i, s (s i) = i := swap_inv _ _
  have ps := perm_invol inv
  obtain ⟨R, hR⟩ := Classical.axiomOfChoice (fun i => cs 0 (s i))
  obtain ⟨C, hC⟩ := Classical.axiomOfChoice (fun j => rs 0 (s j))
  have pR : Perm R := by
    refine ⟨fun i j h => ps.1 _ _ (by rw [← hR, h, hR]), fun i => ?_⟩
    exact ⟨s (L i 0), ci 0 _ _ ((hR _).trans (inv _))⟩
  have pC : Perm C := by
    refine ⟨fun i j h => ps.1 _ _ (by rw [← hC, h, hC]), fun j => ?_⟩
    exact ⟨s (L 0 j), ri 0 _ _ ((hC _).trans (inv _))⟩
  have R0 : R 0 = 0 := ci 0 _ _ (hR 0)
  have C0 : C 0 = 0 := ri 0 _ _ (hC 0)
  let T : Table := fun i j => s (L (R i) (C j))
  have tr (i) : T i 0 = i := by simp only [T, C0, hR, inv]
  have tc (j) : T 0 j = j := by simp only [T, R0, hC, inv]
  obtain ⟨B,t,kind,pt,eq⟩ := reduced T tr tc
    (fun i j k h => pC.1 _ _ (ri _ _ _ (ps.1 _ _ h)))
    (fun j i k h => pR.1 _ _ (ci _ _ _ (ps.1 _ _ h)))
  refine ⟨B, _, _, _, kind, pR.comp pt, pC.comp pt, ps.comp pt, fun i j => ?_⟩
  exact (inv _).symm.trans (congrArg s (eq i j))

theorem pull {L B : Table} {r c e} (copy : Copy L B r c e) (mp : HasMPF (latinGraph L)) :
    HasMPF (latinGraph B) := by
  obtain ⟨pr, pc, pe, he⟩ := copy
  let f (x : V) := cell (r (row x)) (c (col x))
  have inj (x y) (h : f x = f y) : x = y := by
    have a := congrArg row h
    have b := congrArg col h
    simp only [f, row_cell, col_cell] at a b
    exact eq_of_row_col (pr.1 _ _ a) (pc.1 _ _ b)
  have onto (x : V) : ∃ y, f y = x := by
    obtain ⟨i, hi⟩ := pr.2 (row x)
    obtain ⟨j, hj⟩ := pc.2 (col x)
    exact ⟨cell i j, by simp only [f, row_cell, col_cell, hi, hj, cell_row_col]⟩
  have same (x y : V) : latinGraph L (f x) (f y) = latinGraph B x y := by
    have eq {α : Type} {g : α → α} (pg : ∀ i j, g i = g j → i = j) (i j) :
        (g i = g j) ↔ i = j := ⟨pg i j, congrArg g⟩
    simp only [latinGraph, ne_eq, eq inj, f, row_cell, col_cell, he, eq pr.1, eq pc.1, eq pe.1]
  obtain ⟨H,K,hH,hK,hp⟩ := mp
  refine ⟨fun i j => H (f i) (f j), fun i j => K (f i) (f j),
    ⟨fun _ _ => hH.symm _ _, fun _ => hH.irrefl _⟩,
    ⟨fun _ _ => hK.symm _ _, fun _ => hK.irrefl _⟩, fun i j => ?_⟩
  obtain ⟨ex, unique, no⟩ := hp (f i) (f j)
  rw [same] at ex no
  refine ⟨fun h => ?_, fun a b u v w z => inj _ _ (unique _ _ u v w z),
    fun h t => no h (f t)⟩
  obtain ⟨a, u, v⟩ := ex h
  obtain ⟨b,rfl⟩ := onto a
  exact ⟨b,u,v⟩

theorem conjugate {p t : I → I} (perm : Perm p) (inv : FpfInvol t) :
    ∃ u, FpfInvol u ∧ ∀ i, u (p i) = p (t i) := by
  obtain ⟨q,hq⟩ := Classical.axiomOfChoice perm.2
  let u x := p (t (q x))
  have act (i) : u (p i) = p (t i) := by
    unfold u
    rw [perm.1 _ _ (hq (p i))]
  refine ⟨u, ⟨fun x => ?_, fun x => ?_⟩, act⟩
  · obtain ⟨i,rfl⟩ := perm.2 x
    rw [act i, act, inv.1]
  · obtain ⟨i,rfl⟩ := perm.2 x
    rw [act]
    exact fun h => inv.2 _ (perm.1 _ _ h)

theorem push {L B : Table} {r c e f g t} (copy : Copy L B r c e)
    (aut : FpfInvolAutotopism B f g t) : ∃ F G T, FpfInvolAutotopism L F G T := by
  obtain ⟨pr, pc, pe, he⟩ := copy
  obtain ⟨F, hF, hr⟩ := conjugate pr aut.1
  obtain ⟨G, hG, hc⟩ := conjugate pc aut.2.1
  obtain ⟨T, hT, ht⟩ := conjugate pe aut.2.2.1
  refine ⟨F,G,T,hF,hG,hT,fun x y => ?_⟩
  obtain ⟨i,rfl⟩ := pr.2 x
  obtain ⟨j,rfl⟩ := pc.2 y
  rw [hr, hc, he, he, ht, aut.2.2.2]

theorem klein_aut : FpfInvolAutotopism klein (klein 1) (klein 2) (klein 3) := by
  unfold FpfInvolAutotopism FpfInvol
  decide +kernel

end AutoMath.LatinSquareMPF.Four
