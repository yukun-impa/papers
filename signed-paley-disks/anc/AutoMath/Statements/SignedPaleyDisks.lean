import Mathlib

/-- The glued quadrilateral case of Bensmail, Nandi, Roy and Sen,
Conjecture 4.2. A disk records its ordered boundary, all its vertices
and all its unordered edges (including the boundary). The recursion
index bounds the height, with no disks at height zero. -/
def AutoMath.Statements.SignedPaleyDisks : Prop :=
  ∀ n : ℕ,
    let Rim := Fin 4 → Fin n
    let Vertices := Set (Fin n)
    let Edges := Set (Sym2 (Fin n))
    let boundary := fun r : Rim => Set.range (fun i : Fin 4 => s(r i, r (i + 1)))
    let order := fun (r : Rim) (k : Fin 4) (rev : Bool) (i : Fin 4) =>
      r (if rev then k - i else k + i)
    -- The two coordinates count the steps taken strictly before j.
    let advances := fun (w : Fin 8 → Bool) (j : ℕ) =>
      (Finset.univ.filter fun i : Fin 8 => i.val < j ∧ w i = true).card
    let pos := fun (w : Fin 8 → Bool) (j : Fin 8) =>
      (Fin.ofNat 4 (advances w j.val), Fin.ofNat 4 (j.val - advances w j.val))
    let Disk := Rim → Vertices → Edges → Prop
    let fill : ℕ → Disk := Nat.rec (motive := fun _ => Disk)
      (fun _ _ _ => False)
      (fun _ prev r V E =>
        Function.Injective r ∧ (
          (∃ z : Fin n, z ∉ Set.range r ∧
            V = insert z (Set.range r) ∧
            E = boundary r ∪ Set.range (fun i : Fin 4 => s(z, r i))) ∨
          (∃ (k : Fin 4) (rev : Bool) (z : Fin n) (A B : Vertices) (L R : Edges),
            let t := order r k rev
            z ∉ Set.range r ∧
            prev ![t 0, t 1, t 2, z] A L ∧ prev ![t 0, z, t 2, t 3] B R ∧
            A ∩ B = {t 0, z, t 2} ∧ V = A ∪ B ∧ E = L ∪ R) ∨
          (∃ (t : Rim) (A : Vertices) (L : Edges) (w : Fin 8 → Bool),
            prev t A L ∧ Disjoint (Set.range r) A ∧
            advances w 8 = 4 ∧ Function.Injective (pos w) ∧
            V = Set.range r ∪ A ∧
            E = boundary r ∪ L ∪ Set.range (fun j : Fin 8 =>
              s(r (pos w j).1, t (pos w j).2)))))
    -- True is negative. Vertex 9 is infinity, the other nine form a 3 by 3 grid.
    let neg := fun a b : Fin 10 =>
      decide (a ≠ 9 ∧ b ≠ 9 ∧ a.val / 3 ≠ b.val / 3 ∧ a.val % 3 ≠ b.val % 3)
    ∀ (r : Rim) (k : Fin 4) (rev : Bool) (h g : ℕ) (A B : Vertices) (L R : Edges),
      fill h r A L → fill g (order r k rev) B R →
      A ∩ B = Set.range r → A ∪ B = Set.univ →
      ∀ σ : Sym2 (Fin n) → Bool,
        ∃ (sw : Fin n → Bool) (f : Fin n → Fin 10), ∀ u v : Fin n,
          s(u, v) ∈ L ∪ R →
          f u ≠ f v ∧ σ s(u, v) = (sw u ^^ sw v ^^ neg (f u) (f v))
