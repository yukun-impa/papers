import AutoMath.ZarankiewiczK44ThreeHoles

/-!
# Three empty quartets with one possible exception to the upper bound

Use the increasing triples, quartets and pin predicate of the Init-only
three-hole proof. A true bit omits a face. We relax the upper bound on
whole groups of quartets, but always require coverage and keep all pins.
Regenerate with
`python3 -B research/search/zarankiewicz-k44/search/one_exception.py --write`.
-/

namespace AutoMath.ZarankiewiczK44Eight.OneException

open ThreeHoles (Point Word Triple Quad Row row paint)

/-- The cap restricts only unpinned rows. Even without it a row must
have an omitted face, and a pin must have all four. -/
def Rule (r : Row) (cap : Prop) (E : Triple → Bool) : Prop :=
  let n := (E r.a).toNat + (E r.b).toNat + (E r.c).toNat + (E r.d).toNat
  if r.pin then n = 4 else 1 ≤ n ∧ (cap → n ≤ 2)

/-- The exception is an actual increasing quartet. It may itself be a pin. -/
def System (p : Point → Word) (Q : Quad) (E : Triple → Bool) : Prop :=
  ∀ q : Quad, Rule (row p q) (q ≠ Q) E

/-- Bit positions in a cap word are the eight-point masks, not table indices. -/
def mask (q : Quad) : Nat := 2^q.i.val + 2^q.j.val + 2^q.k.val + 2^q.l.val

private structure Test extends Row where
  cap : Bool

private def Test.Holds (r : Test) (E : Triple → Bool) := Rule r.toRow (r.cap = true) E

/-- After choosing a face, both flags still refer to the original quartet. -/
private def focus (r : Row) (cap : Bool) (n : Nat) : Test :=
  if n = 0 then ⟨r, cap⟩
  else if n = 1 then ⟨⟨r.pin,r.b,r.a,r.c,r.d⟩, cap⟩
  else if n = 2 then ⟨⟨r.pin,r.c,r.a,r.b,r.d⟩, cap⟩
  else ⟨⟨r.pin,r.d,r.a,r.b,r.c⟩, cap⟩

private theorem focus_ok {p Q E} (h : System p Q E) {caps : Nat}
    (off : caps.testBit (mask Q) = false) (q : Quad) (n) :
    (focus (row p q) (caps.testBit (mask q)) n).Holds E := by
  have hr := h q
  have hcap : caps.testBit (mask q) = true → q ≠ Q := by
    rintro on rfl
    simp [off] at on
  have hr' : Rule (row p q) (caps.testBit (mask q) = true) E := by
    unfold Rule at hr ⊢
    dsimp only at hr ⊢
    by_cases hp : (row p q).pin = true
    · rw [ite_eq_left hp] at hr ⊢
      exact hr
    · rw [ite_eq_right hp] at hr ⊢
      exact ⟨hr.1, fun on => hr.2 (hcap on)⟩
  unfold focus
  repeat' split
  all_goals
    simpa only [Test.Holds, Rule, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hr'

/-! ## Literal replay

As in ThreeHoles, a literal occupies the bit addressed by its three base-eight
digits and its truth value. Each hint supplies a typed row and a focus.
-/

private def addr (t : Triple) (b : Bool) : Nat :=
  128 * t.i.val + 16 * t.j.val + 2 * t.k.val + b.toNat

private def put (s : Nat) (t : Triple) (b : Bool) := s ||| 2 ^ addr t b

private def Agrees (E : Triple → Bool) (s : Nat) : Prop :=
  ∀ t b, s.testBit (addr t b) = true → E t = b

private theorem insert_bit {E s} (hs : Agrees E s) (t : Triple) (b : Bool)
    (h : E t = b) : Agrees E (put s t b) := by
  intro u c hu
  simp only [put, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hu
  rcases hu with hu | hu
  · exact hs u c hu
  have eq : t = u ∧ b = c := by
    obtain ⟨i,j,k,_⟩ := t
    obtain ⟨x,y,z,_⟩ := u
    have bit : b = c := by cases b <;> cases c <;> simp [addr] at hu ⊢ <;> omega
    subst c
    simp only [addr] at hu
    have hx : i = x := by apply Fin.ext; omega
    have hy : j = y := by apply Fin.ext; omega
    have hz : k = z := by apply Fin.ext; omega
    subst x y z
    exact ⟨rfl,rfl⟩
  exact eq.1 ▸ eq.2 ▸ h

/-- Three retained neighbours force omission regardless of the cap.
Only a capped, unpinned quartet can force retention. -/
private def inferBit (r : Test) (s : Nat) : Option Bool :=
  let known := fun t b => s.testBit (addr t b)
  if r.pin || (known r.b false && known r.c false && known r.d false) then some true
  else if r.cap && ((known r.b true && known r.c true) || (known r.b true && known r.d true) ||
                    (known r.c true && known r.d true)) then some false
  else none

private theorem infer_ok {E s r} (hs : Agrees E s) (hr : Test.Holds r E) {v}
    (h : inferBit r s = some v) : E r.a = v := by
  unfold Test.Holds Rule at hr
  dsimp only at hr
  unfold inferBit at h
  dsimp only at h
  split at h
  · rename_i hu
    simp only [Option.some.injEq] at h
    subst v
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hu
    rcases hu with hp | ⟨⟨hb,hc⟩,hd⟩
    · rw [ite_eq_left hp] at hr
      have bound (v : Bool) : v.toNat ≤ 1 := by cases v <;> decide
      have := bound (E r.b)
      have := bound (E r.c)
      have := bound (E r.d)
      cases ha : E r.a <;> simp [ha] at hr ⊢ <;> omega
    · rw [hs _ _ hb, hs _ _ hc, hs _ _ hd] at hr
      cases ha : E r.a <;> split at hr <;> simp [ha] at hr ⊢
  · rename_i hu
    have hp : r.pin ≠ true := fun he => hu (by simp [he])
    rw [ite_eq_right hp] at hr
    split at h
    · rename_i hz
      simp only [Option.some.injEq] at h
      subst v
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hz
      have hi := hr.2 hz.1
      rcases hz.2 with (⟨hb,hc⟩ | ⟨hb,hd⟩) | ⟨hc,hd⟩
      · rw [hs _ _ hb, hs _ _ hc] at hi
        cases ha : E r.a <;> simp [ha] at hi ⊢ <;> omega
      · rw [hs _ _ hb, hs _ _ hd] at hi
        cases ha : E r.a <;> simp [ha] at hi ⊢ <;> omega
      · rw [hs _ _ hc, hs _ _ hd] at hi
        cases ha : E r.a <;> simp [ha] at hi ⊢ <;> omega
    · contradiction

private def advance (r : Test) (s : Nat) : Nat :=
  (inferBit r s).elim s (put s r.a)

private theorem advance_ok {E s r} (hs : Agrees E s) (hr : Test.Holds r E) :
    Agrees E (advance r s) := by
  unfold advance
  cases hi : inferBit r s with
  | none => exact hs
  | some b => exact insert_bit hs _ _ (infer_ok hs hr hi)

private inductive Tree where
  | stop (steps : List Nat) (clash : Nat)
  | fork (steps : List Nat) (pivot : Nat) (yes no : Tree)

private def replay (rows : Nat → Test) : Tree → Nat → Bool
  | .stop steps clash, s =>
    let s' := steps.foldl (fun z n => advance (rows n) z) s
    let r := rows clash
    (inferBit r s').elim false (fun b => s'.testBit (addr r.a (!b)))
  | .fork steps pivot yes no, s =>
    let s' := steps.foldl (fun z n => advance (rows n) z) s
    let t := (rows pivot).a
    replay rows yes (put s' t true) && replay rows no (put s' t false)

private theorem replay_sound {rows : Nat → Test} {E} (hr : ∀ n, (rows n).Holds E)
    (t : Tree) {s} (hs : Agrees E s) : replay rows t s ≠ true := by
  have walk (steps : List Nat) {z} (hz : Agrees E z) :
      Agrees E (steps.foldl (fun u n => advance (rows n) u) z) := by
    induction steps generalizing z with
    | nil => exact hz
    | cons n _ ih => exact ih (advance_ok hz (hr n))
  intro h
  induction t generalizing s with
  | stop steps clash =>
    let z := steps.foldl (fun u n => advance (rows n) u) s
    change (inferBit (rows clash) z).elim false
      (fun b => z.testBit (addr (rows clash).a (!b))) = true at h
    cases hi : inferBit (rows clash) z with
    | none => rw [hi] at h; contradiction
    | some b =>
      rw [hi] at h
      have hw := walk steps hs
      have he := infer_ok hw (hr clash) hi
      have he' := hw (rows clash).a (!b) h
      have bad := he.symm.trans he'
      cases b <;> contradiction
  | fork steps pivot yes no ihy ihn =>
    let z := steps.foldl (fun u n => advance (rows n) u) s
    let t := (rows pivot).a
    change (replay rows yes (put z t true) && replay rows no (put z t false)) = true at h
    rw [Bool.and_eq_true] at h
    cases he : E (rows pivot).a with
    | true => exact ihy (insert_bit (walk steps hs) _ _ he) h.1
    | false => exact ihn (insert_bit (walk steps hs) _ _ he) h.2

/-! ## Group coverage

The table can only supply genuine quartets, even if a hint is out of range.
The proof of coverage does not rely on table completeness.
-/

-- BEGIN QUARTETS
private def quads : Array Quad := #[
  ⟨0,1,2,3,by decide⟩, ⟨0,1,2,4,by decide⟩, ⟨0,1,3,4,by decide⟩, ⟨0,2,3,4,by decide⟩,
  ⟨1,2,3,4,by decide⟩, ⟨0,1,2,5,by decide⟩, ⟨0,1,3,5,by decide⟩, ⟨0,2,3,5,by decide⟩,
  ⟨1,2,3,5,by decide⟩, ⟨0,1,4,5,by decide⟩, ⟨0,2,4,5,by decide⟩, ⟨1,2,4,5,by decide⟩,
  ⟨0,3,4,5,by decide⟩, ⟨1,3,4,5,by decide⟩, ⟨2,3,4,5,by decide⟩, ⟨0,1,2,6,by decide⟩,
  ⟨0,1,3,6,by decide⟩, ⟨0,2,3,6,by decide⟩, ⟨1,2,3,6,by decide⟩, ⟨0,1,4,6,by decide⟩,
  ⟨0,2,4,6,by decide⟩, ⟨1,2,4,6,by decide⟩, ⟨0,3,4,6,by decide⟩, ⟨1,3,4,6,by decide⟩,
  ⟨2,3,4,6,by decide⟩, ⟨0,1,5,6,by decide⟩, ⟨0,2,5,6,by decide⟩, ⟨1,2,5,6,by decide⟩,
  ⟨0,3,5,6,by decide⟩, ⟨1,3,5,6,by decide⟩, ⟨2,3,5,6,by decide⟩, ⟨0,4,5,6,by decide⟩,
  ⟨1,4,5,6,by decide⟩, ⟨2,4,5,6,by decide⟩, ⟨3,4,5,6,by decide⟩, ⟨0,1,2,7,by decide⟩,
  ⟨0,1,3,7,by decide⟩, ⟨0,2,3,7,by decide⟩, ⟨1,2,3,7,by decide⟩, ⟨0,1,4,7,by decide⟩,
  ⟨0,2,4,7,by decide⟩, ⟨1,2,4,7,by decide⟩, ⟨0,3,4,7,by decide⟩, ⟨1,3,4,7,by decide⟩,
  ⟨2,3,4,7,by decide⟩, ⟨0,1,5,7,by decide⟩, ⟨0,2,5,7,by decide⟩, ⟨1,2,5,7,by decide⟩,
  ⟨0,3,5,7,by decide⟩, ⟨1,3,5,7,by decide⟩, ⟨2,3,5,7,by decide⟩, ⟨0,4,5,7,by decide⟩,
  ⟨1,4,5,7,by decide⟩, ⟨2,4,5,7,by decide⟩, ⟨3,4,5,7,by decide⟩, ⟨0,1,6,7,by decide⟩,
  ⟨0,2,6,7,by decide⟩, ⟨1,2,6,7,by decide⟩, ⟨0,3,6,7,by decide⟩, ⟨1,3,6,7,by decide⟩,
  ⟨2,3,6,7,by decide⟩, ⟨0,4,6,7,by decide⟩, ⟨1,4,6,7,by decide⟩, ⟨2,4,6,7,by decide⟩,
  ⟨3,4,6,7,by decide⟩, ⟨0,5,6,7,by decide⟩, ⟨1,5,6,7,by decide⟩, ⟨2,5,6,7,by decide⟩,
  ⟨3,5,6,7,by decide⟩, ⟨4,5,6,7,by decide⟩]
-- END QUARTETS

private def hints (p : Point → Word) (caps n : Nat) : Test :=
  let q := quads[n/4]?.getD ⟨0,1,2,3,by decide⟩
  focus (row p q) (caps.testBit (mask q)) (n % 4)

private structure Group where
  caps : Nat
  tree : Tree

private def check (p : Point → Word) (g : Group) (gs : List Group) : Bool :=
  (gs.foldr (fun a w => a.caps &&& w) g.caps == 0) &&
    (g :: gs).all fun a => replay (hints p a.caps) a.tree 0

/-- If every group caps a given quartet, its mask bit survives intersection. -/
private theorem common (k : Nat) (g : Group) (gs : List Group)
    (h : ∀ a ∈ g :: gs, a.caps.testBit k = true) :
    (gs.foldr (fun a w => a.caps &&& w) g.caps).testBit k = true := by
  induction gs with
  | nil => exact h g List.mem_cons_self
  | cons a gs ih =>
    rw [List.foldr_cons, Nat.testBit_and, Bool.and_eq_true]
    refine ⟨h a (by simp), ih ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h _ List.mem_cons_self
    · exact h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))

private theorem covered {p g gs} (h : check p g gs = true) (Q : Quad) :
    ∃ a ∈ g :: gs, a.caps.testBit (mask Q) = false ∧ replay (hints p a.caps) a.tree 0 = true := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  apply Classical.byContradiction
  intro missed
  have on : ∀ a ∈ g :: gs, a.caps.testBit (mask Q) = true := by
    intro a ha
    cases off : a.caps.testBit (mask Q) with
    | true => rfl
    | false => exact False.elim (missed ⟨a,ha,off,h.2 a ha⟩)
  have hit := common _ _ _ on
  simp [h.1] at hit

private theorem check_sound {p g gs} (h : check p g gs = true) :
    ∀ Q E, ¬ System p Q E := by
  intro Q E he
  obtain ⟨a,_,off,ok⟩ := covered h Q
  exact replay_sound (rows := hints p a.caps)
    (fun _ => focus_ok he off _ _) a.tree (s := 0) (by simp [Agrees]) ok

-- BEGIN CERTIFICATES
-- Code 4j+i selects face i of quartet j, both zero-based in mask order.
-- Group words set bit q exactly for capped nonpins with point mask q.
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

-- Pins (15, 23, 27)
private def group0_0 : Group := ⟨0x40000000,
  (.stop [3, 7, 11] 16)⟩

private def group0_1 : Group := ⟨0x1011601161668011616681668688001161668166868801668688020000000,
  (.stop [2, 6, 10] 12)⟩

private theorem rep0 : ∀ Q E, ¬ System (paint (15, 23, 27)) Q E :=
  check_sound (g := group0_0) (gs := [group0_1]) (by decide +kernel)

-- Pins (15, 23, 39)
private def group1_0 : Group := ⟨0x11401141400010400000000400001141440004040000040400040000000,
  (.fork [3, 7, 23, 18, 19, 34, 35, 46, 47, 55] 67
    (.fork [73, 75] 83
      (.fork [86] 107
        (.stop [110, 131] 133)
        (.stop [123, 139, 118] 128))
      (.fork [99, 138, 139, 122, 110, 129] 26
        (.fork [] 38
          (.fork [] 147
            (.stop [155, 239, 242, 271, 273, 217, 219, 278, 178] 253)
            (.fork [] 159
              (.fork [250, 251] 183
                (.stop [211, 279, 269, 270, 229, 155, 203, 243] 273)
                (.stop [199, 267, 270, 274, 229, 241] 152))
              (.stop [175, 218, 258, 275, 198, 266, 269, 270, 201, 229] 152)))
          (.fork [] 78
            (.fork [] 147
              (.stop [155, 239, 242, 271, 273, 217, 219, 278, 178] 253)
              (.fork [] 159
                (.fork [250, 251] 183
                  (.stop [211, 279, 269, 270, 229, 155, 203, 243] 273)
                  (.stop [199, 267, 270, 274, 229, 241] 152))
                (.stop [175, 218, 258, 275, 198, 266, 269, 270, 201, 229] 152)))
            (.fork [] 147
              (.stop [155, 239, 242, 271, 273, 217, 219, 278, 178] 253)
              (.fork [] 159
                (.fork [250, 251] 183
                  (.stop [211, 279, 269, 270, 229, 155, 203, 243] 273)
                  (.stop [199, 267, 270, 274, 229, 241] 152))
                (.stop [175, 218, 258, 275, 198, 266, 269, 270, 201, 229] 152)))))
        (.fork [] 66
          (.fork [] 38
            (.fork [] 147
              (.stop [155, 239, 242, 271, 273, 217, 219, 278, 178] 253)
              (.fork [] 159
                (.fork [250, 251] 183
                  (.stop [211, 279, 269, 270, 229, 155, 203, 243] 273)
                  (.stop [199, 267, 270, 274, 229, 241] 152))
                (.stop [175, 218, 258, 275, 198, 266, 269, 270, 201, 229] 152)))
            (.fork [] 78
              (.fork [] 147
                (.stop [155, 239, 242, 271, 273, 217, 219, 278, 178] 253)
                (.fork [] 159
                  (.fork [250, 251] 183
                    (.stop [211, 279, 269, 270, 229, 155, 203, 243] 273)
                    (.stop [199, 267, 270, 274, 229, 241] 152))
                  (.stop [175, 218, 258, 275, 198, 266, 269, 270, 201, 229] 152)))
              (.fork [] 147
                (.stop [155, 239, 242, 271, 273, 217, 219, 278, 178] 253)
                (.fork [] 159
                  (.fork [250, 251] 183
                    (.stop [211, 279, 269, 270, 229, 155, 203, 243] 273)
                    (.stop [199, 267, 270, 274, 229, 241] 152))
                  (.stop [175, 218, 258, 275, 198, 266, 269, 270, 201, 229] 152)))))
          (.fork [] 147
            (.stop [155, 239, 242, 271, 273, 217, 219, 278, 178] 253)
            (.fork [] 159
              (.fork [250, 251] 183
                (.stop [211, 279, 269, 270, 229, 155, 203, 243] 273)
                (.stop [199, 267, 270, 274, 229, 241] 152))
              (.stop [175, 218, 258, 275, 198, 266, 269, 270, 201, 229] 152))))))
    (.fork [] 79
      (.fork [87] 71
        (.fork [] 103
          (.stop [111, 131] 132)
          (.stop [119, 122, 135] 136))
        (.stop [99, 138, 118, 122] 108))
      (.fork [95, 138, 139, 118, 109, 111, 121, 133] 26
        (.fork [] 38
          (.fork [] 147
            (.fork [153, 155] 163
              (.stop [254, 255, 230, 239, 267, 273, 277] 216)
              (.stop [179, 218, 258, 275, 202, 266, 270] 228))
            (.fork [] 159
              (.fork [] 183
                (.stop [211, 266, 267, 278, 239] 256)
                (.fork [199, 217, 219] 151
                  (.stop [153, 242, 230, 251, 267] 276)
                  (.stop [178, 255, 279, 266, 274] 236)))
              (.stop [175, 218, 258, 198, 238] 264)))
          (.fork [] 78
            (.fork [] 147
              (.fork [153, 155] 163
                (.stop [254, 255, 230, 239, 267, 273, 277] 216)
                (.stop [179, 218, 258, 275, 202, 266, 270] 228))
              (.fork [] 159
                (.fork [] 183
                  (.stop [211, 266, 267, 278, 239] 256)
                  (.fork [199, 217, 219] 151
                    (.stop [153, 242, 230, 251, 267] 276)
                    (.stop [178, 255, 279, 266, 274] 236)))
                (.stop [175, 218, 258, 198, 238] 264)))
            (.fork [] 147
              (.fork [153, 155] 163
                (.stop [254, 255, 230, 239, 267, 273, 277] 216)
                (.stop [179, 218, 258, 275, 202, 266, 270] 228))
              (.fork [] 159
                (.fork [] 183
                  (.stop [211, 266, 267, 278, 239] 256)
                  (.fork [199, 217, 219] 151
                    (.stop [153, 242, 230, 251, 267] 276)
                    (.stop [178, 255, 279, 266, 274] 236)))
                (.stop [175, 218, 258, 198, 238] 264)))))
        (.fork [] 66
          (.fork [] 38
            (.fork [] 147
              (.fork [153, 155] 163
                (.stop [254, 255, 230, 239, 267, 273, 277] 216)
                (.stop [179, 218, 258, 275, 202, 266, 270] 228))
              (.fork [] 159
                (.fork [] 183
                  (.stop [211, 266, 267, 278, 239] 256)
                  (.fork [199, 217, 219] 151
                    (.stop [153, 242, 230, 251, 267] 276)
                    (.stop [178, 255, 279, 266, 274] 236)))
                (.stop [175, 218, 258, 198, 238] 264)))
            (.fork [] 78
              (.fork [] 147
                (.fork [153, 155] 163
                  (.stop [254, 255, 230, 239, 267, 273, 277] 216)
                  (.stop [179, 218, 258, 275, 202, 266, 270] 228))
                (.fork [] 159
                  (.fork [] 183
                    (.stop [211, 266, 267, 278, 239] 256)
                    (.fork [199, 217, 219] 151
                      (.stop [153, 242, 230, 251, 267] 276)
                      (.stop [178, 255, 279, 266, 274] 236)))
                  (.stop [175, 218, 258, 198, 238] 264)))
              (.fork [] 147
                (.fork [153, 155] 163
                  (.stop [254, 255, 230, 239, 267, 273, 277] 216)
                  (.stop [179, 218, 258, 275, 202, 266, 270] 228))
                (.fork [] 159
                  (.fork [] 183
                    (.stop [211, 266, 267, 278, 239] 256)
                    (.fork [199, 217, 219] 151
                      (.stop [153, 242, 230, 251, 267] 276)
                      (.stop [178, 255, 279, 266, 274] 236)))
                  (.stop [175, 218, 258, 198, 238] 264)))))
          (.fork [] 147
            (.fork [153, 155] 163
              (.stop [254, 255, 230, 239, 267, 273, 277] 216)
              (.stop [179, 218, 258, 275, 202, 266, 270] 228))
            (.fork [] 159
              (.fork [] 183
                (.stop [211, 266, 267, 278, 239] 256)
                (.fork [199, 217, 219] 151
                  (.stop [153, 242, 230, 251, 267] 276)
                  (.stop [178, 255, 279, 266, 274] 236)))
              (.stop [175, 218, 258, 198, 238] 264)))))))⟩

private def group1_1 : Group := ⟨0x1000200020268011216681668288001020228162828801628280028000000,
  (.fork [1, 2, 5, 6, 7, 21, 22, 10, 11, 15, 26, 27, 38, 39, 43, 51] 66
    (.fork [67, 71] 79
      (.fork [78] 83
        (.fork [] 103
          (.fork [102, 127, 138] 146
            (.fork [147, 151, 234, 235] 159
              (.stop [158, 167, 179, 218, 247, 275] 276)
              (.stop [175, 218, 275, 278, 170] 244))
            (.fork [] 158
              (.fork [159, 163] 147
                (.fork [] 151
                  (.fork [] 182
                    (.stop [183, 207] 208)
                    (.stop [195, 198, 211] 216))
                  (.stop [179, 218, 219, 194, 210] 180))
                (.stop [175, 218, 194, 198] 180))
              (.stop [171, 218, 219, 194, 183, 187, 209, 213] 164)))
          (.stop [119, 139, 114] 124))
        (.stop [99, 138, 139, 118, 126] 100))
      (.stop [95, 138, 139, 90, 118, 126] 100))
    (.fork [] 78
      (.fork [79, 83] 67
        (.fork [] 71
          (.fork [] 102
            (.stop [103, 127] 128)
            (.fork [] 146
              (.fork [147, 151] 159
                (.stop [158, 167, 179, 218, 219, 198, 206] 180)
                (.stop [175, 218, 219, 170, 198, 206] 180))
              (.fork [] 158
                (.fork [159, 163] 147
                  (.fork [] 151
                    (.fork [] 182
                      (.stop [183, 207] 208)
                      (.stop [195, 198, 211] 216))
                    (.stop [179, 218, 219, 194, 210] 180))
                  (.stop [175, 218, 194, 198] 180))
                (.stop [171, 218, 219, 194, 183, 187, 209, 213] 164))))
          (.stop [99, 138, 139, 114, 130] 100))
        (.stop [95, 138, 114, 118] 100))
      (.stop [91, 138, 139, 114, 103, 117, 129] 93)))⟩

private def group1_2 : Group := ⟨0x1011601161668011616681668688000161668166868801668680068000000,
  (.fork [1, 2, 3, 5, 6, 7, 21, 22, 10, 11, 15, 26, 27, 31, 38, 39, 51] 66
    (.fork [67, 71] 79
      (.fork [78, 87, 99] 103
        (.stop [102, 127] 129)
        (.fork [] 146
          (.stop [147, 234, 235, 238, 249, 251, 175, 245] 169)
          (.fork [] 158
            (.fork [159, 163] 147
              (.stop [155, 179, 218, 219, 194, 210] 180)
              (.stop [175, 218, 194, 198] 180))
            (.stop [171, 218, 219, 259, 194, 246, 263, 183, 209, 250] 264))))
      (.fork [95, 90] 103
        (.fork [102] 146
          (.stop [147, 234, 235, 238, 265, 267, 199, 261] 193)
          (.fork [] 158
            (.fork [159, 163] 147
              (.stop [155, 179, 219, 259, 210, 250] 264)
              (.stop [175, 218, 258, 198, 238] 264))
            (.stop [171, 218, 194, 183, 187, 197, 201] 152)))
        (.fork [] 146
          (.fork [147, 234, 235, 238] 159
            (.stop [158, 247] 249)
            (.stop [175, 259, 170] 244))
          (.fork [] 158
            (.fork [159, 163] 147
              (.stop [155, 179, 218, 219, 194, 210] 180)
              (.stop [175, 218, 194, 198] 180))
            (.stop [171, 218, 194, 183, 187, 197, 201] 152)))))
    (.fork [] 78
      (.fork [79, 83] 67
        (.fork [75, 99] 102
          (.stop [103, 127] 128)
          (.fork [115, 118] 146
            (.fork [147, 151] 159
              (.stop [158, 167, 179, 218, 219, 198, 206] 180)
              (.stop [175, 218, 219, 170, 198, 206] 180))
            (.fork [] 158
              (.stop [159, 246, 247, 250, 235] 236)
              (.stop [171, 218, 258, 194, 234, 263, 183, 197, 238] 264))))
        (.fork [95] 102
          (.stop [103, 127] 128)
          (.fork [] 103
            (.fork [] 146
              (.fork [147, 151] 159
                (.stop [167, 179, 218, 258, 198, 238] 264)
                (.stop [175, 218, 258, 198, 238] 264))
              (.fork [] 158
                (.stop [159, 246, 247, 250, 265, 211, 217, 235, 237] 172)
                (.stop [171, 218, 194, 183, 187, 197, 201] 152)))
            (.fork [] 146
              (.fork [147, 151] 159
                (.stop [158, 167, 179, 218, 219, 198, 206] 180)
                (.stop [175, 218, 219, 170, 198, 206] 180))
              (.fork [] 158
                (.stop [159, 246, 247, 250, 235, 237, 257] 172)
                (.stop [171, 218, 194, 183, 187, 197, 201] 152))))))
      (.fork [91] 102
        (.fork [] 67
          (.fork [94] 146
            (.fork [147, 151] 159
              (.stop [158, 167, 179, 219, 259, 206, 246] 260)
              (.stop [175, 219, 259, 170, 206, 246] 260))
            (.fork [] 158
              (.fork [159, 163] 147
                (.stop [155, 179, 238, 251] 256)
                (.stop [175, 218, 258, 194, 234] 260))
              (.stop [171, 218, 258, 194, 234] 260)))
          (.fork [] 79
            (.fork [] 146
              (.fork [147, 151] 159
                (.stop [167, 179, 250, 258] 236)
                (.stop [175, 219, 259, 170, 206, 246] 260))
              (.fork [] 158
                (.fork [159, 163] 147
                  (.stop [155, 179, 218, 258, 194, 234] 260)
                  (.stop [175, 218, 258, 194, 234] 260))
                (.stop [171, 218, 258, 194, 234] 260)))
            (.fork [] 146
              (.fork [147, 151] 159
                (.stop [158, 167, 179, 219, 259, 206, 246] 260)
                (.stop [175, 219, 259, 170, 206, 246] 260))
              (.fork [] 158
                (.fork [159, 163] 147
                  (.stop [155, 179, 218, 258, 194, 234] 260)
                  (.stop [175, 218, 258, 194, 234] 260))
                (.stop [171, 218, 258, 194, 234] 260)))))
        (.fork [] 146
          (.fork [147, 151] 159
            (.stop [158, 167, 179, 218, 219, 198, 206] 180)
            (.stop [175, 218, 219, 170, 198, 206] 180))
          (.fork [] 158
            (.fork [159, 163] 147
              (.stop [155, 179, 218, 219, 194, 210] 180)
              (.stop [175, 218, 194, 198] 180))
            (.stop [171, 218, 194, 183, 187, 197, 201] 152))))))⟩

private def group1_3 : Group := ⟨0x1011601161668001616681668688001161668166868801668680068000000,
  (.fork [1, 2, 3, 5, 6, 7, 21, 22, 10, 11, 15, 26, 27, 31, 38, 39, 51] 66
    (.fork [67, 71] 79
      (.stop [78, 87, 99, 138, 139, 118, 126] 100)
      (.stop [95, 138, 139, 90, 118, 126] 100))
    (.fork [] 78
      (.fork [79, 83] 67
        (.stop [75, 99, 138, 139, 114, 130] 100)
        (.stop [95, 138, 114, 118] 100))
      (.stop [91, 138, 114, 103, 107, 117, 121] 72)))⟩

private theorem rep1 : ∀ Q E, ¬ System (paint (15, 23, 39)) Q E :=
  check_sound (g := group1_0) (gs := [group1_1, group1_2, group1_3]) (by decide +kernel)

-- Pins (15, 23, 43)
private def group2_0 : Group := ⟨0x1401060220011406080040400001140208002840000220400040000000,
  (.fork [3, 5, 6, 7, 25, 26, 27, 18, 19, 33, 35] 43
    (.fork [41, 42] 67
      (.fork [73, 75] 83
        (.stop [81, 134, 106, 115] 120)
        (.fork [99] 103
          (.fork [101, 102] 62
            (.stop [82, 127, 134, 138] 120)
            (.fork [107, 135, 125, 79] 147
              (.stop [155, 199, 202, 213, 270, 179, 243] 256)
              (.fork [] 159
                (.fork [165, 167] 151
                  (.fork [] 183
                    (.stop [181, 182, 211, 266, 205, 222] 244)
                    (.stop [191, 215, 270, 271, 278, 230] 249))
                  (.stop [179, 258, 242, 269, 190, 199] 200))
                (.stop [175, 259, 250, 265, 267, 277, 214, 218, 189, 201] 152))))
          (.fork [111, 135] 78
            (.fork [79, 128] 147
              (.stop [155, 199, 202, 213, 270, 179, 243] 256)
              (.fork [] 159
                (.stop [165, 210, 211, 191, 270, 271, 278, 230] 249)
                (.fork [175, 258, 259, 250] 151
                  (.fork [153] 183
                    (.stop [211, 267] 276)
                    (.stop [191, 213, 254] 268))
                  (.stop [242, 269, 271, 277, 203] 217))))
            (.fork [126, 115] 39
              (.fork [] 147
                (.stop [155, 199, 202, 213, 271, 274, 179] 256)
                (.fork [] 159
                  (.stop [165, 210, 211, 191, 270, 271, 278, 230] 249)
                  (.fork [175, 258, 259] 146
                    (.stop [195, 275, 269, 270, 201, 153, 190, 230] 265)
                    (.fork [] 151
                      (.fork [153] 183
                        (.stop [199, 275, 266, 270] 228)
                        (.stop [191, 213, 254] 268))
                      (.stop [242, 271, 273, 277] 217)))))
              (.fork [129] 147
                (.stop [153, 155, 198, 199, 202, 215, 270, 209, 230] 248)
                (.fork [] 159
                  (.stop [165, 167, 251, 254, 269, 271, 277, 190] 209)
                  (.fork [175, 258, 259] 183
                    (.stop [199, 275, 266, 269, 270, 201, 229] 152)
                    (.stop [211, 213, 218, 254, 271] 272))))))))
      (.fork [] 79
        (.fork [77, 78] 102
          (.fork [103, 113, 115] 10
            (.fork [51] 63
              (.fork [75, 122, 133, 135, 137] 147
                (.stop [155, 199, 202, 215, 217, 258, 271] 272)
                (.fork [] 159
                  (.stop [165, 167, 251, 254, 269, 271, 277, 190] 209)
                  (.fork [175, 258, 259, 238] 146
                    (.stop [195, 275, 265, 269, 189, 201] 152)
                    (.fork [] 151
                      (.fork [153] 183
                        (.stop [199, 267] 272)
                        (.stop [191, 213, 254] 268))
                      (.stop [242, 271, 273, 277] 217)))))
              (.fork [111, 133, 135, 137] 147
                (.stop [155, 199, 202, 215, 217, 258, 271] 272)
                (.fork [] 159
                  (.stop [165, 167, 251, 254, 269, 271, 277, 190] 209)
                  (.fork [175, 258, 259, 238] 146
                    (.stop [195, 275, 265, 269, 189, 201] 152)
                    (.fork [] 163
                      (.stop [165, 214, 215, 279, 190] 265)
                      (.stop [254, 271, 273, 277] 217))))))
            (.fork [91] 63
              (.fork [75, 122, 133, 135] 146
                (.fork [194, 195] 142
                  (.fork [] 151
                    (.fork [153, 154] 159
                      (.stop [167, 251, 254, 269, 271, 277, 190] 209)
                      (.stop [175, 258, 275, 238, 265, 269] 188))
                    (.stop [202, 213, 271, 274, 179] 256))
                  (.stop [187, 215, 271, 274, 278] 256))
                (.fork [] 158
                  (.fork [] 222
                    (.fork [247] 163
                      (.stop [165, 166, 214, 215, 279, 190, 197, 266, 175, 239] 256)
                      (.stop [254, 269, 225, 186, 195, 201, 153, 183] 188))
                    (.fork [235, 257, 259] 147
                      (.stop [155, 178, 199, 202] 212)
                      (.stop [174, 250, 165, 167, 221, 254, 269, 183] 188)))
                  (.fork [171, 258, 259] 182
                    (.stop [183, 195, 275, 269, 189, 201] 152)
                    (.stop [207, 213, 218, 254, 271] 272))))
              (.fork [111, 133, 135] 146
                (.fork [194, 195] 142
                  (.fork [] 151
                    (.fork [153, 154] 159
                      (.stop [167, 251, 254, 269, 271, 277, 190] 209)
                      (.stop [175, 258, 275, 238, 265, 269] 188))
                    (.stop [202, 213, 271, 274, 179] 256))
                  (.stop [187, 215, 271, 274, 278] 256))
                (.fork [] 158
                  (.fork [] 222
                    (.fork [247] 163
                      (.stop [165, 214, 215, 279, 190, 266, 270] 228)
                      (.stop [254, 269, 225, 186, 195, 201, 153, 183] 188))
                    (.fork [235, 257] 147
                      (.stop [155, 178, 199, 202] 212)
                      (.stop [174, 250, 165, 221, 231, 269, 183] 188)))
                  (.fork [171, 258, 259] 182
                    (.stop [183, 195, 275, 269, 189, 201] 152)
                    (.stop [207, 213, 218, 254, 271] 272))))))
          (.stop [127, 130, 133, 134, 109, 75, 99, 123] 137))
        (.fork [95] 62
          (.fork [82, 83] 102
            (.fork [103, 113, 115] 63
              (.fork [75, 122, 135, 128] 147
                (.stop [155, 199, 202, 213, 271, 274, 179] 256)
                (.fork [] 159
                  (.stop [165, 210, 211, 191, 271, 278, 250] 264)
                  (.fork [175, 258, 259, 238] 146
                    (.stop [195, 275, 265, 269, 189, 201] 152)
                    (.stop [234, 227, 241, 253, 153, 214, 215, 279, 190] 265))))
              (.fork [111, 135, 128] 147
                (.stop [155, 199, 202, 213, 271, 274, 179] 256)
                (.fork [] 159
                  (.stop [165, 210, 211, 191, 270, 271, 278, 230] 249)
                  (.fork [175, 258, 259, 238] 146
                    (.stop [195, 275, 265, 269, 189, 201] 152)
                    (.stop [234, 227, 253, 165, 214, 215, 279, 190] 265)))))
            (.fork [127, 134, 136, 138, 121, 73, 110, 128] 147
              (.stop [155, 199, 202, 213, 215, 217, 258, 259, 275, 254] 269)
              (.fork [] 159
                (.fork [165, 167] 151
                  (.fork [] 183
                    (.stop [199, 211, 217, 258, 267] 272)
                    (.fork [191, 215] 158
                      (.fork [] 171
                        (.stop [258, 259, 238, 254, 267, 273, 194, 226] 260)
                        (.fork [218, 194] 223
                          (.stop [251, 254, 267, 226] 260)
                          (.stop [231, 271, 226] 260)))
                      (.stop [206, 195, 217, 258, 275, 238] 264)))
                  (.stop [179, 258, 259, 238, 254, 267, 273, 194, 226] 260))
                (.stop [175, 258, 238, 265, 267, 273, 211] 217))))
          (.fork [] 102
            (.fork [103, 115] 63
              (.fork [75, 122, 133, 135, 128] 147
                (.stop [155, 199, 202, 213, 271, 274, 179] 256)
                (.fork [] 159
                  (.stop [165, 210, 211, 191, 271, 278, 250] 264)
                  (.fork [175, 258, 259, 238] 146
                    (.stop [195, 275, 265, 269, 189, 201] 152)
                    (.fork [] 151
                      (.fork [153] 183
                        (.stop [199, 267] 272)
                        (.stop [191, 213, 254] 268))
                      (.stop [242, 271, 273, 277] 217)))))
              (.fork [111, 133, 135, 128] 147
                (.stop [155, 199, 202, 213, 271, 274, 179] 256)
                (.fork [] 159
                  (.stop [165, 210, 211, 191, 270, 271, 278, 230] 249)
                  (.fork [175, 258, 259, 238] 146
                    (.stop [195, 275, 265, 269, 189, 201] 152)
                    (.fork [] 163
                      (.stop [165, 214, 215, 279, 190] 265)
                      (.stop [254, 271, 273, 277] 217))))))
            (.fork [107, 133, 135, 125, 77] 39
              (.fork [] 147
                (.stop [155, 199, 202, 213, 215, 271, 278, 179] 256)
                (.fork [] 159
                  (.stop [165, 210, 211, 191, 271, 278, 246, 250, 261, 181] 220)
                  (.fork [175, 258, 259, 238] 163
                    (.stop [165, 214, 215, 279, 190] 265)
                    (.stop [254, 269, 271, 277, 210, 218, 189, 201] 152))))
              (.fork [130] 147
                (.stop [155, 199, 202, 213, 215, 271, 278, 179] 256)
                (.fork [] 159
                  (.fork [165, 167] 151
                    (.fork [] 183
                      (.stop [181, 182, 211, 266, 205, 222] 244)
                      (.stop [191, 215, 271, 278, 246, 250, 261, 181] 220))
                    (.stop [179, 258, 259, 238, 254, 265, 269] 188))
                  (.stop [175, 258, 259, 238, 265, 267, 277, 214, 218, 189, 201] 152))))))))
    (.fork [59, 48, 50] 66
      (.fork [114, 115] 71
        (.fork [73, 74] 79
          (.fork [77, 78, 127, 128, 130, 111, 133] 146
            (.stop [194, 195, 234, 263, 269, 270, 201, 153, 190, 230] 265)
            (.fork [] 158
              (.fork [] 147
                (.stop [153, 155, 198, 199, 202, 270, 230, 249, 251, 253, 211] 213)
                (.fork [] 159
                  (.stop [165, 167, 251, 254, 269, 190, 211] 212)
                  (.fork [175, 218, 219, 210, 181, 182] 151
                    (.fork [153] 163
                      (.fork [] 222
                        (.stop [235, 238, 267] 272)
                        (.stop [223, 263] 265))
                      (.stop [214, 270, 230, 251] 252))
                    (.stop [202, 271, 274, 234] 260))))
              (.stop [171, 219, 206, 183, 209, 250, 267, 269, 165] 188)))
          (.fork [95, 139, 125, 77, 81, 83, 134] 39
            (.fork [] 146
              (.stop [194, 195, 234, 263, 269, 270, 201, 153, 190, 230] 265)
              (.fork [] 158
                (.fork [246, 247] 141
                  (.stop [182, 183, 263, 269, 270, 189, 253] 164)
                  (.fork [223] 142
                    (.fork [] 163
                      (.fork [165, 166] 147
                        (.stop [155, 199, 202, 215, 271] 276)
                        (.stop [175, 218, 258, 275, 265, 269] 188))
                      (.stop [254, 269, 271, 277, 209, 210, 217, 173, 189] 152))
                    (.stop [227, 269, 271, 277, 209, 210, 217, 173, 189] 152)))
                (.stop [171, 218, 219, 258, 275, 206, 269, 183, 189, 201] 152)))
            (.fork [130] 146
              (.stop [194, 234, 235, 263, 265, 266, 269, 189, 237] 152)
              (.fork [] 158
                (.fork [246, 247] 141
                  (.stop [182, 183, 263, 266, 269, 189, 249] 164)
                  (.fork [223, 265, 267, 277, 217] 147
                    (.stop [153, 155, 178, 191] 213)
                    (.stop [174, 165, 167, 191, 254] 268)))
                (.stop [171, 218, 258, 275, 265, 266, 269, 189, 237] 152)))))
        (.fork [122] 83
          (.stop [82, 127] 133)
          (.fork [99, 139, 125, 77, 79, 81] 39
            (.fork [] 146
              (.stop [194, 195, 234, 263, 269, 201, 153, 190, 266, 181] 220)
              (.fork [] 158
                (.fork [246, 247] 141
                  (.stop [182, 183, 263, 269, 270, 189, 253] 164)
                  (.fork [223] 142
                    (.fork [] 163
                      (.fork [165, 166] 147
                        (.stop [155, 199, 202, 215, 271] 276)
                        (.stop [175, 218, 258, 275, 265, 269] 188))
                      (.stop [254, 269, 271, 277, 209, 210, 217, 173, 189] 152))
                    (.stop [227, 269, 271, 277, 209, 210, 217, 173, 189] 152)))
                (.stop [171, 218, 219, 258, 275, 206, 269, 183, 189, 201] 152)))
            (.fork [130] 146
              (.stop [194, 195, 234, 263, 265, 269, 189, 201] 152)
              (.fork [] 158
                (.fork [246, 247] 141
                  (.stop [182, 183, 263, 266, 269, 189, 249] 164)
                  (.fork [223, 265, 267, 277, 217] 147
                    (.stop [153, 155, 178, 191] 213)
                    (.stop [174, 165, 167, 191, 254] 268)))
                (.stop [171, 218, 258, 275, 265, 269, 189, 201] 152))))))
      (.fork [] 78
        (.fork [77, 79, 83] 67
          (.fork [73, 75, 99, 138, 139, 122] 39
            (.fork [] 146
              (.fork [194, 195] 151
                (.fork [153, 154] 159
                  (.stop [167, 211, 214, 271, 278, 205] 244)
                  (.stop [175, 258, 259, 275, 250, 265, 269] 188))
                (.stop [202, 271, 274, 257, 259, 277, 178] 213))
              (.fork [] 158
                (.fork [246, 247, 235, 257] 147
                  (.stop [155, 178, 199, 202, 215, 271] 276)
                  (.stop [174, 210, 165, 167, 191, 254] 268))
                (.stop [171, 218, 219, 258, 275, 206, 269, 183, 189, 201] 152)))
            (.fork [130, 102] 146
              (.fork [194, 195] 151
                (.fork [153, 154] 159
                  (.fork [167] 183
                    (.stop [211, 214, 266, 270] 228)
                    (.stop [191, 270, 230, 251] 252))
                  (.stop [175, 219, 259, 210, 250] 264))
                (.stop [202, 271, 274, 234] 260))
              (.fork [] 158
                (.fork [246, 247, 235, 257] 147
                  (.stop [155, 178, 199, 202, 215, 271] 276)
                  (.stop [174, 165, 167, 254, 269, 271, 277, 190] 209))
                (.stop [171, 218, 258, 275, 265, 269, 189, 201] 152))))
          (.fork [95, 138, 139, 134] 39
            (.fork [] 146
              (.fork [194, 195] 151
                (.fork [153, 154] 159
                  (.stop [167, 211, 214, 271, 278, 205] 244)
                  (.stop [175, 258, 275, 238, 265, 269] 188))
                (.stop [202, 271, 274, 257, 259, 277, 178] 213))
              (.fork [] 158
                (.fork [246, 247, 235, 257] 147
                  (.stop [155, 178, 199, 202, 215, 271] 276)
                  (.stop [174, 210, 165, 167, 191, 254] 268))
                (.stop [171, 218, 219, 258, 275, 206, 269, 183, 189, 201] 152)))
            (.fork [130, 102] 146
              (.fork [194, 195] 151
                (.fork [153, 154] 159
                  (.fork [167] 183
                    (.stop [181, 266, 267, 274, 222] 233)
                    (.stop [191, 270, 271, 274, 255] 256))
                  (.stop [175, 219, 258, 210, 238] 264))
                (.stop [202, 271, 274, 234] 260))
              (.fork [] 158
                (.fork [246, 247, 235, 257] 147
                  (.stop [155, 178, 199, 202, 215, 271] 276)
                  (.stop [174, 165, 167, 254, 269, 271, 277, 190] 209))
                (.stop [171, 218, 258, 275, 265, 266, 269, 189, 237] 152)))))
        (.fork [91, 138, 139, 126, 101, 103] 63
          (.fork [74, 75, 122] 39
            (.fork [] 146
              (.fork [195] 151
                (.fork [153, 154] 159
                  (.stop [167, 211, 214, 271, 274, 278] 256)
                  (.stop [175, 258, 275, 238, 265, 269] 188))
                (.stop [202, 271, 274, 257, 259, 277, 178] 213))
              (.fork [] 158
                (.fork [] 222
                  (.fork [247] 207
                    (.stop [209, 210, 217, 173, 153, 155, 178, 191] 213)
                    (.stop [279, 269, 213, 165, 166, 190, 197, 266, 175, 239] 256))
                  (.fork [235, 257, 259] 147
                    (.stop [155, 178, 199, 202, 215, 271] 276)
                    (.stop [174, 210, 211, 279, 165, 191] 268)))
                (.stop [171, 218, 219, 258, 275, 206, 269, 183, 189, 201] 152)))
            (.fork [129] 146
              (.fork [195] 151
                (.fork [153, 154] 159
                  (.stop [250, 239, 234, 221, 183, 191, 267] 268)
                  (.stop [175, 219, 258, 275, 210, 238] 265))
                (.stop [202, 271, 274, 257, 259, 277, 178] 213))
              (.fork [] 158
                (.fork [] 222
                  (.fork [247] 207
                    (.fork [217, 218] 147
                      (.stop [155, 178, 202] 213)
                      (.stop [174, 210, 250, 267, 269, 165] 188))
                    (.stop [279, 269, 213, 165, 166, 190, 197, 266, 175, 239] 256))
                  (.fork [235, 257, 259] 147
                    (.stop [155, 178, 199, 202, 215, 271] 276)
                    (.stop [174, 250, 165, 221, 183, 191, 267] 268)))
                (.stop [171, 218, 219, 258, 275, 206, 269, 183, 189, 201] 152))))
          (.fork [111] 39
            (.fork [] 146
              (.fork [195] 151
                (.fork [153, 154] 159
                  (.stop [167, 211, 214, 270, 271, 278, 230] 249)
                  (.stop [175, 258, 275, 269, 270, 190, 230] 265))
                (.stop [202, 271, 274, 257, 259, 277, 178] 213))
              (.fork [] 158
                (.fork [] 222
                  (.fork [247] 207
                    (.stop [209, 210, 217, 173, 153, 155, 178, 191] 213)
                    (.stop [279, 269, 270, 213, 165, 190, 230] 265))
                  (.fork [235, 257, 259] 147
                    (.stop [155, 178, 199, 202, 215, 271] 276)
                    (.stop [174, 210, 211, 279, 165, 191] 268)))
                (.stop [171, 218, 219, 258, 275, 206, 269, 183, 189, 201] 152)))
            (.fork [129] 146
              (.fork [195] 151
                (.fork [153, 154] 159
                  (.stop [250, 251, 231, 269, 271, 277, 190] 209)
                  (.stop [175, 219, 258, 275, 210, 266, 270] 228))
                (.stop [202, 271, 274, 257, 259, 277, 178] 213))
              (.fork [] 158
                (.fork [] 222
                  (.fork [247] 207
                    (.fork [217, 218] 147
                      (.stop [155, 178, 202] 213)
                      (.stop [174, 210, 250, 267, 269, 165] 188))
                    (.stop [279, 269, 270, 213, 165, 190, 230] 265))
                  (.fork [235, 257, 259] 147
                    (.stop [155, 178, 199, 202, 215, 271] 276)
                    (.stop [174, 250, 165, 221, 231, 269, 183] 188)))
                (.stop [171, 218, 219, 258, 275, 206, 269, 183, 189, 201] 152))))))))⟩

private def group2_1 : Group := ⟨0x1011201141648010212681628288001121468164828801448208028000000,
  (.fork [4, 24, 2, 5, 6, 7, 25, 26, 27, 10, 11, 15, 22, 23, 31, 38, 39] 43
    (.fork [] 66
      (.fork [67, 69, 71] 79
        (.fork [78, 85, 87, 99] 102
          (.fork [103, 111, 135] 146
            (.stop [151, 195, 202, 235, 242] 268)
            (.fork [] 158
              (.fork [159, 161, 163] 147
                (.fork [] 151
                  (.fork [] 182
                    (.stop [183, 207] 208)
                    (.stop [187, 270, 271, 255, 250, 265, 189] 228))
                  (.stop [179, 258, 242, 269, 186, 195] 200))
                (.stop [175, 259, 254, 269, 271, 277, 186] 205))
              (.fork [171, 258, 259, 246, 261, 263, 277, 218] 142
                (.stop [151, 202, 242] 268)
                (.stop [187, 270, 241, 253] 177))))
          (.stop [107, 127] 132))
        (.fork [95, 90] 102
          (.stop [103, 131, 134, 138] 120)
          (.stop [107, 127] 132)))
      (.fork [] 78
        (.fork [79] 67
          (.stop [118, 131, 134, 109, 126, 62] 104)
          (.fork [95] 103
            (.fork [102, 119] 62
              (.fork [71, 122, 133] 146
                (.stop [151, 194, 195, 202, 271, 274, 234] 260)
                (.fork [] 158
                  (.fork [159, 161, 163] 147
                    (.fork [] 151
                      (.fork [] 182
                        (.stop [183, 207] 208)
                        (.stop [187, 203, 271, 274, 238, 251] 256))
                      (.stop [179, 258, 242, 269, 271, 273, 186] 192))
                    (.stop [175, 258, 259, 254, 269, 271, 273, 186] 192))
                  (.fork [171, 258, 234] 182
                    (.stop [195, 263] 272)
                    (.stop [207, 218, 275, 269, 185, 201] 148))))
              (.fork [107, 133] 146
                (.stop [149, 151, 195, 202, 270, 271, 274, 226] 233)
                (.fork [] 158
                  (.fork [159, 161, 163] 147
                    (.fork [] 151
                      (.fork [] 182
                        (.stop [183, 207] 208)
                        (.stop [187, 203, 271, 274, 238, 251] 256))
                      (.stop [179, 258, 259, 254, 269, 271, 273, 186] 192))
                    (.stop [175, 258, 259, 254, 269, 271, 273, 186] 192))
                  (.fork [171, 258, 234] 182
                    (.stop [195, 263] 272)
                    (.stop [207, 218, 275, 269, 185, 201] 148)))))
            (.stop [131, 134, 109, 126, 62] 104)))
        (.fork [91] 102
          (.fork [103] 63
            (.fork [86, 87, 131, 134, 136, 138, 121] 146
              (.fork [147, 194, 195] 159
                (.stop [158, 207, 278, 279, 246, 274] 233)
                (.stop [175, 258, 275, 277, 170] 204))
              (.fork [] 158
                (.fork [159, 163] 147
                  (.fork [] 151
                    (.stop [242, 255, 257, 277, 279, 218, 269] 201)
                    (.stop [179, 259, 250, 254] 228))
                  (.stop [175, 259, 250, 254] 228))
                (.stop [171, 258, 234, 261, 263, 273, 207] 217)))
            (.fork [111, 133, 135, 105, 129] 146
              (.stop [149, 151, 195, 202, 270, 271, 226, 235, 240, 272] 121)
              (.fork [] 158
                (.fork [159, 161, 163] 147
                  (.fork [] 151
                    (.fork [] 182
                      (.stop [183, 207] 208)
                      (.stop [187, 270, 271, 255, 250, 265, 189] 228))
                    (.stop [179, 258, 259, 234, 254, 261, 269] 184))
                  (.stop [175, 258, 259, 234, 254, 261, 269] 184))
                (.fork [171, 258, 259, 234, 261, 263, 277, 218, 272, 121] 142
                  (.stop [151, 202, 242] 268)
                  (.stop [187, 270, 241, 253] 177)))))
          (.stop [127, 134, 138, 105, 121] 68))))
    (.fork [59] 66
      (.fork [67, 69, 71] 79
        (.fork [78, 87, 99, 138, 139, 122, 126] 146
          (.stop [151, 195, 202, 235, 242] 268)
          (.fork [] 158
            (.fork [159, 161, 163] 147
              (.fork [] 151
                (.fork [] 182
                  (.stop [183, 207] 208)
                  (.stop [187, 203, 270, 271, 274, 226] 232))
                (.stop [179, 218, 258, 202, 242] 268))
              (.stop [175, 219, 259, 214, 254] 268))
            (.stop [171, 219, 259, 206, 246] 260)))
        (.stop [95, 139, 90, 126, 130] 100))
      (.fork [] 78
        (.fork [79] 67
          (.fork [118, 119, 131, 137, 126] 71
            (.fork [69, 107] 146
              (.stop [149, 151, 195, 202, 270, 271, 274, 226] 233)
              (.fork [] 158
                (.fork [159, 163] 147
                  (.stop [238, 239, 251, 277, 279, 214, 273, 201, 217] 176)
                  (.stop [175, 218, 219, 214, 271, 274, 238, 251] 257))
                (.fork [171, 218, 219, 206, 183] 143
                  (.fork [] 151
                    (.stop [178, 214, 243, 271] 272)
                    (.stop [202, 271, 274, 238] 264))
                  (.stop [191, 271, 274, 238] 264))))
            (.stop [98, 122] 133))
          (.fork [95, 138, 139, 130, 102] 62
            (.fork [71, 122] 146
              (.stop [151, 194, 195, 202, 271, 274, 234] 260)
              (.fork [] 158
                (.fork [159, 161, 163] 147
                  (.fork [] 151
                    (.fork [] 182
                      (.stop [183, 207] 208)
                      (.stop [187, 203, 271, 274, 238, 251] 256))
                    (.stop [179, 218, 258, 202, 242] 268))
                  (.stop [175, 218, 219, 258, 275, 214] 268))
                (.stop [171, 218, 219, 258, 275, 206, 234] 261)))
            (.fork [107] 146
              (.stop [149, 151, 195, 202, 270, 271, 274, 226] 233)
              (.fork [] 158
                (.fork [159, 161, 163] 147
                  (.fork [] 151
                    (.fork [] 182
                      (.stop [183, 207] 208)
                      (.stop [187, 203, 271, 274, 238, 251] 256))
                    (.stop [179, 218, 258, 275, 202] 268))
                  (.stop [175, 218, 219, 258, 275, 214] 268))
                (.stop [171, 218, 219, 258, 275, 206, 234] 261)))))
        (.fork [91, 138, 139, 126, 103, 129, 85, 87, 111, 105] 146
          (.stop [149, 151, 195, 202, 270, 271, 274, 226] 233)
          (.fork [] 158
            (.fork [159, 161, 163] 147
              (.fork [] 151
                (.fork [] 182
                  (.stop [183, 207] 208)
                  (.stop [187, 203, 270, 271, 274, 255] 256))
                (.stop [179, 218, 258, 275, 234] 260))
              (.stop [175, 218, 258, 275, 234] 260))
            (.stop [171, 219, 258, 206, 234] 260))))))⟩

private def group2_2 : Group := ⟨0x1011601121468011614681668688001161668166068801668608068000000,
  (.fork [4, 24, 2, 3, 5, 6, 7, 25, 26, 27, 10, 11, 15, 22, 23, 31, 38, 39] 43
    (.fork [] 66
      (.stop [71, 114, 115, 122, 133, 135, 99, 125] 89)
      (.fork [] 78
        (.fork [81, 83] 71
          (.fork [73, 74] 79
            (.fork [] 102
              (.fork [103, 111, 115, 127] 51
                (.fork [] 146
                  (.fork [147, 149, 151] 159
                    (.stop [158, 167, 179, 218, 219, 202, 206, 262, 270] 224)
                    (.stop [175, 219, 170, 206, 210] 180))
                  (.fork [] 158
                    (.stop [161, 163, 247, 254, 269, 271, 277, 186] 205)
                    (.stop [171, 218, 219, 206, 263, 274, 278] 257)))
                (.fork [137] 146
                  (.fork [147, 149, 151] 159
                    (.stop [165, 167, 179, 258, 259, 254, 269, 271, 273, 190] 196)
                    (.fork [175, 258, 170] 182
                      (.stop [183, 211, 218, 263] 272)
                      (.stop [187, 207] 212)))
                  (.fork [] 158
                    (.stop [161, 163, 247, 254, 269, 271, 277, 186] 205)
                    (.stop [171, 258, 259, 234, 263, 273, 277] 217))))
              (.fork [107, 123, 135] 51
                (.fork [] 146
                  (.fork [147, 149, 151] 159
                    (.stop [167, 179, 218, 219, 202, 270, 271, 278, 226] 244)
                    (.stop [175, 219, 170, 206, 210] 180))
                  (.fork [] 158
                    (.stop [161, 163, 247, 254, 269, 271, 277, 186] 205)
                    (.stop [171, 219, 206, 183, 209, 165, 191, 270, 271, 278, 185, 226] 244)))
                (.fork [137] 146
                  (.fork [147, 149, 151] 159
                    (.stop [165, 167, 179, 258, 259, 254, 269, 271, 273, 190] 196)
                    (.fork [175, 258, 259, 170] 182
                      (.stop [183, 211, 213, 218, 254, 271] 272)
                      (.stop [187, 207] 212)))
                  (.fork [] 158
                    (.stop [161, 163, 247, 254, 269, 271, 277, 186] 205)
                    (.fork [171, 258, 259, 234] 182
                      (.stop [263, 273, 277] 217)
                      (.stop [207, 213, 218, 254, 271] 272))))))
            (.fork [95] 102
              (.stop [103, 127] 128)
              (.fork [107, 123, 135, 130] 146
                (.fork [147, 151] 159
                  (.stop [165, 167, 179, 258, 259, 238, 254, 265, 269] 188)
                  (.stop [175, 258, 259, 238, 267, 273, 277] 217))
                (.fork [] 158
                  (.stop [159, 161, 163, 247, 250, 254, 267, 269, 277, 186] 205)
                  (.fork [171, 258, 259, 234] 182
                    (.stop [263, 273, 277] 217)
                    (.stop [207, 213, 218, 254, 271] 272))))))
          (.fork [99] 102
            (.fork [115, 122, 127] 146
              (.fork [147, 151] 159
                (.stop [165, 167, 179, 258, 242, 269, 271, 273, 190] 196)
                (.stop [175, 258, 259, 242, 271, 273, 277] 217))
              (.fork [] 158
                (.stop [161, 163, 247, 254, 269, 271, 277, 186] 205)
                (.stop [171, 258, 259, 234, 263, 273, 277] 217)))
            (.fork [107, 135] 79
              (.fork [] 146
                (.fork [147, 151] 159
                  (.stop [165, 167, 179, 258, 242, 269, 190, 199] 200)
                  (.stop [175, 258, 259, 242, 269, 271, 277, 203] 217))
                (.fork [] 158
                  (.stop [161, 163, 247, 254, 269, 271, 277, 186] 205)
                  (.fork [171, 258, 259, 234] 182
                    (.stop [183, 263, 277, 213, 214, 218, 254, 272, 118, 189, 230] 264)
                    (.stop [207, 213, 214, 254, 185] 225))))
              (.fork [130, 117, 119] 146
                (.fork [147, 151] 159
                  (.stop [165, 167, 179, 258, 238, 242, 265, 269] 188)
                  (.stop [175, 258, 259, 238, 267, 273, 277] 217))
                (.fork [] 158
                  (.stop [159, 161, 163, 247, 250, 254, 267, 269, 277, 186] 205)
                  (.fork [171, 258, 259, 234] 182
                    (.stop [263, 273, 277] 217)
                    (.stop [207, 213, 218, 254, 271] 272)))))))
        (.fork [91] 102
          (.fork [103, 115] 63
            (.stop [75, 86, 122, 131] 132)
            (.fork [111, 133, 135] 146
              (.fork [147, 149, 151] 159
                (.stop [158, 167, 179, 259, 246, 254, 261, 269] 184)
                (.stop [175, 259, 170, 246, 261, 263, 277, 187] 212))
              (.fork [] 158
                (.fork [159, 161, 163] 147
                  (.stop [155, 198, 199, 202, 211] 212)
                  (.stop [175, 258, 259, 234, 254, 261, 269] 184))
                (.stop [171, 258, 259, 234, 263, 273, 277] 217))))
          (.stop [127, 134, 138, 105, 121] 68))))
    (.fork [59] 66
      (.fork [67, 71, 114] 79
        (.stop [87, 99, 139, 90] 124)
        (.stop [95, 139, 90] 124))
      (.fork [] 78
        (.fork [81, 83] 71
          (.fork [73, 74] 79
            (.fork [] 102
              (.fork [103, 111, 115, 127] 146
                (.fork [147, 149, 151] 159
                  (.stop [158, 167, 179, 218, 219, 202, 206, 262, 270] 224)
                  (.stop [175, 219, 170, 206, 210] 180))
                (.fork [] 158
                  (.stop [161, 163, 247, 254, 269, 271, 277, 186] 205)
                  (.stop [171, 218, 219, 206, 263, 274, 278] 257)))
              (.fork [107] 146
                (.fork [147, 149, 151] 159
                  (.stop [167, 179, 218, 202, 270, 226, 247] 252)
                  (.stop [175, 219, 170, 206, 210] 180))
                (.fork [] 158
                  (.stop [161, 163, 247, 254, 269, 186, 207] 212)
                  (.stop [171, 219, 206, 183, 209, 165, 167, 191, 270, 185, 226, 247] 252))))
            (.fork [95, 138, 139, 130, 134] 146
              (.fork [147, 151] 159
                (.stop [167, 179, 218, 258, 275, 238] 264)
                (.stop [175, 219, 258, 210, 238] 264))
              (.fork [] 158
                (.stop [159, 161, 163, 247, 250, 254, 267, 269, 277, 186] 205)
                (.stop [171, 218, 219, 258, 275, 206, 234] 261))))
          (.fork [99, 138, 139, 122] 79
            (.fork [93] 146
              (.fork [147, 151] 159
                (.stop [167, 179, 218, 258, 202, 242] 268)
                (.stop [175, 218, 219, 258, 275, 210, 238] 265))
              (.fork [] 158
                (.stop [161, 163, 247, 254, 269, 271, 277, 186] 205)
                (.stop [171, 218, 219, 258, 275, 206, 234] 261)))
            (.fork [130, 117] 146
              (.fork [147, 151] 159
                (.stop [167, 179, 218, 258, 275, 238] 264)
                (.stop [175, 219, 258, 210, 238] 264))
              (.fork [] 158
                (.stop [159, 161, 163, 247, 250, 254, 267, 269, 277, 186] 205)
                (.stop [171, 218, 219, 258, 275, 206, 234] 261)))))
        (.fork [91, 138, 139, 126] 146
          (.fork [147, 151] 159
            (.stop [158, 167, 179, 219, 259, 206, 246] 260)
            (.stop [175, 219, 259, 170, 206, 246] 260))
          (.fork [] 158
            (.fork [159, 163] 147
              (.stop [155, 179, 198, 211] 216)
              (.stop [175, 218, 258, 275, 234] 260))
            (.stop [171, 219, 258, 206, 234] 260))))))⟩

private def group2_3 : Group := ⟨0x1011601161668001616601668688001161660166868801668608068000000,
  (.fork [4, 24, 2, 3, 5, 6, 7, 25, 26, 27, 10, 11, 15, 22, 23, 31, 38, 39] 43
    (.fork [] 66
      (.stop [71, 114, 115, 122, 133, 135, 99, 125] 89)
      (.fork [] 78
        (.fork [79, 81, 83] 67
          (.stop [75, 118, 119, 122, 131] 132)
          (.fork [95] 102
            (.fork [115, 127, 130] 71
              (.fork [] 146
                (.stop [151, 194, 195, 202, 213, 215, 179, 205, 247, 254, 258, 271] 272)
                (.fork [] 158
                  (.stop [163, 246, 247, 254, 235] 240)
                  (.stop [171, 258, 259, 234, 261, 263, 277, 213, 214, 254, 185] 225)))
              (.fork [122] 146
                (.stop [149, 151, 195, 202, 270, 271, 274, 226] 233)
                (.fork [] 158
                  (.stop [159, 161, 163, 247, 250, 254, 267, 269, 277, 186] 205)
                  (.stop [171, 258, 259, 234, 261, 263, 277, 213, 214, 254, 185] 225))))
            (.fork [107, 135, 130, 119] 146
              (.stop [149, 151, 195, 202, 270, 271, 274, 226] 233)
              (.fork [] 158
                (.stop [159, 161, 163, 247, 250, 254, 267, 269, 277, 186] 205)
                (.fork [171, 258, 259, 234] 182
                  (.stop [195, 263] 272)
                  (.stop [207, 213, 214, 254, 185] 225))))))
        (.fork [91] 102
          (.fork [115] 71
            (.fork [69, 73, 74, 98] 103
              (.fork [] 146
                (.stop [151, 194, 195, 202, 213, 215, 179, 205] 169)
                (.fork [] 158
                  (.fork [159, 161] 147
                    (.stop [155, 198, 199, 202, 211] 212)
                    (.stop [175, 258, 234, 238, 261, 265, 187, 211] 212))
                  (.stop [171, 258, 259, 234, 261, 207, 213, 214, 254, 185] 225)))
              (.fork [111, 135] 146
                (.stop [149, 151, 195, 202, 270, 271, 274, 226] 233)
                (.fork [] 158
                  (.fork [159, 161, 163] 147
                    (.stop [155, 198, 199, 202, 211] 212)
                    (.stop [175, 258, 259, 234, 254, 261, 269] 184))
                  (.stop [171, 258, 259, 234, 261, 263, 277, 213, 214, 254, 185] 225))))
            (.fork [122, 133, 135, 105] 79
              (.fork [] 146
                (.stop [149, 151, 195, 202, 270, 271, 274, 226] 233)
                (.fork [] 158
                  (.fork [159, 161, 163] 147
                    (.stop [155, 198, 199, 202, 211] 212)
                    (.stop [175, 258, 259, 234, 254, 261, 269] 184))
                  (.stop [171, 258, 259, 234, 261, 263, 277, 213, 214, 254, 185] 225)))
              (.fork [] 146
                (.stop [149, 151, 195, 202, 270, 271, 274, 226] 233)
                (.fork [] 158
                  (.fork [159, 161, 163] 147
                    (.stop [155, 198, 199, 202, 211] 212)
                    (.stop [175, 258, 259, 234, 254, 261, 269] 184))
                  (.stop [171, 258, 259, 234, 261, 263, 277, 213, 214, 254, 185] 225)))))
          (.stop [127, 134, 138, 105, 121] 68))))
    (.fork [59] 66
      (.fork [67, 71, 114] 79
        (.stop [78, 87, 99, 127] 136)
        (.stop [95, 139, 90] 124))
      (.fork [] 78
        (.fork [79, 81, 83] 67
          (.stop [75, 99, 118, 131] 136)
          (.fork [95, 138, 139, 130, 134] 146
            (.stop [149, 151, 195, 202, 270, 271, 274, 226] 233)
            (.fork [] 158
              (.stop [159, 161, 163, 247, 250, 254, 267, 269, 277, 186] 205)
              (.fork [171, 258, 259, 234] 182
                (.stop [195, 263] 272)
                (.fork [207] 142
                  (.stop [163, 227] 252)
                  (.stop [187, 213, 254] 268))))))
        (.fork [91, 138, 139, 126] 71
          (.fork [69, 98, 134] 79
            (.fork [] 146
              (.stop [149, 151, 195, 202, 270, 271, 274, 226] 233)
              (.fork [] 158
                (.fork [159, 161, 163] 147
                  (.stop [155, 179, 199, 202, 258, 271] 272)
                  (.stop [175, 258, 259, 234, 254, 261, 269] 184))
                (.fork [171, 258, 259, 234, 261, 263, 277] 142
                  (.stop [163, 227] 252)
                  (.stop [187, 213, 254] 268))))
            (.fork [] 146
              (.stop [149, 151, 195, 202, 270, 271, 274, 226] 233)
              (.fork [] 158
                (.fork [159, 161, 163] 147
                  (.stop [155, 179, 199, 202, 258, 271] 272)
                  (.stop [175, 258, 259, 234, 254, 261, 269] 184))
                (.fork [171, 258, 259, 234, 261, 263, 277] 142
                  (.stop [163, 227] 252)
                  (.stop [187, 213, 254] 268)))))
          (.fork [122, 105] 79
            (.fork [87] 146
              (.stop [149, 151, 195, 202, 270, 271, 274, 226] 233)
              (.fork [] 158
                (.fork [159, 161, 163] 147
                  (.stop [155, 179, 199, 202, 258, 271] 272)
                  (.stop [175, 258, 259, 234, 254, 261, 269] 184))
                (.fork [171, 258, 234, 261, 263, 273] 142
                  (.stop [151, 227] 240)
                  (.stop [187, 201, 242] 268))))
            (.fork [] 146
              (.stop [149, 151, 195, 202, 270, 271, 274, 226] 233)
              (.fork [] 158
                (.fork [159, 161, 163] 147
                  (.stop [155, 179, 199, 202, 258, 271] 272)
                  (.stop [175, 258, 234, 261, 263, 273, 187, 201, 242] 268))
                (.fork [171, 258, 234, 261, 263, 273] 142
                  (.stop [151, 227] 240)
                  (.stop [187, 201, 242] 268)))))))))⟩

private def group2_4 : Group := ⟨0x1010601161668011616681668688001061668166868801668608068000000,
  (.fork [4, 24, 2, 3, 5, 6, 7, 25, 26, 27, 10, 11, 15, 22, 31, 38, 39] 43
    (.fork [] 66
      (.fork [67, 71, 114, 115] 79
        (.fork [78, 87, 99, 127, 136] 146
          (.stop [151, 194, 195, 202, 215, 217, 170] 204)
          (.fork [] 158
            (.fork [159, 161] 147
              (.stop [155, 198, 199, 202, 211] 212)
              (.fork [175, 258, 238] 182
                (.stop [183, 207] 208)
                (.stop [187, 215, 210, 267, 273] 196)))
            (.fork [171, 258, 259, 246] 182
              (.stop [195, 263] 272)
              (.stop [207, 218, 275] 276))))
        (.fork [95, 90, 127, 136] 146
          (.stop [151, 194, 195, 202, 215, 217, 170] 204)
          (.fork [] 158
            (.fork [159, 161] 147
              (.stop [155, 198, 199, 202, 211] 212)
              (.fork [175, 258, 238] 182
                (.stop [183, 207] 208)
                (.stop [187, 215, 210, 267, 273] 196)))
            (.fork [171, 258, 259, 246] 182
              (.stop [195, 263] 272)
              (.stop [207, 218, 275] 276)))))
      (.fork [] 78
        (.fork [79, 83] 67
          (.fork [75, 99, 118, 119, 131, 136] 146
            (.stop [151, 194, 195, 202, 215, 217, 170] 204)
            (.fork [] 158
              (.stop [159, 246, 247, 250, 235] 236)
              (.fork [171, 258, 234] 182
                (.stop [195, 263] 272)
                (.stop [207, 218, 275] 276))))
          (.fork [95] 102
            (.stop [103, 127] 128)
            (.fork [] 103
              (.fork [119] 146
                (.stop [151, 194, 195, 202, 213, 215, 179, 205] 169)
                (.fork [] 158
                  (.stop [159, 246, 247, 250, 235, 237, 257] 172)
                  (.fork [171, 258, 259, 234] 182
                    (.stop [195, 263] 272)
                    (.stop [207, 213, 214, 254, 185] 225))))
              (.fork [131, 136, 138] 146
                (.stop [151, 194, 195, 202, 215, 217, 170] 204)
                (.fork [] 158
                  (.stop [159, 246, 247, 250, 235, 237, 257] 172)
                  (.fork [171, 258, 234] 182
                    (.stop [195, 263] 272)
                    (.stop [207, 218, 275] 276)))))))
        (.fork [91] 102
          (.fork [103, 115] 63
            (.fork [86, 131, 136] 146
              (.stop [151, 194, 195, 202, 215, 217, 170] 204)
              (.fork [] 158
                (.fork [159, 161] 147
                  (.stop [155, 198, 199, 202, 211] 212)
                  (.stop [175, 258, 234, 261, 263, 273, 187, 198, 211] 212))
                (.stop [171, 258, 234, 261, 263, 273, 207] 217)))
            (.fork [] 79
              (.fork [] 146
                (.stop [151, 194, 195, 202, 213, 215, 179, 205] 169)
                (.fork [] 158
                  (.fork [159, 161] 147
                    (.stop [155, 198, 199, 202, 211] 212)
                    (.stop [175, 258, 234, 261, 263, 273, 187, 198, 211] 212))
                  (.stop [171, 258, 234, 261, 263, 273, 207] 217)))
              (.fork [131, 136] 146
                (.stop [151, 194, 195, 202, 215, 217, 170] 204)
                (.fork [] 158
                  (.fork [159, 161] 147
                    (.stop [155, 198, 199, 202, 211] 212)
                    (.stop [175, 258, 234, 261, 263, 273, 187, 198, 211] 212))
                  (.stop [171, 258, 234, 261, 263, 273, 207] 217)))))
          (.fork [127, 136, 138] 62
            (.fork [71, 83] 146
              (.stop [151, 194, 195, 202, 215, 217, 170] 204)
              (.fork [] 158
                (.fork [159, 163] 147
                  (.stop [155, 198, 199, 202, 211] 212)
                  (.stop [175, 258, 259, 234, 254] 224))
                (.stop [171, 258, 259, 234, 227, 241, 253] 177)))
            (.fork [] 146
              (.stop [151, 194, 195, 202, 215, 217, 170] 204)
              (.fork [] 158
                (.fork [159, 161] 147
                  (.stop [155, 198, 199, 202, 211] 212)
                  (.fork [175, 258, 259] 182
                    (.stop [183, 207] 208)
                    (.stop [187, 215, 210, 199, 275, 266, 236, 248] 93)))
                (.fork [171, 258, 234] 182
                  (.stop [195, 263] 272)
                  (.stop [207, 218, 275] 276))))))))
    (.fork [59] 66
      (.fork [67, 71, 114] 79
        (.stop [78, 87, 99, 127] 136)
        (.stop [95, 139, 90] 124))
      (.fork [] 78
        (.fork [79, 83] 67
          (.stop [75, 99, 118, 131] 136)
          (.fork [95, 138, 139, 130, 102] 146
            (.fork [147, 151, 194] 159
              (.stop [158, 167, 179, 207] 216)
              (.stop [175, 219, 170] 204))
            (.fork [] 158
              (.stop [159, 246, 247, 250, 267, 277, 206] 260)
              (.stop [171, 218, 219, 258, 275, 206, 234] 261))))
        (.fork [91, 138, 139, 126] 146
          (.fork [147, 151, 194] 159
            (.stop [158, 167, 179, 207] 216)
            (.stop [175, 219, 170] 204))
          (.fork [] 158
            (.fork [159, 163] 147
              (.stop [155, 179, 198, 211] 216)
              (.stop [175, 218, 258, 275, 234] 260))
            (.stop [171, 219, 258, 206, 234] 260))))))⟩

private def group2_5 : Group := ⟨0x1011600161668011616681668688000161668166868801668608068000000,
  (.fork [4, 24, 2, 3, 5, 6, 7, 25, 26, 27, 10, 11, 15, 22, 23, 31, 38, 39] 43
    (.fork [] 66
      (.stop [71, 114, 115, 122, 133, 135, 99, 125] 89)
      (.fork [] 78
        (.fork [79, 81, 83] 67
          (.stop [75, 118, 119, 122, 131] 132)
          (.fork [] 102
            (.stop [103, 127] 128)
            (.fork [107, 135, 130, 119] 146
              (.stop [149, 151, 195, 202, 270, 271, 274, 226] 233)
              (.fork [] 158
                (.stop [159, 161, 163, 247, 250, 254, 267, 269, 277, 186] 205)
                (.fork [171] 182
                  (.fork [183, 195] 143
                    (.stop [155, 166, 202, 211] 212)
                    (.stop [191, 215, 270, 271, 278, 185, 226] 244))
                  (.stop [207, 214, 218, 185, 201] 148))))))
        (.fork [] 102
          (.fork [103, 115] 63
            (.stop [75, 86, 122, 131] 132)
            (.fork [111, 135, 105, 129] 146
              (.stop [149, 151, 195, 202, 270, 271, 274, 226] 233)
              (.fork [] 158
                (.fork [159, 161] 147
                  (.stop [155, 198, 199, 202, 211] 212)
                  (.fork [] 182
                    (.stop [183, 207] 208)
                    (.stop [187, 215, 270, 271, 278, 226] 245)))
                (.fork [171] 182
                  (.stop [183, 262, 263, 266, 247] 248)
                  (.stop [207, 214, 218, 185, 201] 148)))))
          (.stop [127, 134, 105, 63, 71, 110, 119] 120))))
    (.fork [59] 66
      (.fork [69, 71, 114, 115, 122] 79
        (.fork [78, 127, 130] 146
          (.stop [151, 195, 202, 235, 242] 268)
          (.fork [] 158
            (.fork [159, 161, 163] 147
              (.stop [155, 179, 198, 211] 216)
              (.stop [175, 218, 219, 214, 270, 271, 274, 226] 232))
            (.stop [171, 219, 206, 183, 209, 250, 267, 269, 165] 188)))
        (.fork [] 146
          (.stop [151, 195, 202, 235, 242] 268)
          (.fork [] 158
            (.fork [159, 161, 163] 147
              (.stop [155, 179, 198, 211] 216)
              (.stop [175, 218, 219, 214, 270, 271, 274, 226] 232))
            (.stop [171, 218, 219, 206, 183, 209, 165, 191, 270, 271, 274, 185, 226] 232))))
      (.fork [] 78
        (.fork [79, 81, 83] 67
          (.fork [73, 75, 119, 122] 146
            (.stop [149, 151, 195, 202, 270, 271, 274, 226] 233)
            (.fork [] 158
              (.stop [161, 163, 247, 254, 269, 186, 207] 212)
              (.stop [171, 218, 219, 206, 183, 209, 165, 191, 270, 271, 274, 230] 236)))
          (.fork [] 102
            (.stop [103, 127] 128)
            (.fork [107] 103
              (.fork [119] 146
                (.stop [149, 151, 195, 202, 270, 271, 274, 226] 233)
                (.fork [] 158
                  (.stop [159, 161, 163, 247, 250, 254, 265, 269, 186, 207] 208)
                  (.stop [171, 219, 206, 183, 209, 165, 167, 191, 270, 185, 226, 247] 252)))
              (.fork [] 146
                (.stop [149, 151, 195, 202, 270, 271, 226, 235, 240, 272] 121)
                (.fork [] 158
                  (.stop [161, 163, 247, 254, 269, 186, 207] 212)
                  (.stop [171, 219, 206, 183, 209, 165, 167, 191, 270, 185, 226, 247] 252))))))
        (.fork [] 102
          (.fork [101, 103, 115] 63
            (.fork [62, 75, 87, 122] 146
              (.stop [149, 151, 195, 202, 270, 271, 274, 226] 233)
              (.fork [] 158
                (.fork [159, 161, 163] 147
                  (.stop [155, 179, 198, 211] 216)
                  (.stop [175, 219, 214, 270, 226, 247] 252))
                (.stop [171, 219, 206, 262, 181, 183, 209, 223, 247] 249)))
            (.fork [111, 105] 79
              (.fork [87] 146
                (.stop [149, 151, 195, 202, 270, 271, 274, 226] 233)
                (.fork [] 158
                  (.fork [159, 161, 163] 147
                    (.stop [155, 179, 198, 211] 216)
                    (.stop [175, 219, 214, 270, 226, 247] 252))
                  (.stop [171, 219, 206, 262, 181, 183, 209, 223] 248)))
              (.fork [131, 133] 146
                (.stop [149, 151, 195, 202, 270, 271, 274, 226] 233)
                (.fork [] 158
                  (.fork [159, 161, 163] 147
                    (.stop [155, 179, 198, 211] 216)
                    (.stop [175, 219, 214, 270, 226, 247] 252))
                  (.stop [171, 219, 206, 262, 181, 183, 209, 223, 247] 249)))))
          (.fork [127] 62
            (.fork [63, 71, 83] 103
              (.fork [119, 122] 146
                (.stop [151, 194, 195, 202, 271, 274, 234] 260)
                (.fork [] 158
                  (.fork [159, 163] 147
                    (.stop [155, 179, 198, 211] 216)
                    (.stop [175, 219, 210, 214, 266, 270, 189] 228))
                  (.stop [171, 219, 206, 183, 209, 165, 167, 191, 270, 230, 251] 252)))
              (.fork [111] 146
                (.stop [151, 194, 195, 202, 270, 271, 243, 262] 233)
                (.fork [] 158
                  (.fork [159, 163] 147
                    (.stop [155, 179, 198, 211] 216)
                    (.stop [175, 219, 210, 214, 270, 271, 182, 255, 262] 245))
                  (.stop [171, 219, 206, 183, 209, 165, 167, 191, 270, 230, 251] 252))))
            (.fork [107, 133] 146
              (.stop [149, 151, 195, 202, 270, 271, 226, 235, 240, 272] 121)
              (.fork [] 158
                (.fork [159, 161, 163] 147
                  (.stop [155, 179, 198, 211] 216)
                  (.stop [175, 219, 214, 270, 226, 247] 252))
                (.stop [171, 219, 206, 183, 209, 165, 167, 191, 270, 271, 255, 250, 264, 109] 228))))))))⟩

private theorem rep2 : ∀ Q E, ¬ System (paint (15, 23, 43)) Q E :=
  check_sound (g := group2_0) (gs := [group2_1, group2_2, group2_3, group2_4, group2_5]) (by decide +kernel)

-- Pins (15, 23, 57)
private def group3_0 : Group := ⟨0x20000000,
  (.stop [2, 6, 48] 12)⟩

private def group3_1 : Group := ⟨0x1011601161668011616681668688001161668166868801468688048000000,
  (.stop [1, 5, 48] 8)⟩

private theorem rep3 : ∀ Q E, ¬ System (paint (15, 23, 57)) Q E :=
  check_sound (g := group3_0) (gs := [group3_1]) (by decide +kernel)

-- Pins (15, 23, 99)
private def group4_0 : Group := ⟨0x601060600010000000008080000000000000808000008080040000000,
  (.fork [1, 3, 5, 7, 100, 101, 102, 103, 18, 26, 27, 38, 39, 55, 66, 67, 78, 79, 95] 147
    (.fork [146] 182
      (.stop [262, 235, 238, 259, 245, 249] 156)
      (.stop [195, 219, 205, 159, 210, 266, 251, 258, 234] 245))
    (.fork [] 159
      (.fork [158] 183
        (.stop [266, 239, 259, 246, 261, 207, 218, 233] 192)
        (.stop [199, 219, 206, 262, 247, 250, 258] 236))
      (.stop [175, 218, 258, 198, 238] 264)))⟩

private def group4_1 : Group := ⟨0x1011001101068001616681660608001161660166868801668688028000000,
  (.fork [4, 1, 2, 3, 5, 6, 7, 100, 101, 10, 11, 15, 22, 23, 26, 27, 38, 39, 51, 62, 63, 66, 67, 78, 79, 91, 138, 139] 31
    (.fork [58] 83
      (.fork [] 146
        (.fork [149, 151] 163
          (.stop [165, 254, 226, 230] 220)
          (.stop [179, 258, 259, 170, 246, 223, 237, 249] 173))
        (.fork [] 158
          (.fork [161, 163] 151
            (.stop [202, 215, 186] 205)
            (.stop [179, 258, 259, 234, 223, 237, 249] 173))
          (.stop [171, 258, 259, 234, 223, 237, 249] 173)))
      (.fork [134, 121] 146
        (.fork [149, 151] 163
          (.fork [162, 165, 166] 147
            (.fork [] 182
              (.stop [183, 191, 211] 213)
              (.stop [187, 207] 213))
            (.stop [175, 258, 242, 269, 271, 273, 186] 193))
          (.stop [179, 258, 242, 269, 271, 273, 186] 193))
        (.fork [] 158
          (.fork [161, 163] 151
            (.stop [202, 215, 186] 205)
            (.stop [179, 258, 259, 242, 269, 271, 277, 186] 205))
          (.stop [171, 258, 259, 234, 223, 237, 249] 173))))
    (.fork [] 71
      (.fork [98] 43
        (.fork [] 146
          (.fork [149, 151] 163
            (.stop [214, 186, 195] 200)
            (.stop [179, 258, 259, 170, 246, 223, 237, 249] 173))
          (.fork [] 158
            (.fork [161, 163] 151
              (.stop [153, 242, 226, 230] 220)
              (.stop [179, 258, 259, 234, 223, 237, 249] 173))
            (.stop [171, 258, 259, 234, 223, 237, 249] 173)))
        (.fork [134] 146
          (.fork [149, 151] 163
            (.fork [162, 165, 166] 147
              (.fork [] 182
                (.stop [183, 191, 211] 213)
                (.stop [187, 207] 213))
              (.stop [175, 258, 259, 238, 246] 220))
            (.stop [179, 258, 259, 254, 269, 271, 273, 186] 193))
          (.fork [] 158
            (.fork [161, 163] 151
              (.stop [153, 242, 226, 230] 220)
              (.stop [179, 259, 254, 269, 271, 277, 186] 205))
            (.stop [171, 258, 259, 234, 223, 237, 249] 173))))
      (.fork [122] 146
        (.fork [149, 151] 163
          (.fork [162, 165, 166] 147
            (.fork [] 182
              (.stop [183, 191, 211] 213)
              (.stop [187, 207] 213))
            (.stop [175, 258, 242, 269, 271, 273, 186] 193))
          (.stop [179, 258, 242, 269, 271, 273, 186] 193))
        (.fork [] 158
          (.fork [161, 163] 151
            (.fork [153, 154] 159
              (.fork [] 182
                (.stop [183, 191, 199] 201)
                (.stop [187, 195] 201))
              (.stop [175, 258, 234, 238] 220))
            (.stop [179, 258, 259, 242, 269, 271, 277, 186] 205))
          (.stop [171, 258, 259, 234, 223, 237, 249] 173)))))⟩

private def group4_2 : Group := ⟨0x1011600161668011616681668688001161660166868801660608068000000,
  (.fork [4, 1, 2, 3, 5, 6, 7, 100, 101, 102, 103, 10, 11, 15, 22, 23, 62, 63, 66, 67, 78, 91] 26
    (.fork [31, 115] 43
      (.fork [42, 46] 27
        (.fork [] 71
          (.fork [98] 146
            (.stop [151, 194, 195, 202, 213, 215, 179, 205] 169)
            (.fork [] 158
              (.fork [159, 161] 147
                (.stop [155, 198, 199, 202, 211] 212)
                (.fork [] 182
                  (.stop [183, 207] 208)
                  (.stop [187, 215, 210, 266, 189, 231, 239] 240)))
              (.fork [171] 182
                (.stop [195, 262, 263, 274, 241, 242, 202, 225] 185)
                (.stop [207, 213, 214, 218, 201, 242, 243, 255, 275] 277))))
          (.fork [122, 135] 146
            (.stop [149, 151, 195, 202, 270, 271, 274, 226] 233)
            (.fork [] 158
              (.fork [159, 161] 147
                (.stop [155, 198, 199, 202, 211] 212)
                (.fork [] 182
                  (.stop [183, 207] 208)
                  (.stop [187, 215, 270, 271, 278, 226] 245)))
              (.fork [171] 182
                (.fork [183, 195, 262] 143
                  (.stop [155, 166, 202, 211] 212)
                  (.stop [191, 270, 185] 224))
                (.stop [207, 214, 218, 185, 201] 148)))))
        (.fork [55] 71
          (.fork [] 146
            (.stop [147, 151, 195, 198, 202, 266, 267, 274, 189, 231] 240)
            (.fork [] 158
              (.fork [159, 161, 163] 147
                (.stop [153, 155, 179, 218, 219, 210, 266, 267, 274, 231] 240)
                (.stop [175, 218, 198, 266, 267, 274, 182, 187, 189, 231] 240))
              (.stop [171, 218, 219, 206, 183, 197, 209] 173)))
          (.fork [122] 146
            (.stop [147, 151, 195, 198, 202, 266, 270, 189] 228)
            (.fork [] 158
              (.fork [159, 161, 163] 147
                (.stop [153, 155, 179, 218, 219, 202, 210, 266, 270] 228)
                (.stop [175, 218, 198, 266, 182, 187, 189, 231] 268))
              (.stop [171, 218, 219, 206, 183, 197, 209] 173)))))
      (.fork [59, 139, 50] 71
        (.fork [98, 134] 146
          (.stop [149, 151, 195, 202, 270, 271, 274, 226] 233)
          (.fork [] 158
            (.fork [159, 161, 163] 147
              (.stop [153, 155, 179, 218, 202, 270, 271, 274, 230] 237)
              (.stop [175, 219, 214, 270, 271, 278, 226] 245))
            (.stop [171, 218, 219, 206, 262, 263, 274, 241, 242, 202, 225] 185)))
        (.fork [122] 146
          (.stop [149, 151, 195, 202, 270, 271, 274, 226] 233)
          (.fork [] 158
            (.fork [159, 161, 163] 147
              (.stop [153, 155, 179, 218, 202, 270, 271, 274, 230] 237)
              (.stop [175, 219, 214, 270, 271, 278, 226] 245))
            (.fork [171, 218, 219, 206, 262, 183] 143
              (.stop [142, 155, 202, 227] 268)
              (.stop [191, 270, 185] 224))))))
    (.fork [] 38
      (.fork [43, 127] 31
        (.fork [34] 39
          (.fork [] 83
            (.fork [] 146
              (.fork [147, 149] 159
                (.stop [167, 210, 211, 214, 199] 200)
                (.fork [] 182
                  (.stop [183, 195] 196)
                  (.stop [187, 203, 198, 211, 266, 267, 278, 189, 231] 252)))
              (.fork [] 158
                (.stop [163, 206, 207, 214, 195] 200)
                (.fork [171] 182
                  (.stop [207, 262, 263, 278, 253, 254, 214, 225] 185)
                  (.stop [195, 202, 219, 185, 213] 160))))
            (.fork [134, 123] 146
              (.fork [147, 149] 159
                (.stop [167, 210, 211, 214, 199] 200)
                (.fork [] 182
                  (.stop [183, 195] 196)
                  (.stop [187, 203, 270, 271, 274, 226] 233)))
              (.fork [] 158
                (.stop [163, 206, 207, 214, 195] 200)
                (.fork [171] 182
                  (.fork [183, 207, 262] 143
                    (.stop [154, 167, 199, 202] 212)
                    (.stop [191, 270, 185] 224))
                  (.stop [195, 202, 219, 185, 213] 160)))))
          (.fork [55] 83
            (.fork [] 146
              (.fork [147, 149, 151] 159
                (.stop [165, 167, 179, 218, 219, 198, 266, 267, 278, 231] 252)
                (.stop [175, 218, 219, 198, 266, 267, 278, 182, 187, 189, 231] 252))
              (.fork [] 158
                (.stop [163, 206, 207, 214, 195] 200)
                (.stop [171, 218, 219, 194, 183, 197, 209] 173)))
            (.fork [134] 146
              (.fork [147, 149, 151] 159
                (.stop [165, 167, 179, 218, 219, 198, 214, 266, 270] 228)
                (.stop [175, 218, 198, 266, 182, 187, 189, 231] 268))
              (.fork [] 158
                (.stop [163, 206, 207, 214, 195] 200)
                (.stop [171, 218, 219, 194, 183, 197, 209] 173)))))
        (.fork [59, 138] 71
          (.fork [98, 134] 146
            (.fork [147, 149, 151] 159
              (.stop [167, 179, 218, 202, 270, 271, 274, 226] 233)
              (.stop [175, 218, 202, 270, 271, 274, 226] 233))
            (.fork [] 158
              (.stop [161, 163, 207, 214, 270, 271, 278, 226] 245)
              (.stop [171, 218, 194, 262, 263, 274, 241, 242, 202, 225] 185)))
          (.fork [122] 146
            (.fork [147, 149, 151] 159
              (.stop [167, 179, 218, 202, 270, 271, 274, 226] 233)
              (.stop [175, 218, 202, 270, 271, 274, 226] 233))
            (.fork [] 158
              (.stop [161, 163, 207, 214, 270, 271, 278, 226] 245)
              (.fork [171, 218, 194, 262, 183] 143
                (.stop [142, 155, 202, 227] 268)
                (.stop [191, 270, 185] 224))))))
      (.fork [51, 138, 139] 31
        (.fork [34, 58] 83
          (.fork [] 146
            (.fork [147, 151] 159
              (.stop [158, 167, 179, 218, 219, 198, 206] 180)
              (.stop [175, 218, 219, 170, 198, 206] 180))
            (.fork [] 158
              (.fork [159, 161, 163] 147
                (.stop [155, 179, 218, 219, 194, 262, 263, 278, 227] 252)
                (.stop [175, 218, 194, 198] 180))
              (.stop [171, 218, 219, 194, 263, 274, 278, 183, 197, 238, 254, 153] 228)))
          (.fork [134] 146
            (.fork [147, 151] 159
              (.stop [158, 167, 179, 218, 219, 198, 206] 180)
              (.stop [175, 218, 219, 170, 198, 206] 180))
            (.fork [] 158
              (.fork [159, 161, 163] 147
                (.stop [155, 179, 218, 219, 194, 214, 262, 270] 224)
                (.stop [175, 218, 194, 198] 180))
              (.stop [171, 218, 194, 263, 274, 183, 197, 238, 153, 191, 231] 268))))
        (.fork [] 71
          (.fork [98] 43
            (.fork [46] 146
              (.fork [147, 149, 151] 159
                (.stop [158, 167, 179, 218, 219, 206, 262, 263, 274, 227] 240)
                (.stop [175, 219, 170, 206, 210] 180))
              (.fork [] 158
                (.fork [159, 163] 147
                  (.stop [155, 179, 218, 219, 194, 210] 180)
                  (.stop [175, 218, 219, 194, 210] 180))
                (.stop [171, 218, 219, 194, 263, 274, 278, 183, 209, 242, 250, 165] 228)))
            (.fork [134] 146
              (.fork [147, 149, 151] 159
                (.stop [158, 167, 179, 218, 219, 202, 206, 262, 270] 224)
                (.stop [175, 218, 219, 170, 202, 206, 262, 270] 224))
              (.fork [] 158
                (.fork [159, 161, 163] 147
                  (.stop [155, 179, 218, 194, 202, 262, 270] 224)
                  (.stop [175, 218, 219, 194, 214, 262, 270] 224))
                (.stop [171, 218, 194, 262, 263, 274, 241, 242, 202, 225] 185))))
          (.fork [122] 146
            (.fork [147, 149, 151] 159
              (.stop [158, 167, 179, 218, 219, 202, 206, 262, 270] 224)
              (.stop [175, 218, 219, 170, 202, 206, 262, 270] 224))
            (.fork [] 158
              (.fork [159, 161, 163] 147
                (.stop [155, 179, 218, 194, 202, 262, 270] 224)
                (.stop [175, 218, 219, 194, 183, 196, 208] 53))
              (.fork [171, 218, 194, 262, 183] 143
                (.stop [142, 155, 202, 227] 268)
                (.stop [191, 270, 185] 224))))))))⟩

private def group4_3 : Group := ⟨0x1011601161668011616681668688001161660166060801668688068000000,
  (.fork [4, 1, 2, 3, 5, 6, 7, 100, 102, 103, 10, 11, 15, 22, 26, 27, 38, 39, 51] 66
    (.fork [71, 115] 83
      (.fork [82, 86] 67
        (.fork [] 31
          (.fork [] 146
            (.stop [151, 234, 235, 242, 253, 255, 179, 245] 169)
            (.fork [] 158
              (.fork [159] 147
                (.stop [155, 238, 239, 242, 251] 252)
                (.stop [175, 218, 194, 198] 180))
              (.stop [171, 218, 194, 263, 274, 183, 197] 236)))
          (.fork [122] 146
            (.stop [149, 151, 235, 242, 269, 271, 273, 186] 193)
            (.fork [] 158
              (.fork [159] 147
                (.stop [155, 238, 239, 242, 251] 252)
                (.stop [175, 218, 194, 198] 180))
              (.stop [171, 218, 194, 263, 274, 183, 197] 236))))
        (.fork [95] 31
          (.fork [] 146
            (.stop [147, 151, 235, 238, 242, 253, 267, 273, 179] 216)
            (.fork [] 158
              (.fork [159, 163] 147
                (.stop [155, 179, 218, 258, 275, 194] 260)
                (.stop [175, 218, 258, 275, 194] 260))
              (.stop [171, 218, 259, 194, 246] 260)))
          (.fork [122] 146
            (.stop [147, 149, 151, 235, 238, 242, 267, 269, 273, 186] 193)
            (.fork [] 158
              (.fork [159, 163] 147
                (.stop [155, 179, 218, 258, 275, 194] 260)
                (.stop [175, 218, 258, 275, 194] 260))
              (.stop [171, 218, 259, 194, 246] 260)))))
      (.fork [99, 139, 90] 31
        (.fork [58, 134] 146
          (.stop [149, 151, 235, 242, 269, 271, 273, 186] 193)
          (.fork [] 158
            (.fork [159, 163] 147
              (.stop [155, 179, 218, 258, 275, 194] 260)
              (.stop [175, 218, 258, 275, 194] 260))
            (.stop [171, 218, 259, 194, 246] 260)))
        (.fork [122] 146
          (.stop [149, 151, 235, 242, 269, 271, 273, 186] 193)
          (.fork [] 158
            (.fork [159, 163] 147
              (.stop [155, 179, 218, 258, 275, 194] 260)
              (.stop [175, 218, 258, 275, 194] 260))
            (.stop [171, 218, 259, 194, 246] 260)))))
    (.fork [] 78
      (.fork [83, 127] 71
        (.fork [74] 79
          (.fork [] 43
            (.fork [] 146
              (.fork [147] 159
                (.stop [167, 250, 251, 254, 239] 240)
                (.stop [175, 218, 219, 170, 198, 206] 180))
              (.fork [] 158
                (.stop [163, 246, 247, 254, 235] 240)
                (.stop [171, 218, 219, 194, 263, 278, 183, 209] 248)))
            (.fork [134] 146
              (.fork [147, 151] 159
                (.stop [167, 179, 219, 251, 254, 271] 276)
                (.stop [175, 218, 219, 170, 198, 206] 180))
              (.fork [] 158
                (.stop [161, 163, 247, 254, 269, 271, 277, 186] 205)
                (.stop [171, 218, 219, 194, 263, 278, 183, 209] 248))))
          (.fork [95, 138] 43
            (.fork [] 146
              (.fork [147, 151] 159
                (.stop [158, 167, 179, 218, 219, 258, 275, 206] 260)
                (.stop [175, 218, 219, 258, 275, 170, 206] 260))
              (.fork [] 158
                (.stop [163, 246, 247, 254, 235] 240)
                (.stop [171, 218, 258, 194, 234] 260)))
            (.fork [134] 146
              (.fork [147, 151] 159
                (.stop [158, 167, 179, 218, 219, 258, 275, 206] 260)
                (.stop [175, 218, 219, 258, 275, 170, 206] 260))
              (.fork [] 158
                (.stop [159, 161, 163, 247, 250, 254, 267, 269, 277, 186] 205)
                (.stop [171, 218, 258, 194, 234] 260)))))
        (.fork [99, 138] 31
          (.fork [58, 134] 146
            (.fork [147, 151] 159
              (.stop [158, 167, 179, 218, 219, 258, 275, 206] 260)
              (.stop [175, 218, 219, 258, 275, 170, 206] 260))
            (.fork [] 158
              (.stop [161, 163, 247, 254, 269, 271, 277, 186] 205)
              (.stop [171, 218, 258, 194, 234] 260)))
          (.fork [122] 146
            (.fork [147, 151] 159
              (.stop [158, 167, 179, 218, 219, 258, 275, 206] 260)
              (.stop [175, 218, 219, 258, 275, 170, 206] 260))
            (.fork [] 158
              (.stop [161, 163, 247, 254, 269, 271, 277, 186] 205)
              (.stop [171, 218, 258, 194, 234] 260)))))
      (.fork [91] 31
        (.fork [] 83
          (.fork [] 146
            (.fork [147, 151] 159
              (.stop [158, 167, 179, 219, 259, 206, 246] 260)
              (.stop [175, 219, 259, 170, 206, 246] 260))
            (.fork [] 158
              (.fork [159, 163] 147
                (.stop [155, 179, 218, 258, 194, 234] 260)
                (.stop [175, 218, 258, 194, 234] 260))
              (.stop [171, 218, 258, 194, 234] 260)))
          (.fork [] 146
            (.fork [147, 151] 159
              (.stop [158, 167, 179, 219, 259, 206, 246] 260)
              (.stop [175, 219, 259, 170, 206, 246] 260))
            (.fork [] 158
              (.fork [159, 163] 147
                (.stop [155, 179, 218, 258, 194, 234] 260)
                (.stop [175, 218, 258, 194, 234] 260))
              (.stop [171, 218, 258, 194, 234] 260))))
        (.fork [] 71
          (.fork [] 43
            (.fork [] 146
              (.fork [147, 151] 159
                (.stop [158, 167, 179, 219, 259, 206, 246] 260)
                (.stop [175, 219, 259, 170, 206, 246] 260))
              (.fork [] 158
                (.fork [159, 163] 147
                  (.stop [155, 179, 218, 258, 194, 234] 260)
                  (.stop [175, 218, 258, 194, 234] 260))
                (.stop [171, 218, 258, 194, 234] 260)))
            (.fork [] 146
              (.fork [147, 151] 159
                (.stop [158, 167, 179, 219, 259, 206, 246] 260)
                (.stop [175, 219, 259, 170, 206, 246] 260))
              (.fork [] 158
                (.fork [159, 163] 147
                  (.stop [155, 179, 218, 258, 194, 234] 260)
                  (.stop [175, 218, 258, 194, 234] 260))
                (.stop [171, 218, 258, 194, 234] 260))))
          (.fork [] 146
            (.fork [147, 151] 159
              (.stop [158, 167, 179, 219, 259, 206, 246] 260)
              (.stop [175, 219, 259, 170, 206, 246] 260))
            (.fork [] 158
              (.fork [159, 163] 147
                (.stop [155, 179, 218, 258, 194, 234] 260)
                (.stop [175, 218, 258, 194, 234] 260))
              (.stop [171, 218, 258, 194, 234] 260)))))))⟩

private theorem rep4 : ∀ Q E, ¬ System (paint (15, 23, 99)) Q E :=
  check_sound (g := group4_0) (gs := [group4_1, group4_2, group4_3]) (by decide +kernel)

-- Pins (15, 23, 105)
private def group5_0 : Group := ⟨0x601140028001604000028400001001028024028000040000040000000,
  (.fork [1, 2, 3, 5, 6, 7, 113, 114, 115, 18, 19, 65, 67, 69, 71] 79
    (.fork [85, 87, 99, 136, 139, 88, 90] 27
      (.fork [] 31
        (.fork [122, 132, 45, 46, 110, 100] 146
          (.fork [] 147
            (.stop [153, 198, 199, 191, 215, 217, 259, 279, 209, 261, 157] 180)
            (.fork [] 159
              (.stop [157, 250, 251, 222, 261, 263, 277, 183] 209)
              (.fork [175, 258, 259, 238, 265, 267, 277] 141
                (.stop [158, 222] 244)
                (.stop [182, 205, 246] 260))))
          (.fork [] 158
            (.fork [157, 159] 147
              (.stop [153, 198, 211, 214] 188)
              (.stop [175, 258, 259, 238, 265, 267, 277, 182] 205))
            (.fork [171, 258, 259, 246, 261, 263, 277, 214] 141
              (.stop [223, 237, 153, 190] 196)
              (.stop [183, 197, 238] 264))))
        (.fork [58, 45, 46] 103
          (.fork [100] 146
            (.fork [] 147
              (.stop [155, 198, 199, 202, 215, 217, 259, 279, 209, 261, 157] 180)
              (.fork [] 159
                (.stop [157, 250, 251, 222, 261, 263, 277, 183] 209)
                (.fork [175, 258, 259, 238, 265, 267, 277] 141
                  (.stop [158, 222] 244)
                  (.stop [182, 205, 246] 260))))
            (.fork [] 158
              (.fork [157, 159] 147
                (.stop [155, 198, 199, 202, 211] 212)
                (.stop [175, 258, 259, 238, 265, 267, 277, 182] 205))
              (.fork [171, 258, 259, 246, 261, 263, 277, 214] 141
                (.stop [223, 237, 153, 190] 196)
                (.stop [183, 197, 238] 264))))
          (.fork [111, 104] 146
            (.fork [] 147
              (.stop [155, 198, 199, 202, 215, 217, 259, 279, 209, 250, 262, 157] 220)
              (.fork [] 159
                (.stop [157, 250, 251, 222, 263, 265, 277] 209)
                (.fork [175, 258, 259, 238] 183
                  (.fork [267, 277, 213, 214, 254] 142
                    (.stop [162, 226] 244)
                    (.stop [186, 205, 246] 260))
                  (.fork [211, 213, 214, 254] 142
                    (.stop [162, 226] 244)
                    (.stop [186, 205, 246] 260)))))
            (.fork [] 158
              (.fork [159, 161] 147
                (.stop [155, 198, 199, 202, 211] 212)
                (.fork [175, 258, 259, 238] 182
                  (.stop [207, 263] 276)
                  (.stop [187, 215, 279, 210] 265)))
              (.stop [171, 259, 246, 261, 263, 277, 213, 214, 254, 185] 225)))))
      (.stop [54, 47, 57, 122] 132))
    (.fork [95, 136, 139, 88, 90] 27
      (.fork [] 31
        (.fork [122] 39
          (.fork [45, 47, 133, 85, 110, 100] 146
            (.fork [] 147
              (.fork [153, 155, 198, 199, 191] 163
                (.stop [215, 217, 254, 258] 240)
                (.fork [179, 259] 141
                  (.stop [158, 159, 246, 250] 221)
                  (.stop [182, 262, 263, 277, 205] 244)))
              (.fork [] 159
                (.stop [157, 210, 211, 182, 262, 263, 278, 223] 249)
                (.fork [175, 258, 259, 238, 265, 267, 277] 141
                  (.stop [158, 222] 244)
                  (.stop [182, 205, 246] 260))))
            (.fork [] 158
              (.fork [157, 159, 163] 147
                (.stop [155, 179, 198, 259, 182, 207, 263] 276)
                (.stop [175, 258, 259, 238, 265, 267, 277, 182] 205))
              (.stop [171, 259, 246, 261, 263, 277, 209, 210, 250, 181] 221)))
          (.fork [130, 100] 43
            (.fork [45] 146
              (.fork [] 147
                (.stop [153, 198, 199, 191, 215, 217, 259, 279, 209, 261, 157] 180)
                (.fork [] 159
                  (.fork [157, 158] 182
                    (.stop [262, 223, 247] 249)
                    (.stop [183, 199, 211, 217, 259, 267] 276))
                  (.fork [175, 258, 259, 238, 265, 267, 277] 141
                    (.stop [158, 222] 244)
                    (.stop [182, 205, 246] 260))))
              (.fork [] 158
                (.fork [157, 159] 147
                  (.stop [153, 198, 211, 214] 188)
                  (.stop [175, 258, 259, 238, 265, 267, 277, 182] 205))
                (.fork [171, 258, 259, 246, 261] 141
                  (.stop [159, 223] 248)
                  (.stop [183, 197, 238] 264))))
            (.fork [133] 146
              (.fork [] 147
                (.fork [155, 198] 163
                  (.stop [161, 254, 255, 226, 263, 269, 277] 213)
                  (.fork [179, 259] 141
                    (.stop [158, 159, 246, 250] 221)
                    (.stop [182, 262, 263, 277, 205] 244)))
                (.fork [] 159
                  (.fork [157, 158] 182
                    (.stop [262, 223, 247] 249)
                    (.stop [183, 199, 211, 217, 259, 267] 276))
                  (.fork [175, 258, 259, 238, 265, 267, 277] 141
                    (.stop [158, 222] 244)
                    (.stop [182, 205, 246] 260))))
              (.fork [] 158
                (.fork [157, 159] 147
                  (.stop [198, 211, 182] 205)
                  (.stop [175, 258, 259, 238, 265, 267, 277, 182] 205))
                (.fork [171, 258, 259, 246, 261] 141
                  (.stop [159, 223] 248)
                  (.stop [183, 197, 238] 264))))))
        (.fork [58, 46, 130, 100] 146
          (.fork [] 147
            (.stop [155, 198, 199, 202, 215, 217, 259, 279, 209, 261, 157] 180)
            (.fork [] 159
              (.fork [157, 158] 182
                (.stop [262, 223, 247] 249)
                (.stop [183, 199, 211, 217, 259, 267] 276))
              (.fork [175, 258, 259, 238, 265, 267, 277] 141
                (.stop [158, 222] 244)
                (.stop [182, 205, 246] 260))))
          (.fork [] 158
            (.fork [157, 159] 147
              (.stop [155, 198, 199, 202, 211] 212)
              (.stop [175, 258, 259, 238, 265, 267, 277, 182] 205))
            (.fork [171, 258, 259, 246, 261] 141
              (.stop [159, 223] 248)
              (.stop [183, 197, 238] 264)))))
      (.fork [54, 45, 47, 57, 122, 133, 85, 110, 100] 146
        (.fork [] 147
          (.fork [155] 163
            (.stop [161, 254, 255, 226, 263, 269, 277] 213)
            (.fork [179, 259] 183
              (.stop [209, 250] 264)
              (.fork [] 141
                (.stop [158, 159, 246, 250] 221)
                (.stop [182, 262, 263, 277, 205] 244))))
          (.fork [] 159
            (.stop [157, 210, 211, 182, 262, 263, 278, 223] 249)
            (.fork [175, 258, 259, 238, 265, 267, 277] 141
              (.stop [158, 222] 244)
              (.stop [182, 205, 246] 260))))
        (.fork [] 158
          (.fork [157, 159, 163] 147
            (.stop [155, 179, 259, 250, 265, 267, 277, 182] 205)
            (.stop [175, 258, 259, 238, 265, 267, 277, 182] 205))
          (.stop [171, 259, 246, 261, 263, 277, 209, 210, 250, 181] 221)))))⟩

private def group5_1 : Group := ⟨0x1011201121640011412681640688001160440146860801628688028000000,
  (.fork [4, 1, 2, 3, 5, 6, 7, 112, 113, 114, 115, 10, 11, 15, 25, 27, 29, 31, 69, 71] 39
    (.fork [38] 43
      (.fork [] 83
        (.fork [82, 85, 86, 134, 135] 67
          (.fork [118, 108] 146
            (.stop [147, 151, 195, 198, 202, 211, 235, 242, 255, 271] 276)
            (.fork [] 158
              (.fork [] 147
                (.stop [155, 238, 239, 242, 253, 255, 179, 249] 173)
                (.fork [] 159
                  (.stop [210, 211, 199, 274, 275, 278, 254, 269, 201] 240)
                  (.fork [175] 183
                    (.fork [191, 211] 142
                      (.stop [151, 203, 274, 275, 278, 242] 252)
                      (.stop [186, 263, 270, 278] 252))
                    (.stop [199, 219, 274, 275, 278, 254, 269, 201] 240))))
              (.fork [171] 182
                (.stop [262, 263, 247, 254, 269, 185] 224)
                (.stop [207, 209, 210, 218, 197, 238, 251, 267] 277))))
          (.fork [95] 23
            (.fork [] 146
              (.stop [147, 151, 195, 198, 202, 211, 235, 242, 255, 271] 276)
              (.fork [] 158
                (.fork [] 147
                  (.fork [145, 155] 163
                    (.stop [214, 254, 271, 273] 200)
                    (.fork [179, 259] 182
                      (.stop [195, 202, 215, 263] 276)
                      (.stop [183, 191, 203, 211, 275] 276)))
                  (.fork [] 159
                    (.stop [167, 210, 211, 199, 275, 278, 254, 257, 269, 177] 201)
                    (.fork [175, 259] 183
                      (.stop [191, 211, 279, 261, 273, 185, 201] 148)
                      (.stop [199, 219, 275] 276))))
                (.stop [171, 259, 246, 261, 263, 277, 210, 214, 181, 185] 140)))
            (.fork [] 146
              (.stop [147, 151, 195, 198, 202, 211, 235, 242, 255, 271] 276)
              (.fork [] 158
                (.fork [] 147
                  (.fork [145, 155] 163
                    (.stop [214, 254, 271, 273] 200)
                    (.fork [179, 258, 259, 242] 182
                      (.stop [195, 202, 215, 263] 276)
                      (.stop [183, 211, 279, 269, 273] 200)))
                  (.fork [] 159
                    (.stop [165, 210, 211, 191, 199, 201, 274, 275, 278, 242] 252)
                    (.fork [175, 258, 259] 183
                      (.fork [211, 279, 261, 262, 273] 142
                        (.stop [151, 202, 242] 269)
                        (.stop [187, 227] 269))
                      (.stop [199, 219, 275] 276))))
                (.stop [171, 259, 246, 263, 277, 209, 210, 214, 250, 270, 189] 229)))))
        (.fork [99, 136, 139] 146
          (.stop [147, 151, 195, 198, 202, 211, 217, 235, 242, 259, 271] 276)
          (.fork [] 158
            (.fork [] 147
              (.fork [145, 155] 163
                (.stop [214, 215, 203, 274, 275, 278, 242] 253)
                (.fork [179, 258, 259, 242] 182
                  (.stop [195, 202, 215, 263] 276)
                  (.stop [183, 211, 279, 269, 273] 200)))
              (.fork [] 159
                (.stop [167, 210, 211, 199, 275, 278, 194, 257, 177, 181, 202, 142] 184)
                (.fork [175, 258, 259] 183
                  (.fork [211, 279, 261, 262, 273] 142
                    (.stop [151, 202, 242] 269)
                    (.stop [187, 227] 269))
                  (.stop [199, 219, 275] 276))))
            (.fork [171, 259] 182
              (.stop [195, 263, 277, 210, 214, 197, 201] 152)
              (.stop [207, 210, 214, 181, 185] 140)))))
      (.fork [59, 137, 139, 98, 85, 86, 93, 118] 23
        (.fork [] 146
          (.stop [147, 151, 195, 198, 202, 211, 235, 242, 255, 271] 276)
          (.fork [] 158
            (.fork [] 147
              (.stop [155, 238, 239, 242, 255, 257, 174] 248)
              (.fork [] 159
                (.stop [167, 210, 211, 214, 199, 201, 217] 176)
                (.stop [175, 218, 219, 198, 191, 201, 213] 177)))
            (.stop [171, 219, 206, 262, 263, 278, 254, 258, 225, 241] 148)))
        (.fork [111] 146
          (.stop [151, 195, 202, 235, 242] 268)
          (.fork [] 158
            (.fork [] 147
              (.stop [153, 155, 239, 242, 255, 269, 271, 277, 190] 208)
              (.fork [] 159
                (.stop [165, 167, 210, 211, 214, 270, 199, 201, 230, 239] 240)
                (.fork [175, 218, 219, 198] 151
                  (.stop [149, 178, 214, 270, 271, 278, 226] 245)
                  (.stop [202, 270, 189, 230, 239] 240))))
            (.stop [171, 219, 206, 262, 263, 278, 254, 258, 225, 241] 148)))))
    (.stop [55, 137, 139, 98, 86, 93, 118] 128))⟩

private def group5_2 : Group := ⟨0x1011600061668010216681668288001161468162848801668688068000000,
  (.fork [1, 2, 3, 5, 6, 7, 112, 113, 114, 115, 10, 11, 15, 25, 27, 29, 31, 65, 67] 39
    (.fork [38, 45, 47, 59, 137, 139, 94, 130] 71
      (.stop [73, 111] 121)
      (.fork [98, 81] 63
        (.fork [] 146
          (.stop [147, 195, 198, 235, 238, 251, 257, 267, 277] 216)
          (.fork [] 158
            (.fork [157, 159, 161, 163] 147
              (.fork [] 151
                (.fork [] 182
                  (.stop [262, 223, 227] 228)
                  (.fork [] 222
                    (.stop [235, 247, 257, 263, 277] 216)
                    (.stop [223, 227] 228)))
                (.fork [179, 219] 182
                  (.stop [262, 223, 227] 228)
                  (.fork [] 222
                    (.stop [247, 263] 276)
                    (.stop [223, 227] 228))))
              (.fork [175, 219] 222
                (.stop [247, 263] 276)
                (.stop [223, 227] 228)))
            (.stop [171, 219, 206, 262, 263, 278, 250, 265, 181] 220)))
        (.fork [111] 146
          (.stop [151, 195, 202, 235, 242] 268)
          (.fork [] 158
            (.fork [159, 161, 163] 147
              (.fork [] 151
                (.fork [] 182
                  (.stop [207, 214, 262, 270] 224)
                  (.stop [187, 270, 271, 226, 235, 247, 257, 277] 216))
                (.stop [179, 218, 202, 270, 226, 235] 240))
              (.stop [175, 219, 214, 270, 271, 278, 226] 245))
            (.stop [171, 219, 206, 262, 263, 278, 250, 265, 181] 220)))))
    (.fork [55, 137, 139, 50, 94] 71
      (.fork [73, 122] 23
        (.fork [47, 133, 81] 146
          (.stop [147, 151, 195, 198, 202] 188)
          (.fork [] 158
            (.fork [157, 159, 161, 163] 147
              (.fork [] 151
                (.stop [242, 226, 261, 263, 269, 183] 188)
                (.stop [179, 218, 219, 202, 210] 188))
              (.stop [175, 218, 219, 198, 214] 188))
            (.stop [171, 219, 206, 262, 263, 278, 249, 250, 210, 221] 181)))
        (.fork [110] 43
          (.fork [] 146
            (.stop [147, 195, 198, 235, 238] 264)
            (.fork [] 158
              (.fork [157, 159, 161, 163] 147
                (.fork [] 151
                  (.fork [242] 182
                    (.stop [207, 210, 262, 266] 220)
                    (.stop [183, 187, 189, 230] 264))
                  (.stop [179, 219, 210, 266, 267, 278, 222] 245))
                (.stop [175, 218, 198, 266, 222, 235] 236))
              (.stop [171, 219, 206, 262, 263, 278, 249, 250, 210, 221] 181)))
          (.fork [133, 81] 146
            (.stop [147, 195, 198, 235, 238] 264)
            (.fork [] 158
              (.fork [157, 159, 161, 163] 147
                (.fork [] 151
                  (.stop [242, 243, 226, 247, 257, 263, 277] 216)
                  (.stop [179, 219, 210, 266, 267, 278, 222] 245))
                (.stop [175, 218, 198, 266, 222, 235] 236))
              (.stop [171, 219, 206, 262, 263, 278, 249, 250, 210, 221] 181)))))
      (.fork [98, 81] 146
        (.stop [147, 195, 198, 235, 238, 251, 257, 267, 277] 216)
        (.fork [] 158
          (.fork [157, 159, 161, 163] 147
            (.fork [] 151
              (.fork [] 182
                (.stop [207, 262, 263, 278, 223] 248)
                (.fork [183, 187, 188] 222
                  (.stop [235, 247, 257, 263, 277] 216)
                  (.stop [223, 227, 228, 264, 268] 108)))
              (.fork [179, 219, 210] 222
                (.stop [247, 263] 276)
                (.stop [223, 251, 267] 276)))
            (.fork [175, 218, 219, 198] 182
              (.stop [262, 263, 278, 223] 248)
              (.fork [] 222
                (.stop [247, 263] 276)
                (.stop [223, 251, 267] 276))))
          (.stop [171, 219, 206, 262, 263, 278, 249, 250, 210, 221] 181)))))⟩

private def group5_3 : Group := ⟨0x1011401161668011616681668688000161468166868801668688068000000,
  (.fork [1, 2, 3, 5, 6, 7, 112, 113, 10, 11, 15, 27, 31, 67, 71] 39
    (.fork [45, 47, 59] 79
      (.fork [87, 99, 131, 134] 146
        (.stop [151, 195, 202, 235, 242] 268)
        (.fork [] 158
          (.fork [159, 163] 147
            (.stop [155, 179, 218, 258, 202, 242] 268)
            (.stop [175, 218, 219, 258, 259, 279, 198, 238] 265))
          (.stop [171, 218, 219, 259, 279, 269, 201, 213] 177)))
      (.fork [95] 63
        (.fork [87] 107
          (.fork [] 146
            (.stop [151, 195, 202, 235, 242] 268)
            (.fork [] 158
              (.fork [159, 163] 147
                (.stop [155, 179, 218, 258, 202, 242] 268)
                (.stop [175, 219, 259, 214, 254] 268))
              (.fork [171, 218, 258, 259] 147
                (.stop [155, 202, 242] 268)
                (.stop [238, 231, 241, 253] 177))))
          (.fork [] 146
            (.stop [147, 151, 235, 238, 242] 228)
            (.fork [] 158
              (.fork [159, 163] 147
                (.stop [155, 179, 258, 259, 242, 250] 228)
                (.stop [175, 258, 259, 238, 254] 228))
              (.fork [171, 258, 259] 147
                (.stop [155, 174, 242, 250] 228)
                (.stop [238, 231, 241, 253] 177)))))
        (.fork [] 103
          (.fork [131] 83
            (.fork [] 146
              (.stop [147, 195, 198, 235, 238] 264)
              (.fork [] 158
                (.fork [159, 163] 147
                  (.stop [155, 179, 219, 259, 279, 250] 264)
                  (.stop [175, 218, 258, 198, 238] 264))
                (.stop [171, 218, 219, 259, 279, 265, 266, 197, 249] 173)))
            (.fork [134] 146
              (.stop [147, 195, 198, 235, 238] 264)
              (.fork [] 158
                (.fork [159, 163] 147
                  (.stop [155, 179, 219, 259, 279, 250] 264)
                  (.stop [175, 218, 258, 198, 238] 264))
                (.stop [171, 218, 219, 259, 279, 265, 269, 189, 197] 152))))
          (.fork [111] 146
            (.stop [151, 195, 202, 235, 242] 268)
            (.fork [] 158
              (.fork [159, 163] 147
                (.stop [155, 179, 218, 258, 202, 242] 268)
                (.stop [175, 218, 219, 258, 259, 198, 214, 238, 267, 270, 276, 133] 252))
              (.fork [171, 218, 219, 258, 259] 147
                (.stop [155, 202, 242] 268)
                (.fork [198, 238, 267, 276, 133] 151
                  (.stop [178, 214, 254] 268)
                  (.stop [202, 242] 268))))))))
    (.fork [55] 79
      (.fork [85, 87, 99] 23
        (.fork [47] 107
          (.fork [] 146
            (.stop [151, 195, 202, 235, 242] 268)
            (.fork [] 158
              (.fork [159, 163] 147
                (.stop [155, 179, 218, 258, 202, 242] 268)
                (.stop [175, 219, 259, 214, 254] 268))
              (.fork [171, 218, 219, 258] 147
                (.stop [155, 202, 242] 268)
                (.stop [198, 191, 201, 213] 177))))
          (.fork [] 146
            (.stop [147, 151, 195, 198, 202] 188)
            (.fork [] 158
              (.fork [159, 163] 147
                (.stop [155, 179, 218, 219, 202, 210] 188)
                (.stop [175, 218, 219, 198, 214] 188))
              (.fork [171, 218, 219] 147
                (.stop [155, 174, 202, 210] 188)
                (.stop [198, 191, 201, 213] 177)))))
        (.fork [] 103
          (.fork [131] 43
            (.fork [] 146
              (.stop [147, 195, 198, 235, 238] 264)
              (.fork [] 158
                (.fork [159, 163] 147
                  (.stop [155, 179, 219, 259, 279, 210] 264)
                  (.stop [175, 218, 258, 198, 238] 264))
                (.stop [171, 218, 219, 259, 279, 265, 197, 209] 173)))
            (.fork [134] 146
              (.stop [147, 195, 198, 235, 238] 264)
              (.fork [] 158
                (.fork [159, 163] 147
                  (.stop [155, 179, 219, 259, 279, 210] 264)
                  (.stop [175, 218, 258, 198, 238] 264))
                (.stop [171, 218, 219, 259, 279, 265, 269, 189, 197] 152))))
          (.fork [111] 146
            (.stop [151, 195, 202, 235, 242] 268)
            (.fork [] 158
              (.fork [159, 163] 147
                (.stop [155, 179, 218, 258, 202, 242] 268)
                (.stop [175, 218, 219, 258, 259, 198, 238, 254, 267, 269, 276, 132] 212))
              (.fork [171, 218, 219, 258, 259] 147
                (.stop [155, 202, 242] 268)
                (.fork [198, 238, 267, 276, 132] 151
                  (.stop [178, 214, 254] 268)
                  (.stop [202, 242] 268)))))))
      (.fork [95] 103
        (.fork [] 146
          (.stop [147, 195, 198, 235, 238] 264)
          (.fork [] 158
            (.fork [159, 163] 147
              (.stop [155, 179, 219, 259, 210, 250] 264)
              (.stop [175, 218, 258, 198, 238] 264))
            (.fork [171, 218, 219, 258, 259] 147
              (.stop [174, 210, 250] 264)
              (.stop [198, 238] 264))))
        (.fork [131] 23
          (.fork [47] 146
            (.stop [147, 151, 195, 198, 202] 188)
            (.fork [] 158
              (.fork [159, 163] 147
                (.stop [155, 179, 218, 219, 202, 210] 188)
                (.stop [175, 218, 219, 198, 214] 188))
              (.fork [171, 218, 219] 147
                (.stop [155, 174, 202, 210] 188)
                (.stop [198, 191, 201, 213] 177))))
          (.fork [] 63
            (.fork [87] 146
              (.stop [147, 151, 235, 238, 242] 228)
              (.fork [] 158
                (.fork [159, 163] 147
                  (.stop [155, 179, 258, 259, 242, 250] 228)
                  (.stop [175, 258, 259, 238, 254] 228))
                (.fork [171, 258, 259] 147
                  (.stop [155, 174, 242, 250] 228)
                  (.stop [238, 231, 241, 253] 177))))
            (.fork [111, 132, 133] 146
              (.stop [151, 195, 202, 235, 242] 268)
              (.fork [] 158
                (.fork [159, 163] 147
                  (.stop [155, 179, 218, 258, 202, 242] 268)
                  (.stop [175, 219, 259, 214, 254] 268))
                (.fork [171, 218, 219, 258, 259] 147
                  (.stop [155, 202, 242] 268)
                  (.fork [] 151
                    (.stop [178, 214, 254] 268)
                    (.stop [202, 242] 268))))))))))⟩

private theorem rep5 : ∀ Q E, ¬ System (paint (15, 23, 105)) Q E :=
  check_sound (g := group5_0) (gs := [group5_1, group5_2, group5_3]) (by decide +kernel)

-- Pins (15, 23, 120)
private def group6_0 : Group := ⟨0x1401141460011414601468680000141600024040000240400040000000,
  (.fork [1, 2, 3, 5, 6, 7, 136, 137, 138, 139, 18, 19] 147
    (.fork [146, 153, 155] 163
      (.fork [162, 166] 10
        (.fork [49, 50, 89, 90] 182
          (.fork [] 222
            (.fork [] 23
              (.fork [35, 46] 187
                (.stop [190, 211] 213)
                (.stop [203, 219, 198] 208))
              (.fork [] 183
                (.fork [199] 31
                  (.fork [121, 122] 63
                    (.fork [86] 227
                      (.stop [230, 251] 253)
                      (.stop [243, 259, 238] 248))
                    (.stop [110, 129, 266, 231, 251] 253))
                  (.fork [202, 184] 62
                    (.fork [227] 63
                      (.stop [75, 86, 243, 259, 238] 248)
                      (.stop [230, 239, 240, 264, 111] 121))
                    (.fork [] 102
                      (.fork [] 63
                        (.fork [75, 86] 227
                          (.stop [230, 251] 253)
                          (.stop [243, 259, 238] 248))
                        (.fork [] 103
                          (.stop [129, 266, 231, 251] 253)
                          (.stop [111, 121, 270, 230, 239] 240)))
                      (.stop [107, 121, 270, 243, 259, 238, 248, 85] 228))))
                (.fork [191, 215, 208, 129, 130] 63
                  (.fork [75] 227
                    (.stop [230, 251] 253)
                    (.stop [243, 259, 238] 248))
                  (.stop [111, 121, 270, 230, 239] 240))))
            (.stop [235, 247] 256))
          (.stop [195, 207] 216))
        (.fork [171, 218, 219, 258, 259] 26
          (.fork [50, 113, 114, 206, 234] 31
            (.fork [33, 121, 122, 242, 224, 104, 187, 190] 63
              (.stop [86, 230] 248)
              (.stop [110, 129, 250] 264))
            (.fork [202, 184] 62
              (.fork [227, 240, 73, 122, 230] 23
                (.stop [46, 190] 208)
                (.stop [110, 128, 210] 264))
              (.stop [107, 121, 242] 268)))
          (.fork [194] 31
            (.fork [33, 121, 122, 242] 63
              (.stop [86, 230] 248)
              (.stop [110, 128, 129, 210, 250] 264))
            (.fork [202, 184] 39
              (.fork [45, 129, 130, 250] 63
                (.stop [75, 231] 240)
                (.stop [111, 121, 242] 268))
              (.fork [210, 188] 66
                (.fork [90, 114, 246] 62
                  (.stop [227, 240, 73, 122, 230, 264] 108)
                  (.stop [107, 121, 242] 268))
                (.fork [] 71
                  (.stop [73, 122, 110, 129, 250] 264)
                  (.fork [242, 268] 63
                    (.stop [86, 230] 248)
                    (.stop [110, 129, 250] 264))))))))
      (.fork [179, 218, 219, 258, 259, 174] 26
        (.fork [50, 113, 114, 234] 31
          (.fork [33, 121, 122, 242] 63
            (.stop [86, 230] 248)
            (.stop [110, 128, 129, 210, 250] 264))
          (.fork [202] 158
            (.fork [] 39
              (.fork [45, 129, 130, 250] 21
                (.fork [] 63
                  (.stop [75, 231] 240)
                  (.stop [111, 121, 242] 268))
                (.fork [] 63
                  (.stop [75, 231] 240)
                  (.stop [111, 121, 242] 268)))
              (.fork [210, 188] 71
                (.stop [73, 122, 110, 129, 250] 264)
                (.fork [242, 268] 63
                  (.stop [86, 230] 248)
                  (.stop [110, 129, 250] 264))))
            (.fork [206, 184] 62
              (.fork [227, 240, 73, 122, 230] 23
                (.stop [46, 190] 208)
                (.stop [110, 128, 210] 264))
              (.stop [107, 121, 242] 268))))
        (.fork [194] 31
          (.fork [33, 121, 122, 242] 63
            (.stop [86, 230] 248)
            (.stop [110, 128, 129, 210, 250] 264))
          (.fork [202, 184] 39
            (.fork [45, 129, 130, 250] 63
              (.stop [75, 231] 240)
              (.stop [111, 121, 242] 268))
            (.fork [210, 188] 66
              (.fork [114] 62
                (.fork [] 71
                  (.stop [73, 122, 110, 129, 250] 264)
                  (.fork [242, 268] 63
                    (.stop [86, 230] 248)
                    (.stop [110, 129, 250] 264)))
                (.stop [107, 121, 242] 268))
              (.fork [] 71
                (.stop [73, 122, 110, 129, 250] 264)
                (.fork [242, 268] 63
                  (.stop [86, 230] 248)
                  (.stop [110, 129, 250] 264))))))))
    (.fork [] 159
      (.fork [158, 165, 167] 151
        (.fork [150] 10
          (.fork [49, 50, 89, 90] 182
            (.fork [] 222
              (.fork [] 23
                (.fork [34, 47] 183
                  (.stop [191, 211] 212)
                  (.stop [199, 202, 215] 216))
                (.fork [] 183
                  (.fork [211] 43
                    (.fork [133, 134] 63
                      (.fork [74] 223
                        (.stop [231, 251] 252)
                        (.stop [239, 242, 255] 256))
                      (.stop [110, 117, 266, 231, 239] 241))
                    (.fork [214, 184] 62
                      (.fork [227] 63
                        (.stop [74, 87, 255, 258, 238] 249)
                        (.stop [230, 251, 252, 264, 111] 133))
                      (.fork [] 102
                        (.fork [] 63
                          (.fork [74, 87] 223
                            (.stop [231, 251] 252)
                            (.stop [239, 242, 255] 256))
                          (.fork [] 103
                            (.stop [117, 266, 231, 239] 241)
                            (.stop [111, 133, 270, 230, 251] 252)))
                        (.stop [107, 133, 270, 255, 258, 250, 228, 236] 72))))
                  (.fork [191, 203, 196, 117, 118] 63
                    (.fork [87] 223
                      (.stop [231, 251] 252)
                      (.stop [239, 242, 255] 256))
                    (.stop [111, 133, 270, 230, 251] 252))))
              (.stop [235, 247] 256))
            (.stop [195, 207] 216))
          (.fork [171, 218, 219, 258, 259] 26
            (.fork [50, 113, 114, 206, 234] 27
              (.fork [33, 117, 118, 238] 21
                (.fork [] 63
                  (.stop [87, 231] 252)
                  (.stop [111, 132, 133, 214, 254] 268))
                (.fork [] 63
                  (.stop [87, 231] 252)
                  (.stop [111, 132, 133, 214, 254] 268)))
              (.fork [198] 43
                (.fork [45, 133, 134, 254] 63
                  (.stop [74, 230] 236)
                  (.stop [110, 117, 238] 264))
                (.fork [214, 184, 188] 62
                  (.stop [227, 252, 85, 134, 230, 264] 108)
                  (.stop [107, 133, 254] 268))))
            (.fork [194] 27
              (.fork [33, 117, 118, 238] 63
                (.stop [87, 231] 252)
                (.stop [111, 132, 133, 214, 254] 268))
              (.fork [198] 43
                (.fork [45, 133, 134, 254] 63
                  (.stop [74, 230] 236)
                  (.stop [110, 117, 238] 264))
                (.fork [214, 184, 188] 66
                  (.fork [90, 114, 246] 62
                    (.stop [227, 252, 85, 134, 230, 264] 108)
                    (.stop [107, 133, 254] 268))
                  (.fork [] 67
                    (.stop [73, 118, 111, 133, 254] 268)
                    (.fork [238, 264] 63
                      (.stop [87, 231] 252)
                      (.stop [111, 133, 254] 268))))))))
        (.fork [179, 218, 258, 259] 27
          (.fork [33, 35, 117, 118, 202, 238] 63
            (.stop [75, 231] 240)
            (.stop [111, 121, 242] 268))
          (.fork [198] 31
            (.fork [33, 121, 122, 242] 63
              (.stop [74, 230] 236)
              (.stop [110, 117, 238] 264))
            (.fork [202, 188] 38
              (.fork [49] 146
                (.fork [] 67
                  (.stop [73, 75, 118, 242, 268] 108)
                  (.fork [238, 264] 63
                    (.stop [75, 231] 240)
                    (.stop [111, 121, 242] 268)))
                (.fork [194, 184] 66
                  (.fork [90, 114, 246] 62
                    (.stop [227, 240, 73, 122, 230, 264] 108)
                    (.stop [107, 121, 242] 268))
                  (.fork [] 67
                    (.stop [73, 75, 118, 242, 268] 108)
                    (.fork [238, 264] 63
                      (.stop [75, 231] 240)
                      (.stop [111, 121, 242] 268)))))
              (.fork [] 67
                (.stop [73, 75, 118, 242, 268] 108)
                (.fork [238, 264] 63
                  (.stop [75, 231] 240)
                  (.stop [111, 121, 242] 268)))))))
      (.fork [175, 218, 219, 258, 259] 27
        (.fork [33, 35, 117, 118, 238] 63
          (.stop [75, 87, 231, 241, 253] 177)
          (.fork [111, 121, 132, 133] 151
            (.stop [178, 214, 254] 268)
            (.stop [202, 242] 268)))
        (.fork [198] 67
          (.fork [73, 75, 118] 23
            (.stop [35, 47, 191, 201, 213] 177)
            (.fork [111, 120, 132, 133] 151
              (.stop [178, 214, 254] 268)
              (.stop [202, 242] 268)))
          (.fork [238, 264] 21
            (.fork [] 23
              (.stop [35, 47, 191, 201, 213] 177)
              (.fork [] 63
                (.stop [75, 87, 231, 241, 253] 177)
                (.fork [111, 120, 121, 132, 133] 151
                  (.stop [178, 214, 254] 268)
                  (.stop [202, 242] 268))))
            (.fork [] 61
              (.fork [] 23
                (.stop [35, 47, 191, 201, 213] 177)
                (.fork [] 63
                  (.stop [75, 87, 231, 241, 253] 177)
                  (.fork [111, 120, 121, 132, 133] 151
                    (.stop [178, 214, 254] 268)
                    (.stop [202, 242] 268))))
              (.fork [] 146
                (.fork [151] 31
                  (.stop [33, 121, 122, 242, 109] 228)
                  (.fork [202, 188] 63
                    (.stop [75, 231] 240)
                    (.stop [111, 121, 242] 268)))
                (.fork [] 23
                  (.stop [35, 47, 191, 201, 213] 177)
                  (.fork [] 63
                    (.stop [75, 87, 231, 241, 253] 177)
                    (.fork [111, 120, 121, 132, 133] 151
                      (.stop [178, 214, 254] 268)
                      (.stop [202, 242] 268)))))))))))⟩

private def group6_1 : Group := ⟨0x1011601121228011212280260608000060668142828801428288028000000,
  (.fork [4, 1, 2, 3, 5, 6, 7, 136, 137, 138, 139, 10, 11, 15] 146
    (.fork [149, 151] 163
      (.fork [162, 165, 166] 147
        (.fork [] 22
          (.fork [23, 31, 42] 183
            (.fork [] 187
              (.stop [186, 207] 213)
              (.stop [203, 219, 194] 204))
            (.stop [191, 215, 186] 204))
          (.fork [] 182
            (.fork [195] 31
              (.fork [] 62
                (.fork [63, 71, 82] 223
                  (.fork [] 227
                    (.stop [226, 247] 253)
                    (.stop [243, 259, 234] 244))
                  (.stop [231, 255, 226] 244))
                (.fork [] 102
                  (.stop [125, 262, 227, 247] 253)
                  (.fork [107] 222
                    (.fork [235] 71
                      (.fork [] 21
                        (.stop [23, 39, 183, 191, 211] 213)
                        (.fork [] 61
                          (.stop [63, 79, 223, 231, 251] 253)
                          (.fork [103, 108, 109, 128, 129] 183
                            (.stop [266, 231, 251] 253)
                            (.stop [191, 211] 213))))
                      (.fork [242, 255, 269] 23
                        (.stop [21, 110, 101, 223, 248] 76)
                        (.fork [190, 180] 61
                          (.stop [79, 223] 248)
                          (.stop [103, 129, 250] 264))))
                    (.fork [227, 255, 269, 244, 77, 79, 250] 21
                      (.stop [23, 183] 188)
                      (.stop [103, 108, 190] 264)))))
              (.fork [202, 215] 39
                (.fork [37, 130] 61
                  (.fork [62, 63, 78] 102
                    (.stop [262, 227, 247] 253)
                    (.stop [107, 270, 226, 230] 220))
                  (.stop [102, 125, 262, 247, 254, 258, 224, 240] 68))
                (.fork [210, 180] 61
                  (.fork [62, 63, 78] 102
                    (.stop [262, 227, 247] 253)
                    (.stop [107, 270, 226, 230] 220))
                  (.fork [] 102
                    (.stop [125, 262, 247, 254, 258, 224, 240] 68)
                    (.stop [103, 129, 266, 251, 254, 228, 62, 107] 109)))))
            (.fork [187, 215, 204, 37, 39, 126, 210] 61
              (.stop [62, 63, 107, 270, 226, 230] 220)
              (.stop [103, 129, 266, 251, 254, 228, 62, 107] 109))))
        (.fork [175, 218, 219, 258, 259] 27
          (.fork [25, 117, 118, 238] 61
            (.stop [78, 222] 244)
            (.stop [102, 124, 125, 206, 246] 260))
          (.fork [198] 31
            (.fork [] 182
              (.fork [180] 67
                (.stop [65, 118, 102, 125, 246] 260)
                (.fork [238, 264] 61
                  (.stop [78, 222] 244)
                  (.stop [102, 125, 246] 260)))
              (.fork [204, 37, 125, 126, 246] 61
                (.stop [67, 223] 236)
                (.stop [103, 117, 238] 264)))
            (.fork [] 38
              (.fork [37, 125, 126, 246] 61
                (.stop [67, 223] 236)
                (.stop [103, 117, 238] 264))
              (.fork [206, 180] 67
                (.stop [65, 118, 102, 125, 246] 260)
                (.fork [238, 264] 61
                  (.stop [78, 222] 244)
                  (.stop [102, 125, 246] 260)))))))
      (.fork [179, 218, 219, 258, 259, 170] 31
        (.fork [29, 58, 214] 38
          (.fork [125, 126, 246] 61
            (.stop [62, 63, 67, 107, 223, 237, 270, 153] 228)
            (.fork [] 62
              (.stop [71, 227] 240)
              (.stop [107, 270, 240, 252] 97)))
          (.fork [206] 71
            (.stop [69, 98, 254, 268, 106, 125, 246] 260)
            (.fork [242, 268] 62
              (.stop [82, 226] 244)
              (.stop [106, 125, 246] 260))))
        (.fork [202] 38
          (.fork [41, 125, 126, 246] 61
            (.stop [62, 63, 67, 107, 223, 237, 270, 153] 228)
            (.fork [] 62
              (.stop [71, 227] 240)
              (.stop [107, 270, 240, 252] 97)))
          (.fork [206, 184] 71
            (.stop [69, 98, 254, 268, 106, 125, 246] 260)
            (.fork [242, 268] 62
              (.stop [82, 226] 244)
              (.stop [106, 125, 246] 260))))))
    (.fork [] 158
      (.fork [161, 163] 151
        (.fork [153, 154] 159
          (.fork [] 22
            (.fork [23, 30, 43] 183
              (.fork [] 182
                (.stop [187, 207] 212)
                (.stop [195, 202, 215] 216))
              (.stop [191, 203, 186] 192))
            (.fork [] 182
              (.fork [207] 43
                (.fork [] 62
                  (.fork [63, 70, 83] 223
                    (.fork [] 222
                      (.stop [227, 247] 252)
                      (.stop [235, 242, 255] 256))
                    (.stop [231, 243, 226] 232))
                  (.fork [] 102
                    (.stop [113, 262, 227, 235] 241)
                    (.fork [107] 222
                      (.fork [247] 83
                        (.fork [] 21
                          (.stop [23, 27, 183, 191, 199] 201)
                          (.fork [] 61
                            (.stop [63, 67, 223, 231, 239] 241)
                            (.fork [103, 108, 109, 116, 117] 183
                              (.stop [266, 231, 239] 241)
                              (.stop [191, 199] 201))))
                        (.fork [254, 269, 243] 23
                          (.stop [21, 110, 101, 223, 236] 64)
                          (.fork [190, 180] 61
                            (.stop [67, 223] 236)
                            (.stop [103, 117, 238] 264))))
                      (.fork [227, 243, 269, 232, 65, 67, 238] 21
                        (.stop [23, 183] 188)
                        (.stop [103, 108, 190] 264)))))
                (.fork [214, 203] 27
                  (.fork [25, 118] 61
                    (.fork [62, 63, 66] 102
                      (.stop [262, 227, 235] 241)
                      (.stop [107, 270, 226, 230] 220))
                    (.stop [102, 113, 262, 235, 242, 259, 224, 252] 80))
                  (.fork [198, 180, 181] 61
                    (.fork [62, 63, 66] 102
                      (.stop [262, 227, 235] 241)
                      (.stop [107, 270, 226, 230] 220))
                    (.fork [] 102
                      (.stop [113, 262, 235, 242, 259, 224, 252] 80)
                      (.stop [103, 117, 266, 222, 239, 242, 247, 252, 81, 107, 109] 228)))))
              (.fork [187, 203, 192, 25, 27, 114, 198] 61
                (.stop [62, 63, 107, 270, 226, 230] 220)
                (.stop [103, 117, 266, 239, 242, 228, 62, 107] 109))))
          (.fork [175, 218, 258] 26
            (.fork [25, 27, 113, 114, 198, 234] 61
              (.stop [67, 223] 236)
              (.stop [103, 117, 238] 264))
            (.fork [194] 27
              (.fork [25, 117, 118, 238] 61
                (.stop [66, 222] 232)
                (.stop [102, 113, 234] 260))
              (.fork [198, 180] 43
                (.fork [] 66
                  (.stop [65, 67, 114, 238, 264] 100)
                  (.fork [234, 260] 61
                    (.stop [67, 223] 236)
                    (.stop [103, 117, 238] 264)))
                (.fork [] 66
                  (.stop [65, 67, 114, 238, 264] 100)
                  (.fork [234, 260] 61
                    (.stop [67, 223] 236)
                    (.stop [103, 117, 238] 264)))))))
        (.fork [179, 218, 219, 258, 259] 26
          (.fork [29, 31, 113, 114, 202, 234] 61
            (.stop [62, 63, 67, 107, 223, 237, 270, 153] 228)
            (.fork [] 62
              (.stop [71, 227] 240)
              (.stop [107, 270, 240, 252] 97)))
          (.fork [194] 31
            (.fork [29, 58, 214] 66
              (.stop [69, 71, 114, 242, 268] 104)
              (.fork [234, 260] 62
                (.stop [71, 227] 240)
                (.stop [107, 270, 240, 252] 97)))
            (.fork [202, 184] 66
              (.stop [69, 71, 114, 242, 268] 104)
              (.fork [234, 260] 62
                (.stop [71, 227] 240)
                (.stop [107, 270, 240, 252] 97))))))
      (.fork [171, 218, 219, 258, 259] 26
        (.fork [25, 27, 29, 31, 113, 114, 234] 61
          (.stop [62, 63, 67, 107, 223, 237, 153, 155, 202, 231] 268)
          (.fork [103, 117, 128] 62
            (.stop [63, 71, 227, 241, 153, 154, 198, 230] 264)
            (.fork [107, 109] 147
              (.stop [153, 155, 202, 270, 230, 240, 265, 98, 209, 253] 164)
              (.stop [198, 238] 264))))
        (.fork [194] 66
          (.fork [65, 67, 69, 71, 114] 21
            (.stop [22, 23, 27, 107, 183, 197, 153, 155, 191, 242] 268)
            (.fork [103, 116, 129] 22
              (.stop [23, 31, 187, 201, 153, 154, 190, 238] 264)
              (.fork [107, 108] 147
                (.stop [153, 155, 242, 269, 190, 200, 266, 58, 213, 249] 164)
                (.stop [198, 238] 264))))
          (.fork [234, 260] 21
            (.fork [22, 23, 27, 39, 183, 197, 209, 153, 155, 167, 191] 62
              (.stop [71, 227] 240)
              (.stop [107, 270, 240, 252] 97))
            (.fork [] 61
              (.fork [62, 63, 67, 79, 223, 237, 249, 153, 155, 167, 231] 22
                (.stop [31, 187] 200)
                (.stop [107, 269, 200, 212] 57))
              (.fork [103, 116, 117, 128, 129] 147
                (.fork [153, 155] 31
                  (.fork [29, 58] 62
                    (.stop [71, 227] 240)
                    (.fork [107, 108, 109] 183
                      (.stop [266, 231, 249, 269, 167] 212)
                      (.stop [191, 209, 270, 167, 240, 252] 97)))
                  (.fork [202, 184] 62
                    (.stop [71, 227] 240)
                    (.stop [107, 109, 270, 230, 240, 265, 98, 209, 253] 164)))
                (.stop [198, 238] 264))))))))⟩

private def group6_2 : Group := ⟨0x1011601060668010606681608688000161068166868801668688068000000,
  (.fork [4, 1, 2, 3, 5, 6, 7, 136, 137, 138, 139, 10, 11, 15] 146
    (.fork [145, 147, 149, 151] 159
      (.fork [158] 163
        (.fork [] 21
          (.fork [27, 38] 182
            (.stop [183, 195] 196)
            (.stop [207, 210, 218] 196))
          (.fork [] 182
            (.fork [195] 27
              (.fork [33, 35, 202, 184] 61
                (.fork [62, 63] 102
                  (.stop [103, 111, 262, 270] 224)
                  (.stop [107, 121, 270, 226, 235] 240))
                (.fork [] 102
                  (.stop [125, 262, 223, 247] 249)
                  (.fork [] 62
                    (.fork [71, 82] 222
                      (.stop [227, 235] 240)
                      (.stop [223, 247] 249))
                    (.stop [107, 121, 270, 226, 235] 240))))
              (.fork [198] 31
                (.fork [29, 33, 121, 122] 62
                  (.stop [61, 63, 110, 266, 222, 227, 235] 240)
                  (.stop [106, 125, 262, 247, 250, 258, 220, 236] 64))
                (.fork [202, 184, 188, 189] 61
                  (.fork [62, 63] 102
                    (.stop [103, 111, 262, 270] 224)
                    (.stop [107, 121, 270, 226, 235] 240))
                  (.fork [] 102
                    (.stop [125, 262, 223, 247] 249)
                    (.stop [103, 266, 222, 235, 236, 73, 231, 268, 105] 224)))))
            (.fork [183, 211, 204, 41, 126, 187, 189] 61
              (.stop [62, 107, 121, 270, 226, 235] 240)
              (.stop [103, 266, 222, 235, 236, 73, 231, 268, 105] 224))))
        (.fork [179, 218, 219, 258, 259] 27
          (.fork [25, 35, 202] 182
            (.fork [184] 67
              (.fork [75, 242, 268] 62
                (.stop [82, 226] 244)
                (.stop [106, 125, 246] 260))
              (.fork [] 71
                (.stop [69, 122, 106, 125, 246] 260)
                (.fork [242, 268] 62
                  (.stop [82, 226] 244)
                  (.stop [106, 125, 246] 260))))
            (.fork [183, 189, 204, 41, 125, 126, 246] 61
              (.stop [67, 223] 236)
              (.stop [103, 266, 236, 73, 231, 268, 105] 224)))
          (.fork [198] 31
            (.fork [29, 121, 122, 242] 62
              (.stop [82, 226] 244)
              (.stop [106, 124, 125, 206, 246] 260))
            (.fork [202, 188, 189] 38
              (.fork [37, 41, 125, 126, 246] 61
                (.stop [67, 223] 236)
                (.stop [103, 266, 236, 73, 231, 268, 105] 224))
              (.fork [206, 180, 184] 67
                (.stop [65, 73, 75, 242, 268, 110, 266, 222, 224, 260] 104)
                (.fork [238, 264] 61
                  (.stop [78, 222] 244)
                  (.stop [102, 125, 246] 260)))))))
      (.fork [175, 218, 219, 258, 259, 170] 27
        (.fork [25, 33, 35, 54, 202, 210] 38
          (.fork [125, 126, 246] 61
            (.stop [67, 223] 236)
            (.stop [103, 129, 250] 264))
          (.fork [206] 67
            (.stop [73, 75, 94, 242, 250, 264, 268] 108)
            (.fork [238, 264] 61
              (.stop [78, 222] 244)
              (.stop [102, 125, 246] 260))))
        (.fork [198] 31
          (.fork [29, 121, 122, 242] 62
            (.stop [82, 226] 244)
            (.stop [106, 124, 125, 206, 246] 260))
          (.fork [202, 188] 38
            (.fork [37, 125, 126, 246] 61
              (.stop [67, 223] 236)
              (.stop [103, 129, 250] 264))
            (.fork [206, 180] 67
              (.stop [73, 75, 94, 242, 250, 264, 268] 108)
              (.fork [238, 264] 61
                (.stop [78, 222] 244)
                (.stop [102, 125, 246] 260)))))))
    (.fork [] 158
      (.fork [157, 159] 147
        (.fork [153, 155] 163
          (.fork [] 21
            (.fork [26, 39] 183
              (.stop [182, 195] 197)
              (.stop [211, 218, 194] 205))
            (.fork [] 182
              (.fork [207] 39
                (.fork [45, 130] 61
                  (.fork [63, 111, 120, 121] 183
                    (.stop [199, 202, 270, 230, 239] 240)
                    (.stop [191, 270, 230, 239] 240))
                  (.stop [102, 262, 223, 239, 232, 71, 242, 228, 111, 120, 269, 190, 199] 200))
                (.fork [210, 199] 31
                  (.fork [29, 33, 121, 122] 62
                    (.stop [61, 63, 110, 266, 222, 227] 228)
                    (.fork [106, 262] 63
                      (.stop [61, 223, 231, 239] 240)
                      (.stop [110, 266, 101] 220)))
                  (.fork [202, 184, 185, 188] 61
                    (.fork [62, 63] 102
                      (.stop [103, 111, 262, 270] 224)
                      (.stop [107, 121, 270, 230, 239] 240))
                    (.fork [] 102
                      (.stop [262, 223, 239, 264, 232, 69, 227, 228, 268] 108)
                      (.stop [103, 129, 266, 222, 247] 248)))))
              (.fork [183, 199, 192, 29, 31, 202, 188] 61
                (.fork [62, 63] 102
                  (.stop [103, 111, 121, 270, 230, 239] 240)
                  (.stop [107, 121, 270, 230, 239] 240))
                (.fork [] 102
                  (.fork [] 222
                    (.fork [247] 79
                      (.stop [85, 130, 111, 121, 270, 230, 239] 240)
                      (.fork [250, 264, 239] 63
                        (.stop [75, 231] 240)
                        (.stop [111, 121, 242] 268)))
                    (.stop [223, 239, 264, 232, 71, 242, 268, 109] 228))
                  (.stop [103, 129, 266, 222, 247] 248)))))
          (.fork [179, 218, 219, 258, 259] 26
            (.fork [25, 29, 31, 202] 182
              (.fork [185] 39
                (.fork [45, 129, 130, 250] 61
                  (.stop [66, 222] 232)
                  (.stop [102, 262, 232, 69, 227, 228, 268] 108))
                (.fork [210, 188] 66
                  (.stop [65, 69, 71, 242, 268, 106, 262, 223, 228, 264] 108)
                  (.fork [234, 260] 61
                    (.stop [79, 223] 248)
                    (.stop [103, 129, 250] 264))))
              (.fork [183, 188] 66
                (.fork [71, 242, 268] 63
                  (.stop [86, 230] 248)
                  (.stop [110, 129, 250] 264))
                (.fork [] 71
                  (.stop [73, 122, 110, 129, 250] 264)
                  (.fork [242, 268] 63
                    (.stop [86, 230] 248)
                    (.stop [110, 129, 250] 264)))))
            (.fork [194] 31
              (.fork [29, 33, 121, 122, 242] 62
                (.stop [70, 226] 232)
                (.stop [106, 262, 232, 65, 223, 228, 110, 128, 210] 264))
              (.fork [202, 184, 185] 39
                (.fork [37, 45, 129, 130, 250] 61
                  (.stop [66, 222] 232)
                  (.stop [102, 262, 232, 69, 227, 228, 268] 108))
                (.fork [210, 180, 188] 66
                  (.stop [65, 69, 71, 242, 268, 106, 262, 223, 228, 264] 108)
                  (.fork [234, 260] 61
                    (.stop [79, 223] 248)
                    (.stop [103, 129, 250] 264)))))))
        (.fork [175, 218, 219, 258, 259] 26
          (.fork [25, 27, 29, 31, 198] 151
            (.fork [149, 178] 182
              (.fork [] 43
                (.fork [45, 133, 134, 254] 62
                  (.stop [70, 226] 232)
                  (.stop [106, 262, 232, 65, 223, 228, 264] 108))
                (.fork [214, 188] 66
                  (.stop [65, 67, 69, 238, 264, 102, 262, 227, 228, 268] 108)
                  (.fork [234, 260] 61
                    (.stop [67, 223] 236)
                    (.stop [103, 129, 250] 264))))
              (.fork [187, 188] 66
                (.fork [67, 238, 264] 63
                  (.stop [87, 231] 252)
                  (.stop [111, 133, 254] 268))
                (.fork [] 67
                  (.stop [73, 94, 250, 264, 111, 133, 254] 268)
                  (.fork [238, 264] 63
                    (.stop [87, 231] 252)
                    (.stop [111, 133, 254] 268)))))
            (.fork [202, 188] 66
              (.stop [67, 71, 238, 242, 264, 268, 109] 228)
              (.fork [] 67
                (.stop [73, 75, 94, 242, 250, 264, 268] 108)
                (.fork [238, 264] 63
                  (.stop [75, 231] 240)
                  (.stop [111, 121, 242] 268)))))
          (.fork [194] 27
            (.fork [25, 33, 35, 54, 210] 151
              (.fork [149, 178] 43
                (.fork [41, 133, 134, 254] 62
                  (.stop [70, 226] 232)
                  (.stop [106, 262, 232, 65, 223, 228, 264] 108))
                (.fork [214] 66
                  (.stop [65, 67, 69, 238, 264, 102, 262, 227, 228, 268] 108)
                  (.fork [234, 260] 61
                    (.stop [67, 223] 236)
                    (.stop [103, 129, 250] 264))))
              (.fork [202] 66
                (.stop [67, 71, 238, 242, 264, 268, 109] 228)
                (.fork [234, 260] 61
                  (.stop [67, 223] 236)
                  (.stop [103, 129, 250] 264))))
            (.fork [198, 180] 66
              (.fork [65, 67, 69, 71, 238, 264, 102, 262] 142
                (.stop [151, 187, 200, 242, 33, 122, 228] 108)
                (.fork [227, 228] 23
                  (.stop [35, 47, 191, 201, 213] 177)
                  (.stop [111, 120, 132, 269, 201, 213] 177)))
              (.fork [234, 260] 61
                (.stop [67, 223] 236)
                (.stop [103, 129, 250] 264))))))
      (.fork [171, 218, 219, 258, 259] 26
        (.fork [25, 27, 29, 31, 50, 206] 147
          (.fork [155, 174, 202] 39
            (.fork [129, 130, 250] 61
              (.stop [66, 222] 232)
              (.stop [102, 125, 246] 260))
            (.fork [210] 66
              (.stop [69, 71, 90, 242, 246, 260, 268] 104)
              (.fork [234, 260] 61
                (.stop [79, 223] 248)
                (.stop [103, 129, 250] 264))))
          (.fork [198] 151
            (.fork [153, 178] 43
              (.fork [133, 134, 254] 62
                (.stop [70, 226] 232)
                (.stop [106, 125, 246] 260))
              (.fork [214] 66
                (.stop [65, 67, 90, 238, 246, 260, 264] 100)
                (.fork [234, 260] 61
                  (.stop [67, 223] 236)
                  (.stop [103, 266, 236, 73, 231, 268, 105] 224))))
            (.fork [202, 189] 66
              (.stop [65, 67, 90, 238, 246, 260, 264] 100)
              (.fork [234, 260] 61
                (.stop [67, 223] 236)
                (.stop [103, 266, 236, 73, 231, 268, 105] 224)))))
        (.fork [194] 66
          (.fork [69, 71, 90, 246, 260] 21
            (.stop [27, 39, 183, 197, 209] 173)
            (.fork [] 22
              (.stop [31, 43, 187, 201, 213] 177)
              (.fork [107, 120, 132, 133] 151
                (.stop [178, 214, 254] 268)
                (.stop [202, 242] 268))))
          (.fork [234, 260] 21
            (.stop [27, 39, 183, 197, 209] 173)
            (.fork [] 61
              (.stop [67, 79, 223, 237, 249] 173)
              (.fork [103, 128, 129] 159
                (.fork [173] 27
                  (.fork [33, 35] 151
                    (.fork [153, 178] 183
                      (.fork [266, 236, 73, 231, 224] 22
                        (.stop [43, 187] 212)
                        (.stop [107, 132, 214] 268))
                      (.fork [191, 184] 62
                        (.stop [83, 227] 252)
                        (.stop [107, 133, 254] 268)))
                    (.fork [202, 184] 62
                      (.stop [71, 227] 240)
                      (.stop [107, 121, 242] 268)))
                  (.fork [198, 266, 236, 73, 75] 143
                    (.stop [155, 191, 200, 242, 29, 122, 224] 104)
                    (.fork [231, 224] 22
                      (.stop [31, 43, 187, 201, 213] 177)
                      (.stop [107, 120, 132, 269, 201, 213] 177))))
                (.stop [210, 250] 264))))))))⟩

private def group6_3 : Group := ⟨0x1011601161668011616681668488000121668166868801668688068000000,
  (.fork [4, 1, 2, 3, 5, 6, 7, 136, 137, 138, 139, 10, 11, 15] 146
    (.fork [145, 147] 159
      (.fork [158, 165, 167] 151
        (.fork [] 21
          (.fork [23, 27, 38] 183
            (.stop [182, 207] 209)
            (.stop [191, 199] 201))
          (.fork [] 182
            (.fork [195] 27
              (.fork [33, 118] 61
                (.fork [63, 111, 132, 133] 183
                  (.stop [211, 214, 270, 230, 251] 252)
                  (.stop [191, 270, 230, 251] 252))
                (.stop [102, 125, 262, 223, 247] 249))
              (.fork [198, 211] 43
                (.fork [41, 45, 134] 62
                  (.stop [61, 63, 110, 266, 222, 227] 228)
                  (.stop [106, 125, 262, 247, 250, 258, 220, 236] 64))
                (.fork [214, 184, 185, 188] 61
                  (.fork [62, 63] 102
                    (.stop [103, 111, 262, 270] 224)
                    (.stop [107, 133, 270, 230, 251] 252))
                  (.fork [] 102
                    (.stop [125, 262, 223, 247] 249)
                    (.stop [103, 117, 266, 222, 235] 236)))))
            (.fork [183, 211, 204, 41, 43, 126, 214] 61
              (.stop [62, 63, 107, 133, 270, 230, 251] 252)
              (.stop [103, 117, 266, 222, 235] 236))))
        (.fork [179, 218, 219, 258, 259] 27
          (.fork [25, 117, 118, 238] 61
            (.stop [78, 222] 244)
            (.stop [102, 124, 125, 206, 246] 260))
          (.fork [198] 31
            (.fork [29, 121, 122, 242] 62
              (.stop [82, 226] 244)
              (.stop [106, 124, 125, 206, 246] 260))
            (.fork [202, 188] 38
              (.fork [37, 125, 126, 246] 61
                (.stop [67, 223] 236)
                (.stop [103, 117, 238] 264))
              (.fork [206, 180] 67
                (.stop [73, 75, 118, 242, 268] 108)
                (.fork [238, 264] 61
                  (.stop [78, 222] 244)
                  (.stop [102, 125, 246] 260)))))))
      (.fork [175, 218, 219, 258, 259, 170] 27
        (.fork [25, 117, 118, 238] 61
          (.stop [78, 222] 244)
          (.stop [102, 124, 125, 206, 246] 260))
        (.fork [198] 38
          (.fork [37, 125, 126, 246] 61
            (.stop [67, 223] 236)
            (.stop [103, 117, 238] 264))
          (.fork [206, 180] 67
            (.stop [65, 118, 102, 125, 246] 260)
            (.fork [238, 264] 61
              (.stop [78, 222] 244)
              (.stop [102, 125, 246] 260))))))
    (.fork [] 158
      (.fork [159, 163] 147
        (.fork [153, 155, 179, 218, 219, 258, 259] 26
          (.fork [29, 31, 113, 114, 202, 234] 61
            (.stop [79, 223] 248)
            (.fork [] 62
              (.stop [71, 227] 240)
              (.stop [107, 121, 242] 268)))
          (.fork [194] 31
            (.fork [29, 121, 122, 242] 62
              (.stop [70, 226] 232)
              (.stop [106, 113, 234] 260))
            (.fork [202, 184] 39
              (.fork [] 66
                (.stop [69, 71, 114, 242, 268] 104)
                (.fork [234, 260] 61
                  (.stop [79, 223] 248)
                  (.fork [] 62
                    (.stop [71, 227] 240)
                    (.stop [107, 121, 242] 268))))
              (.fork [210, 180] 66
                (.stop [69, 71, 114, 242, 268] 104)
                (.fork [234, 260] 61
                  (.stop [79, 223] 248)
                  (.stop [103, 266, 248, 85, 231, 268, 105] 224))))))
        (.fork [175, 218, 258, 259] 26
          (.fork [25, 27, 113, 114, 198, 234] 61
            (.stop [67, 223] 236)
            (.stop [103, 117, 238] 264))
          (.fork [194] 27
            (.fork [25, 117, 118, 238] 61
              (.stop [66, 222] 232)
              (.stop [102, 113, 234] 260))
            (.fork [198, 180] 43
              (.fork [41, 133, 134, 254] 62
                (.stop [70, 226] 232)
                (.stop [106, 113, 234] 260))
              (.fork [] 66
                (.stop [65, 67, 114, 238, 264] 100)
                (.fork [234, 260] 61
                  (.stop [67, 223] 236)
                  (.stop [103, 117, 238] 264)))))))
      (.fork [171, 218, 219, 258, 259] 26
        (.fork [25, 27, 29, 31, 113, 114, 234] 61
          (.stop [67, 79, 223, 237, 249] 173)
          (.fork [103, 117] 62
            (.stop [71, 83, 227, 241, 253] 177)
            (.fork [107, 121] 147
              (.stop [155, 202, 242] 268)
              (.stop [198, 238] 264))))
        (.fork [194] 66
          (.fork [65, 67, 69, 71, 114] 21
            (.stop [27, 39, 183, 197, 209] 173)
            (.fork [103, 116] 22
              (.stop [31, 43, 187, 201, 213] 177)
              (.fork [107, 120] 147
                (.stop [155, 202, 242] 268)
                (.stop [198, 238] 264))))
          (.fork [234, 260] 21
            (.stop [27, 39, 183, 197, 209] 173)
            (.fork [] 61
              (.stop [67, 79, 223, 237, 249] 173)
              (.fork [103, 116, 117] 147
                (.fork [155] 31
                  (.stop [29, 121, 122, 242, 105] 224)
                  (.fork [202, 184] 62
                    (.stop [71, 227] 240)
                    (.stop [107, 121, 242] 268)))
                (.stop [198, 238] 264))))))))⟩

private def group6_4 : Group := ⟨0x1010601161648011616481668288000161668166868801668688068000000,
  (.fork [4, 1, 2, 3, 5, 6, 7, 136, 137, 138, 139, 10, 11, 15] 146
    (.fork [147, 151] 159
      (.fork [158, 167, 179, 218, 219, 258, 259] 27
        (.fork [25, 117, 118, 238] 61
          (.stop [78, 222] 244)
          (.stop [102, 124, 125, 206, 246] 260))
        (.fork [198] 31
          (.fork [29, 33, 122] 62
            (.stop [63, 110, 117, 238] 264)
            (.stop [106, 124, 125, 206, 246] 260))
          (.fork [] 38
            (.fork [37, 125, 126, 246] 61
              (.stop [67, 223] 236)
              (.stop [103, 117, 238] 264))
            (.fork [206, 180] 67
              (.stop [65, 118, 102, 125, 246] 260)
              (.fork [238, 264] 61
                (.stop [78, 222] 244)
                (.stop [102, 125, 246] 260))))))
      (.fork [175, 218, 219, 258, 259, 170] 27
        (.fork [25, 117, 118, 238] 61
          (.stop [78, 222] 244)
          (.stop [102, 124, 125, 206, 246] 260))
        (.fork [198] 31
          (.fork [29, 33, 122] 62
            (.stop [63, 110, 117, 238] 264)
            (.stop [106, 124, 125, 206, 246] 260))
          (.fork [] 38
            (.fork [37, 125, 126, 246] 61
              (.stop [67, 223] 236)
              (.stop [103, 117, 238] 264))
            (.fork [206, 180] 67
              (.stop [65, 118, 102, 125, 246] 260)
              (.fork [238, 264] 61
                (.stop [78, 222] 244)
                (.stop [102, 125, 246] 260)))))))
    (.fork [] 158
      (.fork [157, 159, 161, 163] 147
        (.fork [] 151
          (.fork [] 21
            (.fork [22, 26, 39] 182
              (.stop [183, 207] 208)
              (.stop [187, 195] 201))
            (.fork [] 182
              (.fork [207] 39
                (.fork [129, 130] 61
                  (.fork [62, 66] 222
                    (.stop [223, 247] 248)
                    (.stop [227, 235] 241))
                  (.stop [102, 113, 262, 223, 235] 237))
                (.fork [210] 43
                  (.fork [41, 45, 134] 62
                    (.stop [61, 63, 110, 129, 266, 222, 247] 248)
                    (.stop [106, 113, 262, 227, 235] 241))
                  (.fork [214, 189] 61
                    (.fork [62, 63, 66, 79] 103
                      (.stop [266, 231, 243, 251, 234] 245)
                      (.fork [] 222
                        (.stop [223, 247] 248)
                        (.stop [227, 235] 241)))
                    (.fork [] 102
                      (.stop [113, 262, 223, 235] 237)
                      (.stop [103, 129, 266, 222, 247] 248)))))
              (.fork [183, 199, 192, 113, 114] 61
                (.fork [62, 79] 222
                  (.stop [223, 247] 248)
                  (.stop [227, 235] 241))
                (.stop [103, 129, 266, 222, 247] 248))))
          (.fork [179, 218, 219, 258, 259] 26
            (.fork [25, 113, 114, 234] 61
              (.stop [79, 223] 248)
              (.stop [103, 128, 129, 210, 250] 264))
            (.fork [194] 31
              (.fork [29, 33, 122] 62
                (.stop [63, 110, 128, 129, 210, 250] 264)
                (.stop [106, 113, 234] 260))
              (.fork [] 39
                (.fork [37, 129, 130, 250] 61
                  (.stop [66, 222] 232)
                  (.stop [102, 113, 234] 260))
                (.fork [210, 180] 66
                  (.stop [65, 114, 103, 129, 250] 264)
                  (.fork [234, 260] 61
                    (.stop [79, 223] 248)
                    (.stop [103, 129, 250] 264)))))))
        (.fork [175, 218, 258] 26
          (.fork [25, 27, 113, 114, 198, 234] 61
            (.stop [67, 223] 236)
            (.stop [103, 117, 238] 264))
          (.fork [194] 27
            (.fork [25, 117, 118, 238] 61
              (.stop [66, 222] 232)
              (.stop [102, 113, 234] 260))
            (.fork [198, 180] 43
              (.fork [41, 45, 134] 62
                (.stop [63, 110, 117, 238] 264)
                (.stop [106, 113, 234] 260))
              (.fork [] 66
                (.stop [65, 67, 114, 238, 264] 100)
                (.fork [234, 260] 61
                  (.stop [67, 223] 236)
                  (.stop [103, 117, 238] 264)))))))
      (.fork [171, 218, 219, 258, 259] 26
        (.fork [25, 27, 113, 114, 234] 61
          (.stop [67, 79, 223, 237, 249] 173)
          (.fork [103, 117, 128, 129] 62
            (.fork [] 147
              (.stop [174, 210, 250] 264)
              (.stop [198, 238] 264))
            (.fork [] 147
              (.stop [174, 210, 250] 264)
              (.stop [198, 238] 264))))
        (.fork [194] 66
          (.fork [65, 67, 114] 21
            (.stop [27, 39, 183, 197, 209] 173)
            (.fork [103, 116, 128, 129] 22
              (.fork [] 147
                (.stop [174, 210, 250] 264)
                (.stop [198, 238] 264))
              (.fork [] 147
                (.stop [174, 210, 250] 264)
                (.stop [198, 238] 264))))
          (.fork [234, 260] 21
            (.stop [27, 39, 183, 197, 209] 173)
            (.fork [] 61
              (.stop [67, 79, 223, 237, 249] 173)
              (.fork [103, 116, 117, 128, 129] 147
                (.stop [174, 210, 250] 264)
                (.stop [198, 238] 264))))))))⟩

private def group6_5 : Group := ⟨0x1011601161668001616681668688000161668166868801668688068000000,
  (.fork [4, 1, 2, 3, 5, 6, 7, 136, 137, 138, 139, 10, 11, 15] 146
    (.fork [145, 147, 149, 151] 159
      (.fork [158, 165, 167, 179, 258, 259] 67
        (.fork [65, 73, 75, 118, 242] 21
          (.stop [22, 23, 111, 120, 269, 186, 195] 200)
          (.stop [102, 124, 125, 246, 261, 183, 207] 209))
        (.fork [238] 71
          (.fork [69, 73, 122] 22
            (.stop [21, 23, 110, 265, 182, 187] 188)
            (.stop [106, 124, 125, 246, 261, 207, 210, 180, 23, 103] 108))
          (.fork [242, 228] 78
            (.fork [77, 81, 126] 21
              (.stop [22, 107, 120, 269, 186, 195] 200)
              (.stop [103, 116, 265, 182, 195] 196))
            (.fork [246, 220, 224] 21
              (.fork [22, 23] 102
                (.stop [103, 111, 261, 269] 184)
                (.stop [107, 120, 269, 186, 195] 200))
              (.fork [] 102
                (.stop [124, 261, 183, 207] 209)
                (.stop [103, 116, 265, 182, 195] 196))))))
      (.fork [175, 258, 259, 170] 67
        (.fork [65, 73, 75, 118, 242] 21
          (.stop [22, 23, 111, 120, 269, 186, 195] 200)
          (.fork [102, 125, 246, 261, 183] 23
            (.stop [22, 187] 188)
            (.stop [111, 269, 104] 184)))
        (.fork [238] 71
          (.fork [69, 73, 122] 22
            (.stop [21, 23, 110, 116, 265, 182, 195] 196)
            (.fork [106, 125, 246, 261, 187] 23
              (.stop [21, 183] 188)
              (.stop [110, 265, 100] 180)))
          (.fork [242, 228] 78
            (.fork [77, 81, 126] 21
              (.stop [22, 107, 120, 269, 186, 195] 200)
              (.stop [103, 116, 265, 182, 195] 196))
            (.fork [246, 220, 224] 21
              (.fork [22, 23] 102
                (.stop [103, 111, 261, 269] 184)
                (.stop [107, 120, 269, 186, 195] 200))
              (.fork [] 102
                (.fork [261, 183, 264] 23
                  (.stop [22, 187] 188)
                  (.stop [111, 269, 104] 184))
                (.stop [103, 116, 265, 182, 195] 196)))))))
    (.fork [] 158
      (.fork [157, 159, 161, 163] 147
        (.fork [153, 155, 179, 258, 259] 66
          (.fork [65, 69, 71, 114, 242] 21
            (.stop [22, 23, 107, 120, 269, 190, 199] 200)
            (.stop [103, 128, 129, 250, 265, 182, 207] 208))
          (.fork [234] 71
            (.fork [69, 73, 122] 22
              (.stop [21, 23, 110, 129, 250, 265, 182, 187] 188)
              (.stop [106, 112, 261, 195, 198, 180, 23, 103] 108))
            (.fork [242, 224] 79
              (.fork [77, 85, 130] 21
                (.stop [23, 111, 120, 269, 190, 199] 200)
                (.stop [102, 112, 261, 183, 195] 197))
              (.fork [250, 220, 228] 21
                (.fork [22, 23] 102
                  (.stop [103, 111, 261, 269] 184)
                  (.stop [107, 120, 269, 190, 199] 200))
                (.fork [] 102
                  (.stop [112, 261, 183, 195] 197)
                  (.stop [103, 128, 265, 182, 207] 208))))))
        (.fork [175, 258, 259] 66
          (.fork [65, 67, 69, 114, 238] 21
            (.stop [22, 107, 132, 133, 254, 269, 186, 207] 212)
            (.stop [103, 128, 265, 182, 207] 208))
          (.fork [234] 67
            (.fork [65, 73, 118] 21
              (.stop [22, 23, 111, 132, 133, 254, 269, 186, 207] 212)
              (.fork [102, 261, 183] 23
                (.stop [22, 187] 188)
                (.stop [111, 133, 254, 269, 104] 184)))
            (.fork [238, 220] 83
              (.fork [81, 85, 134] 22
                (.stop [21, 23, 110, 128, 265, 182, 207] 208)
                (.fork [106, 261, 187] 23
                  (.stop [21, 183] 188)
                  (.stop [110, 265, 100] 180)))
              (.fork [254, 224, 228] 21
                (.fork [22, 23] 102
                  (.stop [103, 111, 261, 269] 184)
                  (.stop [107, 132, 269, 186, 207] 212))
                (.fork [] 102
                  (.fork [261, 183, 264] 23
                    (.stop [22, 187] 188)
                    (.stop [111, 269, 104] 184))
                  (.stop [103, 128, 265, 182, 207] 208)))))))
      (.fork [171, 258, 259] 66
        (.fork [65, 67, 69, 71, 90, 112, 114, 246] 21
          (.fork [22, 23, 107, 133] 182
            (.fork [183] 143
              (.stop [154, 155, 238, 242] 229)
              (.stop [191, 270, 241, 253] 177))
            (.fork [195] 142
              (.stop [151, 227] 240)
              (.stop [187, 201, 242] 268)))
          (.fork [103, 116, 129] 22
            (.fork [23] 182
              (.fork [187] 143
                (.stop [154, 155, 238, 242] 229)
                (.stop [190, 266, 237, 249] 173))
              (.fork [195] 141
                (.stop [147, 223] 236)
                (.stop [183, 197, 238] 264)))
            (.fork [107, 108] 182
              (.fork [] 147
                (.stop [153, 155, 174, 242, 250, 265, 269] 188)
                (.fork [238, 265, 199] 143
                  (.stop [155, 231] 240)
                  (.stop [191, 201, 242] 268)))
              (.fork [195] 141
                (.stop [147, 223] 236)
                (.stop [183, 197, 238] 264)))))
        (.fork [234] 26
          (.fork [25, 27, 29, 31, 50, 114] 61
            (.stop [67, 79, 223, 237, 249] 173)
            (.fork [103, 117, 129] 62
              (.stop [71, 83, 227, 241, 253] 177)
              (.fork [107, 121] 182
                (.fork [195] 147
                  (.stop [155, 202, 242] 268)
                  (.stop [198, 238] 264))
                (.fork [207] 141
                  (.stop [147, 223] 236)
                  (.stop [183, 209, 250] 264)))))
          (.fork [] 182
            (.fork [260, 263] 21
              (.fork [22, 23, 183] 62
                (.stop [71, 83, 227, 241, 253] 177)
                (.fork [107, 121, 133] 143
                  (.stop [154, 155, 166, 242, 230, 236, 248] 93)
                  (.stop [191, 270, 241, 253] 177)))
              (.fork [] 61
                (.stop [67, 79, 223, 237, 249] 173)
                (.fork [103, 116, 117, 129] 147
                  (.fork [153, 155, 174, 250, 265] 23
                    (.stop [22, 111, 105, 227, 240] 68)
                    (.fork [191, 184] 62
                      (.stop [71, 227] 240)
                      (.stop [107, 121, 242] 268)))
                  (.fork [238, 265, 199] 159
                    (.fork [165, 167] 23
                      (.stop [22, 111, 105, 227, 252] 80)
                      (.fork [191, 201, 184] 62
                        (.stop [71, 227] 240)
                        (.stop [107, 121, 242] 268)))
                    (.fork [] 22
                      (.stop [23, 187, 189, 231, 268, 121, 155] 240)
                      (.fork [] 62
                        (.stop [71, 83, 227, 241, 253] 177)
                        (.fork [107, 108, 121] 143
                          (.stop [155, 231] 240)
                          (.stop [191, 201, 242] 268))))))))
            (.fork [195, 275] 38
              (.fork [37, 126] 61
                (.stop [67, 79, 223, 237, 249] 173)
                (.fork [103, 117] 62
                  (.stop [71, 83, 227, 241, 253] 177)
                  (.fork [] 141
                    (.stop [147, 223] 236)
                    (.stop [183, 197, 238] 264))))
              (.fork [] 21
                (.fork [22, 23] 142
                  (.stop [151, 163, 227, 240, 252] 97)
                  (.fork [187, 201] 71
                    (.stop [69, 73, 122, 106, 110] 100)
                    (.stop [242, 268, 224, 106, 103, 109, 230, 265, 74, 197] 236)))
                (.fork [] 141
                  (.stop [147, 159, 223, 236, 248] 93)
                  (.fork [183, 197] 67
                    (.fork [65, 73, 75, 118, 102] 23
                      (.stop [22, 191, 185, 227, 241] 148)
                      (.fork [111, 104] 142
                        (.stop [151, 227] 240)
                        (.stop [187, 201, 242] 268)))
                    (.fork [238, 264, 220, 102] 23
                      (.stop [22, 191, 185, 227, 268, 121, 151] 240)
                      (.fork [] 63
                        (.stop [75, 87, 231, 241, 253] 177)
                        (.fork [111, 121, 104] 142
                          (.stop [151, 227] 240)
                          (.stop [187, 201, 242] 268)))))))))))))⟩

private def group6_6 : Group := ⟨0x1011600161668011616681668688000161668166868801668688068000000,
  (.fork [4, 1, 2, 3, 5, 6, 7, 136, 138, 139, 10, 11, 15] 146
    (.fork [145, 147, 149, 151] 159
      (.fork [158, 165, 167, 179, 218, 219] 27
        (.fork [25, 33, 35, 118, 202] 61
          (.stop [62, 63, 111, 121, 270, 226, 235] 240)
          (.stop [102, 124, 125, 206, 262, 223, 247] 249))
        (.fork [198] 31
          (.fork [29, 33, 122] 62
            (.stop [61, 63, 110, 266, 222, 227] 228)
            (.stop [106, 124, 125, 206, 262, 247, 250, 220, 63, 103] 108))
          (.fork [202, 188] 38
            (.fork [37, 41, 126] 61
              (.stop [62, 107, 121, 270, 226, 235] 240)
              (.stop [103, 117, 266, 222, 235] 236))
            (.fork [206, 180, 184] 61
              (.fork [62, 63] 102
                (.stop [103, 111, 262, 270] 224)
                (.stop [107, 121, 270, 226, 235] 240))
              (.fork [] 102
                (.stop [125, 262, 223, 247] 249)
                (.stop [103, 117, 266, 222, 235] 236))))))
      (.fork [175, 218, 219, 170] 27
        (.fork [25, 33, 35, 118, 202] 61
          (.stop [62, 63, 111, 121, 270, 226, 235] 240)
          (.fork [102, 124, 206, 262, 223] 63
            (.stop [62, 227] 228)
            (.stop [111, 270, 105] 224)))
        (.fork [198] 31
          (.fork [29, 33, 122] 62
            (.stop [61, 63, 110, 117, 266, 222, 235] 236)
            (.fork [106, 124, 206, 262, 227] 63
              (.stop [61, 223] 228)
              (.stop [110, 266, 101] 220)))
          (.fork [202, 188] 38
            (.fork [37, 41, 126] 61
              (.stop [62, 107, 121, 270, 226, 235] 240)
              (.stop [103, 117, 266, 222, 235] 236))
            (.fork [206, 180, 184] 61
              (.fork [62, 63] 102
                (.stop [103, 111, 262, 270] 224)
                (.stop [107, 121, 270, 226, 235] 240))
              (.fork [] 102
                (.fork [262, 223, 264] 63
                  (.stop [62, 227] 228)
                  (.stop [111, 270, 105] 224))
                (.stop [103, 117, 266, 222, 235] 236)))))))
    (.fork [] 158
      (.fork [157, 159, 161, 163] 147
        (.fork [153, 155, 179, 218, 219] 26
          (.fork [25, 29, 31, 114, 202] 61
            (.stop [62, 63, 107, 121, 270, 230, 239] 240)
            (.stop [103, 128, 129, 210, 266, 222, 247] 248))
          (.fork [194] 31
            (.fork [29, 33, 122] 62
              (.stop [61, 63, 110, 128, 210, 266, 222, 227] 228)
              (.stop [106, 113, 262, 235, 238, 220, 63, 103] 108))
            (.fork [202, 184] 39
              (.fork [37, 45, 130] 61
                (.stop [63, 111, 121, 270, 230, 239] 240)
                (.stop [102, 113, 262, 223, 235] 237))
              (.fork [210, 180, 188] 61
                (.fork [62, 63] 102
                  (.stop [103, 111, 262, 270] 224)
                  (.stop [107, 121, 270, 230, 239] 240))
                (.fork [] 102
                  (.stop [113, 262, 223, 235] 237)
                  (.stop [103, 129, 266, 222, 247] 248))))))
        (.fork [175, 218, 219] 26
          (.fork [25, 27, 29, 114, 198] 61
            (.stop [62, 107, 132, 133, 214, 270, 226, 247] 252)
            (.stop [103, 129, 266, 222, 247] 248))
          (.fork [194] 27
            (.fork [25, 33, 118] 61
              (.stop [62, 63, 111, 132, 133, 214, 270, 226, 247] 252)
              (.fork [102, 262, 223] 63
                (.stop [62, 227] 228)
                (.stop [111, 132, 214, 270, 105] 224)))
            (.fork [198, 180] 43
              (.fork [41, 45, 134] 62
                (.stop [61, 63, 110, 129, 266, 222, 247] 248)
                (.fork [106, 262, 227] 63
                  (.stop [61, 223] 228)
                  (.stop [110, 266, 101] 220)))
              (.fork [214, 184, 188] 61
                (.fork [62, 63] 102
                  (.stop [103, 111, 262, 270] 224)
                  (.stop [107, 133, 270, 226, 247] 252))
                (.fork [] 102
                  (.fork [262, 223, 264] 63
                    (.stop [62, 227] 228)
                    (.stop [111, 270, 105] 224))
                  (.stop [103, 129, 266, 222, 247] 248)))))))
      (.fork [171, 218, 219] 26
        (.fork [25, 27, 29, 31, 50, 114, 206] 61
          (.fork [62, 63, 107, 121, 132] 147
            (.stop [153, 155, 202, 270, 230, 239] 240)
            (.fork [198] 151
              (.stop [149, 153, 178, 214, 270, 226, 230] 220)
              (.stop [202, 270, 185, 189, 226, 230] 220)))
          (.fork [103, 117, 128] 62
            (.fork [63] 147
              (.stop [145, 153, 174, 210, 266, 222, 227] 228)
              (.stop [198, 266, 181, 222, 227, 229, 155, 191] 200))
            (.fork [107, 109] 147
              (.stop [153, 155, 174, 202, 210, 266, 270] 228)
              (.fork [198, 266, 239] 151
                (.stop [153, 231] 241)
                (.stop [202, 270, 189] 228)))))
        (.fork [194] 27
          (.fork [25, 33, 35, 118] 61
            (.fork [62, 63, 111, 132] 151
              (.stop [149, 153, 178, 214, 270, 226, 230] 220)
              (.stop [202, 270, 271, 185, 226, 223, 229, 265] 189))
            (.fork [102, 113, 262, 263, 235] 63
              (.fork [62] 151
                (.stop [149, 227] 241)
                (.stop [202, 185, 227, 230, 265, 181] 220))
              (.fork [111, 105] 151
                (.stop [149, 227] 241)
                (.stop [202, 270, 185] 224))))
          (.fork [] 147
            (.fork [145, 153, 155, 174] 31
              (.fork [29, 33, 122] 62
                (.stop [61, 63, 110, 128, 210, 266, 222, 227] 228)
                (.stop [106, 113, 262, 235, 238, 220, 63, 103] 108))
              (.fork [202, 184, 185] 39
                (.fork [37, 45, 130] 61
                  (.stop [63, 111, 121, 270, 230, 239] 240)
                  (.stop [102, 113, 262, 223, 235] 237))
                (.fork [210, 180, 188] 61
                  (.fork [62, 63] 102
                    (.stop [103, 111, 262, 270] 224)
                    (.stop [107, 121, 270, 230, 239] 240))
                  (.fork [] 102
                    (.stop [113, 262, 223, 235] 237)
                    (.fork [103, 266, 222] 62
                      (.stop [63, 227] 228)
                      (.stop [107, 109, 231] 268))))))
            (.fork [198, 180, 181] 61
              (.fork [62, 63, 66, 67] 222
                (.fork [223, 239, 260] 22
                  (.stop [31, 43, 187, 201, 213] 177)
                  (.fork [107, 120] 151
                    (.stop [153, 231] 241)
                    (.stop [202, 270, 189] 228)))
                (.fork [235] 142
                  (.stop [151, 163, 187, 200, 212] 57)
                  (.fork [227, 241] 31
                    (.stop [29, 33, 122, 106, 110] 101)
                    (.stop [202, 268, 184, 188, 106, 110] 101))))
              (.fork [] 102
                (.fork [113, 262, 223, 235, 264] 23
                  (.stop [35, 47, 191, 201, 213] 177)
                  (.fork [] 63
                    (.stop [62, 231, 225, 151, 163, 187, 200, 212] 57)
                    (.fork [111, 120, 105] 151
                      (.stop [149, 227] 241)
                      (.stop [202, 270, 185] 224))))
                (.fork [103, 117, 266, 222, 239] 159
                  (.fork [165, 167] 43
                    (.stop [41, 134, 105, 227, 228] 60)
                    (.fork [214, 184] 62
                      (.stop [63, 227] 228)
                      (.stop [107, 109, 231] 268)))
                  (.fork [] 22
                    (.stop [31, 43, 187, 201, 213] 177)
                    (.fork [] 62
                      (.stop [63, 227, 229, 155, 167, 191, 200, 212] 57)
                      (.fork [107, 109, 120] 151
                        (.stop [153, 231] 241)
                        (.stop [202, 270, 189] 228))))))))))))⟩

private def group6_7 : Group := ⟨0x1011201161668011616681668688000161668166868801668688068000000,
  (.fork [1, 2, 3, 5, 6, 7, 136, 137, 138, 139, 10, 11, 15] 146
    (.fork [147, 151] 159
      (.fork [158, 167, 179, 218, 219, 258, 259] 27
        (.fork [25, 117, 118, 238] 61
          (.stop [78, 222] 244)
          (.stop [102, 124, 125, 206, 246] 260))
        (.fork [198] 31
          (.fork [29, 121, 122, 242] 62
            (.stop [82, 226] 244)
            (.stop [106, 124, 125, 206, 246] 260))
          (.fork [202, 188] 38
            (.fork [41, 125, 126, 246] 61
              (.stop [67, 223] 236)
              (.fork [] 62
                (.stop [71, 227] 240)
                (.stop [107, 121, 242] 268)))
            (.fork [206, 184] 67
              (.stop [73, 75, 118, 242, 268] 108)
              (.fork [] 71
                (.stop [69, 122, 106, 125, 246] 260)
                (.fork [242, 268] 62
                  (.stop [82, 226] 244)
                  (.stop [106, 125, 246] 260)))))))
      (.fork [175, 218, 219, 258, 259, 170] 27
        (.fork [25, 117, 118, 238] 61
          (.stop [78, 222] 244)
          (.stop [102, 124, 125, 206, 246] 260))
        (.fork [198] 31
          (.fork [29, 121, 122, 242] 62
            (.stop [82, 226] 244)
            (.stop [106, 124, 125, 206, 246] 260))
          (.fork [202, 188] 38
            (.fork [41, 125, 126, 246] 61
              (.stop [67, 223] 236)
              (.fork [] 62
                (.stop [71, 227] 240)
                (.stop [107, 121, 242] 268)))
            (.fork [206, 184] 67
              (.stop [73, 75, 118, 242, 268] 108)
              (.fork [] 71
                (.stop [69, 122, 106, 125, 246] 260)
                (.fork [242, 268] 62
                  (.stop [82, 226] 244)
                  (.stop [106, 125, 246] 260))))))))
    (.fork [] 158
      (.fork [159, 163] 147
        (.fork [155, 179, 218, 258, 259] 26
          (.fork [29, 31, 113, 114, 202, 234] 61
            (.stop [79, 223] 248)
            (.fork [] 62
              (.stop [71, 227] 240)
              (.stop [107, 121, 242] 268)))
          (.fork [194] 31
            (.fork [29, 121, 122, 242] 62
              (.stop [70, 226] 232)
              (.stop [106, 113, 234] 260))
            (.fork [202, 184] 39
              (.fork [37, 129, 130, 250] 61
                (.stop [66, 222] 232)
                (.stop [102, 113, 234] 260))
              (.fork [] 66
                (.stop [69, 71, 114, 242, 268] 104)
                (.fork [234, 260] 61
                  (.stop [79, 223] 248)
                  (.fork [] 62
                    (.stop [71, 227] 240)
                    (.stop [107, 121, 242] 268)))))))
        (.fork [175, 218, 219, 258, 259] 26
          (.fork [29, 113, 114, 234] 61
            (.stop [67, 223] 236)
            (.fork [] 62
              (.stop [83, 227] 252)
              (.stop [107, 132, 133, 214, 254] 268)))
          (.fork [194] 27
            (.fork [25, 117, 118, 238] 61
              (.stop [66, 222] 232)
              (.stop [102, 113, 234] 260))
            (.fork [] 43
              (.fork [41, 133, 134, 254] 62
                (.stop [70, 226] 232)
                (.stop [106, 113, 234] 260))
              (.fork [214, 184] 66
                (.stop [69, 114, 107, 133, 254] 268)
                (.fork [234, 260] 61
                  (.stop [67, 223] 236)
                  (.fork [] 62
                    (.stop [83, 227] 252)
                    (.stop [107, 133, 254] 268))))))))
      (.fork [171, 218, 219, 258, 259] 26
        (.fork [29, 31, 113, 114, 234] 61
          (.stop [67, 79, 223, 237, 249] 173)
          (.fork [] 62
            (.stop [71, 83, 227, 241, 253] 177)
            (.fork [107, 121, 132, 133] 147
              (.stop [155, 202, 242] 268)
              (.fork [] 151
                (.stop [178, 214, 254] 268)
                (.stop [202, 242] 268)))))
        (.fork [194] 66
          (.fork [69, 71, 114] 21
            (.stop [27, 39, 183, 197, 209] 173)
            (.fork [] 22
              (.stop [31, 43, 187, 201, 213] 177)
              (.fork [107, 120, 132, 133] 147
                (.stop [155, 202, 242] 268)
                (.fork [] 151
                  (.stop [178, 214, 254] 268)
                  (.stop [202, 242] 268)))))
          (.fork [234, 260] 21
            (.stop [27, 39, 183, 197, 209] 173)
            (.fork [] 61
              (.stop [67, 79, 223, 237, 249] 173)
              (.fork [] 147
                (.fork [155] 31
                  (.stop [29, 121, 122, 242, 105] 224)
                  (.fork [202, 184] 62
                    (.stop [71, 227] 240)
                    (.stop [107, 121, 242] 268)))
                (.fork [] 22
                  (.stop [31, 43, 187, 201, 213] 177)
                  (.fork [] 62
                    (.stop [71, 83, 227, 241, 253] 177)
                    (.fork [107, 120, 121, 132, 133] 151
                      (.stop [178, 214, 254] 268)
                      (.stop [202, 242] 268)))))))))))⟩

private theorem rep6 : ∀ Q E, ¬ System (paint (15, 23, 120)) Q E :=
  check_sound (g := group6_0) (gs := [group6_1, group6_2, group6_3, group6_4, group6_5, group6_6, group6_7]) (by decide +kernel)

-- Pins (15, 23, 225)
private def group7_0 : Group := ⟨0x1001401021200010216001460400001001600146040000060000020000000,
  (.fork [2, 3, 6, 7, 260, 261, 262, 263, 14, 15] 26
    (.fork [113, 115, 193, 195] 78
      (.fork [83, 245, 247, 171] 71
        (.fork [73, 74] 27
          (.fork [] 163
            (.fork [165, 166, 177] 31
              (.fork [122] 23
                (.stop [46, 47, 135, 277, 210, 266, 197, 231, 239] 240)
                (.stop [110, 265, 266, 191, 231] 269))
              (.stop [202, 268, 270, 230, 264, 265, 108, 46, 47, 59, 211] 216))
            (.fork [254, 268, 269, 243] 23
              (.stop [47, 135, 215] 276)
              (.stop [110, 265, 266, 189, 237] 152)))
          (.stop [118, 265, 266, 197, 153, 172, 174, 231, 269, 188, 46, 55, 211] 216))
        (.fork [99, 258] 31
          (.fork [] 151
            (.fork [153, 154, 178, 202, 254, 268] 43
              (.stop [45, 190, 264, 266, 109, 236] 72)
              (.stop [135, 215] 276))
            (.fork [242, 268, 269] 43
              (.fork [45, 46] 63
                (.fork [74, 86] 27
                  (.fork [] 103
                    (.stop [265, 266, 189, 237] 152)
                    (.fork [131, 277] 143
                      (.stop [154, 166, 210, 238] 265)
                      (.stop [190, 197, 238] 265)))
                  (.stop [118, 265, 189, 197] 152))
                (.stop [110, 265, 266, 189, 154, 166, 236, 248] 93))
              (.fork [135, 277, 213, 165, 166] 23
                (.stop [46, 210, 264, 266, 248, 93, 116, 197] 236)
                (.stop [190, 264, 266, 109, 248] 84))))
          (.stop [122, 269, 270, 201, 253] 177)))
      (.fork [91] 158
        (.fork [163, 207, 247] 151
          (.fork [153, 154] 27
            (.fork [] 43
              (.fork [45] 183
                (.fork [264, 266] 63
                  (.stop [74, 87, 239, 242] 252)
                  (.stop [111, 231] 268))
                (.stop [191, 200, 268, 270, 121, 252] 97))
              (.stop [214, 268, 270, 200, 252, 97] 120))
            (.stop [198, 264, 266, 117, 73, 231, 268, 269, 108, 212] 44))
          (.fork [179, 258] 31
            (.fork [] 43
              (.fork [45, 46] 159
                (.fork [165, 172, 173] 27
                  (.fork [] 183
                    (.stop [264, 266, 236, 73, 111, 231] 268)
                    (.stop [191, 270, 240, 252] 97))
                  (.stop [55, 139, 198, 264, 117, 129] 93))
                (.stop [210, 264, 266, 248, 93, 116, 197] 236))
              (.stop [214, 270, 240, 252] 97))
            (.stop [202, 268, 270, 121, 252] 97)))
        (.fork [171, 258, 259] 31
          (.fork [] 27
            (.fork [] 67
              (.fork [73, 75, 94, 118] 23
                (.fork [46, 47, 131, 277] 159
                  (.stop [167, 214, 270, 201] 240)
                  (.stop [210, 250] 265))
                (.stop [111, 269, 270, 241, 153, 190, 230] 265))
              (.fork [] 147
                (.fork [153, 155, 174, 198] 23
                  (.fork [46, 47, 211, 276] 79
                    (.stop [87, 134, 270, 121] 240)
                    (.stop [130, 250] 264))
                  (.stop [191, 268, 270, 240, 73, 110, 230] 264))
                (.fork [238, 264, 265] 23
                  (.fork [46, 47] 79
                    (.fork [87] 107
                      (.stop [121, 270, 241, 253] 177)
                      (.stop [135, 277, 209, 167, 214, 254] 269))
                    (.stop [131, 277, 209, 167, 214, 270, 201, 240, 252] 97))
                  (.fork [] 63
                    (.fork [75, 86, 87] 39
                      (.fork [47] 107
                        (.stop [269, 270, 189, 241] 152)
                        (.fork [135, 277] 143
                          (.stop [155, 167, 214, 242] 269)
                          (.stop [191, 201, 242] 269)))
                      (.stop [131, 277, 209, 165, 191, 201, 242] 269))
                    (.stop [111, 121, 269, 270, 189, 241] 152)))))
            (.fork [] 67
              (.fork [73, 75, 92, 94] 39
                (.fork [45] 103
                  (.stop [265, 266, 197, 249] 173)
                  (.stop [111, 269, 270, 241, 153, 190, 230] 265))
                (.stop [55, 139, 219, 130, 265, 197, 209] 173))
              (.stop [118, 265, 266, 197, 153, 172, 174, 248, 85, 87, 231, 268, 269, 188, 46, 47, 55, 135] 136)))
          (.fork [] 43
            (.fork [45] 71
              (.fork [73, 74, 98] 103
                (.stop [265, 266, 237, 153, 191, 231] 269)
                (.stop [111, 269, 270, 201, 253] 177))
              (.stop [122, 269, 270, 201, 153, 178, 190, 252, 266, 85] 228))
            (.fork [59, 139, 219] 71
              (.stop [98, 134, 269, 201, 213] 177)
              (.stop [122, 269, 201, 213] 177))))))
    (.fork [] 38
      (.fork [43, 205, 207] 31
        (.fork [] 146
          (.fork [195, 232, 235] 78
            (.fork [83, 247] 71
              (.fork [73, 74, 122, 123] 23
                (.fork [46] 27
                  (.fork [] 159
                    (.stop [167, 214, 254] 269)
                    (.stop [210, 266, 197] 236))
                  (.stop [118, 265, 197, 209, 155, 167, 175] 176))
                (.stop [110, 265, 266, 237, 153, 191, 231] 269))
              (.fork [99] 107
                (.stop [269, 270, 213, 241, 153, 154, 166, 179, 216, 139, 172, 93, 94, 238, 264, 265, 128, 188] 44)
                (.fork [135, 136, 138, 217] 163
                  (.fork [165, 166, 177, 242, 269] 23
                    (.stop [46, 210, 264, 266, 248, 93, 116, 197] 236)
                    (.stop [190, 264, 266, 109, 248] 84))
                  (.stop [214, 254] 269))))
            (.fork [91] 163
              (.fork [165, 166] 39
                (.fork [45] 183
                  (.fork [264, 266] 63
                    (.stop [74, 75, 86, 87, 237, 251, 276, 134, 155, 242] 268)
                    (.stop [111, 231] 268))
                  (.stop [191, 201, 268, 270, 240, 73, 110, 230] 264))
                (.fork [210, 264, 266] 79
                  (.stop [85, 87, 92, 93, 231, 237, 268, 135, 136, 196] 52)
                  (.stop [131, 136, 217, 251] 256)))
              (.stop [214, 270, 201, 240, 98, 179, 255] 256)))
          (.fork [171] 163
            (.fork [165, 166, 177] 39
              (.fork [45] 183
                (.fork [264, 266] 63
                  (.stop [75, 86, 87, 99, 251] 256)
                  (.stop [111, 231] 268))
                (.fork [191, 268, 270] 63
                  (.stop [75, 87, 99, 243] 256)
                  (.stop [110, 230] 264)))
              (.fork [210, 264, 266] 79
                (.fork [85, 87, 231, 268, 135] 71
                  (.stop [74, 123, 243, 116, 197] 236)
                  (.stop [99, 138, 258, 93, 116, 197] 236))
                (.stop [131, 251] 276)))
            (.fork [214, 268, 270, 201] 83
              (.fork [82, 85, 86] 66
                (.stop [235, 240, 74, 99, 92, 173, 174, 238, 264, 265, 108, 208] 44)
                (.stop [91, 97, 243] 256))
              (.stop [135, 255] 276))))
        (.fork [59] 146
          (.fork [195, 232, 235] 78
            (.fork [83, 247] 71
              (.fork [73, 74] 107
                (.stop [269, 270, 201, 213, 153, 166, 230, 265, 188, 208] 44)
                (.fork [135, 137, 138, 257] 11
                  (.stop [173, 174, 238, 264, 265, 108, 208] 44)
                  (.fork [] 23
                    (.fork [46] 27
                      (.fork [] 151
                        (.stop [178, 242] 252)
                        (.stop [202, 270, 253, 165, 166, 210, 230] 265))
                      (.stop [118, 265, 197, 209] 173))
                    (.stop [110, 265, 266, 237, 153, 191, 231] 269))))
              (.stop [99, 138, 139, 122, 269, 201, 213, 153, 154, 166, 179, 172, 93, 94, 238, 264, 265, 128, 188] 44))
            (.fork [91, 138, 139] 71
              (.stop [73, 98, 134, 269, 270, 201, 213, 153, 166, 230, 265, 188, 208] 44)
              (.stop [122, 269, 201, 213, 153, 154, 166, 179, 172, 93, 94, 238, 264, 265, 128, 188] 44)))
          (.fork [171, 218] 151
            (.fork [153, 178, 214, 268, 270] 71
              (.fork [73, 74, 230, 264, 265, 108, 46, 209, 172] 79
                (.stop [87, 135, 255] 276)
                (.stop [95, 131] 136))
              (.stop [123, 137, 98, 113, 82] 88))
            (.fork [202, 268, 270] 71
              (.fork [73, 74] 23
                (.fork [46] 83
                  (.stop [82, 86, 99, 89, 92, 173, 174, 210, 235, 238] 265)
                  (.stop [135, 278, 253, 165, 166, 210, 230] 265))
                (.stop [110, 266, 229, 154, 166, 167, 239, 259, 248, 252] 84))
              (.stop [123, 137, 98, 113, 82] 88)))))
      (.fork [51] 66
        (.fork [115, 233, 235] 158
          (.fork [163, 207, 247] 151
            (.fork [153, 154] 43
              (.fork [45] 183
                (.stop [264, 266, 236, 73, 111, 231] 268)
                (.stop [191, 200, 268, 270, 121, 73, 110, 230] 264))
              (.stop [214, 268, 270, 200, 252, 85, 86, 121, 230, 264, 265, 74, 99, 108, 257, 46, 92, 174] 208))
            (.fork [179, 218] 31
              (.fork [] 43
                (.fork [45, 46] 159
                  (.fork [165, 172, 173] 183
                    (.stop [264, 266, 236, 73, 111, 231] 268)
                    (.stop [191, 270, 240, 252, 74, 86, 95] 97))
                  (.stop [210, 264, 266, 248, 85, 111, 121, 242] 268))
                (.stop [214, 268, 270, 240, 252, 73, 74, 86, 99, 92, 173, 174, 238, 264, 265, 108, 208] 44))
              (.stop [202, 268, 270, 121, 252, 73, 74, 86, 99, 92, 173, 174, 238, 264, 265, 108, 208] 44)))
          (.fork [171, 218, 219] 71
            (.fork [73, 74] 27
              (.fork [] 147
                (.stop [153, 174, 198, 208, 45, 191, 268, 270, 110, 230] 264)
                (.fork [238, 264, 265] 23
                  (.fork [46, 47, 209, 167, 172, 214, 268, 270] 79
                    (.stop [87, 135, 255] 276)
                    (.stop [95, 131] 136))
                  (.stop [111, 120, 269, 189, 201] 152)))
              (.stop [118, 265, 266, 197, 153, 174, 208, 231, 269, 45] 188))
            (.fork [] 83
              (.fork [85, 86] 31
                (.fork [] 151
                  (.stop [153, 178, 202, 212, 45, 190, 264, 266, 111, 231] 268)
                  (.fork [242, 268, 269] 23
                    (.stop [46, 47, 213, 166, 210, 264, 266, 131, 251] 276)
                    (.stop [110, 265, 189, 166, 167, 208, 212] 44)))
                (.stop [122, 269, 270, 201, 153, 178, 212, 230, 265, 45] 188))
              (.fork [99, 139, 259] 31
                (.fork [] 43
                  (.fork [45, 46] 79
                    (.fork [85, 93] 103
                      (.stop [265, 266, 209, 237] 173)
                      (.stop [111, 270, 241, 253] 177))
                    (.stop [130, 265, 209, 165, 191, 201, 242] 269))
                  (.stop [134, 269, 270, 213, 241] 177))
                (.stop [122, 269, 270, 201, 253] 177)))))
        (.fork [] 78
          (.fork [83, 245, 247] 71
            (.fork [73, 74] 146
              (.fork [195, 235] 147
                (.fork [153, 155] 163
                  (.fork [166] 31
                    (.fork [122, 123] 23
                      (.stop [46, 47, 135, 277, 210, 264, 116] 196)
                      (.stop [110, 265, 266, 191, 231] 269))
                    (.stop [202, 268, 270, 230, 264, 265, 108, 46, 47, 135, 137, 211, 217] 256))
                  (.stop [179, 219, 254, 268, 269, 212, 45, 110, 190] 264))
                (.fork [238, 264, 265] 23
                  (.fork [46, 47] 79
                    (.fork [] 107
                      (.stop [120, 269, 270, 201, 253, 166, 179, 256, 92] 172)
                      (.stop [135, 277, 209, 167, 214, 254] 269))
                    (.stop [131, 137, 257, 277, 92, 174] 208))
                  (.stop [111, 120, 269, 189, 201] 152)))
              (.fork [171, 218, 219] 163
                (.fork [165, 166, 177] 31
                  (.fork [122, 123] 23
                    (.stop [46, 210, 264, 266, 116, 197, 231, 239] 240)
                    (.stop [110, 265, 266, 191, 231] 269))
                  (.stop [202, 268, 270, 230, 264, 265, 108, 208] 44))
                (.stop [254, 268, 269, 212, 243, 45, 110, 265, 266, 189, 237] 152)))
            (.fork [99, 138, 139] 31
              (.fork [] 43
                (.fork [45, 46] 79
                  (.fork [85, 93] 103
                    (.fork [265, 266] 146
                      (.stop [235, 237, 153, 191, 231] 269)
                      (.stop [171, 219, 258, 209, 237] 173))
                    (.stop [111, 269, 270, 253, 165, 190, 230] 265))
                  (.stop [130, 265, 266, 249, 165, 167, 191, 254] 269))
                (.fork [134, 269, 270, 253, 165, 166] 146
                  (.stop [235, 241, 154, 179, 172, 93, 94, 238, 264, 265, 128, 188] 44)
                  (.stop [171, 177, 243] 256)))
              (.fork [122, 269, 270, 253, 165, 166] 146
                (.stop [195, 201, 235, 154, 179, 172, 93, 94, 238, 264, 265, 128, 188] 44)
                (.stop [171, 177, 203] 216))))
          (.fork [91, 138, 139] 27
            (.fork [] 31
              (.fork [] 39
                (.fork [45, 47] 83
                  (.fork [85] 103
                    (.fork [117, 265, 266] 143
                      (.stop [154, 155, 167, 179, 239] 256)
                      (.stop [191, 231] 269))
                    (.fork [111, 269, 270] 143
                      (.stop [155, 167, 179, 215] 216)
                      (.stop [190, 230] 265)))
                  (.fork [134, 269, 270] 143
                    (.stop [155, 167, 179, 215] 216)
                    (.stop [190, 197, 266, 228, 74, 86, 239, 259, 249, 253] 164)))
                (.fork [] 79
                  (.fork [85, 87, 92] 43
                    (.fork [45] 103
                      (.fork [265, 266] 143
                        (.stop [154, 166, 175, 211] 216)
                        (.stop [191, 231] 269))
                      (.fork [111, 121, 269, 270] 143
                        (.stop [154, 155, 166, 175, 243] 256)
                        (.stop [190, 230] 265)))
                    (.fork [134, 269, 270, 121] 163
                      (.stop [162, 165, 166, 230, 265, 211, 217, 169, 173, 235, 241] 152)
                      (.stop [215, 255] 277)))
                  (.fork [130, 265, 266, 117] 159
                    (.fork [165, 167] 151
                      (.stop [154, 239, 242, 259, 228, 252] 84)
                      (.stop [179, 258, 173] 236))
                    (.stop [211, 251] 277))))
              (.fork [] 71
                (.fork [73, 98] 43
                  (.fork [45, 46] 103
                    (.fork [265, 266] 143
                      (.stop [155, 166, 167, 179, 211] 216)
                      (.stop [191, 231] 269))
                    (.fork [111, 129, 269, 270, 92] 143
                      (.stop [154, 155, 166, 175, 203] 216)
                      (.stop [190, 230] 265)))
                  (.fork [134, 269, 270] 151
                    (.fork [153, 154, 230, 264, 265, 188, 46, 129, 92] 159
                      (.stop [167, 215, 255] 277)
                      (.stop [175, 211] 216))
                    (.stop [203, 217, 178, 193, 162] 168)))
                (.fork [122, 269, 270] 151
                  (.fork [153, 154] 23
                    (.fork [46, 47] 79
                      (.fork [85, 87, 92, 230, 265] 159
                        (.stop [167, 215, 255] 277)
                        (.stop [175, 211] 216))
                      (.stop [130, 266, 117, 228, 239, 259, 87, 249, 253] 164))
                    (.stop [190, 266, 228, 74, 86, 87, 239, 259, 249, 253] 164))
                  (.stop [203, 217, 178, 193, 162] 168))))
            (.fork [] 67
              (.fork [73, 75, 92, 94] 31
                (.fork [] 39
                  (.fork [45, 47] 103
                    (.fork [265, 266] 83
                      (.fork [] 143
                        (.stop [154, 166, 175, 199] 216)
                        (.stop [191, 231] 269))
                      (.stop [134, 269, 189, 154, 166, 175, 199] 216))
                    (.fork [111, 269, 270] 143
                      (.stop [154, 166, 167, 175, 215] 216)
                      (.stop [190, 230] 265)))
                  (.fork [130, 265, 266] 147
                    (.fork [153, 155, 231, 269, 188, 47] 163
                      (.stop [166, 211, 251] 277)
                      (.stop [179, 215] 216))
                    (.stop [199, 201, 217, 174, 178] 164)))
                (.fork [122, 269, 270] 39
                  (.fork [45] 143
                    (.stop [154, 155, 166, 175, 203] 216)
                    (.stop [190, 230] 265))
                  (.stop [130, 265, 266, 229, 154, 166, 175, 199] 216)))
              (.fork [118, 265, 266] 147
                (.fork [153, 155] 163
                  (.fork [162, 166] 146
                    (.fork [235] 23
                      (.stop [46, 47, 211, 278, 248, 85, 87, 134, 231] 268)
                      (.stop [191, 270, 228, 240] 72))
                    (.stop [171, 219, 259, 208, 248, 45, 47, 85, 87, 134, 191, 231] 268))
                  (.stop [179, 219, 259, 174, 208, 248, 45, 47, 85, 87, 134, 191, 231] 268))
                (.stop [199, 217, 219, 193, 170, 163, 177, 202, 212, 45, 153] 188))))))))⟩

private def group7_1 : Group := ⟨0x11401140668011402680248688001160268020868801608688048000000,
  (.fork [1, 2, 3, 5, 7, 260, 261, 262, 263, 10, 11, 19] 26
    (.fork [27, 31, 115, 195] 39
      (.fork [] 43
        (.fork [] 78
          (.fork [] 67
            (.stop [73, 75, 122, 269, 270, 201, 153, 154, 198, 230] 265)
            (.stop [118, 265, 266, 197, 153, 155, 202, 268, 270, 121, 228] 72))
          (.fork [] 67
            (.stop [73, 75, 122, 269, 270, 201, 153, 154, 198, 230] 265)
            (.stop [118, 265, 266, 197, 153, 155, 202, 268, 270, 121, 228] 72)))
        (.fork [] 78
          (.fork [] 67
            (.stop [73, 75, 122, 269, 270, 201, 153, 154, 198, 230] 265)
            (.stop [118, 265, 266, 197, 153, 155, 202, 268, 270, 121, 228] 72))
          (.fork [] 67
            (.stop [73, 75, 122, 269, 270, 201, 153, 154, 198, 230] 265)
            (.stop [118, 265, 266, 197, 153, 155, 202, 268, 270, 121, 228] 72))))
      (.fork [] 78
        (.stop [79, 127, 130, 265, 266, 197, 153, 155, 202, 268, 270, 121, 228] 72)
        (.fork [] 67
          (.stop [73, 75, 122, 269, 270, 201, 153, 154, 198, 230] 265)
          (.stop [118, 265, 266, 197, 153, 155, 202, 268, 270, 121, 228] 72))))
    (.fork [] 38
      (.fork [39, 125, 127] 27
        (.fork [33, 35] 43
          (.fork [] 66
            (.stop [67, 71, 115, 122, 235, 269, 270, 241, 153, 154, 190, 238] 265)
            (.fork [91] 79
              (.fork [] 63
                (.fork [74, 75] 107
                  (.fork [269, 270] 143
                    (.stop [154, 166, 175, 230, 239] 256)
                    (.fork [190, 266] 151
                      (.stop [150, 154, 239, 257, 170, 174] 156)
                      (.stop [203, 243] 273)))
                  (.fork [123, 273, 274] 151
                    (.stop [153, 154, 238, 249, 265, 191, 211] 212)
                    (.stop [202, 242] 269)))
                (.fork [] 103
                  (.fork [265, 266] 143
                    (.stop [154, 155, 166, 175, 211, 214, 218] 200)
                    (.stop [191, 231] 269))
                  (.fork [111, 133, 269, 270] 143
                    (.stop [154, 166, 167, 175, 255] 256)
                    (.stop [190, 230] 265))))
              (.fork [130, 265, 266] 143
                (.stop [154, 166, 175, 251] 256)
                (.stop [191, 268, 270, 228, 74, 75, 123, 274, 237, 241] 152))))
          (.fork [59] 66
            (.stop [67, 71, 115, 122, 235, 269, 270, 241, 153, 154, 190, 238] 265)
            (.fork [91, 138] 71
              (.fork [73] 103
                (.fork [265, 266] 83
                  (.fork [] 143
                    (.stop [154, 166, 175, 211] 216)
                    (.stop [191, 231] 269))
                  (.stop [134, 269, 189, 154, 155, 166, 175, 203] 216))
                (.fork [111, 269, 270] 143
                  (.stop [154, 155, 166, 175, 203] 216)
                  (.stop [190, 230] 265)))
              (.fork [122, 269, 270] 79
                (.fork [] 143
                  (.stop [154, 155, 166, 175, 203] 216)
                  (.fork [190, 266, 228, 74] 151
                    (.stop [150, 154, 239, 257, 170, 174] 156)
                    (.stop [203, 243] 273)))
                (.stop [130, 265, 189, 154, 155, 166, 175, 203] 216)))))
        (.fork [55] 66
          (.stop [67, 71, 115, 118, 235, 265, 266, 237, 153, 155, 242, 268, 269, 120, 188] 32)
          (.fork [91, 138] 67
            (.fork [73, 75] 31
              (.fork [33, 58] 103
                (.fork [265, 266] 83
                  (.fork [] 143
                    (.stop [154, 166, 175, 199] 216)
                    (.stop [191, 231] 269))
                  (.stop [134, 269, 189, 154, 166, 175, 199] 216))
                (.fork [111, 269, 270] 143
                  (.stop [154, 166, 167, 175, 215] 216)
                  (.stop [190, 230] 265)))
              (.fork [122, 269, 270] 79
                (.fork [] 151
                  (.stop [153, 154, 230, 249, 265, 175, 199] 216)
                  (.stop [203, 243] 273))
                (.stop [130, 265, 108, 189, 154, 166, 175, 199] 216)))
            (.fork [118, 265, 266] 147
              (.fork [146, 153, 155] 158
                (.stop [159, 211, 217, 218, 178, 214, 188, 200] 32)
                (.fork [171, 218, 258] 23
                  (.stop [35, 109, 202, 231] 269)
                  (.stop [191, 270, 228, 240] 72)))
              (.stop [199, 239] 273)))))
      (.fork [51] 66
        (.fork [67, 71, 115, 235] 79
          (.fork [] 83
            (.fork [] 27
              (.stop [33, 35, 122, 269, 270, 241, 153, 154, 190, 238] 265)
              (.stop [118, 265, 266, 237, 153, 155, 242, 268, 269, 120, 188] 32))
            (.fork [] 27
              (.stop [33, 35, 122, 269, 270, 241, 153, 154, 190, 238] 265)
              (.stop [118, 265, 266, 237, 153, 155, 242, 268, 269, 120, 188] 32)))
          (.fork [95, 139] 27
            (.stop [33, 35, 54, 122, 130, 265, 266, 269, 189, 237] 152)
            (.stop [118, 265, 266, 237, 153, 155, 242, 268, 269, 120, 188] 32)))
        (.fork [] 78
          (.fork [79, 127] 67
            (.fork [73, 75] 83
              (.fork [] 39
                (.fork [53] 23
                  (.fork [35] 107
                    (.fork [269, 270] 151
                      (.stop [150, 153, 154, 230, 265, 199, 217, 170, 174] 156)
                      (.stop [203, 243] 273))
                    (.fork [123, 273, 274] 147
                      (.stop [155, 202, 242] 269)
                      (.stop [198, 209, 266, 189, 231, 251] 252)))
                  (.fork [] 103
                    (.fork [265, 266] 143
                      (.stop [154, 166, 175, 199] 216)
                      (.stop [191, 231] 269))
                    (.fork [111, 132, 269, 270] 143
                      (.stop [154, 166, 167, 175, 215] 216)
                      (.stop [190, 230] 265))))
                (.fork [130, 265, 266] 159
                  (.stop [165, 231, 268, 269, 188, 34, 35, 123, 273, 197, 201] 152)
                  (.stop [211, 217, 251, 254, 173, 229] 152)))
              (.fork [99, 138] 31
                (.fork [33, 34, 58, 134, 269, 270] 39
                  (.fork [] 143
                    (.stop [154, 166, 167, 175, 215] 216)
                    (.stop [190, 230] 265))
                  (.stop [130, 265, 189, 154, 166, 175, 199] 216))
                (.fork [122, 269, 270] 39
                  (.fork [53] 151
                    (.stop [150, 153, 154, 230, 265, 199, 217, 170, 174] 156)
                    (.stop [203, 243] 273))
                  (.stop [130, 265, 108, 189, 154, 155, 166, 175, 203] 216))))
            (.fork [95, 138] 27
              (.fork [33, 35, 54, 130, 265, 266] 71
                (.fork [73] 143
                  (.stop [154, 166, 175, 211] 216)
                  (.stop [191, 231] 269))
                (.stop [122, 269, 189, 154, 155, 166, 175, 203] 216))
              (.fork [118, 265, 266] 147
                (.fork [146, 153, 155] 158
                  (.stop [159, 251, 257, 258, 178, 254, 228, 240] 72)
                  (.fork [171, 218, 258] 23
                    (.stop [35, 109, 202, 231] 269)
                    (.stop [191, 270, 228, 240] 72)))
                (.stop [199, 239] 273))))
          (.fork [91, 138, 139] 27
            (.fork [33, 35, 54] 71
              (.fork [73] 103
                (.fork [265, 266] 143
                  (.stop [154, 166, 175, 211] 216)
                  (.stop [191, 231] 269))
                (.fork [111, 269, 270] 143
                  (.stop [154, 155, 166, 175, 203] 216)
                  (.stop [190, 230] 265)))
              (.fork [122, 269, 270] 79
                (.fork [] 143
                  (.stop [154, 155, 166, 175, 203] 216)
                  (.fork [190, 266, 228, 74] 151
                    (.stop [150, 154, 239, 257, 170, 174] 156)
                    (.stop [203, 243] 273)))
                (.stop [130, 265, 189, 154, 155, 166, 175, 203] 216)))
            (.fork [] 67
              (.fork [73, 75] 31
                (.fork [33, 58] 103
                  (.fork [265, 266] 83
                    (.fork [] 143
                      (.stop [154, 166, 175, 199] 216)
                      (.stop [191, 231] 269))
                    (.stop [134, 269, 189, 154, 166, 175, 199] 216))
                  (.fork [111, 269, 270] 39
                    (.fork [] 143
                      (.stop [154, 166, 167, 175, 215] 216)
                      (.stop [190, 230] 265))
                    (.fork [] 143
                      (.stop [154, 166, 167, 175, 215] 216)
                      (.stop [190, 230] 265))))
                (.fork [122, 269, 270] 151
                  (.stop [150, 153, 154, 230, 265, 199, 217, 170, 174] 156)
                  (.stop [203, 243] 273)))
              (.fork [118, 265, 266] 147
                (.fork [146, 153, 155] 158
                  (.fork [159] 163
                    (.fork [] 23
                      (.stop [109, 111, 231, 252, 255, 132, 215, 248, 128] 208)
                      (.stop [191, 212, 215, 268, 133, 208, 255, 129] 248))
                    (.stop [179, 219, 259, 208, 248] 128))
                  (.fork [171, 218, 258] 23
                    (.stop [35, 109, 202, 231] 269)
                    (.stop [191, 270, 228, 240] 72)))
                (.stop [199, 239] 273))))))))⟩

private def group7_2 : Group := ⟨0x1011401161468011614681668288001161468166828801668688068000000,
  (.fork [1, 2, 3, 5, 6, 7, 260, 261, 262, 263, 10, 11, 15] 26
    (.fork [27, 31] 39
      (.fork [45, 47, 59] 66
        (.fork [67, 71] 79
          (.stop [87, 99, 130, 138] 116)
          (.stop [95, 138, 118, 122, 265, 266, 269, 189, 166, 167, 215, 251] 277))
        (.fork [] 78
          (.stop [79, 83, 127, 134, 247, 269, 270, 253, 165, 166, 190, 250] 265)
          (.fork [91, 138, 139] 67
            (.fork [94] 71
              (.fork [98, 134, 269, 270] 143
                (.stop [167, 215, 255] 277)
                (.stop [190, 209, 211, 213, 266, 162, 251, 257, 169, 173] 144))
              (.fork [122, 269] 143
                (.stop [166, 167, 215, 217, 278, 173, 238] 248)
                (.stop [190, 209, 211, 213, 266, 162, 251, 257, 169, 173] 144)))
            (.fork [118, 129, 265, 266] 71
              (.stop [98, 134, 269, 189, 166, 167, 215, 251] 277)
              (.stop [122, 269, 189, 166, 167, 215, 251] 277)))))
      (.fork [55] 66
        (.fork [67, 71] 79
          (.stop [87, 99, 138, 118, 122, 265, 269, 270, 108, 189, 166, 167, 211, 255] 277)
          (.stop [95, 138, 118, 122, 265, 266, 269, 108, 189, 166, 211, 251] 277))
        (.fork [] 78
          (.stop [79, 83, 127, 130, 247, 265, 266, 249, 165, 167, 254, 268, 269, 132, 188] 44)
          (.fork [91, 138, 139] 67
            (.fork [94, 130, 265, 266] 71
              (.fork [98] 43
                (.fork [45] 143
                  (.stop [166, 211, 251] 277)
                  (.stop [191, 213, 215, 270, 209, 255, 257, 158, 169, 177] 148))
                (.stop [134, 269, 108, 189, 166, 211, 251] 277))
              (.stop [122, 269, 108, 189, 166, 211, 251] 277))
            (.fork [118, 265, 266] 71
              (.fork [98] 43
                (.fork [45] 143
                  (.stop [166, 167, 211, 217, 278, 177, 242] 252)
                  (.stop [191, 213, 215, 270, 209, 255, 257, 258, 158, 169, 237] 144))
                (.stop [134, 269, 270, 108, 189, 166, 167, 211, 255] 277))
              (.stop [122, 269, 270, 108, 189, 166, 167, 211, 278, 248, 252] 84))))))
    (.fork [] 38
      (.fork [39, 43, 125, 127, 205, 207] 27
        (.fork [33, 35, 59] 66
          (.fork [67, 71] 79
            (.stop [85, 87, 134, 269, 270, 213, 165, 190, 230] 265)
            (.stop [95, 130, 138, 265, 122, 209, 269, 165] 188))
          (.fork [91, 138] 71
            (.stop [98, 134, 269, 213, 165, 190, 199, 201, 150, 171] 177)
            (.stop [122, 269, 213, 165, 190, 199, 201, 150, 171] 177)))
        (.fork [55] 66
          (.fork [67, 71] 79
            (.stop [87, 99, 134, 138, 269, 118, 213, 265, 108, 165] 188)
            (.stop [130, 265, 266, 209, 165, 167, 214, 268, 270, 133, 228] 84))
          (.fork [91, 138] 67
            (.stop [94, 130, 265, 266, 209, 165, 167, 214, 268, 270, 133, 228] 84)
            (.stop [118, 265, 266, 209, 165, 167, 214, 268, 270, 133, 228] 84))))
      (.fork [51] 66
        (.fork [67, 71] 79
          (.fork [85, 87, 99, 138, 139] 27
            (.fork [33, 35, 54, 122, 269, 270] 143
              (.stop [166, 167, 255, 257, 277, 173, 198] 208)
              (.stop [190, 230] 265))
            (.fork [118, 128, 265] 31
              (.stop [33, 58, 134, 269, 270, 189, 166, 167, 211, 255] 277)
              (.stop [122, 269, 270, 108, 189, 166, 167, 211, 255] 277)))
          (.fork [95, 138, 139] 27
            (.stop [33, 35, 54, 122, 130, 265, 266, 269, 189, 166, 211, 251] 277)
            (.fork [118, 265, 266] 31
              (.fork [33, 58] 83
                (.fork [85] 143
                  (.stop [166, 167, 251, 257, 277, 177, 202] 212)
                  (.stop [191, 231] 269))
                (.stop [134, 269, 189, 166, 167, 215, 251] 277))
              (.stop [122, 269, 108, 189, 166, 167, 251, 277, 208, 212] 44))))
        (.fork [] 78
          (.fork [79, 83, 127, 247] 67
            (.fork [] 71
              (.fork [] 39
                (.stop [45, 47, 134, 269, 270, 253, 165, 166, 190, 250] 265)
                (.stop [130, 265, 266, 249, 165, 167, 254, 268, 269, 132, 188] 44))
              (.fork [99, 138] 31
                (.stop [33, 58, 134, 269, 270, 253, 165, 166, 190, 250] 265)
                (.stop [122, 269, 270, 253, 165, 166, 250, 264, 265, 128, 188] 44)))
            (.fork [95, 138] 27
              (.stop [33, 54, 130, 265, 266, 249, 165, 167, 191, 254] 269)
              (.stop [118, 265, 266, 249, 165, 167, 254, 268, 269, 132, 188] 44)))
          (.fork [91, 138, 139] 27
            (.fork [33, 35, 54] 71
              (.fork [98] 79
                (.fork [85] 103
                  (.fork [265, 266] 43
                    (.fork [] 143
                      (.stop [166, 167, 211, 217, 278, 177, 242] 252)
                      (.stop [191, 231] 269))
                    (.stop [134, 269, 270, 189, 166, 167, 211, 255] 277))
                  (.fork [111, 269, 270] 143
                    (.stop [166, 167, 255, 257, 277, 173, 198] 208)
                    (.stop [190, 230] 265)))
                (.fork [130, 265, 266, 117] 43
                  (.fork [] 143
                    (.stop [166, 211, 251] 277)
                    (.stop [191, 213, 215, 270, 209, 255, 257, 258, 158, 169, 237] 144))
                  (.stop [134, 269, 189, 166, 211, 251] 277)))
              (.fork [122, 269, 270] 79
                (.fork [85, 87] 143
                  (.stop [166, 167, 255, 257, 277, 173, 198] 208)
                  (.stop [190, 230] 265))
                (.stop [130, 265, 266, 189, 166, 211, 251] 277)))
            (.fork [] 67
              (.fork [94] 39
                (.fork [45, 47] 83
                  (.fork [85, 97] 103
                    (.fork [265, 266] 31
                      (.fork [] 143
                        (.stop [166, 167, 251, 257, 277, 177, 202] 212)
                        (.stop [191, 231] 269))
                      (.stop [122, 269, 189, 166, 167, 215, 251] 277))
                    (.fork [111, 269, 270] 143
                      (.stop [166, 167, 215, 217, 278, 173, 238] 248)
                      (.stop [190, 230] 265)))
                  (.fork [134, 269, 270] 143
                    (.stop [167, 215, 255] 277)
                    (.stop [190, 209, 211, 213, 266, 162, 251, 257, 169, 173] 144)))
                (.fork [130, 265] 147
                  (.fork [146] 158
                    (.stop [159, 207] 208)
                    (.stop [171, 174, 211] 216))
                  (.stop [199, 217, 174, 158, 167, 169, 177] 148)))
              (.fork [118, 265, 266] 147
                (.fork [146] 158
                  (.stop [159, 207, 208, 247, 248] 128)
                  (.stop [171, 174, 219, 259, 208, 248] 128))
                (.stop [199, 239] 273))))))))⟩

private def group7_3 : Group := ⟨0x1011401161668011616681628688000161668166868801668688068000000,
  (.fork [1, 2, 3, 5, 6, 7, 260, 261, 262, 263, 10, 11, 15] 26
    (.fork [27, 31, 115, 193, 195] 39
      (.fork [45, 47] 78
        (.stop [83, 127, 134, 245, 247, 269, 270, 171, 201, 253] 177)
        (.fork [] 67
          (.stop [73, 75, 122, 269, 270, 201, 153, 190, 230] 265)
          (.stop [118, 265, 266, 197, 153, 191, 268, 270, 121, 228] 72)))
      (.fork [] 78
        (.stop [79, 127, 130, 245, 247, 265, 266, 171, 197, 249] 173)
        (.fork [] 67
          (.stop [73, 75, 122, 269, 270, 201, 153, 154, 198, 230] 265)
          (.stop [118, 265, 266, 197, 153, 155, 202, 268, 270, 121, 228] 72))))
    (.fork [] 38
      (.fork [39, 43, 125, 127, 205, 207] 27
        (.fork [33, 35, 59] 66
          (.stop [71, 115, 122, 233, 235, 269, 270, 171, 213, 241] 177)
          (.fork [91] 79
            (.fork [87, 134, 269, 213] 146
              (.stop [151, 195] 200)
              (.stop [171, 177, 203] 216))
            (.fork [130, 265, 266, 117, 119] 71
              (.stop [98, 134, 269, 189, 154, 155, 203, 239] 273)
              (.stop [122, 269, 189, 154, 155, 203, 239] 273))))
        (.fork [55] 66
          (.stop [67, 115, 118, 233, 235, 265, 266, 171, 209, 237] 173)
          (.fork [91] 79
            (.fork [87, 93, 134, 269, 213] 103
              (.stop [108, 265, 266, 189, 154, 199, 239] 273)
              (.stop [119, 120, 273, 201, 150, 171] 177))
            (.fork [130, 265, 209] 83
              (.fork [] 146
                (.stop [147, 195] 196)
                (.stop [171, 173, 199] 216))
              (.stop [134, 269, 108, 189, 154, 199, 217, 169] 193)))))
      (.fork [51] 66
        (.fork [67, 71, 115, 235] 79
          (.fork [85] 27
            (.stop [33, 35, 122, 269, 270, 241, 153, 190, 230] 265)
            (.stop [118, 265, 266, 237, 153, 231, 268, 269, 120, 188] 32))
          (.fork [] 27
            (.stop [33, 35, 122, 269, 270, 241, 153, 154, 190, 238] 265)
            (.stop [118, 265, 266, 237, 153, 155, 242, 268, 269, 120, 188] 32)))
        (.fork [] 78
          (.fork [79, 83, 127, 245, 247] 67
            (.fork [75, 99] 39
              (.fork [47, 134, 270, 253] 146
                (.stop [151, 235] 240)
                (.stop [171, 177, 243] 256))
              (.fork [130, 265, 116, 119] 31
                (.stop [33, 58, 134, 269, 270, 189, 154, 155, 199, 243] 273)
                (.stop [122, 269, 270, 108, 189, 154, 155, 199, 243] 273)))
            (.fork [95] 39
              (.fork [45, 47, 53, 134, 269, 270, 253] 103
                (.stop [265, 266, 189, 154, 199, 239] 273)
                (.stop [119, 120, 273, 201, 150, 171] 177))
              (.fork [130, 265, 266, 249] 43
                (.fork [] 146
                  (.stop [147, 235] 236)
                  (.stop [171, 173, 239] 256))
                (.stop [134, 269, 108, 189, 154, 239, 257, 169] 233))))
          (.fork [91] 146
            (.fork [147, 151, 195, 235] 159
              (.fork [] 163
                (.fork [] 27
                  (.stop [33, 35, 202, 268, 270, 240, 73, 74, 110, 238] 264)
                  (.stop [198, 264, 266, 236, 73, 75, 242, 268, 269, 108, 200] 32))
                (.fork [179, 259] 27
                  (.stop [35, 202, 270, 240, 252] 97)
                  (.stop [198, 264, 266, 236, 73, 75, 242, 268, 269, 108, 200] 32)))
              (.fork [175, 219, 259] 27
                (.stop [33, 35, 54, 202, 210, 264, 266, 268, 109, 236] 72)
                (.stop [198, 266, 236, 248] 93)))
            (.fork [] 158
              (.fork [159, 163, 207, 247] 147
                (.fork [155, 179, 218, 258] 31
                  (.stop [58, 214, 270, 240, 252] 97)
                  (.stop [202, 270, 240, 252] 97))
                (.fork [175, 218, 258] 27
                  (.stop [54, 210, 266, 236, 248] 93)
                  (.stop [198, 266, 236, 248] 93)))
              (.fork [171, 218, 219, 258, 259] 27
                (.fork [33, 35, 54] 151
                  (.fork [153, 154, 178] 183
                    (.stop [264, 266, 236, 73, 94, 111, 131, 132, 214, 231] 268)
                    (.stop [191, 268, 270, 252, 85, 97, 110, 119] 120))
                  (.stop [202, 268, 270, 240, 73, 74, 110, 266, 229, 237] 152))
                (.fork [] 147
                  (.fork [153, 155, 174] 31
                    (.fork [33, 58] 183
                      (.stop [264, 266, 248, 85, 93, 111, 119] 120)
                      (.stop [191, 208, 268, 270, 240, 73, 98, 110, 131] 132))
                    (.stop [202, 268, 270, 240, 73, 230, 264, 265, 108, 208] 44))
                  (.fork [198, 264, 266, 236, 73, 75] 23
                    (.stop [35, 47, 191, 201, 213] 177)
                    (.stop [111, 270, 229, 241] 152))))))))))⟩

private def group7_4 : Group := ⟨0x1011400161668001616681668688001161668166868801668688068000000,
  (.fork [1, 2, 3, 5, 6, 7, 260, 261, 262, 263, 10, 11, 15] 26
    (.fork [27, 31, 113, 115, 193, 195] 39
      (.fork [45, 47] 78
        (.stop [83, 127, 134, 245, 247, 269, 270, 171, 201, 253] 177)
        (.fork [] 67
          (.stop [73, 75, 122, 269, 270, 201, 153, 190, 230] 265)
          (.stop [118, 265, 266, 197, 153, 191, 268, 270, 121, 228] 72)))
      (.fork [55] 78
        (.stop [79, 127, 130, 245, 247, 265, 266, 171, 197, 249] 173)
        (.fork [91, 139] 67
          (.stop [75, 94, 122, 130, 265, 269, 108, 189, 197] 152)
          (.stop [118, 265, 266, 197, 153, 155, 202, 268, 270, 121, 228] 72))))
    (.fork [] 38
      (.fork [39, 43, 125, 127, 205, 207] 27
        (.fork [33, 35, 59] 66
          (.stop [71, 115, 122, 233, 235, 269, 270, 171, 213, 241] 177)
          (.fork [91, 138] 71
            (.stop [73, 98, 134, 269, 270, 213, 165, 190, 230] 265)
            (.stop [122, 269, 213, 165, 190, 199, 201, 150, 171] 177)))
        (.fork [55] 66
          (.stop [67, 115, 118, 233, 235, 265, 266, 171, 209, 237] 173)
          (.fork [91, 138] 67
            (.stop [73, 94, 130, 265, 266, 209, 165, 167, 214, 231] 269)
            (.stop [118, 265, 266, 209, 165, 167, 214, 268, 270, 133, 228] 84))))
      (.fork [51] 66
        (.fork [67, 71, 115, 235] 79
          (.fork [85] 27
            (.stop [33, 35, 122, 269, 270, 241, 153, 190, 230] 265)
            (.stop [118, 265, 266, 237, 153, 231, 268, 269, 120, 188] 32))
          (.fork [95, 139] 27
            (.stop [33, 35, 54, 122, 130, 265, 266, 269, 189, 237] 152)
            (.stop [118, 265, 266, 237, 153, 155, 242, 268, 269, 120, 188] 32)))
        (.fork [] 78
          (.fork [79, 83, 127, 245, 247] 67
            (.fork [73, 75, 99, 138] 31
              (.stop [33, 58, 134, 269, 270, 253, 165, 190, 230] 265)
              (.stop [122, 270, 253, 165, 230, 239, 241, 150, 171] 177))
            (.fork [95, 138] 27
              (.stop [33, 54, 130, 265, 266, 249, 165, 167, 191, 254] 269)
              (.stop [118, 265, 266, 249, 165, 167, 254, 268, 269, 132, 188] 44)))
          (.fork [91, 138, 139] 27
            (.fork [33, 35, 54] 71
              (.fork [73, 74, 98] 103
                (.fork [265, 266] 43
                  (.fork [] 143
                    (.stop [154, 166, 167, 211, 239, 242, 255] 277)
                    (.stop [191, 231] 269))
                  (.stop [134, 269, 189, 154, 155, 203, 239] 273))
                (.fork [111, 269, 270] 143
                  (.stop [155, 166, 167, 203, 255, 277, 198] 208)
                  (.stop [190, 230] 265)))
              (.fork [122, 269, 270] 79
                (.fork [85] 143
                  (.stop [155, 203, 243] 273)
                  (.stop [190, 230] 265))
                (.stop [130, 265, 266, 117, 189, 154, 155, 203, 239] 273)))
            (.fork [] 67
              (.fork [73, 75, 94] 31
                (.fork [33, 58] 103
                  (.fork [265, 266] 83
                    (.fork [] 143
                      (.stop [154, 166, 167, 199, 202, 215, 251] 277)
                      (.stop [191, 231] 269))
                    (.stop [134, 269, 270, 189, 154, 155, 199, 243] 273))
                  (.fork [111, 128, 269, 270] 143
                    (.stop [154, 155, 167, 215, 243, 273, 198] 208)
                    (.stop [190, 230] 265)))
                (.fork [122, 269, 270] 39
                  (.fork [45] 143
                    (.stop [155, 203, 243] 273)
                    (.stop [190, 230] 265))
                  (.stop [130, 265, 108, 189, 154, 155, 199, 243] 273)))
              (.fork [118, 265, 266] 147
                (.fork [153] 158
                  (.stop [159, 207, 208, 247, 248] 128)
                  (.fork [] 23
                    (.stop [35, 47, 111, 121, 133] 97)
                    (.stop [191, 268, 270, 228, 75, 87, 120, 132] 57)))
                (.stop [199, 239] 273))))))))⟩

private def group7_5 : Group := ⟨0x1011001161668011616681668688001161668166868801668688068000000,
  (.fork [1, 2, 3, 5, 6, 7, 260, 261, 262, 263, 10, 11, 15] 26
    (.fork [27, 31, 113, 115, 193, 195] 39
      (.fork [45, 47, 59] 78
        (.stop [83, 127, 134, 245, 247, 269, 270, 171, 201, 253] 177)
        (.fork [91, 139] 67
          (.stop [75, 122, 269, 201, 153, 190, 211, 213, 162, 171] 177)
          (.fork [] 71
            (.stop [98, 134, 269, 201, 153, 190, 211, 213, 162, 171] 177)
            (.stop [122, 269, 201, 153, 190, 211, 213, 162, 171] 177))))
      (.fork [55] 78
        (.fork [83, 127, 245, 247, 171, 219] 67
          (.stop [75, 122, 269, 270, 201, 253] 177)
          (.fork [] 71
            (.fork [] 43
              (.fork [] 147
                (.stop [155, 202, 213, 254] 269)
                (.fork [] 151
                  (.stop [178, 242] 252)
                  (.stop [202, 213, 254] 269)))
              (.stop [134, 269, 201, 213] 177))
            (.stop [122, 269, 270, 201, 253] 177)))
        (.fork [91, 139] 67
          (.fork [75, 122, 269, 270, 201] 158
            (.stop [163, 207, 212, 247, 252] 132)
            (.stop [171, 178, 219, 259, 212, 252] 132))
          (.fork [] 71
            (.fork [98] 43
              (.fork [] 158
                (.stop [163, 247, 254, 269, 201] 240)
                (.fork [171, 259] 147
                  (.stop [155, 202, 213, 254] 269)
                  (.fork [] 151
                    (.stop [178, 242] 252)
                    (.stop [202, 213, 254] 269))))
              (.fork [134, 269, 201] 158
                (.stop [163, 207] 212)
                (.stop [171, 178, 215] 216)))
            (.fork [122, 269, 270, 201] 158
              (.stop [163, 207, 212, 247, 252] 132)
              (.stop [171, 178, 219, 259, 212, 252] 132))))))
    (.fork [] 38
      (.fork [39, 43, 125, 127, 205, 207] 27
        (.fork [33, 35, 59] 66
          (.stop [71, 115, 122, 233, 235, 269, 270, 171, 213, 241] 177)
          (.fork [91, 138] 71
            (.stop [98, 134, 269, 213, 165, 190, 199, 201, 150, 171] 177)
            (.stop [122, 269, 213, 165, 190, 199, 201, 150, 171] 177)))
        (.fork [55] 66
          (.fork [71, 115, 233, 235, 171, 218] 79
            (.stop [87, 134, 269, 270, 213, 241] 177)
            (.fork [] 31
              (.fork [] 83
                (.fork [] 147
                  (.stop [155, 242, 253, 269] 212)
                  (.fork [] 163
                    (.stop [177, 242] 252)
                    (.stop [214, 270, 201] 240)))
                (.stop [134, 269, 270, 213, 241] 177))
              (.stop [122, 269, 201, 213] 177)))
          (.fork [91, 138] 67
            (.fork [73, 75, 94] 31
              (.fork [] 83
                (.fork [] 146
                  (.stop [151, 235, 242, 253, 269] 212)
                  (.fork [171, 258, 259] 147
                    (.stop [174, 238] 248)
                    (.fork [] 163
                      (.stop [177, 242] 252)
                      (.stop [214, 270, 201] 240))))
                (.stop [134, 269, 270, 213, 165, 230, 239, 241, 150, 171] 177))
              (.stop [122, 269, 270, 213, 165, 230, 239, 241, 150, 171] 177))
            (.fork [] 83
              (.fork [97] 31
                (.fork [] 146
                  (.stop [151, 235, 242, 253, 269] 212)
                  (.fork [171, 258] 147
                    (.stop [155, 242, 253, 269] 212)
                    (.fork [] 163
                      (.stop [177, 242] 252)
                      (.stop [214, 270, 201] 240))))
                (.fork [122, 269, 213] 146
                  (.stop [151, 195] 200)
                  (.stop [171, 177, 203] 216)))
              (.fork [134, 269, 270, 213] 146
                (.stop [151, 195, 200, 235, 240] 120)
                (.stop [171, 177, 218, 258, 200, 240] 120))))))
      (.fork [51] 66
        (.fork [67, 71, 115, 233, 235] 79
          (.fork [85, 87, 99, 139] 27
            (.stop [35, 122, 270, 241, 153, 230, 251, 253, 162, 171] 177)
            (.fork [] 31
              (.stop [58, 134, 270, 241, 153, 230, 251, 253, 162, 171] 177)
              (.stop [122, 270, 241, 153, 230, 251, 253, 162, 171] 177)))
          (.fork [95, 139] 27
            (.fork [35, 122, 269, 270, 241] 158
              (.stop [163, 207, 212, 247, 252] 132)
              (.stop [171, 178, 219, 259, 212, 252] 132))
            (.fork [] 31
              (.fork [58] 83
                (.fork [] 158
                  (.stop [163, 207, 214, 270, 201] 240)
                  (.fork [171, 219] 147
                    (.stop [155, 242, 253, 269] 212)
                    (.fork [] 163
                      (.stop [177, 242] 252)
                      (.stop [214, 270, 201] 240))))
                (.fork [134, 269, 270, 241] 158
                  (.stop [163, 207] 212)
                  (.stop [171, 178, 215] 216)))
              (.fork [122, 269, 270, 241] 158
                (.stop [163, 207, 212, 247, 252] 132)
                (.stop [171, 178, 219, 259, 212, 252] 132)))))
        (.fork [] 78
          (.fork [79, 83, 127, 245, 247] 67
            (.fork [73, 75, 99, 138] 31
              (.stop [58, 134, 270, 253, 165, 230, 239, 241, 150, 171] 177)
              (.stop [122, 270, 253, 165, 230, 239, 241, 150, 171] 177))
            (.fork [95, 138] 27
              (.fork [33, 35] 71
                (.fork [] 43
                  (.fork [] 146
                    (.stop [151, 195, 202, 213, 254] 269)
                    (.fork [171, 218] 151
                      (.stop [178, 242] 252)
                      (.stop [202, 213, 254] 269)))
                  (.stop [134, 269, 270, 253, 165, 190, 199, 201, 150, 171] 177))
                (.stop [122, 269, 270, 253, 165, 190, 199, 201, 150, 171] 177))
              (.fork [] 43
                (.fork [57] 71
                  (.fork [] 146
                    (.stop [151, 195, 202, 213, 254] 269)
                    (.fork [171, 218] 147
                      (.stop [155, 202, 213, 254] 269)
                      (.fork [] 151
                        (.stop [178, 242] 252)
                        (.stop [202, 213, 254] 269))))
                  (.fork [122, 269, 270, 253] 146
                    (.stop [151, 195] 200)
                    (.stop [171, 177, 203] 216)))
                (.fork [134, 269, 270, 253] 146
                  (.stop [151, 195, 200, 235, 240] 120)
                  (.stop [171, 177, 218, 258, 200, 240] 120)))))
          (.fork [91, 138, 139] 27
            (.fork [33, 35, 54] 71
              (.fork [73, 98] 103
                (.fork [] 43
                  (.fork [] 146
                    (.stop [151, 195, 202, 213, 270, 179, 255] 256)
                    (.fork [] 158
                      (.stop [159, 163, 207, 210, 247, 254, 269, 199, 201] 240)
                      (.fork [171, 218, 259] 151
                        (.stop [178, 242] 252)
                        (.stop [202, 213, 254] 269))))
                  (.fork [134, 269] 143
                    (.stop [154, 155, 166, 175, 203] 216)
                    (.fork [190, 199, 201, 150] 158
                      (.stop [163, 207] 212)
                      (.stop [171, 178, 215] 216))))
                (.fork [111, 129, 269, 270] 143
                  (.stop [154, 155, 166, 175, 203] 216)
                  (.stop [190, 199, 201, 230, 251, 253, 150, 162, 171] 177)))
              (.fork [122, 269, 270] 79
                (.fork [85, 87] 143
                  (.stop [154, 155, 166, 175, 203] 216)
                  (.stop [190, 199, 201, 230, 251, 253, 150, 162, 171] 177))
                (.fork [] 143
                  (.stop [154, 155, 166, 175, 203] 216)
                  (.fork [190, 199, 201, 150] 158
                    (.stop [163, 207, 212, 247, 252] 132)
                    (.stop [171, 178, 219, 259, 212, 252] 132)))))
            (.fork [] 67
              (.fork [73, 75, 94] 31
                (.fork [33, 58] 103
                  (.fork [] 83
                    (.fork [] 146
                      (.stop [151, 235, 242, 253, 269, 179, 215] 216)
                      (.fork [] 158
                        (.stop [159, 163, 207, 214, 247, 250, 270, 201, 239] 240)
                        (.fork [171, 219, 258, 259] 147
                          (.stop [174, 238] 248)
                          (.fork [] 163
                            (.stop [177, 242] 252)
                            (.stop [214, 270, 201] 240)))))
                    (.fork [134, 269, 270] 143
                      (.stop [154, 166, 167, 175, 215] 216)
                      (.fork [230, 239, 241, 150] 158
                        (.stop [163, 207] 212)
                        (.stop [171, 178, 215] 216))))
                  (.fork [111, 128, 269, 270] 143
                    (.stop [154, 166, 167, 175, 215] 216)
                    (.stop [190, 211, 213, 230, 239, 241, 150, 162, 171] 177)))
                (.fork [122, 269, 270] 39
                  (.fork [45, 47] 143
                    (.stop [154, 155, 166, 175, 203] 216)
                    (.stop [190, 211, 213, 230, 239, 241, 150, 162, 171] 177))
                  (.fork [] 143
                    (.stop [154, 155, 166, 175, 203] 216)
                    (.fork [230, 239, 241, 150] 158
                      (.stop [163, 207, 212, 247, 252] 132)
                      (.stop [171, 178, 219, 259, 212, 252] 132)))))
              (.fork [] 31
                (.fork [58] 83
                  (.fork [97] 146
                    (.stop [151, 235, 242, 253, 269, 179, 215] 216)
                    (.fork [] 158
                      (.stop [163, 207, 214, 270, 201, 243, 257] 176)
                      (.fork [171, 219, 258] 147
                        (.stop [155, 242, 253, 269] 212)
                        (.fork [] 163
                          (.stop [177, 242] 252)
                          (.stop [214, 270, 201] 240)))))
                  (.fork [134, 269, 270, 121] 143
                    (.stop [154, 166, 167, 175, 215] 216)
                    (.fork [] 163
                      (.fork [162] 146
                        (.stop [151, 235] 240)
                        (.stop [171, 177, 243] 256))
                      (.stop [215, 255] 277))))
                (.fork [] 71
                  (.fork [98] 43
                    (.fork [] 146
                      (.stop [151, 195, 202, 213, 270, 179, 255] 256)
                      (.fork [] 158
                        (.stop [163, 247, 254, 269, 241, 179, 203] 216)
                        (.fork [171, 218, 259] 147
                          (.stop [155, 202, 213, 254] 269)
                          (.fork [] 151
                            (.stop [178, 242] 252)
                            (.stop [202, 213, 254] 269)))))
                    (.fork [134, 269] 143
                      (.stop [154, 155, 166, 175, 203] 216)
                      (.fork [] 151
                        (.fork [150] 158
                          (.stop [163, 207] 212)
                          (.stop [171, 178, 215] 216))
                        (.stop [203, 217, 178, 193, 162] 168))))
                  (.fork [122, 269, 270] 143
                    (.stop [154, 155, 166, 175, 203] 216)
                    (.fork [] 151
                      (.fork [150] 158
                        (.stop [163, 207, 212, 247, 252] 132)
                        (.stop [171, 178, 219, 259, 212, 252] 132))
                      (.stop [203, 243] 273)))))))))))⟩

private def group7_6 : Group := ⟨0x1010401161668011616681668688001161668166868801668688068000000,
  (.fork [1, 2, 3, 5, 6, 7, 260, 261, 262, 263, 10, 11, 15] 26
    (.fork [27, 31, 113, 115, 193, 195] 39
      (.fork [] 78
        (.fork [79, 245, 247, 171] 67
          (.fork [] 147
            (.stop [174, 238] 248)
            (.stop [198, 209, 250] 265))
          (.stop [118, 265, 266, 197, 249] 173))
        (.fork [91] 67
          (.fork [94] 158
            (.stop [159, 247, 250, 265, 197] 236)
            (.fork [171, 259] 147
              (.stop [174, 238] 248)
              (.stop [198, 209, 250] 265)))
          (.fork [118, 129, 265, 266, 197] 71
            (.fork [] 158
              (.stop [159, 247] 248)
              (.stop [171, 174, 251] 256))
            (.fork [] 158
              (.stop [159, 247] 248)
              (.stop [171, 174, 251] 256)))))
      (.fork [55] 78
        (.stop [79, 127, 130, 245, 247, 265, 266, 171, 197, 249] 173)
        (.fork [91, 139] 67
          (.fork [94, 130, 265, 197] 158
            (.stop [159, 207] 208)
            (.stop [171, 174, 211] 216))
          (.fork [118, 265, 197, 155, 202] 71
            (.fork [] 43
              (.stop [213, 215, 179, 209] 173)
              (.fork [] 158
                (.stop [159, 207] 208)
                (.stop [171, 174, 211] 216)))
            (.fork [] 158
              (.stop [159, 207] 208)
              (.stop [171, 174, 211] 216))))))
    (.fork [] 38
      (.fork [39, 43, 125, 127, 205, 207] 27
        (.fork [] 66
          (.fork [67, 233, 235, 171] 79
            (.fork [] 151
              (.stop [154, 238, 249, 265] 208)
              (.fork [] 159
                (.stop [173, 238] 248)
                (.stop [210, 266, 197] 236)))
            (.stop [130, 265, 266, 209, 237] 173))
          (.fork [91] 71
            (.fork [73, 74, 98] 79
              (.fork [] 146
                (.stop [147, 235, 238, 249, 265] 208)
                (.fork [171, 258, 259] 151
                  (.stop [178, 242] 252)
                  (.fork [] 159
                    (.stop [173, 238] 248)
                    (.stop [210, 266, 197] 236))))
              (.stop [130, 265, 266, 209, 165, 167, 231, 241, 243, 179, 237] 173))
            (.fork [] 79
              (.fork [93] 146
                (.stop [147, 235, 238, 249, 265] 208)
                (.fork [171, 258] 151
                  (.stop [154, 238, 249, 265] 208)
                  (.fork [] 159
                    (.stop [173, 238] 248)
                    (.stop [210, 266, 197] 236))))
              (.fork [130, 265, 266, 117, 209] 146
                (.stop [147, 235] 236)
                (.stop [171, 173, 239] 256)))))
        (.fork [55] 66
          (.stop [67, 115, 118, 233, 235, 265, 266, 171, 209, 237] 173)
          (.fork [91, 138] 67
            (.fork [94, 130, 265, 209, 167, 214] 31
              (.stop [201, 203, 179, 197] 173)
              (.fork [] 146
                (.stop [147, 195] 196)
                (.stop [171, 173, 199] 216)))
            (.fork [118, 265, 209, 167, 214] 83
              (.fork [] 31
                (.stop [201, 203, 179, 197] 173)
                (.fork [] 146
                  (.stop [147, 195] 196)
                  (.stop [171, 173, 199] 216)))
              (.fork [] 146
                (.stop [147, 195] 196)
                (.stop [171, 173, 199] 216))))))
      (.fork [51] 66
        (.fork [67, 71, 115, 233, 235] 79
          (.fork [] 27
            (.fork [54] 158
              (.stop [159, 207, 210, 266, 197] 236)
              (.fork [171, 219] 151
                (.stop [154, 238, 249, 265] 208)
                (.fork [] 159
                  (.stop [173, 238] 248)
                  (.stop [210, 266, 197] 236))))
            (.fork [118, 128, 265, 266, 237] 31
              (.fork [] 158
                (.stop [159, 207] 208)
                (.stop [171, 174, 211] 216))
              (.fork [] 158
                (.stop [159, 207] 208)
                (.stop [171, 174, 211] 216))))
          (.fork [95, 139] 27
            (.fork [54, 130, 265, 266, 237] 158
              (.stop [159, 207] 208)
              (.stop [171, 174, 211] 216))
            (.fork [118, 266, 237, 155, 242] 31
              (.fork [] 83
                (.stop [253, 255, 179, 249] 173)
                (.fork [] 158
                  (.stop [159, 247] 248)
                  (.stop [171, 174, 251] 256)))
              (.fork [] 158
                (.stop [159, 247] 248)
                (.stop [171, 174, 251] 256)))))
        (.fork [] 78
          (.fork [79, 83, 127, 245, 247] 67
            (.fork [] 31
              (.fork [33, 34] 39
                (.fork [] 146
                  (.stop [147, 195, 198, 209, 250] 265)
                  (.fork [171, 218] 147
                    (.stop [174, 238] 248)
                    (.stop [198, 209, 250] 265)))
                (.stop [130, 265, 266, 249, 165, 167, 191, 201, 203, 179, 197] 173))
              (.fork [] 39
                (.fork [53] 146
                  (.stop [147, 195, 198, 209, 250] 265)
                  (.fork [171, 218] 147
                    (.stop [174, 238] 248)
                    (.stop [198, 209, 250] 265)))
                (.fork [130, 265, 266, 116, 249] 146
                  (.stop [147, 195] 196)
                  (.stop [171, 173, 199] 216))))
            (.fork [95, 138] 27
              (.fork [54, 130, 266, 249, 167, 254] 71
                (.stop [241, 243, 179, 237] 173)
                (.fork [] 146
                  (.stop [147, 235] 236)
                  (.stop [171, 173, 239] 256)))
              (.fork [118, 265, 266, 249, 167, 254] 43
                (.fork [] 71
                  (.stop [241, 243, 179, 237] 173)
                  (.fork [] 146
                    (.stop [147, 195] 196)
                    (.stop [171, 173, 199] 216)))
                (.fork [] 146
                  (.stop [147, 195] 196)
                  (.stop [171, 173, 199] 216)))))
          (.fork [91, 138, 139] 27
            (.fork [33, 54] 71
              (.fork [73, 74, 98] 103
                (.fork [265, 266] 43
                  (.fork [] 143
                    (.stop [154, 166, 175, 211] 216)
                    (.stop [191, 213, 215, 231, 241, 243, 179, 209, 237] 173))
                  (.fork [] 143
                    (.stop [154, 166, 175, 211] 216)
                    (.fork [231, 243, 237, 146] 158
                      (.stop [159, 207] 208)
                      (.stop [171, 174, 211] 216))))
                (.fork [129] 146
                  (.stop [147, 235, 238, 249, 265, 175, 211] 216)
                  (.fork [] 158
                    (.stop [159, 163, 207, 210, 247, 254, 266, 197, 239] 240)
                    (.fork [171, 219, 258, 259] 151
                      (.stop [178, 242] 252)
                      (.fork [] 159
                        (.stop [173, 238] 248)
                        (.stop [210, 266, 197] 236))))))
              (.fork [] 79
                (.fork [93] 146
                  (.stop [147, 235, 238, 249, 265, 175, 211] 216)
                  (.fork [] 158
                    (.stop [159, 207, 210, 266, 197, 239, 257] 172)
                    (.fork [171, 219, 258] 151
                      (.stop [154, 238, 249, 265] 208)
                      (.fork [] 159
                        (.stop [173, 238] 248)
                        (.stop [210, 266, 197] 236)))))
                (.fork [130, 265, 266, 117] 143
                  (.stop [154, 166, 175, 211] 216)
                  (.fork [] 159
                    (.fork [158] 146
                      (.stop [147, 235] 236)
                      (.stop [171, 173, 239] 256))
                    (.stop [211, 251] 277)))))
            (.fork [] 67
              (.fork [73, 75, 94] 31
                (.fork [33, 58] 103
                  (.fork [265, 266] 83
                    (.fork [] 143
                      (.stop [154, 166, 175, 199] 216)
                      (.stop [191, 201, 203, 231, 253, 255, 179, 197, 249] 173))
                    (.fork [] 143
                      (.stop [154, 166, 175, 199] 216)
                      (.fork [191, 203, 197, 146] 158
                        (.stop [159, 247] 248)
                        (.stop [171, 174, 251] 256))))
                  (.fork [128] 146
                    (.stop [147, 195, 198, 209, 266, 175, 251] 256)
                    (.fork [] 158
                      (.stop [159, 163, 207, 214, 247, 250, 265, 203, 237] 196)
                      (.fork [171, 218, 259] 147
                        (.stop [174, 238] 248)
                        (.stop [198, 209, 250] 265)))))
                (.fork [122] 39
                  (.fork [] 146
                    (.stop [147, 195, 198, 209, 266, 175, 251] 256)
                    (.fork [] 158
                      (.stop [159, 247, 250, 265, 237, 175, 199] 216)
                      (.fork [171, 218, 259] 147
                        (.stop [174, 238] 248)
                        (.stop [198, 209, 250] 265))))
                  (.fork [130, 265, 108] 143
                    (.stop [154, 166, 175, 199] 216)
                    (.fork [191] 147
                      (.fork [146] 158
                        (.stop [159, 207] 208)
                        (.stop [171, 174, 211] 216))
                      (.stop [199, 201, 217, 174, 178] 164)))))
              (.fork [118, 265, 266] 147
                (.fork [146] 158
                  (.stop [159, 207, 208, 247, 248] 128)
                  (.stop [171, 174, 219, 259, 208, 248] 128))
                (.stop [199, 239] 273))))))))⟩

private theorem rep7 : ∀ Q E, ¬ System (paint (15, 23, 225)) Q E :=
  check_sound (g := group7_0) (gs := [group7_1, group7_2, group7_3, group7_4, group7_5, group7_6]) (by decide +kernel)

-- Pins (15, 23, 232)
private def group8_0 : Group := ⟨0x1401001400010014000040000000000000004000000040000040000000,
  (.fork [3, 7, 273, 274, 275, 18, 19] 27
    (.fork [197, 198] 159
      (.fork [165, 167] 151
        (.stop [200, 202, 188, 47, 59, 215] 216)
        (.fork [179, 216, 219, 256, 259] 31
          (.stop [202, 212, 45] 188)
          (.stop [58, 45, 191, 270, 252, 85, 86, 93, 230] 236)))
      (.stop [175, 216, 219, 208, 45, 47, 57, 202, 213, 165] 188))
    (.fork [] 39
      (.fork [45, 47] 31
        (.fork [201, 202] 163
          (.stop [165, 166, 190, 197, 266, 175, 256, 259, 248, 85, 87, 97, 231] 240)
          (.stop [179, 215] 217))
        (.fork [59, 217, 219] 147
          (.fork [198, 236, 238] 79
            (.fork [85] 71
              (.stop [241, 242, 178, 229] 164)
              (.fork [] 103
                (.fork [] 107
                  (.stop [269, 189, 213] 164)
                  (.fork [] 151
                    (.stop [202, 213, 165] 188)
                    (.stop [178, 165, 191, 231] 269)))
                (.stop [111, 269, 189, 213] 164)))
            (.stop [95, 259, 249, 165, 167, 177, 191] 201))
          (.stop [174, 167, 177, 202] 212)))
      (.fork [55, 217, 219] 147
        (.stop [198, 209, 165, 167, 177, 202, 212, 45] 188)
        (.stop [174, 165, 167, 177, 202, 212, 240, 242, 45, 190, 266, 228, 87, 99, 255] 256))))⟩

private def group8_1 : Group := ⟨0x1001200160268001602681628688001161668162868801628688028000000,
  (.fork [4, 1, 2, 3, 5, 6, 272, 273, 274, 275, 10, 11, 15] 26
    (.fork [25, 27, 29, 31, 113, 114, 194] 39
      (.fork [38] 43
        (.fork [] 78
          (.stop [81, 107, 269, 185, 141, 162, 183, 207] 208)
          (.stop [91, 127] 137))
        (.stop [59, 137, 90, 77, 79, 93, 103] 117))
      (.stop [55, 137, 90, 77, 79, 93, 103] 117))
    (.fork [] 38
      (.fork [37, 39, 41, 43] 27
        (.stop [35, 59, 117, 118, 137, 94, 77, 78, 89, 102] 113)
        (.fork [55, 137] 66
          (.stop [65, 67, 69, 94, 114, 234, 78, 107, 270, 225, 141, 162, 223, 247] 248)
          (.stop [90, 126, 77, 79, 93, 103] 117)))
      (.fork [51, 137, 139] 66
        (.stop [67, 94, 114, 125] 76)
        (.stop [90, 79, 83, 93, 97] 72))))⟩

private def group8_2 : Group := ⟨0x1000601161668011616681668688001161668166868801668688068000000,
  (.fork [1, 2, 3, 5, 6, 7, 272, 10, 11, 15] 26
    (.fork [25, 27, 31, 113, 114] 39
      (.stop [47, 59, 137, 90, 77, 79, 93, 103] 117)
      (.stop [55, 137, 90, 77, 79, 93, 103] 117))
    (.fork [] 38
      (.fork [37, 39, 43] 27
        (.stop [35, 59, 117, 118, 137, 94, 77, 78, 89, 102] 113)
        (.fork [55, 137] 66
          (.stop [67, 71, 94, 98] 84)
          (.stop [90, 126, 77, 79, 93, 103] 117)))
      (.fork [51, 137, 139] 66
        (.stop [67, 94, 114, 125] 76)
        (.stop [90, 79, 83, 93, 97, 118, 122, 128, 132] 44))))⟩

private theorem rep8 : ∀ Q E, ¬ System (paint (15, 23, 232)) Q E :=
  check_sound (g := group8_0) (gs := [group8_1, group8_2]) (by decide +kernel)

-- Pins (15, 51, 60)
private def group9_0 : Group := ⟨0x11401140640011400001008400001141008000040000640000000000000,
  (.fork [3, 36, 56, 37, 57, 38, 39, 58, 59, 44, 45, 48, 49, 52, 53] 63
    (.fork [74, 75] 79
      (.fork [130, 131, 119, 122, 137] 66
        (.fork [] 22
          (.fork [] 143
            (.stop [154, 230, 239, 273, 275, 198, 209, 211, 278, 175] 257)
            (.fork [] 159
              (.stop [210, 250, 267, 273, 274, 191, 197, 270, 155] 240)
              (.fork [167, 177, 179, 214, 215] 146
                (.stop [235, 242, 255] 256)
                (.fork [] 182
                  (.fork [] 227
                    (.stop [255, 258, 275] 276)
                    (.stop [243, 271] 272))
                  (.stop [195, 274, 275, 278, 242] 253)))))
          (.fork [] 62
            (.fork [] 143
              (.stop [154, 230, 239, 273, 275, 198, 209, 211, 278, 175] 257)
              (.fork [] 159
                (.stop [210, 250, 267, 273, 274, 191, 197, 270, 155] 240)
                (.fork [167, 177, 179, 214, 215] 146
                  (.stop [235, 242, 255] 256)
                  (.fork [] 142
                    (.fork [] 182
                      (.fork [] 227
                        (.stop [255, 258, 275] 276)
                        (.stop [243, 271] 272))
                      (.stop [195, 274, 275, 278, 242] 253))
                    (.fork [] 227
                      (.stop [255, 258, 275] 276)
                      (.stop [243, 271] 272))))))
            (.fork [106, 101] 6
              (.fork [] 143
                (.stop [154, 230, 239, 273, 275, 198, 209, 211, 278, 175] 257)
                (.fork [] 159
                  (.stop [210, 250, 267, 273, 274, 191, 197, 270, 155] 240)
                  (.fork [167, 177, 179, 215, 173] 146
                    (.stop [235, 242, 255] 256)
                    (.fork [170, 157] 142
                      (.fork [] 182
                        (.fork [] 222
                          (.stop [235, 242, 255] 256)
                          (.stop [223, 231, 239] 240))
                        (.stop [195, 274, 275, 278, 242] 253))
                      (.fork [] 222
                        (.stop [235, 242, 255] 256)
                        (.stop [223, 227] 228))))))
              (.fork [] 78
                (.fork [] 142
                  (.fork [] 143
                    (.stop [154, 230, 239, 273, 275, 198, 209, 211, 278, 175] 257)
                    (.fork [] 159
                      (.stop [210, 250, 267, 273, 274, 191, 197, 270, 155] 240)
                      (.fork [167, 177, 179, 215, 173] 146
                        (.stop [235, 242, 255] 256)
                        (.fork [170, 157] 182
                          (.fork [] 222
                            (.stop [235, 242, 255] 256)
                            (.stop [223, 231, 239] 240))
                          (.stop [195, 274, 275, 278, 242] 253)))))
                  (.fork [] 158
                    (.fork [157, 159] 143
                      (.stop [154, 175, 219, 230, 239, 259, 275] 276)
                      (.fork [167, 177, 179] 222
                        (.stop [235, 242, 255] 256)
                        (.stop [223, 227] 228)))
                    (.stop [163, 177, 179, 169, 235, 242, 255] 256)))
                (.fork [83] 142
                  (.fork [] 143
                    (.stop [154, 230, 239, 273, 275, 198, 209, 211, 278, 175] 257)
                    (.fork [] 159
                      (.stop [210, 250, 267, 273, 274, 191, 197, 270, 155] 240)
                      (.stop [167, 179, 214, 254, 255, 258, 271] 272)))
                  (.fork [] 158
                    (.fork [159] 143
                      (.stop [154, 175, 219, 230, 239, 259, 275] 276)
                      (.stop [167, 179, 214, 254, 255, 258, 271] 272))
                    (.stop [163, 179, 214, 254, 255, 258, 271] 272)))))))
        (.fork [] 22
          (.fork [] 143
            (.stop [154, 230, 239, 273, 275, 198, 209, 211, 278, 175] 257)
            (.fork [] 159
              (.stop [210, 250, 267, 273, 274, 191, 197, 270, 155] 240)
              (.fork [167, 177, 179, 214, 215] 146
                (.fork [] 227
                  (.stop [255, 258, 275] 276)
                  (.stop [243, 271] 272))
                (.fork [] 182
                  (.fork [] 222
                    (.fork [] 227
                      (.stop [255, 258, 275] 276)
                      (.stop [243, 271] 272))
                    (.stop [235, 275, 278, 254] 268))
                  (.stop [195, 274, 275, 278, 242] 253)))))
          (.fork [] 62
            (.fork [] 143
              (.stop [154, 230, 239, 273, 275, 198, 209, 211, 278, 175] 257)
              (.fork [] 159
                (.stop [210, 250, 267, 273, 274, 191, 197, 270, 155] 240)
                (.fork [167, 177, 179, 214, 215] 146
                  (.fork [] 142
                    (.fork [] 227
                      (.stop [255, 258, 275] 276)
                      (.stop [243, 271] 272))
                    (.fork [] 227
                      (.stop [255, 258, 275] 276)
                      (.stop [243, 271] 272)))
                  (.fork [] 142
                    (.fork [] 182
                      (.fork [] 222
                        (.fork [] 227
                          (.stop [255, 258, 275] 276)
                          (.stop [243, 271] 272))
                        (.stop [235, 275, 278, 254] 268))
                      (.stop [195, 274, 275, 278, 242] 253))
                    (.fork [] 222
                      (.fork [] 227
                        (.stop [255, 258, 275] 276)
                        (.stop [243, 271] 272))
                      (.stop [235, 275, 278, 254] 268))))))
            (.fork [106, 101] 143
              (.stop [154, 230, 239, 273, 275, 198, 209, 211, 278, 175] 257)
              (.fork [] 159
                (.stop [210, 250, 267, 273, 274, 191, 197, 270, 155] 240)
                (.fork [167, 177, 179, 214, 215, 173] 146
                  (.fork [] 142
                    (.fork [] 227
                      (.stop [255, 258, 275] 276)
                      (.stop [243, 271] 272))
                    (.fork [] 222
                      (.stop [235, 242, 255] 256)
                      (.stop [227, 255, 258, 275] 276)))
                  (.fork [170, 157] 142
                    (.fork [] 182
                      (.fork [] 222
                        (.fork [] 227
                          (.stop [255, 258, 275] 276)
                          (.stop [243, 271] 272))
                        (.stop [223, 235] 237))
                      (.stop [195, 274, 275, 278, 242] 253))
                    (.fork [] 222
                      (.fork [] 227
                        (.stop [255, 258, 275] 276)
                        (.stop [243, 271] 272))
                      (.stop [223, 227] 228)))))))))
      (.fork [95, 138, 139, 118, 101, 102, 113] 22
        (.fork [] 143
          (.stop [154, 230, 239, 257, 174, 233, 158] 168)
          (.fork [] 159
            (.fork [157, 158, 210, 211, 191] 6
              (.fork [] 146
                (.stop [234, 223, 251, 267] 276)
                (.stop [171, 177, 218, 258, 275, 242] 269))
              (.fork [] 146
                (.stop [234, 223, 251, 267] 276)
                (.stop [171, 177, 218, 258, 275, 242] 269)))
            (.stop [167, 177, 214, 215, 190, 267, 278, 254, 258] 240)))
        (.fork [] 62
          (.fork [] 143
            (.stop [154, 230, 239, 257, 174, 233, 158] 168)
            (.fork [] 159
              (.fork [157, 158, 210, 211, 191] 6
                (.fork [] 146
                  (.stop [234, 223, 251, 267] 276)
                  (.stop [171, 177, 218, 258, 275, 242] 269))
                (.fork [] 146
                  (.stop [234, 223, 251, 267] 276)
                  (.stop [171, 177, 218, 258, 275, 242] 269)))
              (.stop [167, 177, 214, 215, 190, 267, 278, 254, 258] 240)))
          (.fork [107] 6
            (.fork [] 143
              (.stop [154, 230, 239, 257, 174, 233, 158] 168)
              (.fork [] 159
                (.stop [157, 158, 210, 211, 191, 271, 278, 250, 257, 169, 222] 232)
                (.stop [167, 177, 214, 215, 190, 267, 278, 254, 258] 240)))
            (.fork [] 142
              (.fork [] 143
                (.stop [154, 230, 239, 257, 174, 233, 158] 168)
                (.fork [] 159
                  (.stop [157, 158, 210, 211, 191, 271, 278, 250, 257, 169, 222] 232)
                  (.stop [167, 177, 214, 215, 190, 267, 278, 254, 258] 240)))
              (.fork [] 158
                (.fork [157, 159] 143
                  (.stop [154, 175, 230, 239] 256)
                  (.stop [167, 177, 214, 215, 190, 266, 267, 278, 222, 235, 242] 253))
                (.stop [163, 177, 179, 215, 169, 235, 242, 255, 271] 276)))))))
    (.fork [] 79
      (.fork [130, 131, 111, 121, 123, 133, 117] 66
        (.fork [] 6
          (.fork [] 143
            (.fork [154, 155] 159
              (.stop [210, 250, 267, 270, 199, 243] 273)
              (.fork [175, 178, 218, 219] 146
                (.stop [235, 242, 271] 272)
                (.fork [] 227
                  (.stop [271, 274, 278] 257)
                  (.stop [243, 255] 257))))
            (.fork [] 159
              (.stop [210, 250, 267, 269] 188)
              (.stop [167, 177, 179, 215, 173, 239, 242, 255, 271] 276)))
          (.fork [] 62
            (.fork [] 142
              (.fork [] 143
                (.fork [154, 155] 159
                  (.stop [210, 250, 267, 270, 199, 243] 273)
                  (.fork [175, 178, 218, 219] 146
                    (.stop [235, 242, 271] 272)
                    (.fork [] 227
                      (.stop [271, 274, 278] 257)
                      (.stop [243, 255] 257))))
                (.fork [] 159
                  (.stop [210, 250, 267, 269] 188)
                  (.stop [167, 177, 179, 215, 173, 239, 242, 255, 271] 276)))
              (.fork [] 158
                (.fork [159] 143
                  (.fork [154, 155, 175, 178, 218, 219] 146
                    (.stop [235, 242, 271] 272)
                    (.fork [] 227
                      (.stop [271, 274, 278] 257)
                      (.stop [243, 255] 257)))
                  (.stop [167, 177, 179, 215, 173, 239, 242, 255, 271] 276))
                (.stop [163, 177, 179, 215, 169, 235, 242, 255, 271] 276)))
            (.fork [] 142
              (.fork [] 143
                (.fork [154, 155] 159
                  (.stop [210, 250, 267, 270, 199, 243] 273)
                  (.fork [175, 178, 218, 219] 146
                    (.stop [235, 242, 271] 272)
                    (.fork [] 227
                      (.stop [271, 274, 278] 257)
                      (.stop [243, 255] 257))))
                (.fork [] 159
                  (.stop [210, 250, 267, 269] 188)
                  (.stop [167, 177, 179, 215, 173, 239, 242, 255, 271] 276)))
              (.fork [] 158
                (.fork [159] 143
                  (.fork [154, 155, 175, 218, 219] 146
                    (.stop [235, 242, 271] 272)
                    (.fork [] 222
                      (.stop [235, 242, 271] 272)
                      (.stop [227, 271, 274, 278] 257)))
                  (.stop [167, 177, 179, 215, 173, 239, 242, 255, 271] 276))
                (.stop [163, 177, 179, 215, 169, 235, 242, 255, 271] 276)))))
        (.fork [114, 101] 78
          (.fork [] 143
            (.fork [154, 155] 159
              (.stop [210, 250, 267, 270, 199, 243] 273)
              (.fork [175, 178, 218, 219] 146
                (.fork [] 227
                  (.stop [271, 274, 278] 257)
                  (.stop [243, 255] 257))
                (.fork [] 222
                  (.fork [] 227
                    (.stop [271, 274, 278] 257)
                    (.stop [243, 255] 257))
                  (.stop [235, 259, 279, 254] 268))))
            (.fork [] 159
              (.stop [210, 250, 267, 269] 188)
              (.stop [167, 177, 179, 215, 173, 239, 242, 255, 271] 276)))
          (.fork [91] 6
            (.fork [] 143
              (.fork [154, 155] 159
                (.stop [210, 250, 267, 270, 199, 243] 273)
                (.stop [175, 218, 258, 275, 242] 268))
              (.fork [] 159
                (.stop [210, 250, 267, 269] 188)
                (.stop [167, 177, 179, 215, 173, 239, 242, 255, 271] 276)))
            (.fork [] 142
              (.fork [] 143
                (.fork [154, 155] 159
                  (.stop [210, 250, 267, 270, 199, 243] 273)
                  (.stop [175, 218, 258, 275, 242] 268))
                (.fork [] 159
                  (.stop [210, 250, 267, 269] 188)
                  (.stop [167, 177, 179, 215, 173, 239, 242, 255, 271] 276)))
              (.fork [] 158
                (.fork [159] 143
                  (.stop [154, 155, 175, 218, 258, 275, 242] 268)
                  (.stop [167, 177, 179, 215, 173, 239, 242, 255, 271] 276))
                (.fork [163, 177, 179, 215, 169] 147
                  (.stop [239, 242, 255, 271] 276)
                  (.stop [174, 210, 250, 267, 270, 157, 222, 235] 240)))))))
      (.fork [87, 134, 135, 110, 101, 102] 67
        (.fork [75] 22
          (.fork [] 66
            (.fork [] 143
              (.fork [154, 155] 159
                (.stop [157, 158, 210, 199, 217, 169, 234, 235, 242, 223] 229)
                (.stop [175, 218, 219, 198, 267, 278, 254, 258] 240))
              (.fork [] 159
                (.fork [157, 158, 210, 211, 191] 6
                  (.fork [] 146
                    (.stop [234, 223, 251, 267] 276)
                    (.stop [171, 177, 218, 197, 239, 242, 255, 271] 276))
                  (.fork [] 146
                    (.stop [234, 223, 251, 267] 276)
                    (.stop [171, 177, 218, 197, 239, 242, 255, 271] 276)))
                (.stop [167, 179, 254, 173, 230] 236)))
            (.fork [115, 137] 143
              (.fork [154, 155] 159
                (.stop [210, 211, 199, 274, 275, 278, 242] 252)
                (.stop [175, 218, 219, 198, 267, 278, 254, 258] 240))
              (.fork [] 159
                (.fork [158, 210, 211, 191] 6
                  (.fork [] 146
                    (.fork [] 147
                      (.stop [155, 239, 242, 255, 271] 276)
                      (.stop [199, 275, 278, 250, 254] 228))
                    (.stop [171, 177, 218, 197, 239, 242, 255, 271] 276))
                  (.fork [] 146
                    (.fork [] 147
                      (.stop [155, 239, 242, 255, 271] 276)
                      (.stop [199, 275, 278, 250, 254] 228))
                    (.stop [171, 177, 218, 197, 239, 242, 255, 271] 276)))
                (.stop [167, 179, 214, 254, 255, 258, 271] 272))))
          (.fork [] 66
            (.fork [] 143
              (.fork [154, 155] 159
                (.stop [157, 158, 210, 199, 217, 169, 234, 235, 242, 223] 229)
                (.stop [175, 218, 219, 198, 267, 278, 254, 258] 240))
              (.fork [] 159
                (.fork [157, 158, 210, 211, 191] 6
                  (.fork [] 146
                    (.stop [234, 223, 251, 267] 276)
                    (.stop [171, 177, 218, 197, 239, 242, 255, 271] 276))
                  (.fork [] 146
                    (.stop [234, 223, 251, 267] 276)
                    (.stop [171, 177, 218, 197, 239, 242, 255, 271] 276)))
                (.stop [167, 179, 254, 173, 230] 236)))
            (.fork [115, 137] 143
              (.fork [154, 155] 159
                (.stop [210, 211, 199, 274, 275, 278, 242] 252)
                (.stop [175, 218, 219, 198, 267, 278, 254, 258] 240))
              (.fork [] 159
                (.fork [158, 210, 211, 191] 6
                  (.fork [] 146
                    (.fork [] 147
                      (.stop [155, 239, 242, 255, 271] 276)
                      (.stop [199, 275, 278, 250, 254] 228))
                    (.stop [171, 177, 218, 197, 239, 242, 255, 271] 276))
                  (.fork [] 146
                    (.fork [] 147
                      (.stop [155, 239, 242, 255, 271] 276)
                      (.stop [199, 275, 278, 250, 254] 228))
                    (.stop [171, 177, 218, 197, 239, 242, 255, 271] 276)))
                (.stop [167, 179, 214, 254, 255, 258, 271] 272)))))
        (.fork [95, 138, 113] 22
          (.fork [] 143
            (.fork [154] 159
              (.stop [158, 210, 211, 199, 217, 169, 235, 238, 251, 267] 276)
              (.stop [175, 218, 258, 198, 238] 264))
            (.fork [] 159
              (.fork [157, 158, 210, 211, 191] 6
                (.fork [] 146
                  (.stop [234, 223, 251, 267] 276)
                  (.stop [171, 218, 258, 275, 266, 270] 228))
                (.fork [] 146
                  (.stop [234, 223, 251, 267] 276)
                  (.stop [171, 218, 258, 275, 266, 270] 228)))
              (.stop [167, 214, 254, 190, 230] 264)))
          (.fork [] 143
            (.fork [154] 159
              (.stop [158, 210, 211, 199, 217, 169, 235, 238, 251, 267] 276)
              (.stop [175, 218, 258, 198, 238] 264))
            (.fork [] 159
              (.fork [157, 158, 210, 211, 191] 6
                (.fork [] 146
                  (.stop [234, 223, 251, 267] 276)
                  (.stop [171, 218, 258, 275, 266, 270] 228))
                (.fork [] 146
                  (.stop [234, 223, 251, 267] 276)
                  (.stop [171, 218, 258, 275, 266, 270] 228)))
              (.stop [167, 214, 254, 190, 230] 264)))))))⟩

private def group9_1 : Group := ⟨0x1011600021228000216681660288000020660166828800020688068800000,
  (.fork [0, 1, 2, 36, 56, 37, 57, 38, 6, 7, 10, 11, 22, 23, 26, 27] 62
    (.fork [61, 63, 70, 71] 79
      (.fork [78, 91, 93] 103
        (.fork [] 102
          (.fork [107] 142
            (.stop [143, 150, 227, 230, 267, 269, 186, 195] 200)
            (.fork [] 158
              (.stop [206, 187, 203, 193, 145, 147, 198, 266, 189, 222, 227] 228)
              (.fork [163, 179, 169, 145, 147, 174, 165] 182
                (.stop [183, 195] 196)
                (.stop [187, 203, 198, 266, 222, 227] 228))))
          (.fork [115] 142
            (.stop [143, 150, 226, 227, 230, 235, 265, 273, 191, 194] 185)
            (.fork [] 158
              (.stop [206, 187, 203, 193, 145, 147, 198, 266, 189, 222, 227] 228)
              (.fork [163, 179, 169, 145, 147, 174, 165] 182
                (.stop [183, 195] 196)
                (.stop [187, 203, 198, 266, 222, 227] 228)))))
        (.fork [111, 119, 106] 142
          (.stop [143, 150, 226, 235, 273, 194, 183, 187] 188)
          (.fork [] 158
            (.stop [206, 187, 201, 203, 270, 271, 193, 243, 262] 233)
            (.fork [163, 177, 179, 169, 147] 182
              (.stop [183, 195] 196)
              (.stop [187, 270, 271, 243, 262] 233)))))
      (.stop [87, 99, 82] 88))
    (.fork [] 78
      (.fork [79, 126, 107] 63
        (.fork [110] 67
          (.fork [66, 115] 142
            (.fork [143, 150, 151] 159
              (.fork [] 158
                (.stop [206, 246, 263, 273] 192)
                (.fork [171, 173, 178] 183
                  (.stop [182, 195, 274, 234, 247, 227, 240, 252] 96)
                  (.stop [191, 199] 200)))
              (.stop [167, 179, 162] 168))
            (.fork [] 158
              (.stop [206, 246, 263, 269] 184)
              (.fork [163, 177, 179, 169, 147] 182
                (.stop [183, 195] 196)
                (.stop [187, 270, 226, 235, 240, 247, 256] 96))))
          (.fork [95, 97, 98, 119, 89] 142
            (.fork [143, 150, 151] 159
              (.fork [] 158
                (.stop [163, 206, 246, 247, 254, 263] 268)
                (.fork [171, 173] 183
                  (.stop [182, 195, 274, 234, 242] 225)
                  (.stop [191, 199] 200)))
              (.stop [167, 179, 162] 168))
            (.fork [] 158
              (.stop [206, 246, 263, 269] 184)
              (.fork [163, 177, 179, 169, 147] 182
                (.stop [183, 195] 196)
                (.stop [187, 270, 226, 235] 240)))))
        (.fork [87, 97, 99, 93, 66, 115] 142
          (.fork [143, 150, 151] 159
            (.fork [] 158
              (.stop [206, 246, 263, 273] 192)
              (.fork [171, 173] 183
                (.stop [182, 195, 274, 234, 242] 225)
                (.stop [191, 199] 200)))
            (.stop [167, 179, 162] 168))
          (.fork [] 158
            (.stop [206, 246, 263, 269] 184)
            (.fork [163, 177, 179, 169, 147] 182
              (.stop [183, 195] 196)
              (.stop [187, 270, 226, 235] 240)))))
      (.fork [83, 97, 99, 89, 65, 67, 94, 85] 102
        (.fork [115, 118] 142
          (.fork [141, 143, 150] 159
            (.fork [] 158
              (.stop [206, 195, 202, 190, 266, 222, 227] 228)
              (.fork [171, 173] 183
                (.stop [266, 222, 227] 228)
                (.stop [191, 199] 200)))
            (.stop [167, 179, 162] 168))
          (.fork [] 158
            (.stop [206, 187, 201, 203, 193, 235, 242, 271] 272)
            (.stop [163, 179, 169, 234, 235, 145, 147, 174, 223, 265, 267, 273, 165, 191] 200)))
        (.fork [107] 103
          (.fork [] 142
            (.fork [141, 143, 150] 159
              (.fork [] 158
                (.stop [206, 195, 202, 190, 266, 222, 227] 228)
                (.fork [171, 173] 183
                  (.stop [266, 222, 227] 228)
                  (.stop [191, 199] 200)))
              (.stop [167, 179, 162] 168))
            (.fork [] 158
              (.stop [206, 187, 203, 270, 193, 226] 232)
              (.stop [163, 177, 179, 169, 234, 235, 242, 269, 145, 147, 186, 195, 198, 223] 264)))
          (.fork [119] 142
            (.fork [143, 150, 151] 159
              (.fork [] 158
                (.stop [206, 195, 274, 275, 242, 262] 225)
                (.fork [171, 173] 183
                  (.stop [182, 195, 274, 275, 242, 262] 225)
                  (.stop [191, 199] 200)))
              (.stop [167, 179, 162] 168))
            (.fork [] 158
              (.stop [206, 187, 203, 270, 193, 226] 232)
              (.stop [163, 177, 179, 169, 235, 242, 269, 147, 186, 195, 198] 180)))))))⟩

private def group9_2 : Group := ⟨0x1000201161468011616680668688001161668166868800660688068800000,
  (.fork [0, 1, 2, 36, 56, 37, 57, 38, 39, 58, 59, 6, 7, 10, 22, 26, 27] 62
    (.fork [63, 70] 79
      (.stop [78, 91, 93, 130, 138] 116)
      (.stop [87, 99, 82] 88))
    (.fork [] 78
      (.stop [79, 126, 107, 123, 133, 85, 110, 113, 117] 64)
      (.stop [83, 99, 134, 89, 106, 115, 67, 103] 116)))⟩

private theorem rep9 : ∀ Q E, ¬ System (paint (15, 51, 60)) Q E :=
  check_sound (g := group9_0) (gs := [group9_1, group9_2]) (by decide +kernel)

-- Pins (15, 51, 85)
private def group10_0 : Group := ⟨0x11000120660010610081000600000020008000020000040080000000000,
  (.fork [1, 2, 3, 37, 38, 39, 81, 82, 83, 26, 27, 70, 71, 126, 127, 115] 146
    (.fork [151] 227
      (.fork [226, 253, 255] 15
        (.fork [] 182
          (.stop [183, 207, 279, 269, 273, 197, 212, 45, 153] 188)
          (.fork [263, 268, 269, 273] 147
            (.fork [153] 7
              (.stop [45, 47, 190, 211] 212)
              (.stop [166, 210, 211, 212, 45] 188))
            (.stop [198, 209, 211, 212, 44, 45, 165, 181, 228, 230, 110, 220] 100)))
        (.fork [] 182
          (.stop [183, 207, 279, 269, 273, 197, 212, 45, 153] 188)
          (.fork [263, 268, 269, 273] 147
            (.fork [153] 7
              (.stop [45, 47, 190, 211] 212)
              (.stop [166, 210, 211, 212, 45] 188))
            (.stop [198, 209, 211, 212, 44, 45, 165, 181, 228, 230, 110, 220] 100))))
      (.stop [243, 273, 275, 234, 261, 181, 183, 197, 238, 264, 101] 220))
    (.fork [] 182
      (.fork [181, 183, 207] 10
        (.fork [] 147
          (.fork [153, 155] 23
            (.fork [44] 159
              (.fork [] 163
                (.stop [254, 255, 279, 243] 272)
                (.fork [] 15
                  (.fork [] 222
                    (.stop [227, 243, 247, 275] 276)
                    (.stop [235, 238, 275, 220, 264] 100))
                  (.fork [] 31
                    (.fork [] 222
                      (.stop [227, 243, 247, 275] 276)
                      (.stop [235, 238, 275, 220, 264] 100))
                    (.fork [] 222
                      (.stop [227, 243, 247, 275] 276)
                      (.stop [235, 238, 275, 220, 264] 100)))))
              (.stop [167, 254, 255, 279, 243] 272))
            (.fork [] 222
              (.stop [227, 243, 247, 275] 276)
              (.stop [235, 238, 275, 220, 264] 100)))
          (.stop [199, 274, 275, 278, 234] 244))
        (.fork [] 147
          (.fork [153, 155] 23
            (.fork [44] 159
              (.fork [] 163
                (.stop [254, 255, 279, 243] 272)
                (.fork [] 222
                  (.stop [227, 243, 247, 275] 276)
                  (.stop [235, 238, 275, 220, 264] 100)))
              (.stop [167, 254, 255, 279, 243] 272))
            (.fork [] 222
              (.stop [227, 243, 247, 275] 276)
              (.stop [235, 238, 275, 220, 264] 100)))
          (.stop [199, 274, 275, 278, 234] 244)))
      (.stop [195, 274, 275, 234, 247, 277, 209, 210, 216, 227, 241, 153, 200, 202, 188, 44, 47, 56, 167] 176)))⟩

private def group10_1 : Group := ⟨0x1000601041008001006600668088001141660164848801620608068800000,
  (.stop [0, 36, 80] 4)⟩

private theorem rep10 : ∀ Q E, ¬ System (paint (15, 51, 85)) Q E :=
  check_sound (g := group10_0) (gs := [group10_1]) (by decide +kernel)

-- Pins (15, 51, 92)
private def group11_0 : Group := ⟨0x11400160040001600601400400001001008000060000060080000000000,
  (.fork [1, 2, 3, 96, 37, 38, 39, 97, 98, 99, 26, 27, 69, 70, 73, 74] 102
    (.fork [103, 119, 120, 122, 136, 139, 108, 44] 143
      (.stop [154, 190, 191, 199, 274, 275, 238, 270] 229)
      (.fork [] 159
        (.fork [210, 211] 147
          (.stop [175, 218, 275, 278, 250] 264)
          (.stop [199, 274, 275, 278, 238] 249))
        (.fork [167, 177, 179, 254, 255] 11
          (.fork [] 187
            (.stop [215, 218, 275] 276)
            (.stop [203, 271] 272))
          (.fork [] 187
            (.stop [215, 218, 275] 276)
            (.stop [203, 271] 272)))))
    (.fork [115, 120, 122, 136, 139, 104, 40, 43] 23
      (.fork [44] 142
        (.fork [186, 187] 146
          (.fork [] 151
            (.stop [153, 178, 215, 166] 208)
            (.stop [203, 274, 275, 270, 253, 255, 277, 209, 165, 230, 237] 152))
          (.stop [195, 274, 275, 270, 253, 255, 277, 209, 165, 230, 237] 152))
        (.fork [] 158
          (.fork [206, 207] 146
            (.fork [] 163
              (.stop [179, 218, 255, 275] 276)
              (.fork [214, 189, 190, 166] 147
                (.stop [175, 218, 275, 278, 246] 260)
                (.stop [199, 274, 275, 278, 238] 249)))
            (.stop [195, 274, 275, 278, 234] 245))
          (.fork [163, 177, 179, 254, 255] 10
            (.fork [] 187
              (.stop [215, 218, 275] 276)
              (.stop [203, 271] 272))
            (.fork [] 187
              (.stop [215, 218, 275] 276)
              (.stop [203, 271] 272)))))
      (.fork [110] 142
        (.fork [187] 143
          (.stop [154, 155, 203, 274, 275, 238, 270] 229)
          (.stop [190, 211, 213, 254, 267] 268))
        (.fork [] 158
          (.fork [206, 207] 146
            (.fork [] 163
              (.stop [179, 218, 255, 275] 276)
              (.fork [214] 171
                (.fork [] 222
                  (.stop [247, 279, 265, 266, 270, 273, 197, 229] 152)
                  (.stop [227, 263] 269))
                (.stop [218, 275, 278, 246] 260)))
            (.stop [195, 274, 275, 278, 234] 245))
          (.fork [163, 177, 179, 254, 255] 10
            (.fork [] 187
              (.stop [215, 218, 275] 276)
              (.stop [203, 271] 272))
            (.fork [] 187
              (.stop [215, 218, 275] 276)
              (.stop [203, 271] 272)))))))⟩

private def group11_1 : Group := ⟨0x1001601101628011616080268688000160660066848801600608068800000,
  (.fork [0, 1, 2, 3, 36, 37, 38, 39, 97, 98, 99, 6, 7, 10, 11, 22, 23, 73, 74] 103
    (.fork [131] 62
      (.fork [82] 142
        (.fork [143, 150, 226, 227, 230, 265, 267, 191] 159
          (.stop [158, 171, 247] 256)
          (.stop [167, 215, 255] 276))
        (.fork [] 158
          (.fork [159, 207] 143
            (.stop [154, 175, 258, 259, 279, 238] 264)
            (.stop [167, 254, 255, 279, 230] 264))
          (.fork [163, 254, 255, 246] 146
            (.stop [147, 235, 238, 267, 277, 206, 214] 184)
            (.fork [171, 258] 182
              (.stop [207, 263] 276)
              (.stop [187, 215, 279, 266, 229, 237] 152)))))
      (.fork [] 102
        (.fork [125] 142
          (.fork [143, 150] 159
            (.stop [158, 171, 211, 259, 279, 246] 260)
            (.stop [167, 254, 255, 162, 230, 246, 263, 265, 277, 191] 213))
          (.fork [] 158
            (.fork [159, 207] 143
              (.stop [154, 175, 258, 259, 279, 238] 264)
              (.stop [167, 254, 255, 279, 226] 260))
            (.stop [163, 254, 255, 226, 261, 263, 277, 187] 213)))
        (.fork [107] 26
          (.fork [31] 142
            (.fork [143, 150] 159
              (.stop [158, 171, 210, 211, 259, 279, 191] 268)
              (.stop [167, 254, 255, 230, 265, 267, 277, 191] 213))
            (.fork [] 158
              (.stop [159, 206, 207, 187, 271, 278, 253, 257, 165, 173] 152)
              (.fork [163, 254, 255, 226] 146
                (.stop [147, 151, 195, 202, 215, 235, 238, 267] 276)
                (.fork [] 182
                  (.stop [207, 263] 276)
                  (.stop [187, 215, 271] 276)))))
          (.fork [] 66
            (.fork [] 142
              (.fork [143, 150] 159
                (.stop [158, 171, 210, 211, 259, 279, 191] 268)
                (.stop [167, 254, 255, 230, 265, 267, 277, 191] 213))
              (.fork [] 158
                (.stop [159, 206, 207, 187, 271, 278, 253, 257, 165, 173] 152)
                (.fork [163, 254, 255, 226] 182
                  (.stop [207, 263] 276)
                  (.stop [187, 215, 271] 276))))
            (.fork [115, 116] 142
              (.fork [143, 150] 159
                (.stop [158, 171, 210, 211, 259, 279, 191] 268)
                (.stop [167, 254, 255, 230, 265, 267, 277, 191] 213))
              (.fork [] 158
                (.stop [159, 206, 207, 187, 271, 278, 253, 257, 165, 173] 152)
                (.fork [163, 254, 255, 226] 146
                  (.stop [147, 235, 238, 265, 267, 277, 199, 209, 217] 172)
                  (.fork [] 182
                    (.stop [207, 263] 276)
                    (.stop [187, 215, 271] 276)))))))))
    (.fork [111, 135] 27
      (.fork [35, 55] 142
        (.fork [143, 150] 159
          (.stop [158, 171, 210, 211, 259, 279, 191] 268)
          (.fork [167, 254, 255, 230] 183
            (.stop [211, 267] 276)
            (.stop [191, 215, 271] 276)))
        (.fork [] 158
          (.stop [159, 206, 207, 187, 271, 278, 257, 173, 199] 216)
          (.fork [163, 254, 255] 146
            (.fork [151] 159
              (.stop [165, 210, 211, 279, 191] 268)
              (.fork [] 182
                (.stop [195, 202, 207, 271] 276)
                (.stop [187, 215, 271] 276)))
            (.fork [] 182
              (.stop [207, 279, 262, 224, 244] 81)
              (.stop [187, 215, 271] 276)))))
      (.fork [] 142
        (.fork [143, 150] 159
          (.stop [158, 171, 210, 211, 259, 279, 191] 268)
          (.fork [167, 254, 255, 230] 183
            (.stop [211, 267] 276)
            (.stop [191, 215, 271] 276)))
        (.fork [] 158
          (.stop [159, 206, 207, 187, 271, 278, 253, 257, 165, 173] 152)
          (.fork [163, 254, 255] 146
            (.fork [147] 159
              (.stop [165, 210, 211, 279, 191] 268)
              (.fork [] 182
                (.stop [183, 195] 196)
                (.stop [187, 215, 271] 276)))
            (.fork [] 182
              (.stop [207, 279, 262, 224, 244] 81)
              (.stop [187, 215, 271] 276)))))))⟩

private def group11_2 : Group := ⟨0x1010201161668011016681668288001161668066828801660688068800000,
  (.fork [0, 1, 2, 36, 96, 37, 38, 97, 98, 99, 6, 7, 10, 11, 22, 23, 26, 27, 69, 70] 102
    (.fork [101, 103, 127] 63
      (.fork [86] 67
        (.fork [] 142
          (.fork [143, 150] 159
            (.stop [158, 171, 258, 259, 234, 261, 263, 277, 195] 217)
            (.stop [167, 179, 162] 168))
          (.fork [] 158
            (.fork [157, 159] 143
              (.stop [230, 251, 222] 245)
              (.stop [167, 179, 255, 173, 238] 248))
            (.stop [163, 254, 255, 226, 261, 263, 277, 187] 213)))
        (.fork [119, 122] 142
          (.fork [143, 150] 159
            (.stop [158, 171, 258, 259, 234, 261, 263, 277, 195] 217)
            (.stop [167, 179, 162] 168))
          (.fork [] 158
            (.fork [157, 159] 143
              (.stop [230, 251, 222] 245)
              (.stop [167, 254, 255, 226, 263, 269, 277] 213))
            (.stop [163, 254, 255, 226, 263, 269, 277] 213))))
      (.fork [111, 123, 117, 94] 142
        (.fork [143, 150] 159
          (.stop [158, 171, 258, 259, 234, 263, 273, 277] 217)
          (.stop [167, 179, 162] 168))
        (.fork [] 158
          (.fork [157, 159] 143
            (.fork [] 147
              (.stop [238, 251, 222] 245)
              (.stop [175, 258, 259, 169, 234, 263, 273, 277] 217))
            (.stop [167, 179, 254, 173, 230] 236))
          (.stop [163, 254, 255, 226, 261, 263, 277, 187] 213))))
    (.stop [107, 115] 121))⟩

private def group11_3 : Group := ⟨0x1011601061668010616681668688001161668066868801660688068800000,
  (.fork [0, 1, 2, 3, 37, 97, 22, 23, 26, 27, 69, 70, 73, 74] 102
    (.stop [103, 111, 119] 121)
    (.stop [107, 115] 121))⟩

private theorem rep11 : ∀ Q E, ¬ System (paint (15, 51, 92)) Q E :=
  check_sound (g := group11_0) (gs := [group11_1, group11_2, group11_3]) (by decide +kernel)

-- Pins (15, 51, 195)
private def group12_0 : Group := ⟨0x11001100660000010081008088000001008100840000440000000000000,
  (.fork [0, 1, 3, 36, 37, 39, 220, 221, 222, 223, 78, 79, 102, 103, 142, 143, 146, 147, 158, 159, 182, 183] 6
    (.fork [] 7
      (.fork [45, 47, 191] 63
        (.fork [74, 75, 231] 11
          (.stop [53, 119, 199, 201, 243] 272)
          (.stop [95, 175, 258, 241, 176, 200, 203, 59, 196] 53))
        (.fork [111, 270] 10
          (.fork [] 11
            (.fork [53, 199, 201] 67
              (.stop [75, 239] 240)
              (.stop [119, 121, 243] 272))
            (.fork [175] 67
              (.stop [75, 239, 241, 176, 200, 203, 59, 196] 53)
              (.fork [95, 258] 27
                (.fork [55] 15
                  (.stop [97, 177] 240)
                  (.stop [57, 121, 201] 240))
                (.stop [119, 121, 199, 201] 240))))
          (.fork [171] 66
            (.fork [235] 26
              (.fork [] 27
                (.fork [52, 55] 15
                  (.stop [177, 240, 74, 95] 96)
                  (.stop [57, 121, 201] 240))
                (.stop [199, 201, 240, 74, 119] 121))
              (.stop [195, 200, 201, 240, 74, 123, 116, 52, 55, 56, 95] 96))
            (.fork [91, 258] 26
              (.fork [] 27
                (.fork [55] 15
                  (.stop [97, 177] 240)
                  (.stop [57, 121, 201] 240))
                (.stop [199, 201, 240, 74, 119] 121))
              (.stop [115, 121, 195, 201] 240)))))
      (.fork [167] 63
        (.fork [74, 75, 231] 11
          (.stop [53, 55, 119, 199, 274, 241, 176, 200, 202, 58, 188] 45)
          (.stop [95, 175, 177, 243] 256))
        (.fork [87, 254] 23
          (.fork [47] 10
            (.fork [] 11
              (.fork [53, 55, 199] 15
                (.stop [97, 177, 243, 272, 117] 236)
                (.fork [57, 201] 67
                  (.stop [75, 239] 240)
                  (.stop [119, 121, 243] 272)))
              (.fork [175, 177] 31
                (.fork [] 67
                  (.stop [75, 239] 240)
                  (.stop [95, 97, 243] 256))
                (.fork [] 67
                  (.stop [75, 239] 240)
                  (.stop [95, 97, 243] 256))))
            (.fork [171, 176, 177] 31
              (.fork [] 66
                (.stop [235, 240, 74, 99, 123, 92, 116] 52)
                (.stop [91, 97, 243] 256))
              (.fork [59, 52] 66
                (.stop [235, 240, 74, 95] 97)
                (.stop [91, 97, 243] 256))))
          (.fork [111, 191] 10
            (.fork [] 11
              (.fork [53, 199, 201] 15
                (.stop [97, 243, 272, 117] 236)
                (.fork [] 67
                  (.stop [75, 239] 240)
                  (.stop [119, 121, 243] 272)))
              (.fork [175, 177] 67
                (.stop [75, 239] 240)
                (.stop [95, 97, 243] 256)))
            (.fork [171, 177] 66
              (.stop [235, 240, 74, 99, 123, 92, 116] 52)
              (.stop [91, 97, 243] 256))))))
    (.fork [163] 62
      (.fork [227] 10
        (.fork [] 11
          (.fork [53, 55, 199] 67
            (.stop [75, 239, 241, 176, 200, 202, 58, 188] 45)
            (.fork [119, 274] 22
              (.fork [] 23
                (.fork [44, 47] 15
                  (.stop [177, 240, 73, 87] 96)
                  (.stop [57, 121, 201] 240))
                (.stop [191, 201, 240, 73, 111] 121))
              (.stop [187, 200, 201, 240, 73, 122, 108, 44, 47, 56, 87] 96)))
          (.fork [175, 176, 177] 67
            (.stop [75, 239] 240)
            (.stop [95, 258, 240, 73, 98, 84, 45, 47, 111, 120, 123, 59, 116] 53)))
        (.fork [171, 176, 177] 66
          (.fork [235, 240, 73, 74] 7
            (.stop [45, 47, 111, 120, 123, 59, 116] 53)
            (.stop [87, 99, 92, 53, 55, 119, 120, 122, 58, 108] 45))
          (.stop [91, 258, 240, 73, 74, 98, 84, 45, 47, 111, 120, 123, 59, 116] 53)))
      (.fork [83, 254] 22
        (.fork [] 10
          (.fork [] 11
            (.fork [53, 55, 199] 67
              (.stop [75, 239, 241, 176, 200, 202, 58, 188] 45)
              (.fork [119, 274] 23
                (.fork [47] 15
                  (.stop [97, 177] 240)
                  (.stop [57, 121, 201] 240))
                (.stop [191, 201, 240, 73, 111] 121)))
            (.fork [175, 177] 67
              (.stop [75, 239] 240)
              (.stop [95, 97, 243] 256)))
          (.fork [171, 176, 177] 66
            (.stop [235, 240, 73, 74, 99, 92, 53, 55, 119, 120, 122, 58, 108] 45)
            (.stop [91, 97, 243] 256)))
        (.fork [107, 187] 10
          (.fork [] 11
            (.fork [53, 199, 201] 15
              (.stop [97, 243, 272, 117] 236)
              (.fork [] 67
                (.stop [75, 239] 240)
                (.stop [119, 121, 243] 272)))
            (.fork [175, 177] 67
              (.stop [75, 239] 240)
              (.stop [95, 97, 243] 256)))
          (.fork [171, 177] 66
            (.stop [235, 240, 74, 99, 123, 92, 116] 52)
            (.stop [91, 97, 243] 256))))))⟩

private def group12_1 : Group := ⟨0x1011601161000011606680660600001160660066028801220688068800000,
  (.fork [0, 1, 2, 36, 37, 38, 220, 221, 222, 6, 10, 22, 26, 62, 66, 182] 78
    (.fork [126, 127, 245, 247, 107, 115] 79
      (.fork [] 142
        (.stop [150, 171, 195, 219, 275] 276)
        (.stop [163, 187, 215, 271] 276))
      (.fork [] 15
        (.fork [] 142
          (.stop [150, 171, 195, 219, 275] 276)
          (.stop [163, 187, 215, 271] 276))
        (.fork [] 142
          (.stop [150, 171, 195, 219, 275] 276)
          (.stop [163, 187, 215, 271] 276))))
    (.fork [83, 91] 102
      (.fork [127, 263] 103
        (.fork [] 142
          (.fork [150, 195] 158
            (.stop [207, 247] 276)
            (.stop [171, 219, 259] 276))
          (.fork [187] 158
            (.stop [207, 247] 276)
            (.stop [163, 215, 255] 276)))
        (.fork [] 15
          (.fork [] 142
            (.fork [150, 195] 158
              (.stop [207, 247] 276)
              (.stop [171, 219, 259] 276))
            (.fork [187] 158
              (.stop [207, 247] 276)
              (.stop [163, 215, 255] 276)))
          (.fork [] 142
            (.fork [150, 195] 158
              (.stop [207, 247] 276)
              (.stop [171, 219, 259] 276))
            (.fork [187] 158
              (.stop [207, 247] 276)
              (.stop [163, 215, 255] 276)))))
      (.fork [107, 115, 135] 15
        (.fork [] 142
          (.fork [150, 195, 275] 158
            (.stop [207, 247] 276)
            (.stop [171, 219, 259] 276))
          (.fork [187, 271] 158
            (.stop [207, 247] 276)
            (.stop [163, 215, 255] 276)))
        (.fork [] 142
          (.fork [150, 195, 275] 158
            (.stop [207, 247] 276)
            (.stop [171, 219, 259] 276))
          (.fork [187, 271] 158
            (.stop [207, 247] 276)
            (.stop [163, 215, 255] 276))))))⟩

private def group12_2 : Group := ⟨0x1000600061660011616601668688001161668166868801660688068800000,
  (.stop [0, 1, 36, 37, 220, 6, 10, 22, 26, 62, 66, 78, 83, 91, 96, 102, 107, 115, 120, 132, 136] 56)⟩

private theorem rep12 : ∀ Q E, ¬ System (paint (15, 51, 195)) Q E :=
  check_sound (g := group12_0) (gs := [group12_1, group12_2]) (by decide +kernel)

-- Pins (15, 51, 197)
private def group13_0 : Group := ⟨0x11000100400010604001400208001060400140020800040208000000000,
  (.fork [0, 2, 37, 38, 39, 224, 225, 227, 23, 63, 70, 71, 143, 150, 151] 103
    (.fork [129, 131] 7
      (.fork [47] 83
        (.fork [253, 255] 15
          (.fork [99] 10
            (.fork [] 11
              (.fork [] 51
                (.fork [] 183
                  (.stop [211, 214, 271] 276)
                  (.stop [191, 268, 271, 277, 206, 209, 217, 218, 250, 258, 192, 237, 31, 123, 196] 116))
                (.fork [138, 116] 183
                  (.stop [211, 214, 271] 276)
                  (.fork [191, 271, 277, 206, 209, 250] 26
                    (.fork [] 147
                      (.stop [175, 239] 256)
                      (.stop [199, 217, 258] 272))
                    (.stop [195, 217, 258] 272))))
              (.fork [93, 119, 136] 26
                (.stop [31, 122, 269, 271, 277, 190] 208)
                (.fork [] 31
                  (.fork [] 183
                    (.stop [211, 214, 271] 276)
                    (.stop [191, 271, 277, 206, 218] 192))
                  (.stop [122, 269, 271, 277, 190] 208))))
            (.fork [90, 126] 11
              (.fork [] 26
                (.fork [31] 107
                  (.stop [269, 271, 277, 190] 208)
                  (.fork [123, 116] 158
                    (.stop [207, 214, 271] 276)
                    (.fork [171, 173] 183
                      (.stop [211, 214, 271] 276)
                      (.stop [191, 199, 219, 271] 276))))
                (.fork [115, 116] 158
                  (.stop [207, 214, 271] 276)
                  (.fork [171, 173] 183
                    (.stop [211, 214, 271] 276)
                    (.stop [191, 199, 219, 271] 276))))
              (.stop [93, 119, 112, 31, 122, 269, 271, 277, 190] 208)))
          (.fork [179] 31
            (.fork [30] 102
              (.fork [] 10
                (.fork [] 183
                  (.stop [211, 214, 271] 276)
                  (.stop [191, 271, 277, 206, 218] 192))
                (.fork [] 183
                  (.stop [211, 214, 271] 276)
                  (.stop [191, 271, 277, 206, 218] 192)))
              (.fork [115, 116] 11
                (.fork [173] 183
                  (.stop [211, 214, 271] 276)
                  (.stop [191, 199, 219, 271] 276))
                (.fork [] 183
                  (.stop [211, 214, 271] 276)
                  (.stop [191, 271, 277, 206, 218] 192))))
            (.stop [59, 218, 219, 279, 202] 269)))
        (.stop [134, 269, 271, 190, 211, 213, 255] 276))
      (.stop [87, 253, 255, 166, 210, 211, 279, 191] 269))
    (.fork [111, 269, 271, 190, 209, 211] 7
      (.fork [47, 213, 252, 255, 276, 125, 126, 129, 250] 10
        (.fork [] 15
          (.fork [179] 26
            (.fork [31, 203, 196, 197, 172] 67
              (.stop [95, 239] 256)
              (.stop [119, 137, 258] 272))
            (.stop [115, 136, 137, 218, 258] 272))
          (.stop [99, 136, 138, 57, 112] 28))
        (.stop [91, 136, 138, 112, 31, 56, 179, 203, 196, 197, 117, 172] 92))
      (.stop [167, 252, 255, 276, 86] 128)))⟩

private def group13_1 : Group := ⟨0x1010601161248011012680668680001141268026848001620480068800000,
  (.fork [0, 1, 2, 3, 36, 37, 39, 224, 225, 226, 227, 7, 10, 11, 26, 27, 150, 151] 158
    (.fork [159, 163, 165, 228, 230, 247, 248, 130, 131, 154, 175] 66
      (.stop [67, 235] 236)
      (.fork [] 23
        (.stop [190, 199, 267, 272, 114] 260)
        (.fork [111, 106, 115] 15
          (.fork [] 182
            (.stop [183, 263] 264)
            (.stop [195, 219, 275] 276))
          (.fork [] 182
            (.stop [183, 263] 264)
            (.stop [195, 219, 275] 276)))))
    (.fork [171] 182
      (.fork [183, 187, 260, 263] 66
        (.fork [67, 235] 79
          (.stop [130, 131, 266, 229, 251, 277, 188, 218, 35] 200)
          (.fork [95, 259] 63
            (.stop [230, 237, 249] 173)
            (.fork [87, 253] 103
              (.stop [131, 277, 218, 197, 153, 166] 173)
              (.stop [119, 139, 266, 277, 218, 229, 166, 173] 196))))
        (.fork [115] 78
          (.stop [79, 83, 85, 229, 230, 264, 108] 188)
          (.stop [91, 139, 259, 277, 218, 197, 200, 33, 153] 188)))
      (.fork [195, 216, 219] 15
        (.fork [] 63
          (.fork [74, 229, 230] 79
            (.stop [130, 131, 119, 275, 278, 249, 253] 164)
            (.stop [95, 258, 259, 237, 249] 173))
          (.fork [] 79
            (.fork [78, 130, 131] 66
              (.stop [67, 119, 235, 275, 278, 249, 250, 253, 165, 237] 152)
              (.stop [91, 259, 279, 260, 272] 112))
            (.fork [87, 255, 82] 66
              (.fork [67, 95, 235] 103
                (.stop [131, 279, 266, 237, 249] 173)
                (.stop [119, 139, 275] 276))
              (.fork [91] 102
                (.stop [103, 107, 108, 263, 276, 35, 138, 117, 121] 72)
                (.stop [115, 139, 275] 276)))))
        (.fork [] 31
          (.fork [33, 202] 143
            (.fork [154, 228, 230] 79
              (.stop [130, 111, 123, 106, 113, 117] 64)
              (.stop [87, 253, 255, 212, 135, 279, 260, 272, 274, 113, 236] 64))
            (.fork [190] 159
              (.fork [173] 43
                (.fork [] 63
                  (.stop [74, 230, 239, 256, 272, 94, 118] 128)
                  (.fork [] 79
                    (.stop [130, 131, 251, 279, 111, 123, 260, 113, 117] 64)
                    (.stop [87, 134, 135, 255, 279, 110] 264)))
                (.fork [213, 252] 63
                  (.stop [74, 75, 99, 230, 239] 256)
                  (.stop [86, 130, 131, 134, 106, 123, 113, 117] 64)))
              (.fork [167, 252, 255] 63
                (.stop [74, 230, 248, 130, 131, 279, 119] 272)
                (.stop [86, 130, 131, 279, 111, 123, 260, 113, 117] 64))))
          (.fork [58] 63
            (.fork [74, 75, 230] 79
              (.stop [87, 99, 130, 131, 259, 279, 119] 272)
              (.stop [95, 258, 259, 237, 249] 173))
            (.fork [] 79
              (.fork [78, 130, 131] 66
                (.stop [67, 119, 275, 278, 249, 250, 252, 253, 256, 265, 97, 122, 165, 188] 108)
                (.stop [91, 259, 279, 260, 272] 112))
              (.stop [87, 135, 255, 279, 260, 272, 274, 113, 67, 118, 266, 237, 249] 173)))))))⟩

private def group13_2 : Group := ⟨0x1001601161648011616681668488000121668166868801660688068800000,
  (.fork [0, 1, 2, 36, 37, 39, 224, 225, 226, 227, 7, 10, 11, 23, 26, 27, 63, 70, 143] 79
    (.fork [78, 91, 93] 103
      (.fork [] 159
        (.fork [158, 250] 146
          (.stop [147, 235] 236)
          (.stop [171, 173, 239] 256))
        (.fork [167, 162] 146
          (.stop [147, 175, 176, 235, 238, 265, 191, 199, 200, 212, 216] 56)
          (.fork [171, 176, 258] 183
            (.stop [182, 195, 197, 238] 264)
            (.stop [191, 212, 186, 195, 200, 216] 56))))
      (.fork [111, 119, 120, 269, 271, 190, 209, 211, 167, 182, 255, 276, 132, 162] 15
        (.stop [177, 179, 203, 173] 197)
        (.fork [59] 146
          (.stop [147, 175, 177, 203] 216)
          (.stop [171, 195] 216))))
    (.fork [87, 253, 255, 82, 91, 96, 166, 210, 211, 158, 191, 271, 276, 132, 186] 31
      (.stop [203, 193, 197] 144)
      (.fork [59] 146
        (.stop [147, 199, 201, 217] 176)
        (.stop [171, 195] 216))))⟩

private def group13_3 : Group := ⟨0x1011601061648001616681268688001161668166868801660688068800000,
  (.fork [0, 1, 2, 36, 37, 39, 224, 225, 227, 7, 10, 23, 26, 27, 63, 70, 143, 150, 151] 79
    (.stop [78, 91, 93, 130, 131, 111, 119, 120, 269, 271, 190, 203, 211, 274, 278, 197, 238] 248)
    (.fork [87, 82, 91, 96] 103
      (.fork [102, 115, 131, 136] 31
        (.fork [] 159
          (.stop [158, 171, 210, 211, 259, 279, 191] 269)
          (.stop [167, 162, 171, 259, 250, 265, 267, 277, 191] 213))
        (.fork [58] 159
          (.stop [158, 171, 210, 211, 259, 279, 191] 269)
          (.stop [167, 214, 215, 162, 171, 190, 259, 267] 276)))
      (.stop [111, 132, 106, 115, 120, 136] 56)))⟩

private theorem rep13 : ∀ Q E, ¬ System (paint (15, 51, 197)) Q E :=
  check_sound (g := group13_0) (gs := [group13_1, group13_2, group13_3]) (by decide +kernel)

-- Pins (15, 51, 204)
private def group14_0 : Group := ⟨0x10001000200000600080008400000060008000840000600000000000000,
  (.fork [3, 36, 37, 38, 39, 240, 241, 243, 74, 154] 7
    (.fork [] 11
      (.fork [53, 55] 103
        (.fork [102, 131] 91
          (.fork [257, 259] 183
            (.stop [211, 218, 275] 276)
            (.stop [199, 272, 275, 277, 205, 206, 262, 232, 233, 112, 168] 48))
          (.stop [138, 273, 275, 198, 211, 217, 259] 276))
        (.stop [119, 273, 275, 198, 211, 217, 256, 259, 276, 125, 126, 182, 262, 232, 233, 88, 192] 48))
      (.fork [] 79
        (.fork [78, 130, 131] 23
          (.fork [] 27
            (.fork [55] 91
              (.stop [257, 259, 174, 211, 218, 275] 276)
              (.fork [138, 273, 275] 10
                (.fork [49] 159
                  (.stop [211, 217, 259] 276)
                  (.stop [175, 259, 277, 205, 206, 246, 193] 233))
                (.fork [89, 233, 234] 158
                  (.stop [159, 175, 207, 259] 276)
                  (.stop [171, 247] 257))))
            (.stop [119, 273, 275, 198, 209, 211, 278, 175] 257))
          (.fork [] 27
            (.fork [55] 91
              (.stop [257, 259, 174, 211, 218, 275] 276)
              (.fork [138, 273, 275] 10
                (.fork [49] 159
                  (.stop [211, 217, 259] 276)
                  (.stop [175, 259, 277, 205, 206, 246, 193] 233))
                (.fork [89, 233, 234] 158
                  (.stop [159, 175, 207, 259] 276)
                  (.stop [171, 247] 257))))
            (.stop [119, 273, 275, 198, 209, 211, 278, 175] 257)))
        (.fork [95, 257, 259, 174, 211, 158] 10
          (.stop [49, 51, 218, 272, 275, 276, 125, 126, 246, 113] 232)
          (.stop [169, 232, 234, 244, 126, 127, 279, 272, 273, 112, 216] 49))))
    (.fork [] 79
      (.fork [78, 130, 131] 23
        (.fork [] 27
          (.fork [52, 55] 91
            (.stop [257, 259, 174, 211, 218, 275] 276)
            (.fork [138, 273, 275] 10
              (.fork [49] 159
                (.stop [211, 217, 259] 276)
                (.stop [175, 259, 277, 205, 206, 246, 193] 233))
              (.fork [89, 233, 234] 159
                (.stop [158, 171, 247] 257)
                (.stop [175, 259, 277, 205] 244))))
          (.stop [119, 273, 275, 198, 209, 211, 278, 257, 172, 216] 52))
        (.fork [] 27
          (.fork [52, 55] 91
            (.stop [257, 259, 174, 211, 218, 275] 276)
            (.fork [138, 273, 275] 10
              (.fork [49] 159
                (.stop [211, 217, 259] 276)
                (.stop [175, 259, 277, 205, 206, 246, 193] 233))
              (.fork [89, 233, 234] 159
                (.stop [158, 171, 247] 257)
                (.stop [175, 259, 277, 205] 244))))
          (.stop [119, 273, 275, 198, 209, 211, 278, 257, 172, 216] 52)))
      (.fork [] 11
        (.fork [53, 55] 103
          (.fork [102, 131] 91
            (.fork [257, 259] 159
              (.stop [211, 218, 275] 276)
              (.fork [] 183
                (.stop [211, 218, 275] 276)
                (.stop [199, 272, 275, 277, 205, 206, 262, 232, 233, 112, 168] 48)))
            (.stop [138, 273, 275, 198, 211, 217, 259] 276))
          (.stop [119, 273, 275, 198, 211, 217, 256, 259, 276, 125, 126, 182, 262, 232, 233, 88, 192] 48))
        (.fork [95, 257, 259, 174, 211, 158] 10
          (.stop [49, 51, 218, 272, 275, 276, 125, 126, 246, 113] 232)
          (.stop [169, 232, 234, 244, 126, 127, 279, 272, 273, 112, 216] 49)))))⟩

private def group14_1 : Group := ⟨0x1001600160468011216601660288001101660166028801060688068800000,
  (.fork [0, 1, 2, 36, 37, 38, 240, 241, 6, 10, 22, 26, 69, 70, 149, 150] 78
    (.fork [] 102
      (.fork [] 158
        (.stop [206, 187, 195] 201)
        (.stop [163, 171] 177))
      (.stop [107, 115] 121))
    (.stop [83, 91] 97))⟩

private def group14_2 : Group := ⟨0x1011601160668011416681668688001161668166868801660688068800000,
  (.fork [0, 1, 2, 3, 36, 240, 6, 7, 10, 11, 69, 70, 73, 74] 78
    (.stop [79, 87, 95] 97)
    (.stop [83, 91] 97))⟩

private theorem rep14 : ∀ Q E, ¬ System (paint (15, 51, 204)) Q E :=
  check_sound (g := group14_0) (gs := [group14_1, group14_2]) (by decide +kernel)

-- Pins (15, 51, 212)
private def group15_0 : Group := ⟨0x11001040660010006080040680000100608040060000400008000000000,
  (.fork [0, 1, 2, 3, 37, 39, 252, 253, 254, 255, 22, 23] 62
    (.fork [70, 225, 226] 182
      (.fork [181, 183] 143
        (.stop [228, 230, 220, 103, 111, 267] 268)
        (.fork [191, 268, 271] 63
          (.stop [230, 264, 101] 220)
          (.fork [110, 101, 102, 223, 248, 249] 26
            (.stop [193, 195, 235, 236, 237, 256, 92, 196] 52)
            (.fork [115, 116, 117] 11
              (.fork [] 147
                (.stop [146, 235] 237)
                (.stop [199, 274, 193] 232))
              (.stop [95, 257, 258, 173, 233] 144)))))
      (.stop [187, 268, 271, 260, 101, 103, 109, 230, 265, 181] 220))
    (.fork [] 102
      (.fork [101, 103] 63
        (.fork [74, 229, 230] 27
          (.fork [52] 79
            (.fork [249] 147
              (.stop [198, 267, 269] 188)
              (.stop [175, 239] 257))
            (.stop [95, 258, 237, 198, 267, 269] 188))
          (.fork [119, 112] 183
            (.fork [181, 182, 222] 146
              (.stop [147, 235] 236)
              (.stop [195, 197, 239] 272))
            (.stop [191, 267] 269)))
        (.fork [111, 135, 269, 271] 142
          (.fork [150, 226] 143
            (.stop [230, 265, 181] 220)
            (.fork [190, 181, 182, 223, 248, 249] 26
              (.stop [113, 115, 235, 236, 256, 92, 116] 52)
              (.fork [195, 196, 197] 67
                (.fork [239, 232, 115] 51
                  (.stop [52, 175] 216)
                  (.stop [137, 257, 92] 172))
                (.stop [119, 274, 113] 232))))
          (.stop [186, 183, 189, 230] 264)))
      (.fork [107, 135, 269, 271] 142
        (.stop [226, 261, 181, 183, 189, 230, 264, 101] 220)
        (.fork [186, 181, 183, 189, 230, 264, 101, 154, 166, 222] 11
          (.fork [53, 55, 199, 192] 15
            (.fork [] 66
              (.stop [235, 236, 95, 119] 136)
              (.stop [115, 117, 239] 272))
            (.fork [] 66
              (.stop [235, 236, 95, 119] 136)
              (.stop [115, 117, 239] 272)))
          (.stop [175, 256, 258, 236, 116, 119, 136, 199] 216)))))⟩

private def group15_1 : Group := ⟨0x1011601061408001616601628408001061060126808801260680068800000,
  (.fork [0, 1, 2, 3, 36, 37, 38, 39, 252, 253, 254, 255, 10, 11, 26, 27] 66
    (.fork [65, 67] 79
      (.fork [85, 130, 249, 250, 119] 23
        (.fork [35] 15
          (.fork [177, 179, 173] 146
            (.fork [] 187
              (.stop [190, 267] 269)
              (.stop [203, 275, 198] 264))
            (.stop [170, 246, 157] 220))
          (.fork [] 147
            (.fork [155] 187
              (.stop [190, 267] 269)
              (.stop [203, 275, 198] 264))
            (.stop [175, 239] 257)))
        (.fork [111, 120, 269, 271, 265] 147
          (.stop [155, 199] 200)
          (.stop [175, 239] 257)))
      (.fork [95, 96, 97, 257, 258] 103
        (.fork [] 146
          (.fork [] 147
            (.fork [153, 155] 31
              (.fork [33] 183
                (.stop [199, 211, 216, 267, 272] 136)
                (.stop [191, 203, 215, 216, 271, 272] 136))
              (.fork [] 43
                (.stop [45, 214, 190, 199] 200)
                (.stop [59, 138, 122, 269, 271, 273, 108, 190] 197)))
            (.stop [174, 238] 249))
          (.fork [170, 206, 246, 157, 161, 195, 223, 267, 260] 22
            (.stop [31, 43, 59, 107, 123] 136)
            (.stop [187, 200, 212, 268, 59, 123] 136)))
        (.fork [119, 136] 31
          (.fork [29, 33] 146
            (.fork [] 147
              (.fork [153] 183
                (.stop [199, 211] 216)
                (.stop [191, 203, 215] 216))
              (.stop [174, 238] 249))
            (.stop [170, 206, 207, 218, 161, 187] 200))
          (.fork [58, 214, 215, 218, 275, 41, 45] 63
            (.fork [] 102
              (.fork [] 146
                (.stop [194, 185, 143, 190, 197, 209] 172)
                (.stop [170, 206, 161] 184))
              (.fork [] 146
                (.stop [194, 185, 143, 190, 197, 209] 172)
                (.stop [170, 206, 246] 260)))
            (.fork [] 146
              (.stop [194, 185, 143, 190, 197, 209] 172)
              (.stop [170, 206, 161] 184))))))
    (.fork [] 78
      (.fork [77, 79, 81, 126, 245, 246, 115] 67
        (.fork [] 22
          (.fork [31] 15
            (.fork [177, 179, 169] 147
              (.fork [] 187
                (.stop [186, 263] 269)
                (.stop [203, 275, 194] 260))
              (.stop [174, 250, 157] 220))
            (.fork [] 146
              (.fork [] 141
                (.fork [159] 147
                  (.fork [155] 187
                    (.stop [186, 263] 269)
                    (.stop [203, 275, 194] 260))
                  (.fork [175, 177] 183
                    (.fork [] 187
                      (.stop [186, 263] 269)
                      (.stop [203, 275, 194] 260))
                    (.stop [199, 275, 194] 260)))
                (.fork [223, 237, 249, 175, 177] 183
                  (.stop [267, 261, 187, 195] 200)
                  (.stop [199, 275, 194] 260)))
              (.stop [171, 235] 257)))
          (.fork [107, 120, 269, 271, 261] 146
            (.stop [195, 201, 154, 179, 198, 209] 172)
            (.stop [171, 235] 257)))
        (.fork [95, 96, 136, 257, 169] 31
          (.stop [29, 107] 120)
          (.stop [58, 215, 218, 275, 194] 260)))
      (.fork [91, 96, 97, 257, 258] 102
        (.fork [] 146
          (.fork [] 147
            (.fork [153, 155] 31
              (.fork [29, 33] 183
                (.stop [199, 211, 216, 138, 275, 261, 262, 264, 266, 268, 269, 109, 185, 61, 141] 220)
                (.stop [191, 203, 215, 216, 271, 272] 136))
              (.fork [] 43
                (.stop [45, 214, 190, 199] 200)
                (.stop [59, 138, 122, 269, 271, 273, 198, 188, 110, 117, 238] 264)))
            (.fork [174, 210, 250, 157, 199, 236, 65, 194, 222, 263, 264] 31
              (.stop [29, 33, 202, 185, 189] 140)
              (.fork [] 43
                (.stop [41, 45, 214, 185, 189] 140)
                (.stop [59, 138, 122, 269, 104, 108, 185, 189] 140))))
          (.stop [170, 234] 245))
        (.fork [115, 136] 31
          (.fork [29, 33] 146
            (.fork [] 147
              (.fork [153] 183
                (.stop [199, 211] 216)
                (.stop [191, 203, 215] 216))
              (.stop [174, 210, 211, 218, 194, 202, 185, 189] 140))
            (.stop [170, 234] 245))
          (.fork [58, 214, 215, 218, 41, 45] 62
            (.fork [] 103
              (.fork [] 146
                (.stop [194, 185, 143, 190, 197, 209] 172)
                (.stop [170, 234] 245))
              (.fork [] 146
                (.stop [194, 185, 143, 190, 197, 209] 172)
                (.stop [170, 234] 245)))
            (.fork [] 146
              (.stop [194, 185, 143, 190, 197, 209] 172)
              (.stop [170, 234] 245)))))))⟩

private def group15_2 : Group := ⟨0x1001601021268011610681668288001161668166868801660688068800000,
  (.fork [0, 1, 2, 3, 36, 37, 38, 39, 252, 253, 254, 255, 10, 11, 22, 23, 26, 27] 66
    (.fork [67, 69] 79
      (.fork [85, 130, 111, 119, 120, 132, 269, 271, 114] 15
        (.fork [179] 146
          (.stop [147, 174, 210, 165] 188)
          (.stop [170, 206, 246] 260))
        (.fork [59] 142
          (.stop [150, 151, 162, 171, 203] 216)
          (.stop [186, 183, 189, 230] 264)))
      (.fork [95, 257] 102
        (.stop [103, 115] 116)
        (.fork [107, 269, 271] 31
          (.fork [] 146
            (.stop [147, 174, 210, 165] 188)
            (.stop [170, 206, 246] 260))
          (.fork [] 146
            (.stop [147, 174, 210, 165] 188)
            (.stop [170, 206, 246] 260)))))
    (.fork [] 78
      (.stop [77, 81, 126, 246, 107, 269, 271, 261, 181, 183, 189, 223] 229)
      (.fork [91, 96, 257, 258] 102
        (.fork [101, 103] 63
          (.stop [74, 230, 237, 145, 146, 170, 222] 245)
          (.fork [111, 269] 31
            (.fork [] 146
              (.stop [147, 174, 210, 165] 188)
              (.stop [170, 234] 245))
            (.fork [] 146
              (.stop [147, 174, 210, 165] 188)
              (.stop [170, 234] 245))))
        (.fork [115, 136] 31
          (.stop [122, 105, 226, 233, 61, 145, 147, 174, 210, 211, 218, 223, 229, 191] 200)
          (.stop [58, 134, 214, 105, 226, 233, 61, 145, 147, 174, 210, 223, 229] 188)))))⟩

private def group15_3 : Group := ⟨0x1010600061668011616681668688001161668166868801660688068800000,
  (.fork [0, 1, 2, 3, 36, 37, 38, 39, 252, 253, 254, 255, 10, 11, 22, 23, 26, 27] 66
    (.fork [65, 67, 69] 79
      (.fork [85, 130, 249, 250, 111, 119, 120, 132, 114] 15
        (.stop [179, 173, 145, 146, 170, 222] 245)
        (.fork [59] 147
          (.stop [145, 146, 222, 245, 171, 218, 194, 263, 265] 180)
          (.stop [175, 218, 239, 275, 198, 234, 261] 180)))
      (.fork [95, 96] 102
        (.stop [103, 115] 116)
        (.fork [107, 132] 31
          (.fork [123, 118] 146
            (.stop [147, 234, 235, 238, 267, 273, 194] 260)
            (.fork [] 158
              (.stop [161, 206, 187, 195] 200)
              (.fork [] 182
                (.fork [181, 183] 143
                  (.stop [154, 230, 239, 222] 232)
                  (.fork [191, 203, 197] 222
                    (.stop [235, 263] 272)
                    (.stop [223, 239, 267] 272)))
                (.stop [195, 202, 185, 226, 263, 265, 143] 188))))
          (.fork [59, 138, 118] 146
            (.stop [147, 235, 238, 249, 267, 273, 175] 216)
            (.fork [] 158
              (.stop [157, 206, 246, 263, 266] 220)
              (.fork [171, 218, 194, 181, 183, 197] 222
                (.stop [235, 263] 272)
                (.stop [223, 239, 267] 272)))))))
    (.fork [] 78
      (.fork [77, 79, 81, 126, 245, 246, 107, 115, 120, 132] 15
        (.stop [179, 169, 145, 147, 174, 223] 249)
        (.fork [59, 137, 93] 146
          (.stop [145, 147, 223, 249, 175, 218, 198, 267, 182] 260)
          (.stop [171, 218, 235, 238, 194, 221] 180)))
      (.fork [91, 96] 102
        (.fork [101, 103] 63
          (.fork [74, 119, 136, 229, 230] 31
            (.fork [] 183
              (.stop [181, 182, 222, 225, 187, 203, 193, 235, 237] 144)
              (.stop [191, 203, 267, 197, 261, 146] 192))
            (.stop [58, 214, 190, 181, 182, 185, 222] 225))
          (.fork [111, 132] 31
            (.fork [123, 117] 146
              (.fork [145, 147, 149] 159
                (.stop [165, 210, 191, 199] 200)
                (.fork [] 182
                  (.stop [183, 195] 196)
                  (.fork [187, 203, 198] 222
                    (.stop [235, 263] 272)
                    (.stop [223, 239, 267] 272))))
              (.fork [] 158
                (.stop [161, 206, 187, 195] 200)
                (.fork [] 182
                  (.stop [183, 262, 263, 266, 235] 236)
                  (.stop [195, 202, 185, 226, 235, 238, 141] 220))))
            (.fork [59, 138, 117] 146
              (.fork [145, 147] 159
                (.stop [210, 250, 267, 222] 260)
                (.fork [175, 218, 198] 222
                  (.stop [235, 263] 272)
                  (.stop [223, 239, 267] 272)))
              (.fork [] 158
                (.stop [157, 246, 223, 235] 236)
                (.stop [171, 218, 194, 262, 181, 183, 197, 223] 236)))))
        (.fork [115, 136] 31
          (.fork [122, 105, 225, 226, 61, 63, 110] 182
            (.stop [181, 183, 223, 229, 191, 203, 197, 239, 146] 232)
            (.stop [187, 203, 263, 266, 193, 221] 144))
          (.stop [58, 134, 214, 105, 225, 226, 61, 186, 181, 183, 189, 223] 229)))))⟩

private theorem rep15 : ∀ Q E, ¬ System (paint (15, 51, 212)) Q E :=
  check_sound (g := group15_0) (gs := [group15_1, group15_2, group15_3]) (by decide +kernel)
-- END CERTIFICATES

/-- For every representative, if all three pins have four omissions and
every quartet has an omission, at least two nonpins have more than two.
The exception Q may have any positive number of omissions when off the pins. -/
theorem normalized : ∀ m ∈ ThreeHoles.reps, ∀ Q : Quad, ∀ E : Triple → Bool,
    ¬ System (paint m) Q E := by
  intro m hm
  simp only [ThreeHoles.reps, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rep0
  · exact rep1
  · exact rep2
  · exact rep3
  · exact rep4
  · exact rep5
  · exact rep6
  · exact rep7
  · exact rep8
  · exact rep9
  · exact rep10
  · exact rep11
  · exact rep12
  · exact rep13
  · exact rep14
  · exact rep15

end AutoMath.ZarankiewiczK44Eight.OneException
