import Init

/-!
# Three empty quartets on eight points

A true face is an omitted triple. The three bits at a point specify membership
in the three holes. A quartet in a hole has all four faces omitted. Every
other quartet must have one or two faces omitted (load three or two).

The certificates below are hints. Only the row implications and exhaustive
Boolean splits matter to soundness. Regenerate the marked section with
`python3 research/search/zarankiewicz-k44/search/three_holes.py --write`.
-/

namespace AutoMath.ZarankiewiczK44Eight.ThreeHoles

abbrev Point := Fin 8
abbrev Word := Bool × Bool × Bool
abbrev Masks := Nat × Nat × Nat

def paint (m : Masks) (i : Point) : Word :=
  (m.1.testBit i.val, m.2.1.testBit i.val, m.2.2.testBit i.val)

def hole (a b c d : Word) : Bool :=
  (a.1 && b.1 && c.1 && d.1) ||
  (a.2.1 && b.2.1 && c.2.1 && d.2.1) ||
  (a.2.2 && b.2.2 && c.2.2 && d.2.2)

def Rule (pin a b c d : Bool) : Prop :=
  let n := a.toNat + b.toNat + c.toNat + d.toNat
  if pin then n = 4 else 1 ≤ n ∧ n ≤ 2

/-- One variable per increasing triple, hence 56 variables. -/
structure Triple where
  i : Point
  j : Point
  k : Point
  lt : i < j ∧ j < k

structure Quad where
  i : Point
  j : Point
  k : Point
  l : Point
  lt : i < j ∧ j < k ∧ k < l

structure Row where
  pin : Bool
  a : Triple
  b : Triple
  c : Triple
  d : Triple

/-- The faces in increasing order of bit mask. -/
def row (p : Point → Word) (q : Quad) : Row :=
  let ⟨i,j,k,l,hij,hjk,hkl⟩ := q
  ⟨hole (p i) (p j) (p k) (p l),
   ⟨i,j,k,hij,hjk⟩, ⟨i,j,l,hij,Fin.lt_trans hjk hkl⟩,
   ⟨i,k,l,Fin.lt_trans hij hjk,hkl⟩, ⟨j,k,l,hjk,hkl⟩⟩

def Row.Holds (r : Row) (E : Triple → Bool) : Prop :=
  Rule r.pin (E r.a) (E r.b) (E r.c) (E r.d)

def System (p : Point → Word) (E : Triple → Bool) : Prop :=
  ∀ q, (row p q).Holds E

/-! ## Proof checker

A state stores proved literals as bits. The three base-eight digits of a
triple and one truth bit suffice. Unused bit positions play no role.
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

/-- Focus on a single face. The other three may be considered in any order. -/
private def focus (r : Row) (n : Nat) : Row :=
  if n = 0 then r
  else if n = 1 then ⟨r.pin,r.b,r.a,r.c,r.d⟩
  else if n = 2 then ⟨r.pin,r.c,r.a,r.b,r.d⟩
  else ⟨r.pin,r.d,r.a,r.b,r.c⟩

private theorem focus_ok {r : Row} {E} (h : r.Holds E) (n) : (focus r n).Holds E := by
  unfold focus
  repeat' split
  all_goals simpa only [Row.Holds, Rule, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

/-- Three known retained neighbours force omission. Two known omitted
neighbours forbid omission on an ordinary row. -/
private def inferBit (r : Row) (s : Nat) : Option Bool :=
  let known := fun t b => s.testBit (addr t b)
  if r.pin || (known r.b false && known r.c false && known r.d false) then some true
  else if (known r.b true && known r.c true) || (known r.b true && known r.d true) ||
          (known r.c true && known r.d true) then some false
  else none

private theorem infer_ok {E s r} (hs : Agrees E s) (hr : Row.Holds r E) {v}
    (h : inferBit r s = some v) : E r.a = v := by
  unfold Row.Holds Rule at hr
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
      rcases hz with (⟨hb,hc⟩ | ⟨hb,hd⟩) | ⟨hc,hd⟩
      · rw [hs _ _ hb, hs _ _ hc] at hr
        cases ha : E r.a <;> simp [ha] at hr ⊢ <;> omega
      · rw [hs _ _ hb, hs _ _ hd] at hr
        cases ha : E r.a <;> simp [ha] at hr ⊢ <;> omega
      · rw [hs _ _ hc, hs _ _ hd] at hr
        cases ha : E r.a <;> simp [ha] at hr ⊢ <;> omega
    · contradiction

private def advance (r : Row) (s : Nat) : Nat :=
  match inferBit r s with
  | some b => put s r.a b
  | none => s

private theorem advance_ok {E s r} (hs : Agrees E s) (hr : Row.Holds r E) :
    Agrees E (advance r s) := by
  unfold advance
  split
  · exact insert_bit hs _ _ (infer_ok hs hr ‹_›)
  · exact hs

private inductive Tree where
  | stop (steps : List Nat) (clash : Nat)
  | fork (steps : List Nat) (pivot : Nat) (yes no : Tree)

private def replay (rows : Nat → Row) : Tree → Nat → Bool
  | .stop steps clash, s =>
    let s' := steps.foldl (fun z n => advance (rows n) z) s
    let r := rows clash
    match inferBit r s' with
    | some b => s'.testBit (addr r.a (!b))
    | none => false
  | .fork steps pivot yes no, s =>
    let s' := steps.foldl (fun z n => advance (rows n) z) s
    let t := (rows pivot).a
    replay rows yes (put s' t true) && replay rows no (put s' t false)

private theorem replay_sound {rows : Nat → Row} {E} (hr : ∀ n, (rows n).Holds E)
    (t : Tree) {s} (hs : Agrees E s) : replay rows t s ≠ true := by
  have walk (steps : List Nat) {z} (hz : Agrees E z) :
      Agrees E (steps.foldl (fun u n => advance (rows n) u) z) := by
    induction steps generalizing z with
    | nil => exact hz
    | cons n _ ih => exact ih (advance_ok hz (hr n))
  intro h
  induction t generalizing s with
  | stop steps clash =>
    simp only [replay] at h
    split at h
    · have hw := walk steps hs
      have he := infer_ok hw (hr clash) ‹_›
      have he' := hw _ _ h
      cases ‹Bool› <;> simp_all
    · contradiction
  | fork steps pivot _ _ ihy ihn =>
    simp only [replay, Bool.and_eq_true] at h
    cases he : E (rows pivot).a with
    | true => exact ihy (insert_bit (walk steps hs) _ _ he) h.1
    | false => exact ihn (insert_bit (walk steps hs) _ _ he) h.2

-- BEGIN GENERATED
-- Code 4j+i selects face i of quartet j, both zero-based in mask order.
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

def reps : List Masks := [
  (15, 23, 27), (15, 23, 39), (15, 23, 43), (15, 23, 57),
  (15, 23, 99), (15, 23, 105), (15, 23, 120), (15, 23, 225),
  (15, 23, 232), (15, 51, 60), (15, 51, 85), (15, 51, 92),
  (15, 51, 195), (15, 51, 197), (15, 51, 204), (15, 51, 212)]

private def trees : List Tree := [
    (.stop [2, 6, 10] 12),
    (.fork [1, 2, 3, 5, 6, 7, 21, 22, 10, 11, 15, 26, 27, 31, 38, 39, 51] 66
      (.fork [67, 71] 79
        (.stop [78, 87, 99, 138, 139, 118, 126] 100)
        (.stop [95, 138, 139, 90, 118, 126] 100))
      (.fork [] 78
        (.fork [79, 83] 67
          (.stop [75, 99, 138, 139, 114, 130] 100)
          (.stop [95, 138, 114, 118] 100))
        (.stop [91, 138, 114, 103, 107, 117, 121] 72))),
    (.fork [4, 24, 2, 3, 5, 6, 7, 25, 26, 27, 10, 11, 15, 22, 23, 31, 38, 39] 43
      (.fork [] 66
        (.stop [71, 114, 115, 122, 133, 135, 99, 125] 89)
        (.fork [] 78
          (.fork [79, 81, 83] 67
            (.stop [75, 118, 119, 122, 131] 132)
            (.fork [95] 102
              (.stop [103, 127] 128)
              (.fork [107, 135, 130, 119] 146
                (.stop [149, 151, 195, 202, 270, 271, 274, 226] 233)
                (.fork [] 158
                  (.stop [159, 161, 163, 247, 250, 254, 267, 269, 277, 186] 205)
                  (.fork [171, 258, 259, 234] 182
                    (.stop [195, 263] 272)
                    (.stop [207, 213, 218, 254, 271] 272))))))
          (.fork [91] 102
            (.fork [103, 115] 63
              (.stop [75, 86, 122, 131] 132)
              (.fork [111, 133, 135, 105] 146
                (.stop [149, 151, 195, 202, 270, 271, 274, 226] 233)
                (.fork [] 158
                  (.fork [159, 161, 163] 147
                    (.stop [155, 198, 199, 202, 211] 212)
                    (.stop [175, 258, 259, 234, 254, 261, 269] 184))
                  (.stop [171, 258, 259, 234, 263, 273, 277] 217))))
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
                (.stop [171, 218, 219, 258, 275, 206, 234] 261))))
          (.fork [91, 138, 139, 126, 103, 129, 85, 111, 105] 146
            (.stop [149, 151, 195, 202, 270, 271, 274, 226] 233)
            (.fork [] 158
              (.fork [159, 163] 147
                (.stop [155, 179, 198, 211] 216)
                (.stop [175, 218, 258, 275, 234] 260))
              (.stop [171, 219, 258, 206, 234] 260)))))),
    (.stop [1, 5, 48] 8),
    (.fork [1, 2, 3, 5, 6, 7, 100, 101, 102, 10, 11, 15, 26, 38, 51, 66, 78, 91] 31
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
            (.stop [171, 218, 258, 194, 234] 260))))),
    (.fork [1, 2, 5, 6, 7, 112, 113, 115, 11, 15, 27, 31, 67, 71] 39
      (.stop [47, 59, 137, 94, 98] 84)
      (.stop [55, 137, 94, 98] 84)),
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
              (.fork [37, 125, 126, 246] 61
                (.stop [67, 223] 236)
                (.stop [103, 117, 238] 264))
              (.fork [206, 180] 67
                (.stop [73, 75, 118, 242, 268] 108)
                (.fork [238, 264] 61
                  (.stop [78, 222] 244)
                  (.stop [102, 125, 246] 260))))))
        (.fork [175, 218, 219, 258, 259, 170] 27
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
      (.fork [] 158
        (.fork [159, 163] 147
          (.fork [155, 179, 218, 219, 258, 259] 26
            (.fork [25, 113, 114, 234] 61
              (.stop [79, 223] 248)
              (.stop [103, 128, 129, 210, 250] 264))
            (.fork [194] 31
              (.fork [29, 121, 122, 242] 62
                (.stop [70, 226] 232)
                (.stop [106, 113, 234] 260))
              (.fork [202, 184] 39
                (.fork [37, 129, 130, 250] 61
                  (.stop [66, 222] 232)
                  (.stop [102, 113, 234] 260))
                (.fork [210, 180] 66
                  (.stop [69, 71, 114, 242, 268] 104)
                  (.fork [234, 260] 61
                    (.stop [79, 223] 248)
                    (.stop [103, 129, 250] 264))))))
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
          (.fork [25, 27, 113, 114, 234] 61
            (.stop [67, 79, 223, 237, 249] 173)
            (.fork [103, 117, 128, 129] 62
              (.stop [71, 83, 227, 241, 253] 177)
              (.fork [] 147
                (.stop [174, 210, 250] 264)
                (.stop [198, 238] 264))))
          (.fork [194] 66
            (.fork [65, 67, 114] 21
              (.stop [27, 39, 183, 197, 209] 173)
              (.fork [103, 116, 128, 129] 22
                (.stop [31, 43, 187, 201, 213] 177)
                (.fork [] 147
                  (.stop [174, 210, 250] 264)
                  (.stop [198, 238] 264))))
            (.fork [234, 260] 21
              (.stop [27, 39, 183, 197, 209] 173)
              (.fork [] 61
                (.stop [67, 79, 223, 237, 249] 173)
                (.fork [103, 116, 117, 128, 129] 147
                  (.stop [174, 210, 250] 264)
                  (.stop [198, 238] 264)))))))),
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
                (.fork [73, 98] 103
                  (.fork [265, 266] 43
                    (.fork [] 143
                      (.stop [154, 166, 175, 211] 216)
                      (.stop [191, 231] 269))
                    (.stop [134, 269, 189, 154, 155, 166, 175, 203] 216))
                  (.fork [111, 269, 270] 143
                    (.stop [154, 155, 166, 175, 203] 216)
                    (.stop [190, 230] 265)))
                (.fork [122, 269, 270] 79
                  (.fork [85] 143
                    (.stop [154, 155, 166, 175, 203] 216)
                    (.stop [190, 230] 265))
                  (.stop [130, 265, 189, 154, 155, 166, 175, 203] 216)))
              (.fork [] 67
                (.fork [73, 75, 94] 31
                  (.fork [33, 58] 103
                    (.fork [265, 266] 83
                      (.fork [] 143
                        (.stop [154, 166, 175, 199] 216)
                        (.stop [191, 231] 269))
                      (.stop [134, 269, 189, 154, 166, 175, 199] 216))
                    (.fork [111, 269, 270] 143
                      (.stop [154, 166, 167, 175, 215] 216)
                      (.stop [190, 230] 265)))
                  (.fork [122, 269, 270] 39
                    (.fork [45] 143
                      (.stop [154, 155, 166, 175, 203] 216)
                      (.stop [190, 230] 265))
                    (.stop [130, 265, 108, 189, 154, 166, 175, 199] 216)))
                (.fork [118, 265, 266] 147
                  (.fork [146] 158
                    (.stop [159, 207, 208, 247, 248] 128)
                    (.stop [171, 174, 219, 259, 208, 248] 128))
                  (.stop [199, 239] 273)))))))),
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
          (.stop [90, 79, 83, 93, 97, 118, 122, 128, 132] 44)))),
    (.fork [0, 1, 2, 36, 56, 37, 57, 38, 39, 58, 59, 6, 7, 10, 22, 26, 27] 62
      (.fork [63, 70] 79
        (.stop [78, 91, 93, 130, 138] 116)
        (.stop [87, 99, 82] 88))
      (.fork [] 78
        (.stop [79, 126, 107, 123, 133, 85, 110, 113, 117] 64)
        (.stop [83, 99, 134, 89, 106, 115, 67, 103] 116))),
    (.stop [0, 36, 80] 4),
    (.fork [0, 1, 2, 3, 37, 97, 22, 23, 26, 27, 69, 70, 73, 74] 102
      (.stop [103, 111, 119] 121)
      (.stop [107, 115] 121)),
    (.stop [0, 36, 37, 220, 221, 6, 22, 62, 78, 83, 102, 107, 135, 142, 158, 163, 182, 187, 215, 255, 271] 276),
    (.fork [0, 1, 2, 36, 37, 39, 224, 225, 227, 7, 10, 23, 27, 63, 70, 143, 151] 79
      (.stop [78, 91, 93, 130, 131, 111, 119, 120, 269, 271, 190, 203, 211, 274, 278, 197, 238] 248)
      (.stop [87, 253, 255, 166, 210, 211, 191, 268, 271, 276, 110] 128)),
    (.fork [0, 1, 2, 3, 36, 240, 6, 7, 10, 11, 69, 70, 73, 74] 78
      (.stop [79, 87, 95] 97)
      (.stop [83, 91] 97)),
    (.fork [0, 1, 2, 3, 36, 37, 38, 39, 252, 253, 254, 255, 10, 11, 22, 23, 26, 27] 66
      (.fork [65, 67, 69] 79
        (.stop [85, 130, 250, 111, 269, 271, 265, 181, 182, 185, 222] 225)
        (.fork [95, 96, 257, 258] 102
          (.stop [103, 115] 116)
          (.fork [107, 132, 269, 271] 31
            (.fork [123, 273] 146
              (.stop [149, 186] 193)
              (.stop [170, 206, 246] 260))
            (.fork [59, 138, 273] 146
              (.stop [149, 186] 193)
              (.stop [170, 206, 246] 260)))))
      (.fork [] 78
        (.stop [77, 81, 126, 246, 107, 269, 271, 261, 181, 183, 189, 223] 229)
        (.fork [91, 96, 257, 258] 102
          (.fork [101, 103] 63
            (.stop [74, 230, 237, 145, 146, 170, 222] 245)
            (.fork [111, 132, 269, 271] 31
              (.fork [123, 273] 146
                (.stop [149, 186] 193)
                (.stop [170, 234] 245))
              (.fork [59, 138, 273] 146
                (.stop [149, 186] 193)
                (.stop [170, 234] 245))))
          (.fork [115, 136] 31
            (.stop [122, 105, 226, 233, 61, 145, 147, 174, 223] 249)
            (.stop [58, 134, 215, 218, 275, 105, 226, 233, 261] 193)))))]
-- END GENERATED

private def hints (p : Point → Word) (n : Nat) : Row :=
  focus (row p (quads[n/4]?.getD ⟨0,1,2,3,by decide⟩)) (n % 4)

private def check : List Masks → List Tree → Bool
  | [], [] => true
  | m :: ms, t :: ts => replay (hints (paint m)) t 0 && check ms ts
  | [], _ :: _ => false
  | _ :: _, [] => false

private theorem check_sound {ms ts} (h : check ms ts = true) :
    ∀ m ∈ ms, ∀ E, ¬ System (paint m) E := by
  induction ms generalizing ts with
  | nil => simp
  | cons m ms ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      simp only [check, Bool.and_eq_true] at h
      intro m' hm E he
      rcases List.mem_cons.mp hm with rfl | hm
      · exact replay_sound (rows := hints (paint m')) (fun n => focus_ok (he _) _)
          t (s := 0) (by simp [Agrees]) h.1
      · exact ih h.2 _ hm _ he

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem normalized : ∀ m ∈ reps, ∀ E, ¬ System (paint m) E :=
  check_sound (ts := trees) (by decide +kernel)

/-! ## From arbitrary hole labels to the sixteen representatives

Once the holes are ordered by decreasing pair intersections AB, AC, BC,
these three numbers and the triple intersection specify all eight word
multiplicities. We check coverage on four numbers in 0..3. In particular
we do not have to trust the orbit computation in the generator.
-/

abbrev Support := Point → Bool

def size (A : Support) := (List.finRange 8).countP A

private def meet (A B : Support) := size (fun i => A i && B i)

def colors (A B C : Support) (i : Point) : Word := (A i, B i, C i)

/-- Population, three sizes, three pair intersections, triple intersection. -/
private def signature (ws : List Word) :=
  let o := ws.count (false,false,false)
  let a := ws.count (true,false,false)
  let b := ws.count (false,true,false)
  let c := ws.count (false,false,true)
  let x := ws.count (true,true,false)
  let y := ws.count (true,false,true)
  let z := ws.count (false,true,true)
  let t := ws.count (true,true,true)
  (o+a+b+c+x+y+z+t, a+x+y+t, b+x+z+t, c+y+z+t, x+t, y+t, z+t, t)

private theorem signature_map (A B C : Support) (xs : List Point) :
    signature (xs.map (colors A B C)) =
      (xs.length, xs.countP A, xs.countP B, xs.countP C,
       xs.countP (fun i => A i && B i), xs.countP (fun i => A i && C i),
       xs.countP (fun i => B i && C i), xs.countP (fun i => A i && B i && C i)) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [signature, Prod.mk.injEq] at ih
    rw [List.map_cons]
    cases ha : A i <;> cases hb : B i <;> cases hc : C i <;>
      simp [signature, colors, ha, hb, hc] <;> omega

private theorem signature_perm {xs ys : List Word} (h : signature xs = signature ys) :
    xs.Perm ys := by
  simp only [signature, Prod.mk.injEq] at h
  apply List.perm_iff_count.mpr
  rintro ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> omega

/-- The ABC, A-only and outside cells bound the four parameters. -/
private theorem feasible {ws : List Word} {x y z t : Nat}
    (h : signature ws = (8,4,4,4,x,y,z,t)) :
    t ≤ z ∧ x + y ≤ 4 + t ∧ 4 + t ≤ x + y + z := by
  simp only [signature, Prod.mk.injEq] at h
  omega

private def words (p : Point → Word) := (List.finRange 8).map p

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxSize 1024 in
private theorem cover : ∀ x y z t : Fin 4,
    t.val ≤ z.val → z.val ≤ y.val → y.val ≤ x.val →
    x.val + y.val ≤ 4 + t.val → 4 + t.val ≤ x.val + y.val + z.val →
    (8,4,4,4,x.val,y.val,z.val,t.val) ∈ reps.map (fun m => signature (words (paint m))) := by
  decide +kernel

private theorem representative {A B C : Support}
    (ha : size A = 4) (hb : size B = 4) (hc : size C = 4)
    (hx : meet A B < 4) (hy : meet A C ≤ meet A B) (hz : meet B C ≤ meet A C) :
    ∃ m ∈ reps, (words (paint m)).Perm (words (colors A B C)) := by
  let t := size (fun i => A i && B i && C i)
  have h : signature (words (colors A B C)) = (8,4,4,4,meet A B,meet A C,meet B C,t) := by
    unfold words
    rw [signature_map, List.length_finRange]
    unfold size at ha hb hc
    rw [ha, hb, hc]
    rfl
  obtain ⟨ht,h₁,h₂⟩ := feasible h
  have key := cover ⟨_,hx⟩ ⟨meet A C,by omega⟩ ⟨meet B C,by omega⟩ ⟨t,by omega⟩ ht hz hy h₁ h₂
  obtain ⟨m,hm,e⟩ := List.mem_map.mp key
  exact ⟨m,hm,signature_perm (e.trans h.symm)⟩

/-- Match equal words, erasing a point as soon as it is used. -/
private theorem lift_words {p : Point → Word} {ws : List Word} {xs : List Point}
    (h : ws.Perm (xs.map p)) : ∃ ys, xs.Perm ys ∧ ys.map p = ws := by
  induction ws generalizing xs with
  | nil => exact ⟨xs,.rfl,h.symm.eq_nil⟩
  | cons w ws ih =>
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (h.subset List.mem_cons_self)
    have he := List.perm_cons_erase hx
    obtain ⟨ys,hy,eq⟩ := ih (h.trans (he.map p)).cons_inv
    exact ⟨x::ys,he.trans (hy.cons x),by simp [eq]⟩

private theorem relabel {p q : Point → Word} (h : (words q).Perm (words p)) :
    ∃ f : Point → Point, (∀ i j, f i = f j → i = j) ∧ ∀ i, p (f i) = q i := by
  obtain ⟨ys,hy,he⟩ := lift_words h
  have len : ys.length = 8 := hy.length_eq.symm.trans List.length_finRange
  have nd := hy.nodup (List.nodup_finRange 8)
  let f := fun i : Point => ys[i.val]'(by rw [len]; exact i.isLt)
  refine ⟨f,fun i j hij => Fin.ext (nd.getElem_inj.mp hij),?_⟩
  intro i
  have eq := congrArg (fun l : List Word => l[i.val]?) he
  have hi : i.val < ys.length := by rw [len]; exact i.isLt
  simpa [words, f, List.getElem?_eq_getElem, hi] using eq

/-- On arbitrary point labels, evaluate a triple on its three points in
the given order. For a family of sets take F i j k to mean {i,j,k} is
omitted. The proof only asks for the load rule on every distinct tuple. -/
def Fits (A B C : Support) (F : Point → Point → Point → Bool) : Prop :=
  let p := colors A B C
  ∀ i j k l : Point, [i,j,k,l].Nodup →
    Rule (hole (p i) (p j) (p k) (p l)) (F i j k) (F i j l) (F i k l) (F j k l)

private theorem distinct {A B : Support} (ha : size A = 4) (hb : size B = 4)
    (hne : A ≠ B) : meet A B < 4 := by
  have diff (xs : List Point) :
      xs.countP (fun i => A i != B i) + 2 * xs.countP (fun i => A i && B i) =
      xs.countP A + xs.countP B := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      cases ha' : A i <;> cases hb' : B i <;> simp [ha',hb'] <;> omega
  have h := diff (List.finRange 8)
  unfold meet size at *
  apply Nat.lt_of_not_ge
  intro hge
  have zero : (List.finRange 8).countP (fun i => A i != B i) = 0 := by omega
  apply hne
  funext i
  simpa using List.countP_eq_zero.mp zero i (List.mem_finRange i)

private theorem sorted {A B C : Support} {F}
    (ha : size A = 4) (hb : size B = 4) (hc : size C = 4)
    (hab : A ≠ B) (hy : meet A C ≤ meet A B) (hz : meet B C ≤ meet A C)
    (h : Fits A B C F) : False := by
  obtain ⟨m,hm,hw⟩ := representative ha hb hc (distinct ha hb hab) hy hz
  obtain ⟨f,hf,colors_eq⟩ := relabel hw
  let E := fun t : Triple => F (f t.i) (f t.j) (f t.k)
  apply normalized m hm E
  rintro ⟨i,j,k,l,hij,hjk,hkl⟩
  have ne (u v : Point) (huv : u < v) : f u ≠ f v :=
    fun e => (Fin.ne_of_lt huv) (hf u v e)
  have nd : [f i, f j, f k, f l].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨ne i j hij,ne i k (Fin.lt_trans hij hjk),ne i l (Fin.lt_trans hij (Fin.lt_trans hjk hkl))⟩,
      ⟨ne j k hjk,ne j l (Fin.lt_trans hjk hkl)⟩,ne k l hkl⟩
  have rule := h _ _ _ _ nd
  rw [colors_eq, colors_eq, colors_eq, colors_eq] at rule
  exact rule

private theorem meet_comm (A B : Support) : meet A B = meet B A := by
  unfold meet
  simp only [Bool.and_comm]

/-- No three distinct four-point holes with every other load two or
three. There is no restriction on total family size or pair degrees. -/
theorem no_three_holes {A B C : Support}
    (ha : size A = 4) (hb : size B = 4) (hc : size C = 4)
    (hab : A ≠ B) (hac : A ≠ C) (hbc : B ≠ C)
    (F : Point → Point → Point → Bool) : ¬ Fits A B C F := by
  intro h
  have ba := meet_comm B A
  have ca := meet_comm C A
  have cb := meet_comm C B
  have order (x y z : Nat) :
      (x ≥ y ∧ y ≥ z) ∨ (y ≥ x ∧ x ≥ z) ∨ (x ≥ z ∧ z ≥ y) ∨
      (z ≥ x ∧ x ≥ y) ∨ (y ≥ z ∧ z ≥ x) ∨ (z ≥ y ∧ y ≥ x) := by omega
  have perms : Fits A C B F ∧ Fits B A C F ∧ Fits B C A F ∧ Fits C A B F ∧ Fits C B A F := by
    simpa only [Fits, colors, hole, Bool.or_assoc, Bool.or_left_comm, Bool.or_comm, and_self] using h
  obtain ⟨p₁,p₂,p₃,p₄,p₅⟩ := perms
  rcases order (meet A B) (meet A C) (meet B C) with e | e | e | e | e | e
  · exact sorted ha hb hc hab e.1 e.2 h
  · exact sorted ha hc hb hac (by omega) (by omega) p₁
  · exact sorted hb ha hc (Ne.symm hab) (by omega) (by omega) p₂
  · exact sorted hb hc ha hbc (by omega) (by omega) p₃
  · exact sorted hc ha hb (Ne.symm hac) (by omega) (by omega) p₄
  · exact sorted hc hb ha (Ne.symm hbc) (by omega) (by omega) p₅

private theorem swap_rules (p : Point → Word) (F : Point → Point → Point → Bool)
    (swap₁ : ∀ i j k, F i j k = F j i k) (swap₂ : ∀ i j k, F i j k = F i k j)
    (i j k l : Point) :
    let P := fun a b c d => Rule (hole (p a) (p b) (p c) (p d))
      (F a b c) (F a b d) (F a c d) (F b c d)
    (P j i k l → P i j k l) ∧ (P i k j l → P i j k l) ∧ (P i j l k → P i j k l) := by
  dsimp only
  rw [swap₁ j i k, swap₁ j i l, swap₂ i k j, swap₁ k j l, swap₂ i l k, swap₂ j l k]
  simp only [Rule,hole,Bool.and_left_comm,Bool.and_comm,
    Nat.add_left_comm,Nat.add_comm,imp_self, and_self]

/-- Read the same 56 variables on arbitrarily ordered faces. Adjacent
inversions in the quartet can be removed without changing its rule. -/
private theorem extend {A B C : Support} {E} (h : System (colors A B C) E) :
    ∃ F, Fits A B C F := by
  classical
  let omitted := fun xs : List Point =>
    ∃ t : Triple, xs.Perm [t.i,t.j,t.k] ∧ E t = true
  let F := fun i j k => decide (omitted [i,j,k])
  have perm {xs ys : List Point} (e : xs.Perm ys) : decide (omitted xs) = decide (omitted ys) := by
    apply decide_eq_decide.mpr
    exact ⟨fun ⟨t,ht,he⟩ => ⟨t,e.symm.trans ht,he⟩, fun ⟨t,ht,he⟩ => ⟨t,e.trans ht,he⟩⟩
  have swap₁ (i j k) : F i j k = F j i k := perm (.swap j i [k])
  have swap₂ (i j k) : F i j k = F i k j := perm ((List.Perm.swap k j []).cons i)
  have inc (t : Triple) : [t.i,t.j,t.k].Pairwise (· < ·) := by
    simp [t.lt.1,t.lt.2,Fin.lt_trans t.lt.1 t.lt.2]
  have asc (i j k) (hij : i < j) (hjk : j < k) :
      F i j k = E ⟨i,j,k,hij,hjk⟩ := by
    apply Bool.eq_iff_iff.mpr
    simp only [F,decide_eq_true_eq,omitted]
    constructor
    · rintro ⟨t,ht,he⟩
      have eq := List.Perm.eq_of_pairwise (le := fun a b : Point => a < b)
        (fun _ _ _ _ h₁ h₂ => False.elim (Fin.lt_asymm h₁ h₂))
        (inc ⟨i,j,k,hij,hjk⟩) (inc t) ht
      obtain ⟨a,b,c,_⟩ := t
      simp only [List.cons.injEq, and_true] at eq
      obtain ⟨rfl,rfl,rfl⟩ := eq
      exact he
    · exact fun he => ⟨⟨i,j,k,hij,hjk⟩,.rfl,he⟩
  let p := colors A B C
  let P := fun i j k l => Rule (hole (p i) (p j) (p k) (p l))
    (F i j k) (F i j l) (F i k l) (F j k l)
  have swaps := swap_rules p F swap₁ swap₂
  let weight := fun i j k : Point => 3*i.val + 2*j.val + k.val
  suffices ∀ n i j k l, weight i j k = n → [i,j,k,l].Nodup → P i j k l from
    ⟨F,fun i j k l => this _ i j k l rfl⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i j k l hn nd
    unfold weight at hn
    by_cases ji : j.val < i.val
    · exact (swaps i j k l).1 (ih _ (by unfold weight; omega) j i k l rfl
        (nd.perm (.swap j i [k,l])))
    by_cases kj : k.val < j.val
    · exact (swaps i j k l).2.1 (ih _ (by unfold weight; omega) i k j l rfl
        (nd.perm ((List.Perm.swap k j [l]).cons i)))
    by_cases lk : l.val < k.val
    · exact (swaps i j k l).2.2 (ih _ (by unfold weight; omega) i j l k rfl
        (nd.perm (((List.Perm.swap l k []).cons j).cons i)))
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at nd
    have ij : i < j := Fin.lt_iff_le_and_ne.mpr ⟨Nat.le_of_not_lt ji, nd.1.1⟩
    have jk : j < k := Fin.lt_iff_le_and_ne.mpr ⟨Nat.le_of_not_lt kj, nd.2.1.1⟩
    have kl : k < l := Fin.lt_iff_le_and_ne.mpr ⟨Nat.le_of_not_lt lk, nd.2.2⟩
    unfold P
    rw [asc i j k ij jk, asc i j l ij (Fin.lt_trans jk kl),
        asc i k l (Fin.lt_trans ij jk) kl, asc j k l jk kl]
    exact h ⟨i,j,k,l,ij,jk,kl⟩

/-- The original 56-variable system, with no normalization premise. -/
theorem no_system {A B C : Support}
    (ha : size A = 4) (hb : size B = 4) (hc : size C = 4)
    (hab : A ≠ B) (hac : A ≠ C) (hbc : B ≠ C)
    (E : Triple → Bool) : ¬ System (colors A B C) E := by
  intro h
  obtain ⟨F,hF⟩ := extend h
  exact no_three_holes ha hb hc hab hac hbc F hF

end AutoMath.ZarankiewiczK44Eight.ThreeHoles
