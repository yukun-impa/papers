import AutoMath.ZarankiewiczK44Basic

/-!
# Kernel replay for simple eight-row extremizers

The 70 bits in each mask index quartets. A triple loads the five quartets
containing it. The companion SimplePacking module verifies the masks
against the sets and proves that the pruning preserves every solution.
The search starts with two missing triples, 012 and 013. It adds in turn
the other triples on 0..4, those introducing 5, those introducing 6, those
containing both 6 and 7, then those containing 7 alone. The cumulative
numbers of allowed omissions (including the first two) are 3, 6, 12, 14
and 20, respectively.
-/

namespace AutoMath.K44Simple

/-- The bits of a, b, c mark loads at least 1, 2, 3. We may omit a
triple if s is positive, and take it if it avoids the saturated mask c.
At the end of this block, k checks the remaining blocks. -/
def walk (k : ℕ → ℕ → ℕ → ℕ → Bool) : List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], a, b, c, s => k a b c s
  | m :: ms, a, b, c, s =>
    (s == 0 || walk k ms a b c (s - 1)) &&
    (c &&& m != 0 || walk k ms (a ||| m) (b ||| (a &&& m)) (c ||| (b &&& m)) s)

def pop (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => pop c i + if c.testBit i then 1 else 0

def last (_ _ c _ : ℕ) : Bool := 48 ≤ pop c 70

def m0 : List ℕ := [137439084681, 274878169361, 549756338694, 1099512677386, 2199025354770,
    4398050709516, 8796101419028, 17592202838040]
def m1 : List ℕ := [35184405643872, 70368811287712, 140737622575392, 281475245150400,
    562950490300736, 1125900980601216, 2251801961174528, 4503603922348544, 9007207844695040,
    18014415689379840]
def m2 : List ℕ := [36028797053140992, 72057594106249216, 144115188212465664, 288230376424538112,
    576460752849010688, 1152921505697759232, 2305843011366944768, 4611686022733365248,
    9223372045464633344, 18446744090918780928, 36893488149935685632, 73786976299837816832,
    147573952599541415936, 295147905198411743232, 590295810390917906432]
def m3 : List ℕ := [39595647923841400832, 79155267050663837696, 158166418913251819520,
    315612261886124359680, 624883455496911060992, 1143698132569992200192]
def m4 : List ℕ := [36064634226081792, 72129234092425216, 144258433825112064, 288516455333363712,
    577032841947250688, 1154065409016594432, 2308100856341331968, 4616201162926850048,
    9232400126830444544, 18464789258544611328, 36896126975325765632, 73792218766279442432,
    147584296795070529536, 295167889902699282432, 590329587355910930432]

def stage4 (a b c s : ℕ) := walk last m4 a b c (s + 6)
def stage3 (a b c s : ℕ) := walk stage4 m3 a b c (s + 2)
def stage2 (a b c s : ℕ) := walk stage3 m2 a b c (s + 6)
def stage1 (a b c s : ℕ) := walk stage2 m1 a b c (s + 3)
def census := walk stage1 m0 0 0 0 1

set_option maxHeartbeats 2000000 in
theorem census_ok : census = true := by decide +kernel

end AutoMath.K44Simple
