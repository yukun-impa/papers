import AutoMath.GyarmatiRuzsaSignsReduction
import AutoMath.GyarmatiRuzsaSignsUpper

/-!
# The sharp largest-root cutoff for completely multiplicative signs

The table is a certificate on the positive integers through 2368. The kernel
checks its product law and all parameter rows. To obtain a global colouring,
use only the bits at primes and prove agreement with the entire table.
-/

namespace AutoMath.GyarmatiRuzsaSigns

/-- Read a bit for each prime factor, including every repeated occurrence. -/
def extendSigns (b : ℕ → Bool) (n : ℕ) : Bool :=
  n.primeFactorsList.foldr (fun p r => Bool.xor (b p) r) false

theorem extendSigns_law (b : ℕ → Bool) : SignLaw (extendSigns b) := by
  refine ⟨by simp [extendSigns], ?_⟩
  intro a d ha hd
  have perm := Nat.perm_primeFactorsList_mul ha.ne' hd.ne'
  unfold extendSigns
  rw [perm.foldr_eq' (f := fun p r => Bool.xor (b p) r)
    (fun _ _ _ _ _ => Bool.xor_left_comm ..) false, List.foldr_append]
  induction a.primeFactorsList with
  | nil => simp
  | cons p ps ih => simp only [List.foldr_cons, ih, Bool.xor_assoc]

/-- A table with the bounded product law is recovered on its whole positive
domain from the bits at primes. No coprimality assumption is needed. -/
theorem extendSigns_agrees {b : ℕ → Bool} {N : ℕ} (one : b 1 = false)
    (mul : ∀ a d : ℕ, 0 < a → 0 < d → a * d ≤ N → b (a * d) = Bool.xor (b a) (b d))
    (n : ℕ) (hn : 0 < n) (bound : n ≤ N) : extendSigns b n = b n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases unit : n = 1
    · rw [unit, (extendSigns_law b).1, one]
    by_cases prime : n.Prime
    · simp [extendSigns, Nat.primeFactorsList_prime prime]
    obtain ⟨a, d, ha, hd, rfl⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ n)).mp prime
    have pa := Nat.pos_of_mul_pos_right hn
    have pd := Nat.pos_of_mul_pos_left hn
    rw [(extendSigns_law b).2 a d pa pd, mul a d pa pd bound,
      ih a ha pa (ha.le.trans bound), ih d hd pd (hd.le.trans bound)]

/-- Bit n is the sign of n from the scout's lower_control. The ten blocks
start at bits 0, 256, …, 2304. All bits above 2368 are zero. -/
private def packed : ℕ :=
  (0x51d0e485e03528aa26808112fc30d024dca387002014e4c2e13006a894206080 <<< 0) |||
  (0x91015108f4b24019d402253124c2ec66263640aac0ab23247f522d2053a02610 <<< 256) |||
  (0x8c14a7341002eeccf22044c7a6a52412bdf593ae067ba6a813a5cc200414a100 <<< 512) |||
  (0xc38b80a99b03a060d5b2cd06302801eb511288a484198d21843050a47c523c94 <<< 768) |||
  (0xe559f533498d64fe089e3de7c416c4ea01a54c11f85a860000b2a31a640120a2 <<< 1024) |||
  (0x60708112649507308382020474d45270fd2c862010105237ee34641324180184 <<< 1280) |||
  (0x9329abac6860ce10c2182be1c0f124034210a5829300461815f231a425d04192 <<< 1536) |||
  (0x502d40cf62a04c63e1c50885460014aa73934724f05122140d2286680221dccd <<< 1792) |||
  (0x200b449310f0a381df4091444034208208a8e5ae4c250bc436900881a4024c04 <<< 2048) |||
  (0x000000000000000000000000000000000000000000000001501a039650b07444 <<< 2304)

private def table (n : ℕ) : Bool := packed.testBit n

private theorem table_one : table 1 = false := by decide +kernel

-- For each positive a, check all d from 1 through ⌊2368/a⌋, 18770 products in all.
set_option maxHeartbeats 2000000 in
private theorem products :
    ∀ a ∈ List.range' 1 2368, ∀ d ∈ List.range' 1 (2368 / a),
      table (a * d) = Bool.xor (table a) (table d) := by
  decide +kernel

private theorem table_mul (a d : ℕ) (ha : 0 < a) (hd : 0 < d) (h : a * d ≤ 2368) :
    table (a * d) = Bool.xor (table a) (table d) := by
  have small := (Nat.le_mul_of_pos_right a hd).trans h
  have quot : d ≤ 2368 / a := (Nat.le_div_iff_mul_le ha).mpr (by rwa [Nat.mul_comm])
  exact products a (List.mem_range'_1.mpr ⟨ha, by omega⟩) d
    (List.mem_range'_1.mpr ⟨hd, by omega⟩)

private theorem table_rows : lowerTest table = true := by decide +kernel

private theorem lastRow : rowParams 48 = [] ∧ checkRow table 48 = true := by
  decide +kernel

-- Removing 7 at the prime level preserves the law but fails at the very first pair.
private theorem removeSeven :
    let f := extendSigns (fun p => if p = 7 then false else table p)
    SignLaw f ∧ HitAt f 2368 1 5 7 ∧ checkRow f 2 = false := by
  refine ⟨extendSigns_law _, ?_⟩
  decide +kernel

private theorem inputBounds : ∀ m ∈ rowIndices, ∀ n ∈ rowParams m,
    let u := m ^ 2 - n ^ 2
    let v := 2 * m * n
    let x := Nat.dist u v
    let z := m ^ 2 + n ^ 2
    let y := u + v
    (0 < x ∧ x ≤ 2368) ∧ (0 < z ∧ z ≤ 2368) ∧ (0 < y ∧ y ≤ 2368) := by
  decide +kernel

private theorem witness_rows : lowerTest (extendSigns table) = true := by
  have agree := extendSigns_agrees table_one table_mul
  refine List.all_eq_true.mpr fun m hm => List.all_eq_true.mpr fun n hn => ?_
  obtain ⟨⟨px, bx⟩, ⟨pz, bz⟩, ⟨py, by'⟩⟩ := inputBounds m hm n hn
  dsimp only
  rw [agree _ px bx, agree _ pz bz, agree _ py by']
  exact List.all_eq_true.mp (List.all_eq_true.mp table_rows m hm) n hn

/-- The scout colouring on all positive integers avoids every hit through 2368. -/
theorem lower : ∃ f : ℕ → Bool, SignLaw f ∧ ¬ Hit f 2368 :=
  ⟨extendSigns table, extendSigns_law table, noHit_of_test (extendSigns_law table) witness_rows⟩

/-- Every sign colouring has a hit through 2369, and this bound is sharp. -/
theorem solution : AutoMath.Statements.GyarmatiRuzsaSigns :=
  ⟨upper, lower⟩

end AutoMath.GyarmatiRuzsaSigns
