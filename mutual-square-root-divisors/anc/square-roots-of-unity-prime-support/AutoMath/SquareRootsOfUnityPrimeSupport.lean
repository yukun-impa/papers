import Mathlib.Data.Nat.Factorization.Basic
import AutoMath.SquareRootsOfUnityThreePrimes
import AutoMath.SquareRootsOfUnityEvenModuli

/-!
Cherukupally, arXiv:2603.17434v1, Conjecture 3.4 for moduli with at most
three distinct prime factors after division by the gcd with four.
-/
namespace AutoMath.SquareRootsOfUnityPrimeSupport

/-- Retain the lower bound on each base needed in the odd case, even for a
padding factor. The base 2 is allowed when the quotient is even. -/
private def Base (m p : Nat) : Prop := p.Prime ∧ (m % 2 = 1 → 2 < p)

/-- Expand the support once for both parity cases. Only the powers must be
coprime, so the padding prime can coincide with a prime in the support. -/
private theorem three_powers {m : Nat} (hm : m ≠ 0) (hc : m.primeFactors.card ≤ 3) :
    ∃ p q r i j k : Nat, Base m p ∧ Base m q ∧ Base m r ∧
      m = p^i * q^j * r^k ∧ Nat.Coprime (p^i) (q^j) ∧
      Nat.Coprime (p^i) (r^k) ∧ Nat.Coprime (q^j) (r^k) := by
  have hprod := Nat.prod_primeFactors_pow_factorization hm
  have pad : Base m 3 := ⟨Nat.prime_three, fun _ => by decide⟩
  have base : ∀ p ∈ m.primeFactors, Base m p := by
    intro p hp
    obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
    refine ⟨hprime, fun ho => lt_of_le_of_ne hprime.two_le ?_⟩
    rintro rfl
    omega
  have sizes : m.primeFactors.card = 0 ∨ m.primeFactors.card = 1 ∨
      m.primeFactors.card = 2 ∨ m.primeFactors.card = 3 := by omega
  rcases sizes with h | h | h | h
  · refine ⟨3, 3, 3, 0, 0, 0, pad, pad, pad, ?_, by simp, by simp, by simp⟩
    simpa [Finset.card_eq_zero.mp h] using hprod
  · obtain ⟨p, hs⟩ := Finset.card_eq_one.mp h
    refine ⟨p, 3, 3, m.factorization p, 0, 0, base p (by simp [hs]), pad, pad,
      ?_, by simp, by simp, by simp⟩
    simpa [hs] using hprod
  · obtain ⟨p, q, hpq, hs⟩ := Finset.card_eq_two.mp h
    have hp := base p (by simp [hs])
    have hq := base q (by simp [hs])
    refine ⟨p, q, 3, m.factorization p, m.factorization q, 0, hp, hq, pad,
      ?_, Nat.coprime_pow_primes _ _ hp.1 hq.1 hpq, by simp, by simp⟩
    simpa [hs, hpq] using hprod
  · obtain ⟨p, q, r, hpq, hpr, hqr, hs⟩ := Finset.card_eq_three.mp h
    have hp := base p (by simp [hs])
    have hq := base q (by simp [hs])
    have hr := base r (by simp [hs])
    refine ⟨p, q, r, m.factorization p, m.factorization q, m.factorization r,
      hp, hq, hr, ?_, Nat.coprime_pow_primes _ _ hp.1 hq.1 hpq,
      Nat.coprime_pow_primes _ _ hp.1 hr.1 hpr, Nat.coprime_pow_primes _ _ hq.1 hr.1 hqr⟩
    simpa [hs, hpq, hpr, hqr, Nat.mul_assoc] using hprod

/-- The literal mutual-divisor filter for every modulus with at most three
distinct primes in the normalized quotient. -/
theorem length_le_three (n : Nat) (hn : 1 < n)
    (hc : (n / Nat.gcd n 4).primeFactors.card ≤ 3) :
    ((List.range n).filter
      (fun a => 1 ≤ a && (a * a - 1) % n == 0 && (n * n - 1) % a == 0)).length ≤ 3 := by
  let d := Nat.gcd n 4
  let m := n / d
  have hnm : n = d * m := (Nat.mul_div_cancel' (Nat.gcd_dvd_left n 4)).symm
  have hm : 0 < m := Nat.div_gcd_pos_of_pos_left 4 (by omega)
  obtain ⟨p, q, r, i, j, k, hp, hq, hr, he, hpq, hpr, hqr⟩ :=
    three_powers hm.ne' hc
  have cases_d : d = 1 ∨ d = 2 ∨ d = 4 := by
    have hd : d ∣ 2^2 := Nat.gcd_dvd_right n 4
    obtain ⟨e, he2, hde⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    rw [hde]
    rcases (show e = 0 ∨ e = 1 ∨ e = 2 by omega) with rfl | rfl | rfl <;> decide
  -- Only m and 4/d need to be coprime. At d = 4 there is no parity restriction.
  have odd (hd : d = 1 ∨ d = 2) : m % 2 = 1 := by
    have hcop : Nat.Coprime m (4 / d) :=
      Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right n (by decide))
    have htwo : 2 ∣ 4 / d := by
      rcases hd with h | h <;> rw [h] <;> decide
    exact Nat.odd_iff.mp (hcop.coprime_dvd_right htwo).odd_of_right
  rcases cases_d with h1 | heven
  · have ho := odd (.inl h1)
    have hn' : n = m := by rw [hnm, h1, Nat.one_mul]
    exact SquareRootsOfUnityThreePrimes.length_le_three_odd_prime_powers n p q r i j k hn
      (Nat.prime_def.mp hp.1) (Nat.prime_def.mp hq.1) (Nat.prime_def.mp hr.1)
      (hp.2 ho) (hq.2 ho) (hr.2 ho) (hn'.trans he) hpq hpr hqr
  · have hd : d = 4 ∨ d = 2 ∧ m % 2 = 1 := by
      rcases heven with h2 | h4
      · exact .inr ⟨h2, odd (.inr h2)⟩
      · exact .inl h4
    exact SquareRootsOfUnityEvenModuli.length_le_three_even_moduli n d m p q r i j k hn
      hnm hd (Nat.prime_def.mp hp.1) (Nat.prime_def.mp hq.1) (Nat.prime_def.mp hr.1)
      he hpq hpr hqr

end AutoMath.SquareRootsOfUnityPrimeSupport
