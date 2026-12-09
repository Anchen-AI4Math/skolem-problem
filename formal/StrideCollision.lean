import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.Data.Nat.Factorization.Basic

namespace SkolemStride

/-- Only the two-primary exponent can acquire a new divisor at a dyadic step. -/
theorem new_divisor {m S e : ℕ} (hm : m ≠ 0) (hS : S ≠ 0)
    (before : ¬ m ∣ S) (after : m ∣ S * 2^e) :
    S.factorization 2 < m.factorization 2 := by
  by_contra! bad
  apply before
  apply (Nat.factorization_le_iff_dvd hm hS).mp
  intro p
  by_cases same : p = 2
  · simpa [same] using bad
  · have h := (Nat.factorization_le_iff_dvd hm (mul_ne_zero hS (by positivity))).mpr after p
    simpa [Nat.factorization_mul hS (by positivity : (2:ℕ)^e ≠ 0),
      Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne same] using h

/-- A collision under a further dyadic sampling step bounds the two-primary
part of the stride already paid, in the field containing the root ratio. -/
theorem collision_stride {F : Type*} [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
    (x : F) {S e : ℕ} (hS : S ≠ 0) (before : x^S ≠ 1)
    (after : x^(S * 2^e) = 1) :
    2^(S.factorization 2) ≤ Module.finrank ℚ F := by
  let m := orderOf x
  have hd : m ∣ S * 2^e := orderOf_dvd_iff_pow_eq_one.mpr after
  have hm : m ≠ 0 := by
    intro h
    simp only [h, zero_dvd_iff] at hd
    exact (mul_ne_zero hS (by positivity)) hd
  have before' : ¬ m ∣ S := fun h => before (orderOf_dvd_iff_pow_eq_one.mp h)
  have hdiv : 2^(S.factorization 2+1) ∣ m :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hm).mpr (new_divisor hm hS before' hd)
  have small := Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hm)) (Nat.totient_dvd_of_dvd hdiv)
  have hdegree : m.totient ≤ Module.finrank ℚ F := by
    have hirr : Irreducible (Polynomial.cyclotomic (Nat.lcm m m) ℚ) :=
      Polynomial.cyclotomic.irreducible_rat (by simpa using Nat.pos_of_ne_zero hm)
    simpa [m] using (IsPrimitiveRoot.orderOf x).lcm_totient_le_finrank
      (K := ℚ) (IsPrimitiveRoot.orderOf x) hirr
  apply le_trans _ hdegree
  simpa [Nat.totient_prime_pow_succ Nat.prime_two] using small

/-- Capturing an odd order from a fixed finite-field exponent consumes the
corresponding factor of the remaining gcd quotient. -/
theorem charge_gcd {V S q h : ℕ} (unused : q ∣ V / Nat.gcd V S) (inStep : q ∣ h) :
    Nat.gcd V S * q ∣ Nat.gcd V (S*h) := by
  apply Nat.dvd_gcd
  · have hd := Nat.mul_dvd_mul_left (Nat.gcd V S) unused
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left V S)] at hd
  · exact Nat.mul_dvd_mul (Nat.gcd_dvd_right V S) inStep

/-- Absorbed factors multiply along a path, even with uncharged intervening steps. -/
theorem charges_dvd {V : ℕ} (stride cost : ℕ → ℕ)
    (step : ∀ i, Nat.gcd V (stride i) * cost i ∣ Nat.gcd V (stride (i+1))) (n : ℕ) :
    (∏ i ∈ Finset.range n, cost i) ∣ V := by
  have path (m : ℕ) : (∏ i ∈ Finset.range m, cost i) ∣ Nat.gcd V (stride m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ]
      exact dvd_trans (Nat.mul_dvd_mul ih (dvd_refl (cost m))) (step m)
  exact dvd_trans (path n) (Nat.gcd_dvd_left V (stride n))

end SkolemStride
