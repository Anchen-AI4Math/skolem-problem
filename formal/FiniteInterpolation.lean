import Mathlib.Data.Nat.Multiplicity
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import HankelPrecision

namespace SkolemIsolation

open Polynomial
open scoped Polynomial

/-- The odd part of j! is invertible modulo 2^E. Clearing only that part
retains an extra factor of 2^j in each Mahler term for a stride 1+4D. -/
theorem factorial_weight (E j : ℕ) :
    ∃ b : ZMod (2^E), (j.factorial : ZMod (2^E))*b = 2^j := by
  by_cases hj : j = 0
  · subst j; exact ⟨1, by simp⟩
  have finite : FiniteMultiplicity 2 j.factorial :=
    Nat.finiteMultiplicity_iff.mpr ⟨by decide, Nat.factorial_pos _⟩
  let t := multiplicity 2 j.factorial
  have ht : t ≤ j := by
    have lt := Nat.emultiplicity_two_factorial_lt hj
    rw [finite.emultiplicity_eq_multiplicity] at lt
    exact_mod_cast lt.le
  obtain ⟨s,hs,hodd⟩ := finite.exists_eq_pow_mul_and_not_dvd
  have cop := ((Nat.prime_two.coprime_iff_not_dvd).mpr hodd).symm.pow_right E
  obtain ⟨v,hv⟩ := (ZMod.isUnit_iff_coprime s (2^E)).mpr cop
  refine ⟨(↑v⁻¹ : ZMod (2^E))*2^(j-t), ?_⟩
  rw [hs,Nat.cast_mul,Nat.cast_pow,← hv]
  push_cast
  change ((2 : ZMod (2^E))^t * (v : ZMod (2^E))) * ((↑v⁻¹ : ZMod (2^E)) * 2^(j-t)) = 2^j
  rw [mul_assoc, ← mul_assoc (v : ZMod (2^E)), Units.mul_inv, one_mul, ← pow_add]
  congr 1; omega

noncomputable def weight (E j : ℕ) : ZMod (2^E) := (factorial_weight E j).choose

noncomputable def mahlerPoly (E : ℕ) (v : ℕ → ZMod (2^E)) : (ZMod (2^E))[X] :=
  ∑ j ∈ Finset.range E, C (2^j * weight E j * v j) * descPochhammer _ j

theorem mahler_eval (E n : ℕ) (v : ℕ → ZMod (2^E)) :
    (mahlerPoly E v).eval (n : ZMod (2^E)) = ∑ j ∈ Finset.range E, 4^j * v j * n.choose j := by
  simp only [mahlerPoly, eval_finsetSum, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial]
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have weight_eq := (factorial_weight E j).choose_spec
  change (j.factorial : ZMod (2^E)) * weight E j = 2^j at weight_eq
  calc
    _ = (2^j * ((j.factorial : ZMod (2^E))*weight E j)) * v j * n.choose j := by ring
    _ = _ := by rw [weight_eq, ← mul_pow]; norm_num

/-- Scalar observation of a power in any (possibly noncommutative) ring,
using the binomial formula before mapping to the finite residue ring. -/
theorem stride_interpolant {R : Type*} [Ring R] (E : ℕ) (D : R) (obs : R →+ ZMod (2^E))
    (n : ℕ) :
    (mahlerPoly E (fun j => obs (D^j))).eval (n : ZMod (2^E)) = obs ((1+4 • D)^n) := by
  rw [mahler_eval, add_comm (1:R), (Commute.one_right _).add_pow, map_sum]
  have term (j : ℕ) :
      obs ((4 • D)^j * 1^(n-j) * (n.choose j : R)) =
        (4 : ZMod (2^E))^j * obs (D^j) * n.choose j := by
    rw [one_pow, mul_one, ← nsmul_eq_mul', smul_pow, map_nsmul, map_nsmul,
      nsmul_eq_mul, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  simp_rw [term]
  let f := fun j => (4 : ZMod (2^E))^j * obs (D^j) * (n.choose j)
  change ∑ j ∈ Finset.range E, f j = ∑ j ∈ Finset.range (n+1), f j
  rcases le_total E (n+1) with h | h
  · apply Finset.sum_subset_zero_on_sdiff (Finset.range_mono h)
    · intro j hj
      have le : E ≤ j := by simpa using (Finset.mem_sdiff.mp hj).2
      have z : (4 : ZMod (2^E))^j = 0 := by
        have dvd : 2^E ∣ 4^j := (pow_dvd_pow 2 le).trans (pow_dvd_pow_of_dvd (by decide : 2 ∣ 4) j)
        exact_mod_cast (ZMod.natCast_eq_zero_iff (4^j) (2^E)).mpr dvd
      simp [f,z]
    · simp
  · symm
    apply Finset.sum_subset_zero_on_sdiff (Finset.range_mono h)
    · intro j hj
      have lt : n < j := by simpa using (Finset.mem_sdiff.mp hj).2
      simp [f, Nat.choose_eq_zero_of_lt lt]
    · simp

/-- Specialization to the actual scalar observations used by the isolation
algorithm. The polynomial has integer coefficients and one fixed choice
works for every index of this residue class. -/
theorem integer_interpolant {k : ℕ} (E : ℕ)
    (a : Matrix (Fin 1) (Fin k) (ZMod (2^E)))
    (T D : Matrix (Fin k) (Fin k) (ZMod (2^E)))
    (b : Matrix (Fin k) (Fin 1) (ZMod (2^E))) (h z : ℕ)
    (stride : T^h = 1+4 • D) :
    ∃ P : ℤ[X], ∀ n : ℕ,
      ((P.eval (n:ℤ) : ℤ) : ZMod (2^E)) = SkolemPrecision.observed a T b (z+h*n) := by
  let obs : Matrix (Fin k) (Fin k) (ZMod (2^E)) →+ ZMod (2^E) :=
    { toFun := fun M => ((a*T^z)*M*b) 0 0
      map_zero' := by simp
      map_add' := by intro M Q; simp [Matrix.mul_add, Matrix.add_mul] }
  let f := Int.castRingHom (ZMod (2^E))
  obtain ⟨P,hP⟩ := Polynomial.map_surjective f (ZMod.intCast_surjective (n := 2^E))
    (mahlerPoly E (fun j => obs (D^j)))
  refine ⟨P,fun n => ?_⟩
  change f (P.eval (n:ℤ)) = _
  rw [← eval_map_apply, hP]
  rw [map_natCast]
  rw [stride_interpolant, ← stride]
  simp only [obs, AddMonoidHom.coe_mk, ZeroHom.coe_mk, SkolemPrecision.observed,
    pow_add, pow_mul, Matrix.mul_assoc]

end SkolemIsolation
