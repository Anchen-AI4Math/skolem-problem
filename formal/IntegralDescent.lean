import FiniteRecurrence
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

namespace SkolemPrecision

open Polynomial
open scoped Polynomial

private theorem integral_annihilator {V : Type*} [AddCommGroup V] [Module ℚ V]
    (S : Module.End ℚ V) (u : V) (p : ℤ[X]) (monic : p.Monic)
    (q : ℚ[X]) (nq : q ≠ 0) (hp : aeval S (p.map (algebraMap ℤ ℚ)) u = 0)
    (hq : aeval S q u = 0) :
    ∃ b : ℤ[X], b.Monic ∧ b.natDegree ≤ q.natDegree ∧
      aeval S (b.map (algebraMap ℤ ℚ)) u = 0 := by
  let f := algebraMap ℤ ℚ
  let d := EuclideanDomain.gcd (p.map f) q
  have dp : d ∣ p.map f := EuclideanDomain.gcd_dvd_left ..
  have dq : d ∣ q := EuclideanDomain.gcd_dvd_right ..
  have nd : d ≠ 0 := ne_zero_of_dvd_ne_zero nq dq
  have hu : aeval S d u = 0 := by
    rw [show d = _ from EuclideanDomain.gcd_eq_gcd_ab (p.map f) q,
      mul_comm (p.map f),mul_comm q,map_add,map_mul,map_mul,LinearMap.add_apply,
      Module.End.mul_apply,Module.End.mul_apply,hp,hq,map_zero,map_zero,zero_add]
  let m := d * C d.leadingCoeff⁻¹
  have monM : m.Monic := monic_mul_leadingCoeff_inv nd
  have assoc : Associated m d := (associated_mul_isUnit_left_iff
    (isUnit_C.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr nd)).isUnit)).mpr (Associated.refl d)
  obtain ⟨b,hb⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ monic
    (assoc.dvd_iff_dvd_left.mpr dp)
  rw [monM.leadingCoeff,map_one,mul_one] at hb
  have inj : Function.Injective f := Int.cast_injective
  have bm : b.Monic := inj.monic_map_iff.mpr (hb ▸ monM)
  refine ⟨b,bm,?_,?_⟩
  · rw [←natDegree_map_eq_of_injective inj,hb]
    exact natDegree_le_of_dvd (assoc.dvd_iff_dvd_left.mpr dq) nq
  · rw [hb,show m=C d.leadingCoeff⁻¹*d from mul_comm ..,map_mul,Module.End.mul_apply,hu,map_zero]

private noncomputable def recPoly {R : Type*} [CommRing R] {k : ℕ} (a : Fin k → R) : R[X] :=
  X^k-∑ i, C (a i)*X^i.val

private theorem recPoly_monic {R : Type*} [CommRing R] [Nontrivial R]
    {k : ℕ} (a : Fin k → R) : (recPoly a).Monic := monic_X_pow_sub (degree_sum_fin_lt a)

private theorem recPoly_degree {R : Type*} [CommRing R] [Nontrivial R]
    {k : ℕ} (a : Fin k → R) : (recPoly a).natDegree = k := by
  apply natDegree_eq_of_degree_eq_some
  rw [recPoly,degree_sub_eq_left_of_degree_lt,degree_X_pow]
  simpa only [degree_X_pow] using degree_sum_fin_lt a

private def shift : Module.End ℚ (ℕ → ℚ) where
  toFun u n := u (n+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem shift_power (u : ℕ → ℚ) (n j : ℕ) : (shift^j) u n = u (n+j) := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih => rw [pow_succ',Module.End.mul_apply]; exact (ih (n+1)).trans (by congr 1; omega)

private theorem annihilates {r : ℕ} (c : Fin r → ℚ) (u : ℕ → ℚ)
    (law : ∀ n, u (n+r) = shiftSum u c n) : aeval shift (recPoly c) u = 0 := by
  ext n
  simp only [recPoly,map_sub,map_pow,aeval_X,map_sum,map_mul,aeval_C,LinearMap.sub_apply,
    LinearMap.sum_apply,Pi.sub_apply,Finset.sum_apply,Module.End.mul_apply,shift_power,
    Module.algebraMap_end_apply,Pi.smul_apply,smul_eq_mul]
  exact sub_eq_zero.mpr (law n)

/-- Singular Hankel descent for the actual integer phase. The lower-order
recurrence has integer coefficients even when the kernel was found over ℚ. -/
theorem singular_integer_phase_drop {d : ℕ}
    (a : Matrix (Fin 1) (Fin d) ℤ) (Cmat : Matrix (Fin d) (Fin d) ℤ)
    (b : Matrix (Fin d) (Fin 1) ℤ) (z step : ℕ) :
    let y := fun n => observed a Cmat b (z+step*n)
    (hankel d y).det = 0 → ∃ m < d, ∃ c : Fin m → ℤ,
      ∀ n, y (n+m) = ∑ i, c i * y (n+i.val) := by
  intro y singular
  let u := fun n => (y n : ℚ)
  obtain ⟨r,rd,c,rc⟩ := singular_integer_phase_rational_drop a Cmat b z step singular
  let T := Cmat^step
  let A := fun i : Fin d => -T.charpoly.coeff i.val
  let f := algebraMap ℤ ℚ
  have phase (n : ℕ) : y n = observed (a*Cmat^z) T b n := by
    simp only [y,observed,T,pow_add,pow_mul,Matrix.mul_assoc]
  have full (n : ℕ) : u (n+d) = shiftSum u (fun i => f (A i)) n := by
    have law := orbit_rec (a*Cmat^z) T b n
    simp only [←phase] at law
    change f (y (n+d)) = ∑ i : Fin d, f (-T.charpoly.coeff i.val) * f (y (n+i.val))
    simpa only [map_sum,map_mul] using congrArg f law
  have lift : (recPoly A).map f = recPoly (fun i => f (A i)) := by
    simp only [recPoly,Polynomial.map_sub,Polynomial.map_pow,map_X,Polynomial.map_sum,
      Polynomial.map_mul,map_C]
  obtain ⟨P,monic,degree,van⟩ := integral_annihilator shift u (recPoly A) (recPoly_monic _)
    (recPoly c) (recPoly_monic c).ne_zero (lift ▸ annihilates _ _ full) (annihilates _ _ rc)
  rw [recPoly_degree] at degree
  refine ⟨P.natDegree,degree.trans_lt rd,fun i => -P.coeff i.val,?_⟩
  intro n
  let Q := P.map f
  have degQ : Q.natDegree = P.natDegree := natDegree_map_eq_of_injective Int.cast_injective _
  have hz := congrFun van n
  change (aeval shift Q) u n = 0 at hz
  rw [aeval_eq_sum_range,degQ,Finset.sum_range_succ] at hz
  simp only [LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,Pi.add_apply,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,shift_power,Q,coeff_map,coeff_natDegree,
    monic.leadingCoeff,map_one,one_mul] at hz
  have eq := eq_neg_of_add_eq_zero_left ((add_comm ..).trans hz)
  apply (Int.cast_injective (α := ℚ))
  rw [Int.cast_sum,Fin.sum_univ_eq_sum_range (fun j => ((-P.coeff j * y (n+j):ℤ):ℚ)) P.natDegree]
  simpa only [Int.cast_mul,Int.cast_neg,neg_mul,Finset.sum_neg_distrib,f,u,eq_intCast] using eq

end SkolemPrecision
