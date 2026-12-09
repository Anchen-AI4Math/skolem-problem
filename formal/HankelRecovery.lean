import HankelPrecision
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Tactic

namespace SkolemPrecision

open Matrix

/-- The Cramer numerator uses only observations with index below 2m. -/
def replacedHankel (m : ℕ) (y : ℕ → ℤ) (i : Fin m) :=
  (hankel m y).updateCol i (fun j => y (j.val+m))

theorem hankel_cramer_eq {m : ℕ} (y : ℕ → ℤ) (c : Fin m → ℤ)
    (law : ∀ n, y (n+m) = ∑ j, c j*y (n+j.val)) (i : Fin m) :
    (replacedHankel m y i).det = (hankel m y).det*c i := by
  let H := hankel m y
  have system : H *ᵥ c = fun j => y (j.val+m) := by
    funext j
    rw [law j.val]
    simp only [mulVec,dotProduct,H,hankel,mul_comm]
  change (H.updateCol i (fun j => y (j.val+m))).det = H.det*c i
  rw [←cramer_apply,←system,cramer_eq_adjugate_mulVec,mulVec_mulVec,adjugate_mul,
    smul_mulVec,one_mulVec]
  rfl

/-- Exact integer division recovers each coefficient whenever the initial
Hankel matrix of the supplied recurrence order is nonsingular. -/
theorem hankel_recover {m : ℕ} (y : ℕ → ℤ) (c : Fin m → ℤ)
    (law : ∀ n, y (n+m) = ∑ j, c j*y (n+j.val)) (nz : (hankel m y).det ≠ 0) (i : Fin m) :
    (replacedHankel m y i).det / (hankel m y).det = c i := by
  rw [hankel_cramer_eq y c law,Int.mul_ediv_cancel_left _ nz]

/-- Magnitudes of all Cramer integers in terms of the first 2m samples. -/
theorem hankel_minor_height (m B : ℕ) (y : ℕ → ℤ)
    (samples : ∀ n < 2*m, |y n| ≤ (2:ℤ)^B) :
    let bound := (2:ℤ)^(m*(m.log2+1+B))
    |(hankel m y).det| ≤ bound ∧ ∀ i : Fin m, |(replacedHankel m y i).det| ≤ bound := by
  have entry (i j : Fin m) : |hankel m y i j| ≤ (2:ℤ)^B :=
    samples _ (by have := i.isLt; have := j.isLt; omega)
  have bound (A : Matrix (Fin m) (Fin m) ℤ) (small : ∀ i j, |A i j| ≤ (2:ℤ)^B) :
      |A.det| ≤ (2:ℤ)^(m*(m.log2+1+B)) := by
    have det := Matrix.det_le (abv := AbsoluteValue.abs) small
    have fact : m.factorial ≤ (2^(m.log2+1))^m :=
      (Nat.factorial_le_pow m).trans (Nat.pow_le_pow_left Nat.lt_log2_self.le _)
    have cast : (m.factorial:ℤ) ≤ ((2:ℤ)^(m.log2+1))^m := by exact_mod_cast fact
    calc
      |A.det| ≤ (m.factorial:ℤ) * ((2:ℤ)^B)^m := by simpa [nsmul_eq_mul] using det
      _ ≤ ((2:ℤ)^(m.log2+1))^m * ((2:ℤ)^B)^m := by gcongr
      _ = _ := by rw [←mul_pow,←pow_add,←pow_mul,Nat.mul_comm]
  refine ⟨bound _ entry, fun i => bound _ fun l j => ?_⟩
  by_cases equal : j=i
  · subst j
    simpa [replacedHankel] using samples (l.val+m) (by have := l.isLt; omega)
  · simpa [replacedHankel,Matrix.updateCol_ne equal] using entry l j

end SkolemPrecision
