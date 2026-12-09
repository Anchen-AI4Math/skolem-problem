import HankelPrecision
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace SkolemPrecision

variable {F : Type*} [Field F] {k : ℕ}

def shiftSum {r : ℕ} (u : ℕ → F) (c : Fin r → F) (n : ℕ) :=
  ∑ i, c i * u (n+i.val)

/-- Every linear combination of shifts satisfies the supplied recurrence. -/
theorem shiftSum_rec {r : ℕ} (u : ℕ → F) (a : Fin k → F) (c : Fin r → F)
    (rec : ∀ n, u (n+k) = shiftSum u a n) (n : ℕ) :
    shiftSum u c (n+k) = shiftSum (shiftSum u c) a n := by
  unfold shiftSum at rec ⊢
  simp_rw [show ∀ i : Fin r, n+k+i.val = n+i.val+k by intro i; omega,
    rec, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [show n+i.val+j.val = n+j.val+i.val by omega]
  ring

/-- A trial recurrence of order r can be checked from k+r samples,
including the singular and zero-sequence cases. -/
theorem recurrence_iff_samples {r : ℕ} (u : ℕ → F) (a : Fin k → F) (c : Fin r → F)
    (rec : ∀ n, u (n+k) = shiftSum u a n) :
    (∀ n, u (n+r) = shiftSum u c n) ↔
    ∀ j : Fin k, u (j.val+r) = shiftSum u c j.val := by
  refine ⟨fun h i => h i.val, fun first n => ?_⟩
  let g := fun j => u (j+r) - shiftSum u c j
  have rg (j : ℕ) : g (j+k) = ∑ i, a i * g (j+i.val) := by
    change u (j+k+r) - shiftSum u c (j+k) = _
    rw [show j+k+r = j+r+k by omega, rec, shiftSum_rec u a c rec]
    simp only [shiftSum, g, mul_sub, Finset.sum_sub_distrib, Nat.add_right_comm j r]
  exact sub_eq_zero.mp (propagate g a rg (fun i => sub_eq_zero.mpr (first i)) n)

def hankelOver (u : ℕ → F) (k : ℕ) : Matrix (Fin k) (Fin k) F :=
  fun i j => u (i.val+j.val)

/-- The initial k by k Hankel matrix detects independence of the first
k shifts as infinite sequences. -/
theorem hankel_nonsingular_iff (u : ℕ → F) (a : Fin k → F)
    (rec : ∀ n, u (n+k) = shiftSum u a n) :
    (hankelOver u k).det ≠ 0 ↔
    Function.Injective (fun c : Fin k → F => shiftSum u c) := by
  have rowEq (c : Fin k → F) (j : Fin k) :
      (hankelOver u k).mulVec c j = shiftSum u c j.val := by
    simp [hankelOver, Matrix.mulVec, dotProduct, shiftSum, mul_comm]
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  constructor
  · intro h c d hd
    apply h
    funext j
    rw [rowEq,rowEq]
    exact congrFun hd j.val
  · intro h c d hd
    apply h
    funext n
    let g := fun j => shiftSum u c j - shiftSum u d j
    have rg (j : ℕ) : g (j+k) = ∑ i, a i*g (j+i.val) := by
      change shiftSum u c (j+k) - shiftSum u d (j+k) = _
      rw [shiftSum_rec u a c rec, shiftSum_rec u a d rec]
      simp [shiftSum, g, mul_sub, Finset.sum_sub_distrib]
    apply sub_eq_zero.mp (propagate g a rg ?_ n)
    intro i
    exact sub_eq_zero.mpr (by simpa only [rowEq] using congrFun hd i)

end SkolemPrecision
