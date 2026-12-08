import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Data.ZMod.Basic

namespace SkolemPrecision

open Matrix

/-- A square matrix factoring through fewer coordinates has zero determinant,
including over rings with zero divisors. -/
theorem det_rectangular {R : Type*} [CommRing R] {r k : ℕ} (small : r < k)
    (A : Matrix (Fin k) (Fin r) R) (B : Matrix (Fin r) (Fin k) R) :
    (A * B).det = 0 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le small.le
  let U : Matrix (Fin (r+s)) (Fin (r+s)) R := fun i =>
    Fin.addCases (A i) (fun _ => 0)
  let V : Matrix (Fin (r+s)) (Fin (r+s)) R := fun j =>
    Fin.addCases (fun a => B a) (fun _ _ => 0) j
  have padded : A * B = U * V := by
    ext i j
    rw [Matrix.mul_apply,Matrix.mul_apply,Fin.sum_univ_add]
    simp only [U,V,Fin.addCases_left,Fin.addCases_right,zero_mul,Finset.sum_const_zero,add_zero]
  have zeroRow : V.det = 0 := by
    apply Matrix.det_eq_zero_of_row_eq_zero (Fin.natAdd r (⟨0,by omega⟩ : Fin s))
    intro j
    unfold V
    rw [Fin.addCases_right]
  rw [padded,Matrix.det_mul,zeroRow,mul_zero]

def hankel (k : ℕ) (y : ℕ → ℤ) : Matrix (Fin k) (Fin k) ℤ :=
  fun i j => y (i.val+j.val)

def observed {R : Type*} [CommRing R] {r : ℕ}
    (row : Matrix (Fin 1) (Fin r) R) (T : Matrix (Fin r) (Fin r) R)
    (col : Matrix (Fin r) (Fin 1) R) (n : ℕ) : R := (row * T^n * col) 0 0

/-- A first block of k zero observations propagates under a monic recurrence. -/
theorem propagate {R : Type*} [CommRing R] {k : ℕ} (g : ℕ → R) (a : Fin k → R)
    (rec : ∀ n, g (n+k) = ∑ i, a i * g (n+i.val)) (first : ∀ i : Fin k, g i.val=0) :
    ∀ n, g n=0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n<k
    · exact first ⟨n,hn⟩
    · rw [show n=(n-k)+k by omega, rec]
      apply Finset.sum_eq_zero
      intro i _
      rw [ih (n-k+i.val) (by have := i.isLt; omega),mul_zero]

/-- Over Z/mZ, subtract a lower-dimensional matrix orbit from the integer
Hankel observations. If the determinant survives modulo m, at least one of
the first k residual observations survives. No field or primality premise. -/
theorem hankel_survivor (k r m : ℕ) (small : r<k) (y : ℕ → ℤ)
    (g : ℕ → ZMod m) (a : Fin k → ZMod m)
    (rec : ∀ n, g (n+k) = ∑ i, a i*g (n+i.val))
    (row : Matrix (Fin 1) (Fin r) (ZMod m)) (T : Matrix (Fin r) (Fin r) (ZMod m))
    (col : Matrix (Fin r) (Fin 1) (ZMod m))
    (split : ∀ n, (y n : ZMod m) = g n + observed row T col n)
    (nondiv : ¬(m:ℤ) ∣ (hankel k y).det) : ∃ i : Fin k, g i.val ≠ 0 := by
  classical
  by_contra! vanished
  have allZero := propagate g a rec vanished
  let X : Matrix (Fin k) (Fin r) (ZMod m) := fun i t => (row*T^i.val) 0 t
  let Y : Matrix (Fin r) (Fin k) (ZMod m) := fun t j => (T^j.val*col) t 0
  have factor : (hankel k y).map (Int.castRingHom (ZMod m)) = X*Y := by
    ext i j
    change (y (i.val+j.val) : ZMod m) = (X*Y) i j
    rw [split,allZero,zero_add]
    unfold observed
    rw [pow_add]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc row (T^i.val) (T^j.val * col)]
    rw [Matrix.mul_apply,Matrix.mul_apply]
  apply nondiv
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp
  change (Int.castRingHom (ZMod m)) (hankel k y).det = 0
  rw [RingHom.map_det]
  change ((hankel k y).map (Int.castRingHom (ZMod m))).det = 0
  rw [factor]
  exact det_rectangular small X Y

/-- Cayley--Hamilton supplies the recurrence of the observed component. -/
theorem orbit_rec {R : Type*} [CommRing R] [Nontrivial R] {k : ℕ}
    (row : Matrix (Fin 1) (Fin k) R) (T : Matrix (Fin k) (Fin k) R)
    (col : Matrix (Fin k) (Fin 1) R) (n : ℕ) :
    observed row T col (n+k) = ∑ i : Fin k, -T.charpoly.coeff i.val * observed row T col (n+i.val) := by
  have leading : T.charpoly.coeff k = 1 := by
    simpa [Polynomial.leadingCoeff] using T.charpoly_monic.leadingCoeff
  have annihilator := T.aeval_self_charpoly
  rw [Polynomial.aeval_eq_sum_range] at annihilator
  simp only [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin,Finset.sum_range_succ,leading,one_smul] at annihilator
  have power : T^k = -(∑ i ∈ Finset.range k, T.charpoly.coeff i • T^i) :=
    eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using annihilator)
  unfold observed
  simp_rw [pow_add]
  rw [power]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_apply, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_assoc, neg_mul, Finset.sum_neg_distrib]
  exact congrArg Neg.neg (Fin.sum_univ_eq_sum_range
    (fun x : ℕ => T.charpoly.coeff x * (row * (T^n * (T^x * col))) 0 0) k).symm

/-- Concrete two-orbit form. Both observation laws are built from matrices;
no recurrence certificate or rank assumption about the Hankel data is supplied. -/
theorem matrix_orbit_survivor {m k r : ℕ} [Nontrivial (ZMod m)] (small : r < k)
    (y : ℕ → ℤ)
    (a : Matrix (Fin 1) (Fin k) (ZMod m)) (S : Matrix (Fin k) (Fin k) (ZMod m))
    (b : Matrix (Fin k) (Fin 1) (ZMod m))
    (c : Matrix (Fin 1) (Fin r) (ZMod m)) (T : Matrix (Fin r) (Fin r) (ZMod m))
    (f : Matrix (Fin r) (Fin 1) (ZMod m))
    (split : ∀ n, (y n : ZMod m) = observed a S b n + observed c T f n)
    (nondiv : ¬(m:ℤ) ∣ (hankel k y).det) :
    ∃ i : Fin k, observed a S b i.val ≠ 0 :=
  hankel_survivor k r m small y _ _ (orbit_rec a S b) c T f split nondiv

/-- k+1 equal residues certify a whole matrix-observation progression.
Use over ZMod (2^(c+1)) with residue 2^c for a valuation-c leaf. -/
theorem constant_samples {R : Type*} [CommRing R] [Nontrivial R] {k : ℕ}
    (row : Matrix (Fin 1) (Fin k) R) (T : Matrix (Fin k) (Fin k) R)
    (col : Matrix (Fin k) (Fin 1) R) (start step : ℕ) (value : R)
    (samples : ∀ j, j≤k → observed row T col (start+step*j)=value) :
    ∀ j, observed row T col (start+step*j)=value := by
  let S := T^step
  let a := row*T^start
  let g := observed a S col
  have atStep (j : ℕ) : observed row T col (start+step*j) = g j := by
    simp only [g,a,S,observed,pow_add,pow_mul,Matrix.mul_assoc]
  have recurrence := orbit_rec a S col
  let diff := fun j => g (j+1)-g j
  have hdiff : ∀ n, diff (n+k) = ∑ i : Fin k, -S.charpoly.coeff i.val * diff (n+i.val) := by
    intro n
    change g (n+k+1)-g (n+k) = _
    rw [show n+k+1=n+1+k by omega,show g (n+1+k)=_ from recurrence (n+1),
        show g (n+k)=_ from recurrence n,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [diff,mul_sub]
    rw [show n+1+i.val=n+i.val+1 by omega]
  have vanishes := propagate diff _ hdiff (by
    intro i
    change g (i.val+1) - g i.val = 0
    rw [←atStep,←atStep,samples _ (by omega),samples _ (by omega),sub_self])
  intro j
  rw [atStep]
  induction j with
  | zero => exact (atStep 0).symm.trans (samples 0 (by omega))
  | succ j ih =>
    have eq : g (j+1)-g j=0 := vanishes j
    exact (sub_eq_zero.mp eq).trans ih

end SkolemPrecision
