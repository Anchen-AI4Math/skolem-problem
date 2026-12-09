import HankelPrecision
import Mathlib.LinearAlgebra.Matrix.Adjugate

namespace SkolemPrecision

open Matrix

private theorem complement_det {R : Type*} [CommRing R] {k : ℕ}
    (P : Matrix (Fin k) (Fin k) R) (idem : IsIdempotentElem P)
    (i j : Fin k) (pivot : IsUnit (P i j)) : (1-P).det = 0 := by
  have zero : (1-P)*P = 0 := by rw [sub_mul,one_mul,idem.eq,sub_self]
  have eq := congrArg ((1-P).adjugate * ·) zero
  rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul,one_mul,mul_zero] at eq
  have entry : (1-P).det * P i j = 0 := congrFun (congrFun eq i) j
  exact pivot.mul_right_cancel (entry.trans (zero_mul _).symm)

private def columns {R : Type*} [CommRing R] {k : ℕ}
    (T : Matrix (Fin k) (Fin k) R) (b : Matrix (Fin k) (Fin 1) R) :
    Matrix (Fin k) (Fin k) R := fun i j => (T^j.val*b) i 0

private def rows {R : Type*} [CommRing R] {k : ℕ}
    (a : Matrix (Fin 1) (Fin k) R) (T : Matrix (Fin k) (Fin k) R) :
    Matrix (Fin k) (Fin k) R := fun i j => (a*T^i.val) 0 j

private theorem hankel_factor {R : Type*} [CommRing R] {k : ℕ}
    (a : Matrix (Fin 1) (Fin k) R) (T : Matrix (Fin k) (Fin k) R)
    (b : Matrix (Fin k) (Fin 1) R) :
    (fun i j : Fin k => observed a T b (i.val+j.val)) = rows a T * columns T b := by
  ext i j
  unfold observed
  rw [pow_add, Matrix.mul_assoc, Matrix.mul_assoc,
    ←Matrix.mul_assoc a (T^i.val), Matrix.mul_apply,Matrix.mul_apply]
  rfl

/-- A unit entry of the commuting projector suffices for a Hankel witness
over any nontrivial commutative ring. No basis for either summand is needed. -/
theorem projector_hankel_witness {R : Type*} [CommRing R] [Nontrivial R] {k : ℕ}
    (a : Matrix (Fin 1) (Fin k) R) (T P : Matrix (Fin k) (Fin k) R)
    (b : Matrix (Fin k) (Fin 1) R) (idem : IsIdempotentElem P) (comm : Commute T P)
    (i j : Fin k) (pivot : IsUnit (P i j))
    (nonzero : (Matrix.of fun l m : Fin k => observed a T b (l.val+m.val)).det ≠ 0) :
    ∃ n : Fin k, observed a T (P*b) n.val ≠ 0 := by
  by_contra! van
  have allZero := propagate _ _ (orbit_rec a T (P*b)) van
  let Q := 1-P
  have cQ : Commute T Q := (Commute.one_right T).sub_right comm
  have eq (n : ℕ) : observed a T b n = observed a T (Q*b) n := by
    have hz := allZero n
    simp only [observed,Q,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.sub_apply] at hz ⊢
    rw [hz,sub_zero]
  have cols : columns T (Q*b) = Q*columns T b := by
    ext l m
    change (T^m.val*(Q*b)) l 0 = _
    rw [←Matrix.mul_assoc,(cQ.pow_left m.val).eq,Matrix.mul_assoc,Matrix.mul_apply,Matrix.mul_apply]
    rfl
  apply nonzero
  change Matrix.det (fun l m : Fin k => observed a T b (l.val+m.val)) = 0
  simp_rw [eq]
  rw [hankel_factor,cols,Matrix.det_mul,Matrix.det_mul,complement_det P idem i j pivot,
    zero_mul,mul_zero]

end SkolemPrecision
