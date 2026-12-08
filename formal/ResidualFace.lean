import SlopeLattice
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-! Powering a matrix whose characteristic polynomial has one residual face. -/
noncomputable section

namespace SkolemLattice
open Polynomial Matrix
open scoped Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem power_face_closed {K : Type*} [Field K] [CharP K 2] [IsAlgClosed K]
    (A : Matrix ι ι K) (b t : ℕ) (ht : 0<t) (H : K[X])
    (shape : A.charpoly = X^b * H.comp (X^t)) :
    (A^t).charpoly = X^b * H^t := by
  classical
  apply Polynomial.funext
  intro y
  let f : K[X] := X^t-C y
  have mon : f.Monic := monic_X_pow_sub_C _ ht.ne'
  have sp : f.Splits := IsAlgClosed.splits _
  have card : f.roots.card = t := by rw [sp.natDegree_eq_card_roots.symm]; exact natDegree_X_pow_sub_C
  have prod : f.roots.prod = y := by
    have h := sp.eval_eq_prod_roots_of_monic mon 0
    simpa [f,zero_pow ht.ne',CharTwo.neg_eq',Multiset.map_id'] using h.symm
  let N : K[X] →* K := Matrix.detMonoidHom.comp (aeval A).toMonoidHom
  have value (m : ℕ) (z : K) : N (X^m-C z) = (A^m).charpoly.eval z := by
    rw [Matrix.eval_charpoly]
    change (aeval A (X^m-C z)).det = _
    simp only [map_sub,map_pow,aeval_X,aeval_C]
    congr 1
    ext i j
    change (A^m) i j - (Matrix.scalar ι z) i j = (Matrix.scalar ι z) i j - (A^m) i j
    simp only [CharTwo.sub_eq_add,add_comm]
  have onroots : f.roots.map (fun z => N (X-C z)) = f.roots.map (fun z => z^b * H.eval y) := by
    apply Multiset.map_congr rfl
    intro z hz
    have root := (mem_roots mon.ne_zero).mp hz
    have zy : z^t=y := by simpa [IsRoot,f,sub_eq_zero] using root
    have val := value 1 z
    simpa [shape,eval_comp,zy] using val
  calc
    (A^t).charpoly.eval y = N f := (value t y).symm
    _ = ((f.roots.map fun z => X-C z).map N).prod := by
      conv_lhs => rw [sp.eq_prod_roots_of_monic mon]
      rw [map_multiset_prod]
    _ = (f.roots.map fun z => z^b * H.eval y).prod := by
      rw [Multiset.map_map]; exact congrArg Multiset.prod onroots
    _ = (X^b * H^t).eval y := by
      rw [Multiset.prod_map_mul,Multiset.prod_map_pow]
      simp [prod,card]
  all_goals rfl

/-- General decimation identity over any characteristic-two field. The argument
keeps all multiplicities, including when the stride is even. -/
theorem power_face {K : Type*} [Field K] [CharP K 2] (A : Matrix ι ι K)
    (b t : ℕ) (ht : 0<t) (H : K[X]) (shape : A.charpoly = X^b * H.comp (X^t)) :
    (A^t).charpoly = X^b * H^t := by
  let f := algebraMap K (AlgebraicClosure K)
  apply Polynomial.map_injective f (algebraMap K (AlgebraicClosure K)).injective
  have mapped := congrArg (Polynomial.map f) shape
  have h : (A.map f).charpoly = X^b * (H.map f).comp (X^t) := by
    simpa [Matrix.charpoly_map,Polynomial.map_comp] using mapped
  have finish := power_face_closed (A.map f) b t ht (H.map f) h
  have powers : (A.map f)^t = (A^t).map f := (map_pow f.mapMatrix A t).symm
  simpa [powers,Matrix.charpoly_map] using finish

/-- Reading the first coordinate of the first k+1 powers recovers each input coordinate. -/
private theorem first_row {k : ℕ} (a : Fin (k+1) → ZMod 2) (n : ℕ) (hn : n ≤ k)
    (j : Fin (k+1)) : (companion a ^ n) 0 j = if n=j.val then 1 else 0 := by
  induction n generalizing j with
  | zero =>
    simp only [pow_zero,Matrix.one_apply]
    congr 1
    exact propext (by simp [Fin.ext_iff])
  | succ n ih =>
    let i : Fin k := ⟨n,by omega⟩
    rw [pow_succ,Matrix.mul_apply]
    have rows (l : Fin (k+1)) : (companion a ^ n) 0 l = if l=i.castSucc then 1 else 0 := by
      rw [ih (by omega)]
      simp only [Fin.ext_iff, Fin.val_castSucc, i, eq_comm]
    simp only [rows,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,
      companion,Fin.lastCases_castSucc]
    simp [Fin.ext_iff,i]

private theorem last_row {k : ℕ} (a : Fin (k+1) → ZMod 2) (j : Fin (k+1)) :
    (companion a^(k+1)) 0 j = a j := by
  rw [pow_succ,Matrix.mul_apply]
  have rows (l : Fin (k+1)) : (companion a ^ k) 0 l = if l=Fin.last k then 1 else 0 := by
    rw [first_row _ _ le_rfl]; simp [Fin.ext_iff,eq_comm]
  simp [rows,ite_mul,companion]

/-- The lower coefficients of a chronological binary companion's characteristic
polynomial are exactly its feedback bits. -/
theorem companion_coeff {k : ℕ} (a : Fin (k+1) → ZMod 2) (j : Fin (k+1)) :
    (companion a).charpoly.coeff j.val = a j := by
  let A := companion a
  have leading : A.charpoly.coeff (k+1) = 1 := by
    simpa [Polynomial.leadingCoeff] using A.charpoly_monic.leadingCoeff
  have rel := A.aeval_self_charpoly
  rw [Polynomial.aeval_eq_sum_range] at rel
  simp only [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin,Finset.sum_range_succ
    (n:=k+1),leading,one_smul] at rel
  have ent := congrArg (fun M : Matrix (Fin (k+1)) (Fin (k+1)) (ZMod 2) => M 0 j) rel
  simp only [Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply] at ent
  have val (n : ℕ) (hn : n ∈ Finset.range (k+1)) :
      A.charpoly.coeff n * (A^n) 0 j = if n=j.val then A.charpoly.coeff n else 0 := by
    rw [first_row a n (by simpa using hn)]
    split <;> simp
  rw [Finset.sum_congr rfl val,last_row,Finset.sum_ite_eq',if_pos (Finset.mem_range.mpr j.isLt)] at ent
  exact (eq_neg_of_add_eq_zero_left ent).trans (CharTwo.neg_eq _)


/-- Feedback vector and the finite list of critical indices, both computed from valuations. -/
def feedback {k : ℕ} (s t : ℕ) (v : Fin (k+1) → Option ℕ) (i : Fin (k+1)) : ZMod 2 :=
  (v i).elim 0 (fun n => if s*(k+1-i.val)=t*n then 1 else 0)

def faceIndices {k : ℕ} (s t : ℕ) (v : Fin (k+1) → Option ℕ) : Finset (Fin (k+1)) :=
  Finset.univ.filter (fun i => feedback s t v i ≠ 0)

def residual {k : ℕ} (a : Fin (k+1) → ZMod 2) (b t : ℕ) : (ZMod 2)[X] :=
  X^((k+1-b)/t) + ∑ j : Fin (k+1), C (a j) * X^((j.val-b)/t)

private theorem companion_shape {k : ℕ} (a : Fin (k+1) → ZMod 2) (b t : ℕ)
    (bt : b≤k+1) (top : t ∣ k+1-b)
    (support : ∀ j, a j ≠ 0 → b≤j.val ∧ t ∣ j.val-b) :
    (companion a).charpoly = X^b * (residual a b t).comp (X^t) := by
  have ex (n : ℕ) (bn : b≤n) (hd : t ∣ n-b) :
      (X :(ZMod 2)[X])^b * (X^t)^((n-b)/t) = X^n := by
    rw [← pow_mul,← pow_add,Nat.mul_div_cancel' hd,Nat.add_sub_of_le bn]
  have poly := (companion a).charpoly_monic.as_sum
  rw [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin,← Fin.sum_univ_eq_sum_range] at poly
  simp_rw [companion_coeff] at poly
  rw [poly,residual,add_comp,Polynomial.sum_comp,X_pow_comp,mul_add,Finset.mul_sum,ex _ bt top]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comp,C_comp,X_pow_comp,mul_left_comm]
  by_cases zero : a j=0
  · simp [zero]
  · rw [ex _ (support j zero).1 (support j zero).2]

private theorem face_divides {k s t : ℕ} (cop : t.Coprime s)
    {v : Fin (k+1) → Option ℕ} (j : Fin (k+1)) (hit : j ∈ faceIndices s t v) :
    t ∣ k+1-j.val := by
  apply cop.dvd_of_dvd_mul_left
  simp only [faceIndices,Finset.mem_filter,Finset.mem_univ,true_and] at hit
  cases h : v j with
  | none => simp [feedback, h] at hit
  | some n =>
    have eq : s*(k+1-j.val)=t*n := by
      by_contra hn
      simp [feedback,h,hn] at hit
    exact ⟨n,eq⟩

/-- Explicit full residual characteristic polynomial at any starting phase.
The face starts at the smallest critical index; a nonempty face means the slope
is attained. No squarefreeness, diagonalizability or odd-stride premise. -/
theorem slope_residual_charpoly {k s t : ℕ} (ht : 0<t) (cop : t.Coprime s)
    (v : Fin (k+1) → Option ℕ) (hs : ∀ j n, v j=some n → s*(k+1-j.val) ≤ t*n)
    (nonempty : (faceIndices s t v).Nonempty) (r : ℕ) :
    let b := ((faceIndices s t v).min' nonempty).val
    (transfer (fun n => actual s t (r+n) v) t).charpoly =
      X^b * (residual (feedback s t v) b t)^t := by
  let b := (faceIndices s t v).min' nonempty
  have least : b ∈ faceIndices s t v := Finset.min'_mem _ _
  have top := face_divides cop b least
  rw [slope_charpoly ht v hs r]
  apply power_face _ _ _ ht
  change (companion (feedback s t v)).charpoly = _
  apply companion_shape _ _ _ b.isLt.le top
  intro j hj
  have mem : j ∈ faceIndices s t v := by simpa [faceIndices] using hj
  have le : b.val ≤ j.val := Finset.min'_le _ _ mem
  refine ⟨le,?_⟩
  have diff := Nat.dvd_sub top (face_divides cop j mem)
  rwa [show k+1-b.val-(k+1-j.val) = j.val-b.val by have := j.isLt; omega] at diff


private theorem residual_at_zero {k s t : ℕ} (ht : 0<t) (cop : t.Coprime s)
    (v : Fin (k+1) → Option ℕ) (ne : (faceIndices s t v).Nonempty) :
    let b := (faceIndices s t v).min' ne
    (residual (feedback s t v) b.val t).eval 0 ≠ 0 := by
  let b := (faceIndices s t v).min' ne
  have hit : b ∈ faceIndices s t v := Finset.min'_mem _ _
  have hb : feedback s t v b ≠ 0 := (Finset.mem_filter.mp hit).2
  have top := face_divides cop b hit
  have htop : 0 < (k+1-b.val)/t :=
    Nat.div_pos (Nat.le_of_dvd (by have := b.isLt; omega) top) ht
  change (residual _ b.val t).eval 0 ≠ 0
  simp only [residual,eval_add,eval_pow,eval_X,zero_pow htop.ne',zero_add,
    eval_finsetSum,eval_mul,eval_C]
  rw [Finset.sum_eq_single b]
  · simpa using hb
  · intro j _ different
    by_cases hj : feedback s t v j=0
    · simp [hj]
    have mem : j ∈ faceIndices s t v := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
    have le : b.val ≤ j.val := Finset.min'_le _ _ mem
    have lt : b.val < j.val := lt_of_le_of_ne le (fun h => different (Fin.ext h.symm))
    have diff := Nat.dvd_sub top (face_divides cop j mem)
    rw [show k+1-b.val-(k+1-j.val)=j.val-b.val by have := j.isLt; omega] at diff
    have pos := Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt lt) diff) ht
    simp [zero_pow pos.ne']
  · simp

/-- Dimension of the stable image (range after the ambient dimension many
steps). The formula concerns the full transfer before scalar minimization. -/
theorem slope_stable_rank {k s t : ℕ} (ht : 0<t) (cop : t.Coprime s)
    (v : Fin (k+1) → Option ℕ) (hs : ∀ j n, v j=some n → s*(k+1-j.val) ≤ t*n)
    (ne : (faceIndices s t v).Nonempty) (r : ℕ) :
    let F := (transfer (fun n => actual s t (r+n) v) t).toLin'
    Module.finrank (ZMod 2) (LinearMap.range (F^(k+1))) =
      k+1-((faceIndices s t v).min' ne).val := by
  let A := transfer (fun n => actual s t (r+n) v) t
  let F := A.toLin'
  let b := ((faceIndices s t v).min' ne).val
  let H := residual (feedback s t v) b t
  have h0 : H.eval 0 ≠ 0 := residual_at_zero ht cop v ne
  have hconst : constantCoeff (H^t) ≠ 0 := by
    rw [Polynomial.constantCoeff_apply,Polynomial.coeff_zero_eq_eval_zero,eval_pow]
    exact pow_ne_zero _ h0
  have nh : H^t ≠ 0 := by intro h; apply hconst; simp [h]
  have kerDim := LinearMap.finrank_maxGenEigenspace_zero_eq F
  rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank,Module.End.genEigenspace_zero_nat] at kerDim
  have dim : Module.finrank (ZMod 2) (Fin (k+1) → ZMod 2) = k+1 := by simp
  rw [dim] at kerDim
  have chi : F.charpoly = X^b*H^t := (Matrix.charpoly_toLin' A).trans (slope_residual_charpoly ht cop v hs ne r)
  rw [chi,natTrailingDegree_mul (pow_ne_zero _ X_ne_zero) nh,natTrailingDegree_X_pow,
    natTrailingDegree_eq_zero_of_constantCoeff_ne_zero hconst,add_zero] at kerDim
  have rn := (F^(k+1)).finrank_range_add_finrank_ker
  rw [dim,kerDim] at rn
  change Module.finrank (ZMod 2) (LinearMap.range (F^(k+1))) = k+1-b
  omega

end SkolemLattice
