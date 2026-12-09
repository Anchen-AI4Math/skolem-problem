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

/-- A singular initial Hankel block forces a recurrence of strictly smaller
order over the same field. Order zero is allowed and means the zero sequence. -/
theorem lower_order_of_singular (u : ℕ → F) (a : Fin k → F)
    (rec : ∀ n, u (n+k) = shiftSum u a n) (singular : (hankelOver u k).det = 0) :
    ∃ r < k, ∃ b : Fin r → F, ∀ n, u (n+r) = shiftSum u b n := by
  classical
  have fail : ¬ Function.Injective (fun c : Fin k → F => shiftSum u c) :=
    fun inj => ((hankel_nonsingular_iff u a rec).mpr inj) singular
  unfold Function.Injective at fail
  push Not at fail
  obtain ⟨c,d,eq,diff⟩ := fail
  let coeff := fun i : ℕ => if h : i<k then c ⟨i,h⟩-d ⟨i,h⟩ else 0
  let support := (Finset.range k).filter (fun i => coeff i ≠ 0)
  have ne : support.Nonempty := by
    by_contra! empty
    apply diff
    funext i
    by_contra neq
    have mem : i.val ∈ support :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, by simpa [coeff,i.isLt] using sub_ne_zero.mpr neq⟩
    exact (Finset.notMem_empty i.val) (empty ▸ mem)
  let r := support.max' ne
  have mem := Finset.mem_filter.mp (support.max'_mem ne)
  have rk : r<k := Finset.mem_range.mp mem.1
  have nr : coeff r ≠ 0 := mem.2
  refine ⟨r,rk,fun i => -(coeff i.val / coeff r),fun n => ?_⟩
  let term := fun i => coeff i * u (n+i)
  have sumZero : ∑ i ∈ Finset.range k, term i = 0 := by
    rw [←Fin.sum_univ_eq_sum_range]
    have rel := sub_eq_zero.mpr (congrFun eq n)
    simpa only [term,coeff,dif_pos,Fin.is_lt,Fin.eta,sub_mul,Finset.sum_sub_distrib,
      shiftSum] using rel
  have trunc : ∑ i ∈ Finset.range (r+1), term i = ∑ i ∈ Finset.range k, term i := by
    apply Finset.sum_subset_zero_on_sdiff (Finset.range_mono rk)
    · intro i hi
      have out := Finset.mem_sdiff.mp hi
      have above : r < i := by simpa using out.2
      have zero : coeff i = 0 := by
        by_contra nz
        exact above.not_ge (support.le_max' i (Finset.mem_filter.mpr ⟨out.1,nz⟩))
      simp [term,zero]
    · simp
  rw [←trunc,Finset.sum_range_succ] at sumZero
  apply mul_left_cancel₀ nr
  rw [shiftSum,Finset.mul_sum,Fin.sum_univ_eq_sum_range
    (fun j => coeff r * (-(coeff j / coeff r) * u (n+j))) r]
  have target : coeff r*u (n+r) = -(∑ i ∈ Finset.range r, term i) := by
    change _ + coeff r * u (n+r) = 0 at sumZero
    exact eq_neg_of_add_eq_zero_left ((add_comm ..).trans sumZero)
  rw [target,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  dsimp [term]
  field_simp

/-- Applied to an integer matrix progression, a singular integer Hankel
determinant produces a lower-order recurrence for the whole phase over ℚ. -/
theorem singular_integer_phase_rational_drop {d : ℕ}
    (a : Matrix (Fin 1) (Fin d) ℤ) (C : Matrix (Fin d) (Fin d) ℤ)
    (b : Matrix (Fin d) (Fin 1) ℤ) (z step : ℕ) :
    let y := fun n => observed a C b (z+step*n)
    (hankel d y).det = 0 → ∃ r < d, ∃ c : Fin r → ℚ,
      ∀ n, (y (n+r) : ℚ) = shiftSum (fun j => (y j : ℚ)) c n := by
  intro y singular
  let T := C^step
  let row := a*C^z
  have phase (n : ℕ) : y n = observed row T b n := by
    simp only [y,observed,row,T,pow_add,pow_mul,Matrix.mul_assoc]
  apply lower_order_of_singular (fun n => (y n : ℚ)) (fun i : Fin d => ((-T.charpoly.coeff i.val : ℤ) : ℚ))
  · intro n
    have law := orbit_rec row T b n
    simp only [←phase] at law
    unfold shiftSum
    simpa only [Int.cast_sum, Int.cast_mul] using congrArg (fun v : ℤ => (v : ℚ)) law
  · let f := Int.castRingHom ℚ
    change (f.mapMatrix (hankel d y)).det = 0
    rw [←RingHom.map_det,singular,map_zero]

end SkolemPrecision
