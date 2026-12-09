import ResidualFace
import RecurrenceInput
import ProjectorLift
import Mathlib.Tactic

namespace SkolemLattice

open SkolemPrecision SkolemIsolation

/-- The integer lattice weight for slope s/t. -/
def latticeWeight (s t n : ℕ) : ℕ := s*n/t

theorem latticeWeight_mono (s t : ℕ) {i j : ℕ} (h : i ≤ j) :
    latticeWeight s t i ≤ latticeWeight s t j :=
  Nat.div_le_div_right (Nat.mul_le_mul_left s h)

theorem latticeWeight_period (s t n : ℕ) (ht : 0<t) :
    latticeWeight s t (n+t) = latticeWeight s t n+s := by
  unfold latticeWeight
  rw [Nat.mul_add, Nat.add_mul_div_right _ _ ht]

/-- A zero coefficient has no valuation. All other coefficients are supplied
as a power of two times an odd integer. The oddness is used only for reduction. -/
def dyadicCoeff {k : ℕ} (v : Fin (k+1) → Option ℕ) (oddPart : Fin (k+1) → ℤ)
    (i : Fin (k+1)) : ℤ :=
  (v i).elim 0 (fun b => (2:ℤ)^b*oddPart i)

def normCoeff {k : ℕ} (s t n : ℕ) (v : Fin (k+1) → Option ℕ)
    (oddPart : Fin (k+1) → ℤ) (i : Fin (k+1)) : ℤ :=
  (v i).elim 0 (fun b =>
    (2:ℤ)^(b-(latticeWeight s t (n+(k+1))-latticeWeight s t (n+i.val)))*oddPart i)

theorem lattice_cost_bound {k s t : ℕ} (ht : 0<t) (i : Fin (k+1))
    (n b : ℕ) (hs : s*(k+1-i.val) ≤ t*b) :
    latticeWeight s t (n+(k+1))-latticeWeight s t (n+i.val) ≤ b := by
  have eq : s*(n+(k+1))=s*(n+i.val)+s*(k+1-i.val) := by
    rw [← Nat.mul_add]
    congr 1
    have := i.isLt
    omega
  apply floor_cost ht
  rw [eq]
  exact Nat.add_le_add_left hs _

/-- Exact equality in the integer lattice, not just equality modulo two. -/
theorem normCoeff_scaling {k s t : ℕ} (ht : 0<t)
    (v : Fin (k+1) → Option ℕ) (oddPart : Fin (k+1) → ℤ)
    (hs : ∀ i b, v i=some b → s*(k+1-i.val) ≤ t*b)
    (n : ℕ) (i : Fin (k+1)) :
    (2:ℤ)^latticeWeight s t (n+(k+1))*normCoeff s t n v oddPart i =
      dyadicCoeff v oddPart i*(2:ℤ)^latticeWeight s t (n+i.val) := by
  cases hv : v i with
  | none => simp [normCoeff, dyadicCoeff, hv]
  | some b =>
    have hc := lattice_cost_bound ht i n b (hs i b hv)
    have hm : latticeWeight s t (n+i.val) ≤ latticeWeight s t (n+(k+1)) :=
      latticeWeight_mono s t (by have := i.isLt; omega)
    have e : latticeWeight s t (n+(k+1))+
        (b-(latticeWeight s t (n+(k+1))-latticeWeight s t (n+i.val))) =
          b+latticeWeight s t (n+i.val) := by omega
    simp only [normCoeff, dyadicCoeff, hv, Option.elim_some]
    rw [← mul_assoc, ← pow_add, e, pow_add]
    ring

theorem normCoeff_period {k s t : ℕ} (ht : 0<t)
    (v : Fin (k+1) → Option ℕ) (oddPart : Fin (k+1) → ℤ)
    (n : ℕ) (i : Fin (k+1)) :
    normCoeff s t (n+t) v oddPart i = normCoeff s t n v oddPart i := by
  have shift (j : ℕ) : latticeWeight s t (n+t+j)=latticeWeight s t (n+j)+s := by
    rw [show n+t+j=n+j+t by omega, latticeWeight_period s t (n+j) ht]
  have cost : latticeWeight s t (n+t+(k+1))-latticeWeight s t (n+t+i.val) =
      latticeWeight s t (n+(k+1))-latticeWeight s t (n+i.val) := by
    rw [shift, shift]
    omega
  simp only [normCoeff, cost]

def normStep {k : ℕ} (s t : ℕ) (v : Fin (k+1) → Option ℕ)
    (oddPart : Fin (k+1) → ℤ) (n : ℕ) :
    Matrix (Fin (k+1)) (Fin (k+1)) ℤ :=
  transition (normCoeff s t n v oddPart)

theorem normStep_period {k s t : ℕ} (ht : 0<t)
    (v : Fin (k+1) → Option ℕ) (oddPart : Fin (k+1) → ℤ) (n : ℕ) :
    normStep s t v oddPart (n+t)=normStep s t v oddPart n := by
  unfold normStep
  congr 1
  funext i
  exact normCoeff_period ht v oddPart n i

theorem normStep_stride {k s t : ℕ} (ht : 0<t)
    (v : Fin (k+1) → Option ℕ) (oddPart : Fin (k+1) → ℤ) (n j : ℕ) :
    normStep s t v oddPart (n+t*j)=normStep s t v oddPart n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, normStep_period ht, ih]

/-- Products of time-dependent integer transitions compose at any cut. -/
theorem transfer_add {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (f : ℕ → Matrix ι ι R) (m n : ℕ) :
    transfer f (m+n)=transfer (fun j => f (m+j)) n * transfer f m := by
  induction n with
  | zero => simp [transfer]
  | succ n ih =>
    change f (m+n)*transfer f (m+n) =
      (f (m+n)*transfer (fun j => f (m+j)) n)*transfer f m
    rw [ih, Matrix.mul_assoc]

/-- All starting entries are made integral by one common positive factor.
The state then evolves entirely by integer matrix multiplication. -/
def normState {k : ℕ} (s t : ℕ) (v : Fin (k+1) → Option ℕ)
    (oddPart : Fin (k+1) → ℤ) (u : ℕ → ℤ) (n : ℕ) :
    Matrix (Fin (k+1)) (Fin 1) ℤ :=
  transfer (normStep s t v oddPart) n *
    initialColumn (fun i => (2:ℤ)^(latticeWeight s t k-latticeWeight s t i.val)*u i.val)

theorem normState_add {k : ℕ} (s t : ℕ) (v : Fin (k+1) → Option ℕ)
    (oddPart : Fin (k+1) → ℤ) (u : ℕ → ℤ) (m n : ℕ) :
    normState s t v oddPart u (m+n) =
      transfer (fun j => normStep s t v oddPart (m+j)) n *
        normState s t v oddPart u m := by
  unfold normState
  rw [transfer_add, Matrix.mul_assoc]

theorem normState_succ {k : ℕ} (s t : ℕ) (v : Fin (k+1) → Option ℕ)
    (oddPart : Fin (k+1) → ℤ) (u : ℕ → ℤ) (n : ℕ) :
    normState s t v oddPart u (n+1) =
      normStep s t v oddPart n * normState s t v oddPart u n := by
  simp only [normState, transfer, Matrix.mul_assoc]

/-- The defining invariant holds at every index. In particular there is no
division of a possibly huge original term in the normalized state definition. -/
theorem normState_scaling {k s t : ℕ} (ht : 0<t)
    (v : Fin (k+1) → Option ℕ) (oddPart : Fin (k+1) → ℤ) (u : ℕ → ℤ)
    (hs : ∀ i b, v i=some b → s*(k+1-i.val) ≤ t*b)
    (law : ∀ n, u (n+(k+1))=∑ i, dyadicCoeff v oddPart i*u (n+i.val)) :
    ∀ n (i : Fin (k+1)),
      (2:ℤ)^latticeWeight s t (n+i.val)*normState s t v oddPart u n i 0 =
        (2:ℤ)^latticeWeight s t k*u (n+i.val) := by
  intro n
  induction n with
  | zero =>
    intro i
    have le : latticeWeight s t i.val ≤ latticeWeight s t k :=
      latticeWeight_mono s t (by have := i.isLt; omega)
    have e : latticeWeight s t i.val+(latticeWeight s t k-latticeWeight s t i.val)=
        latticeWeight s t k := by omega
    rw [normState, transfer, Matrix.one_mul]
    simp only [Nat.zero_add]
    change (2:ℤ)^latticeWeight s t i.val *
        ((2:ℤ)^(latticeWeight s t k-latticeWeight s t i.val)*u i.val) = _
    rw [← mul_assoc, ← pow_add, e]
  | succ n ih =>
    intro i
    rw [normState_succ]
    induction i using Fin.lastCases with
    | last =>
      rw [Matrix.mul_apply]
      simp only [normStep, transition, Fin.lastCases_last, Fin.val_last]
      rw [show n+1+k=n+(k+1) by omega, Finset.mul_sum]
      calc
        _ = ∑ j, dyadicCoeff v oddPart j *
              ((2:ℤ)^latticeWeight s t (n+j.val)*normState s t v oddPart u n j 0) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [← mul_assoc, normCoeff_scaling ht v oddPart hs n j, mul_assoc]
        _ = ∑ j, dyadicCoeff v oddPart j *
              ((2:ℤ)^latticeWeight s t k*u (n+j.val)) := by
          simp only [ih]
        _ = _ := by
          rw [law n, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
    | cast i =>
      simpa [normStep, transition, Matrix.mul_apply, ite_mul, Finset.sum_ite_eq,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih i.succ

/-- Each residue phase now has a single integer matrix, irrespective of
how large the query window is. -/
def normPhaseMatrix {k : ℕ} (s t : ℕ) (v : Fin (k+1) → Option ℕ)
    (oddPart : Fin (k+1) → ℤ) (r : ℕ) :
    Matrix (Fin (k+1)) (Fin (k+1)) ℤ :=
  transfer (fun q => normStep s t v oddPart (r+q)) t

theorem normState_phase {k s t : ℕ} (ht : 0<t)
    (v : Fin (k+1) → Option ℕ) (oddPart : Fin (k+1) → ℤ) (u : ℕ → ℤ) (r j : ℕ) :
    normState s t v oddPart u (r+t*j) =
      (normPhaseMatrix s t v oddPart r)^j*normState s t v oddPart u r := by
  induction j with
  | zero => simp
  | succ j ih =>
    have shifted : (fun q => normStep s t v oddPart (r+t*j+q)) =
        fun q => normStep s t v oddPart (r+q) := by
      funext q
      rw [show r+t*j+q=r+q+t*j by omega, normStep_stride ht]
    rw [Nat.mul_succ, ← Nat.add_assoc, normState_add, shifted, ih, pow_succ', Matrix.mul_assoc]
    rfl

/-- An exact zero in a normalized phase is an exact zero of the original
recurrence at the corresponding original index, and conversely. -/
theorem normPhase_zeros {k s t : ℕ} (ht : 0<t)
    (v : Fin (k+1) → Option ℕ) (oddPart : Fin (k+1) → ℤ) (u : ℕ → ℤ)
    (hs : ∀ i b, v i=some b → s*(k+1-i.val) ≤ t*b)
    (law : ∀ n, u (n+(k+1))=∑ i, dyadicCoeff v oddPart i*u (n+i.val))
    (r j : ℕ) :
    observed (firstRow k) (normPhaseMatrix s t v oddPart r)
      (normState s t v oddPart u r) j=0 ↔ u (r+t*j)=0 := by
  have invariant := normState_scaling ht v oddPart u hs law (r+t*j) (0 : Fin (k+1))
  have obs : normState s t v oddPart u (r+t*j) 0 0 =
      observed (firstRow k) (normPhaseMatrix s t v oddPart r)
        (normState s t v oddPart u r) j := by
    rw [normState_phase ht]
    simp [observed, Matrix.mul_assoc, firstRow, Matrix.mul_apply, ite_mul]
  simp only [Fin.val_zero, Nat.add_zero, obs] at invariant
  constructor
  · intro h
    rw [h, mul_zero] at invariant
    exact (mul_eq_zero.mp invariant.symm).resolve_left (pow_ne_zero _ (by decide))
  · intro h
    rw [h, mul_zero] at invariant
    exact (mul_eq_zero.mp invariant).resolve_left (pow_ne_zero _ (by decide))

/-- The same integer coefficient has precisely the parity used by the
previously formalized graded residual transfer. -/
theorem normCoeff_modTwo {k s t : ℕ} (ht : 0<t)
    (v : Fin (k+1) → Option ℕ) (oddPart : Fin (k+1) → ℤ)
    (hs : ∀ i b, v i=some b → s*(k+1-i.val) ≤ t*b)
    (odd : ∀ i b, v i=some b → (oddPart i : ZMod 2)=1)
    (n : ℕ) (i : Fin (k+1)) :
    (normCoeff s t n v oddPart i : ZMod 2) =
      (v i).elim 0 (liveBit (s*(n+i.val)) (s*(n+(k+1))) t) := by
  cases hv : v i with
  | none => simp [normCoeff, hv]
  | some b =>
    have hc := lattice_cost_bound ht i n b (hs i b hv)
    have hm : latticeWeight s t (n+i.val) ≤ latticeWeight s t (n+(k+1)) :=
      latticeWeight_mono s t (by have := i.isLt; omega)
    let low := latticeWeight s t (n+i.val)
    let high := latticeWeight s t (n+(k+1))
    change high-low ≤ b at hc
    change low ≤ high at hm
    simp only [normCoeff, hv, Option.elim_some]
    change (((2:ℤ)^(b-(high-low))*oddPart i : ℤ) : ZMod 2) =
      if high=low+b then 1 else 0
    push_cast
    by_cases eq : high=low+b
    · have hz : b-(high-low)=0 := by omega
      simp [eq, hz, odd i b hv]
    · have hz : b-(high-low)≠0 := by omega
      simp [eq, show (2:ZMod 2)=0 by decide, zero_pow hz]

theorem normStep_modTwo {k s t : ℕ} (ht : 0<t)
    (v : Fin (k+1) → Option ℕ) (oddPart : Fin (k+1) → ℤ)
    (hs : ∀ i b, v i=some b → s*(k+1-i.val) ≤ t*b)
    (odd : ∀ i b, v i=some b → (oddPart i : ZMod 2)=1) (n : ℕ) :
    reduceMatrix 2 (normStep s t v oddPart n)=actual s t n v := by
  ext i j
  induction i using Fin.lastCases with
  | last =>
    change (transition (normCoeff s t n v oddPart) (Fin.last k) j : ZMod 2) =
      companion (fun j => (v j).elim 0 (liveBit (s*(n+j.val)) (s*(n+(k+1))) t))
        (Fin.last k) j
    simpa [transition, companion] using normCoeff_modTwo ht v oddPart hs odd n j
  | cast i =>
    change (transition (normCoeff s t n v oddPart) i.castSucc j : ZMod 2) =
      companion (fun j => (v j).elim 0 (liveBit (s*(n+j.val)) (s*(n+(k+1))) t))
        i.castSucc j
    by_cases eq : i.succ=j <;> simp [transition, companion, eq]

theorem normPhase_modTwo {k s t : ℕ} (ht : 0<t)
    (v : Fin (k+1) → Option ℕ) (oddPart : Fin (k+1) → ℤ)
    (hs : ∀ i b, v i=some b → s*(k+1-i.val) ≤ t*b)
    (odd : ∀ i b, v i=some b → (oddPart i : ZMod 2)=1) (r : ℕ) :
    reduceMatrix 2 (normPhaseMatrix s t v oddPart r)=
      transfer (fun q => actual s t (r+q) v) t := by
  have path (m : ℕ) : reduceMatrix 2 (transfer (fun q => normStep s t v oddPart (r+q)) m) =
      transfer (fun q => actual s t (r+q) v) m := by
    induction m with
    | zero => simp [transfer]
    | succ m ih =>
      simp only [transfer, map_mul, normStep_modTwo ht v oddPart hs odd, ih]
  exact path t

/-- The nonempty critical face supplies a surviving binary component of
the actual integer phase matrix, the premise of integer_phase_alternatives. -/
theorem normPhase_survives {k s t : ℕ} (ht : 0<t) (cop : t.Coprime s)
    (v : Fin (k+1) → Option ℕ) (oddPart : Fin (k+1) → ℤ)
    (hs : ∀ i b, v i=some b → s*(k+1-i.val) ≤ t*b)
    (odd : ∀ i b, v i=some b → (oddPart i : ZMod 2)=1)
    (ne : (faceIndices s t v).Nonempty) (r : ℕ) :
    (reduceMatrix 2 (normPhaseMatrix s t v oddPart r))^(k+1) ≠ 0 := by
  rw [normPhase_modTwo ht v oddPart hs odd r]
  intro gone
  have rank := slope_stable_rank ht cop v hs ne r
  dsimp only at rank
  rw [← Matrix.toLin'_pow, gone] at rank
  have hz : (0 : Matrix (Fin (k+1)) (Fin (k+1)) (ZMod 2)).toLin' = 0 := map_zero _
  rw [hz, LinearMap.range_zero] at rank
  have botrank : Module.finrank (ZMod 2)
      (⊥ : Submodule (ZMod 2) (Fin (k+1) → ZMod 2)) = 0 := by simp
  rw [botrank] at rank
  have lt := ((faceIndices s t v).min' ne).isLt
  omega

end SkolemLattice
