import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Fintype
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic

namespace SkolemIsolation

open Polynomial
open scoped Polynomial

/-- In the quotient by a monic polynomial with nonzero constant term over
the binary field, X is a unit. Its order is bounded by the quotient size. -/
private theorem unit_factor_period (g : (ZMod 2)[X]) (monic : g.Monic)
    (constant : g.eval 0 ≠ 0) :
    ∃ h : ℕ, 0<h ∧ h ≤ 2^g.natDegree ∧ g ∣ X^h-1 := by
  classical
  let f := AdjoinRoot.mk g
  have one : g.coeff 0 = 1 := by
    rw [←coeff_zero_eq_eval_zero] at constant
    generalize hv : g.coeff 0 = v at *
    fin_cases v
    · exact (constant rfl).elim
    · rfl
  obtain ⟨q,hq⟩ : (X : (ZMod 2)[X]) ∣ 1-g := X_dvd_iff.mpr (by simp [one])
  have zg : f g = 0 := AdjoinRoot.mk_eq_zero.mpr (dvd_refl _)
  have inverse := congrArg f hq
  rw [map_sub,map_one,zg,sub_zero,map_mul] at inverse
  have unit : IsUnit (f X) := isUnit_iff_exists_inv.mpr ⟨_,inverse.symm⟩
  let equiv := (AdjoinRoot.powerBasisAux' monic).equivFun.toEquiv
  let _ : Fintype (AdjoinRoot g) := Fintype.ofEquiv _ equiv.symm
  have card : Fintype.card (AdjoinRoot g) = 2^g.natDegree := by
    rw [Fintype.card_congr equiv, Fintype.card_fun,Fintype.card_fin,ZMod.card]
  let u := unit.unit
  refine ⟨orderOf u, orderOf_pos u, ?_, ?_⟩
  · rw [←card]
    exact orderOf_le_card_univ.trans (Fintype.card_le_of_injective Units.val Units.val_injective)
  · apply AdjoinRoot.mk_eq_zero.mp
    change f (X^orderOf u-1) = 0
    rw [map_sub,map_one,map_pow,←unit.unit_spec,←Units.val_pow_eq_pow_val,pow_orderOf_eq_one]
    simp

/-- A mod-two matrix of size k has a period after at most k steps. Removing
the full X-primary factor gives the exponent in the period bound. -/
theorem binary_tail_period {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2)) :
    ∃ h : ℕ, 0<h ∧ h ≤ 2^(k - A.charpoly.rootMultiplicity 0) ∧
      A^(k+h) = A^k := by
  let p := A.charpoly
  let s := p.rootMultiplicity 0
  let g := p /ₘ (X^s)
  have monic : p.Monic := A.charpoly_monic
  have factor : X^s*g = p := by
    simpa [s,g] using p.pow_mul_divByMonic_rootMultiplicity_eq 0
  have monG : g.Monic := (monic_X.pow s).of_mul_monic_left (factor ▸ monic)
  have constant : g.eval 0 ≠ 0 := by
    simpa [g,s] using eval_divByMonic_pow_rootMultiplicity_ne_zero 0 monic.ne_zero
  have size : s+g.natDegree = k := by
    have eq := congrArg natDegree factor
    simpa [natDegree_mul (pow_ne_zero s X_ne_zero) monG.ne_zero,p] using eq
  obtain ⟨h,pos,bound,w,hw⟩ := unit_factor_period g monG constant
  have deg : k-s=g.natDegree := by omega
  refine ⟨h,pos,by change h ≤ 2^(k-s); rwa [deg],?_⟩
  have annih : p ∣ X^k*(X^h-1) := by
    refine ⟨X^(k-s)*w, ?_⟩
    rw [hw,←factor]
    conv_lhs => rw [show k=s+(k-s) by omega,pow_add]
    ring
  obtain ⟨B,hB⟩ := annih
  have eval := congrArg (aeval A) hB
  simp only [map_mul,map_sub,map_one,map_pow,aeval_X,p,A.aeval_self_charpoly,zero_mul] at eval
  rwa [mul_sub,mul_one,←pow_add,sub_eq_zero] at eval

/-- Scan successive powers, carrying the current power rather than
recomputing the exponentiation at every comparison. Zero denotes exhaustion. -/
private def scanPeriod {k : ℕ} (A target : Matrix (Fin k) (Fin k) (ZMod 2))
    (i : ℕ) (current : Matrix (Fin k) (Fin k) (ZMod 2)) (fuel : ℕ) : ℕ :=
  match fuel with
  | 0 => 0
  | n+1 => if current = target then i else scanPeriod A target (i+1) (current*A) n

private theorem scanPeriod_spec {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2))
    (fuel i h : ℕ) (lo : i ≤ h) (hi : h < i+fuel) (per : A^(k+h) = A^k) :
    let result := scanPeriod A (A^k) i (A^(k+i)) fuel
    i ≤ result ∧ result ≤ h ∧ A^(k+result) = A^k := by
  induction fuel generalizing i with
  | zero => omega
  | succ n ih =>
    simp only [scanPeriod]
    split
    · exact ⟨le_rfl,lo,by assumption⟩
    · rename_i miss
      have lt : i < h := by
        by_contra! rev
        exact miss ((le_antisymm lo rev) ▸ per)
      have next := ih (i+1) lt (by omega)
      rw [show k+(i+1)=k+i+1 by omega,pow_succ] at next
      exact ⟨(Nat.le_succ _).trans next.1,next.2⟩

/-- A finite search with an output bound depending on the non-nilpotent
degree. Each iteration advances one matrix power. -/
def binaryPeriod {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2)) : ℕ :=
  scanPeriod A (A^k) 1 (A^(k+1)) (2^k)

theorem binaryPeriod_spec {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2)) :
    0 < binaryPeriod A ∧ binaryPeriod A ≤ 2^(k-A.charpoly.rootMultiplicity 0) ∧
      A^(k+binaryPeriod A)=A^k := by
  obtain ⟨h,pos,bound,per⟩ := binary_tail_period A
  have cap : 2^(k-A.charpoly.rootMultiplicity 0) ≤ 2^k :=
    Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  have found := scanPeriod_spec A (2^k) 1 h pos (by omega) per
  exact ⟨found.1,found.2.1.trans bound,found.2.2⟩

end SkolemIsolation
