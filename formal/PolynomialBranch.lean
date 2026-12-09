import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace SkolemIsolation

open Polynomial
open scoped Polynomial

noncomputable def modTwo (P : ℤ[X]) : (ZMod 2)[X] := P.map (Int.castRingHom (ZMod 2))

private theorem cancel_scale (p q : ℤ) (c i : ℕ) (le : c ≤ i)
    (eq : p * 2^i = q * 2^c) : q = p * 2^(i-c) := by
  apply mul_right_cancel₀ (show (2:ℤ)^c ≠ 0 by positivity)
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel le, eq]

private theorem even_scaled (p : ℤ) {t : ℕ} (pos : 0 < t) : (2:ℤ) ∣ p*2^t := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  exact ⟨p*2^s, by rw [pow_succ]; ring⟩

/-- Substituting X = a+2Y and removing a common power of two cannot give
a child of larger effective degree than the multiplicity of the parent digit.
The premise is a polynomial identity over the integers, not a bound on the
child degree or an assumption about its roots. -/
theorem child_budget (P Q : ℤ[X]) (a : ℤ) (c : ℕ) (primitive : modTwo P ≠ 0)
    (child : (P.taylor a).comp (C 2 * X) = C (2^c) * Q) :
    c ≤ (modTwo P).rootMultiplicity (a : ZMod 2) ∧
      (modTwo Q).natDegree ≤ (modTwo P).rootMultiplicity (a : ZMod 2) := by
  let H := P.taylor a
  let m := (modTwo P).rootMultiplicity (a : ZMod 2)
  have coeffEq (i : ℕ) : H.coeff i * 2^i = Q.coeff i * 2^c := by
    simpa only [H, comp_C_mul_X_coeff, coeff_C_mul, mul_comm (2^c : ℤ)] using
      congrArg (fun F : ℤ[X] => F.coeff i) child
  have mid : m = (modTwo H).natTrailingDegree := by
    simpa [m, H, modTwo, taylor_apply, map_comp] using
      (rootMultiplicity_eq_natTrailingDegree (p := modTwo P) (t := (a : ZMod 2)))
  have nonzero : modTwo H ≠ 0 := by
    intro erased
    apply primitive
    rw [modTwo, show H = P.taylor a from rfl, map_taylor] at erased
    exact (taylor_eq_zero _ _).mp erased
  have odd : ¬ (2:ℤ) ∣ H.coeff m := by
    have nz : (modTwo H).coeff m ≠ 0 := by
      rw [mid]; exact coeff_natTrailingDegree_ne_zero.mpr nonzero
    intro dvd
    apply nz
    rw [modTwo, coeff_map]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr dvd
  have budget : c ≤ m := by
    by_contra! h
    have eq := cancel_scale (Q.coeff m) (H.coeff m) m c h.le (coeffEq m).symm
    exact odd (eq ▸ even_scaled _ (by omega))
  refine ⟨budget, natDegree_le_iff_coeff_eq_zero.mpr ?_⟩
  intro i hi
  simp only [modTwo, coeff_map, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd,
    Nat.cast_ofNat]
  rw [cancel_scale _ _ c i (by change m < i at hi; omega) (coeffEq i)]
  change m < i at hi
  exact even_scaled _ (by omega)

private theorem count_digits (L : Multiset (ZMod 2)) : L.count 0 + L.count 1 ≤ L.card := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons x xs ih =>
    by_cases h0 : x = 0
    · subst x; simpa [Multiset.count_cons, Nat.add_right_comm] using Nat.succ_le_succ ih
    · by_cases h1 : x = 1
      · subst x; simpa [Multiset.count_cons, Nat.add_assoc] using Nat.succ_le_succ ih
      · simp [Ne.symm h0, Ne.symm h1]; omega

/-- The combined effective degree of the two children fits in the parent
budget, even when the two extracted powers of two differ. -/
theorem split_degree (P A B : ℤ[X]) (c d : ℕ) (hp : modTwo P ≠ 0)
    (left : (P.taylor 0).comp (C 2 * X) = C (2^c) * A)
    (right : (P.taylor 1).comp (C 2 * X) = C (2^d) * B) :
    (modTwo A).natDegree + (modTwo B).natDegree ≤ (modTwo P).natDegree := by
  have h := Nat.add_le_add (child_budget P A 0 c hp left).2 (child_budget P B 1 d hp right).2
  simp only [Int.cast_zero, Int.cast_one] at h
  have count := count_digits (modTwo P).roots
  simp only [count_roots] at count
  exact h.trans (count.trans (card_roots' _))

/-- A specific coefficient survives at every translated depth l with
c+l*J < E; J is computed from P, not provided as a nonvanishing witness. -/
theorem retained_coefficient (P : ℤ[X]) (hp : modTwo P ≠ 0) (a : ℤ)
    (l c E : ℕ) (room : c+l*(modTwo P).natDegree < E) :
    let J := (modTwo P).natDegree
    ¬ (2:ℤ)^E ∣ 2^c * ((P.taylor a).comp (C (2^l) * X)).coeff J := by
  let J := (modTwo P).natDegree
  let q := P.taylor a
  have tr : modTwo q = (modTwo P).taylor (a : ZMod 2) := map_taylor P a _
  have degree : (modTwo q).natDegree = J := by rw [tr, natDegree_taylor]
  have nz : modTwo q ≠ 0 := by rw [tr]; exact (taylor_eq_zero _ _).not.mpr hp
  have odd : ¬(2:ℤ) ∣ q.coeff J := by
    intro hd
    have hc := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hd
    have vanished : (modTwo q).coeff J = 0 := by rw [modTwo, coeff_map]; exact hc
    rw [← degree, coeff_natDegree, leadingCoeff_eq_zero] at vanished
    exact nz vanished
  change ¬(2:ℤ)^E ∣ 2^c * (q.comp (C (2^l)*X)).coeff J
  intro hd
  obtain ⟨x,hx⟩ := hd
  change 2^c * (q.comp (C (2^l)*X)).coeff J = 2^E*x at hx
  rw [comp_C_mul_X_coeff, ← pow_mul] at hx
  have fact : x*2^E = q.coeff J * 2^(c+l*J) := by rw [pow_add]; linarith only [hx]
  have reduced := cancel_scale x (q.coeff J) (c+l*J) E room.le fact
  exact odd (reduced ▸ even_scaled _ (Nat.sub_pos_of_lt room))

end SkolemIsolation
