import IntegralDescent
import RecurrenceInput
import HankelRecovery
import Mathlib.Tactic

namespace SkolemIsolation

open SkolemPrecision

/-- A Hankel block larger than the dimension of an integer matrix orbit
is singular. The factorization uses the actual observations. -/
theorem larger_orbit_hankel_singular {r k : ℕ}
    (a : Matrix (Fin 1) (Fin r) ℤ) (T : Matrix (Fin r) (Fin r) ℤ)
    (b : Matrix (Fin r) (Fin 1) ℤ) (small : r < k) :
    (hankel k (observed a T b)).det = 0 := by
  let X : Matrix (Fin k) (Fin r) ℤ := fun i t => (a*T^i.val) 0 t
  let Y : Matrix (Fin r) (Fin k) ℤ := fun t j => (T^j.val*b) t 0
  have factor : hankel k (observed a T b) = X*Y := by
    ext i j
    change observed a T b (i.val+j.val) = (X*Y) i j
    unfold observed
    rw [pow_add]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc a (T^i.val) (T^j.val*b)]
    rw [Matrix.mul_apply, Matrix.mul_apply]
  rw [factor]
  exact det_rectangular small X Y

/-- A recurrence of order r, including order zero, annihilates every
initial Hankel determinant of strictly larger order. -/
theorem larger_recurrence_hankel_singular {r k : ℕ} (y : ℕ → ℤ)
    (c : Fin r → ℤ) (law : ∀ n, y (n+r) = ∑ i, c i*y (n+i.val))
    (small : r < k) : (hankel k y).det = 0 := by
  cases r with
  | zero =>
    have van : ∀ n, y n = 0 := by
      intro n
      simpa using law n
    have factor : hankel k y =
        (0 : Matrix (Fin k) (Fin 0) ℤ) * (0 : Matrix (Fin 0) (Fin k) ℤ) := by
      ext i j
      simp [hankel, van]
    rw [factor]
    exact det_rectangular small _ _
  | succ r =>
    let v : Fin (r+1) → ℤ := fun i => y i.val
    have eq : observed (firstRow r) (transition c) (initialColumn v) = y :=
      funext (input_observation c v y (fun _ => rfl) law)
    rw [← eq]
    exact larger_orbit_hankel_singular _ _ _ small

/-- Strong induction composes integral singular-Hankel descent with the
companion representation. Order zero represents the identically zero sequence. -/
theorem regular_orbit_exists : ∀ (k : ℕ)
    (a : Matrix (Fin 1) (Fin k) ℤ) (T : Matrix (Fin k) (Fin k) ℤ)
    (b : Matrix (Fin k) (Fin 1) ℤ),
    ∃ r ≤ k, ∃ c : Fin r → ℤ,
      (hankel r (observed a T b)).det ≠ 0 ∧
      ∀ n, observed a T b (n+r) = ∑ i, c i*observed a T b (n+i.val) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro a T b
    by_cases nz : (hankel k (observed a T b)).det ≠ 0
    · exact ⟨k, le_rfl, fun i => -T.charpoly.coeff i.val, nz, orbit_rec a T b⟩
    · have singular : (hankel k (observed a T b)).det = 0 := not_ne_iff.mp nz
      have drop : ∃ r < k, ∃ c : Fin r → ℤ,
          ∀ n, observed a T b (n+r) = ∑ i, c i*observed a T b (n+i.val) := by
        have result := singular_integer_phase_drop a T b 0 1
        simp only [zero_add, one_mul] at result
        exact result singular
      obtain ⟨r, hr, c, law⟩ := drop
      cases r with
      | zero => exact ⟨0, Nat.zero_le _, c, by simp [Matrix.det_fin_zero], law⟩
      | succ r =>
        let v : Fin (r+1) → ℤ := fun i => observed a T b i.val
        have eq : observed (firstRow r) (transition c) (initialColumn v) =
            observed a T b := funext (input_observation c v _ (fun _ => rfl) law)
        obtain ⟨m, hm, d, hd, rec⟩ :=
          ih (r+1) hr (firstRow r) (transition c) (initialColumn v)
        exact ⟨m, hm.trans hr.le, d, by simpa only [eq] using hd,
          by simpa only [eq] using rec⟩

/-- Descending finite search over leading Hankel determinants. The
noncomputable annotation deliberately makes no claim about an executable
polynomial-time determinant implementation in the current Mathlib model. -/
noncomputable def hankelOrder (y : ℕ → ℤ) : ℕ → ℕ
  | 0 => 0
  | k+1 => if (hankel (k+1) y).det = 0 then hankelOrder y k else k+1

theorem hankelOrder_spec (y : ℕ → ℤ) (k : ℕ) :
    hankelOrder y k ≤ k ∧ (hankel (hankelOrder y k) y).det ≠ 0 ∧
    ∀ j ≤ k, (hankel j y).det ≠ 0 → j ≤ hankelOrder y k := by
  induction k with
  | zero =>
    change 0 ≤ 0 ∧ (hankel 0 y).det ≠ 0 ∧ _
    refine ⟨le_rfl, ?_, fun _ hj _ => hj⟩
    rw [Matrix.det_fin_zero]
    decide
  | succ k ih =>
    by_cases hz : (hankel (k+1) y).det = 0
    · have eq : hankelOrder y (k+1) = hankelOrder y k := by
        rw [hankelOrder, if_pos hz]
      have de : (hankel (hankelOrder y (k+1)) y).det =
          (hankel (hankelOrder y k) y).det :=
        congrArg (fun n => (hankel n y).det) eq
      refine ⟨?_, fun h => ih.2.1 (de.symm.trans h), ?_⟩
      · rw [eq]
        exact ih.1.trans (Nat.le_succ k)
      · intro j hj hd
        rw [eq]
        have hj' : j ≤ k := by
          by_contra! h
          have same : j = k+1 := by omega
          subst j
          exact hd hz
        exact ih.2.2 j hj' hd
    · have eq : hankelOrder y (k+1) = k+1 := by
        rw [hankelOrder, if_neg hz]
      have de : (hankel (hankelOrder y (k+1)) y).det =
          (hankel (k+1) y).det :=
        congrArg (fun n => (hankel n y).det) eq
      refine ⟨eq.le, fun h => hz (de.symm.trans h), ?_⟩
      intro j hj _
      rw [eq]
      exact hj

/-- Recover coefficients from the same finite samples used by the order
scan. No independently supplied minimal recurrence is used. -/
noncomputable def recoveredCoefficients (y : ℕ → ℤ) (r : ℕ) : Fin r → ℤ :=
  fun i => (replacedHankel r y i).det / (hankel r y).det

/-- The largest nonsingular initial Hankel block up to k has exactly the
minimal integer recurrence order, and its Cramer quotients give the full
infinite recurrence. All determinants need only the first 2k samples. -/
theorem recover_minimal_orbit {k : ℕ}
    (a : Matrix (Fin 1) (Fin k) ℤ) (T : Matrix (Fin k) (Fin k) ℤ)
    (b : Matrix (Fin k) (Fin 1) ℤ) :
    let y := observed a T b
    let m := hankelOrder y k
    m ≤ k ∧ (hankel m y).det ≠ 0 ∧
    (∀ n, y (n+m) = ∑ i, recoveredCoefficients y m i*y (n+i.val)) ∧
    (∀ r < m, ∀ c : Fin r → ℤ, ¬ ∀ n, y (n+r) = ∑ i, c i*y (n+i.val)) := by
  intro y m
  have spec := hankelOrder_spec y k
  obtain ⟨r, hr, c, nz, law⟩ := regular_orbit_exists k a T b
  have lower : r ≤ m := spec.2.2 r hr nz
  have upper : m ≤ r := by
    by_contra! lt
    exact spec.2.1 (larger_recurrence_hankel_singular y c law lt)
  have eq : m = r := le_antisymm upper lower
  refine ⟨spec.1, spec.2.1, ?_, ?_⟩
  · rw [eq]
    have coeff : recoveredCoefficients y r = c := by
      funext i
      exact hankel_recover y c law nz i
    rw [coeff]
    exact law
  · intro j hj d rec
    exact spec.2.1 (larger_recurrence_hankel_singular y d rec hj)

/-- Sample locality of the Hankel determinants and Cramer numerators.
This isolates the finite data interface from the infinite sequence law. -/
theorem recovery_samples_congr (y v : ℕ → ℤ) (k : ℕ)
    (samples : ∀ n < 2*k, y n = v n) :
    (∀ r ≤ k, hankel r y = hankel r v) ∧
    (∀ r ≤ k, ∀ i : Fin r, replacedHankel r y i = replacedHankel r v i) := by
  have same (r : ℕ) (hr : r ≤ k) : hankel r y = hankel r v := by
    ext i j
    exact samples _ (by have := i.isLt; have := j.isLt; omega)
  refine ⟨same, ?_⟩
  intro r hr i
  unfold replacedHankel
  rw [same r hr]
  have rhs : (fun j : Fin r => y (j.val+r)) = fun j : Fin r => v (j.val+r) := by
    funext j
    exact samples _ (by have := j.isLt; omega)
  rw [rhs]

/-- The descending search itself is invariant under changes after the
first 2k terms. -/
theorem hankelOrder_congr (y v : ℕ → ℤ) (k : ℕ)
    (samples : ∀ n < 2*k, y n = v n) : hankelOrder y k = hankelOrder v k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have same := (recovery_samples_congr y v (k+1) samples).1 (k+1) le_rfl
    simp only [hankelOrder, same]
    split
    · exact ih (fun n hn => samples n (by omega))
    · rfl

/-- Every coefficient of the recovered recurrence depends only on the same
finite sample block, at any proposed order at most k. -/
theorem recoveredCoefficients_congr (y v : ℕ → ℤ) (k r : ℕ) (hr : r ≤ k)
    (samples : ∀ n < 2*k, y n = v n) :
    recoveredCoefficients y r = recoveredCoefficients v r := by
  obtain ⟨same, replaced⟩ := recovery_samples_congr y v k samples
  funext i
  simp only [recoveredCoefficients, same r hr, replaced r hr i]

/-- A finite sample vector, extended by zero only to reuse the determinant
interface. No value of the extension beyond its length influences recovery. -/
def sampleExtension {k : ℕ} (samples : Fin (2*k) → ℤ) (n : ℕ) : ℤ :=
  if h : n < 2*k then samples ⟨n,h⟩ else 0

theorem recovery_from_samples (y : ℕ → ℤ) (k : ℕ) :
    let v := sampleExtension (k := k) (fun i => y i.val)
    hankelOrder v k = hankelOrder y k ∧
      ∀ r ≤ k, recoveredCoefficients v r = recoveredCoefficients y r := by
  intro v
  have eq (n : ℕ) (hn : n < 2*k) : v n = y n := by
    simp [v, sampleExtension, hn]
  exact ⟨hankelOrder_congr v y k eq,
    fun r hr => recoveredCoefficients_congr v y k r hr eq⟩

end SkolemIsolation
