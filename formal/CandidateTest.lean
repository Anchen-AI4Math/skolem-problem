import SampleCover
import Mathlib.Data.Nat.Factorization.Basic

namespace SkolemIsolation

open SkolemPrecision

/-- Square once for the next bit and multiply once when this bit is set.
The second output counts monoid multiplications. -/
def bitPower {M : Type*} [Monoid M] : ℕ → M → ℕ → M × ℕ
  | 0, _, _ => (1, 0)
  | w+1, x, n =>
    let (y, cost) := bitPower w (x*x) (n/2)
    if n%2 = 0 then (y, cost+1) else (x*y, cost+2)

theorem bitPower_spec {M : Type*} [Monoid M] (w : ℕ) (x : M) (n : ℕ)
    (fits : n < 2^w) :
    (bitPower w x n).1 = x^n ∧ (bitPower w x n).2 ≤ 2*w := by
  induction w generalizing n x with
  | zero =>
    have : n = 0 := by simpa using fits
    simp [this,bitPower]
  | succ w ih =>
    rw [pow_succ] at fits
    obtain ⟨hv,hc⟩ := ih (x*x) (n/2) (by omega)
    simp only [bitPower]
    split
    · rename_i even
      refine ⟨?_, by omega⟩
      rw [hv, ← pow_two, ← pow_mul]
      congr 1; omega
    · rename_i odd
      refine ⟨?_, by omega⟩
      change x * (bitPower w (x*x) (n/2)).1 = x^n
      rw [hv, ← pow_two x, ← pow_mul, ← pow_succ']
      exact congrArg (x ^ ·) (show 2*(n/2)+1 = n by omega)

variable {k : ℕ}

def productAt {R : Type*} [CommRing R] (a : Matrix (Fin 1) (Fin k) R)
    (T : Matrix (Fin k) (Fin k) R) (b : Matrix (Fin k) (Fin 1) R) (ns : List ℕ) : R :=
  (ns.map (fun n => (a * (bitPower (n.log2+1) T n).1 * b) 0 0)).prod

theorem productAt_eq {R : Type*} [CommRing R] (a : Matrix (Fin 1) (Fin k) R)
    (T : Matrix (Fin k) (Fin k) R) (b : Matrix (Fin k) (Fin 1) R) (ns : List ℕ) :
    productAt a T b ns = (ns.map (observed a T b)).prod := by
  unfold productAt
  simp_rw [(bitPower_spec _ _ _ Nat.lt_log2_self).1]
  rfl

theorem productAt_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a : Matrix (Fin 1) (Fin k) R) (T : Matrix (Fin k) (Fin k) R)
    (b : Matrix (Fin k) (Fin 1) R) (ns : List ℕ) :
    f (productAt a T b ns) = productAt (a.map f) (T.map f) (b.map f) ns := by
  simp only [productAt_eq, map_list_prod, List.map_map]
  congr 2
  funext n
  exact observed_map f a T b n

/-- At most log2 |z| distinct primes can turn a nonzero product into zero. -/
theorem bad_prime_count (z : ℤ) (hz : z ≠ 0) (pool : Finset ℕ)
    (prime : ∀ p ∈ pool, Nat.Prime p) :
    (pool.filter (fun p => p ∣ z.natAbs)).card ≤ z.natAbs.log2 := by
  have nz : z.natAbs ≠ 0 := by simpa using hz
  have sub : pool.filter (fun p => p ∣ z.natAbs) ⊆ z.natAbs.primeFactors := by
    intro p hp
    obtain ⟨hmem,hdvd⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨prime p hmem, hdvd, nz⟩
  have lb : 2 ^ z.natAbs.primeFactors.card ≤ ∏ p ∈ z.natAbs.primeFactors, p := by
    calc
      _ = ∏ _p ∈ z.natAbs.primeFactors, 2 := by simp
      _ ≤ _ := Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have ub := Nat.le_of_dvd (Nat.pos_of_ne_zero nz) (Nat.prod_primeFactors_dvd z.natAbs)
  exact (Finset.card_le_card sub).trans ((Nat.le_log2 nz).mpr (lb.trans ub))

def passes (p : ℕ) (a : Matrix (Fin 1) (Fin k) ℤ) (T : Matrix (Fin k) (Fin k) ℤ)
    (b : Matrix (Fin k) (Fin 1) ℤ) (ns : List ℕ) : Bool :=
  let f := Int.castRingHom (ZMod p)
  decide (productAt (a.map f) (T.map f) (b.map f) ns = 0)

theorem passes_iff (p : ℕ) (a : Matrix (Fin 1) (Fin k) ℤ) (T : Matrix (Fin k) (Fin k) ℤ)
    (b : Matrix (Fin k) (Fin 1) ℤ) (ns : List ℕ) :
    passes p a T b ns = true ↔ p ∣ (productAt a T b ns).natAbs := by
  simp only [passes, decide_eq_true_eq, ← productAt_map]
  rw [Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd, ← Int.natAbs_dvd_natAbs]
  simp

/-- Cardinal form of the one-sided error estimate for uniform sampling from
a finite pool of distinct primes. Generating such a sample efficiently is
a separate resource obligation. -/
theorem modular_test_error (a : Matrix (Fin 1) (Fin k) ℤ) (T : Matrix (Fin k) (Fin k) ℤ)
    (b : Matrix (Fin k) (Fin 1) ℤ) (ns : List ℕ) (pool : Finset ℕ)
    (prime : ∀ p ∈ pool, Nat.Prime p) :
    ((∃ n ∈ ns, observed a T b n = 0) → ∀ p, passes p a T b ns = true) ∧
    ((¬∃ n ∈ ns, observed a T b n = 0) →
      (pool.filter (fun p => passes p a T b ns)).card ≤ (productAt a T b ns).natAbs.log2) := by
  have zero : productAt a T b ns = 0 ↔ ∃ n ∈ ns, observed a T b n = 0 := by
    rw [productAt_eq, List.prod_eq_zero_iff, List.mem_map]
  constructor
  · intro h p
    rw [passes_iff, zero.mpr h]
    simp
  · intro h
    simpa only [passes_iff] using bad_prime_count (productAt a T b ns) (h ∘ zero.mp) pool prime

end SkolemIsolation
