import CandidateTest

namespace SkolemIsolation

open SkolemPrecision

private theorem entry_bound {r k s : ℕ} (A : Matrix (Fin r) (Fin k) ℤ)
    (B : Matrix (Fin k) (Fin s) ℤ) (U V : ℕ)
    (ha : ∀ i j, (A i j).natAbs ≤ U) (hb : ∀ i j, (B i j).natAbs ≤ V)
    (i j) : ((A*B) i j).natAbs ≤ k*(U*V) := by
  rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ l, (A i l * B l j).natAbs := Int.natAbs_sum_le _ _
    _ ≤ ∑ _l : Fin k, U*V := Finset.sum_le_sum fun l _ => by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul (ha i l) (hb l j)
    _ = _ := by simp

/-- Each multiplication by a matrix of width k adds at most d+h bits to
the exponent bound when k ≤ 2^d and each entry has magnitude at most 2^h. -/
theorem observation_bits {k : ℕ} (a : Matrix (Fin 1) (Fin k) ℤ)
    (T : Matrix (Fin k) (Fin k) ℤ) (b : Matrix (Fin k) (Fin 1) ℤ) (d h : ℕ)
    (dim : k ≤ 2^d) (ha : ∀ i j, (a i j).natAbs ≤ 2^h)
    (ht : ∀ i j, (T i j).natAbs ≤ 2^h) (hb : ∀ i j, (b i j).natAbs ≤ 2^h)
    (n : ℕ) : (observed a T b n).natAbs ≤ 2^((n+1)*(d+h)+h) := by
  have orbit (j : ℕ) : ∀ i l, ((T^j*b) i l).natAbs ≤ 2^(j*(d+h)+h) := by
    induction j with
    | zero => simpa using hb
    | succ j ih =>
      intro i l
      rw [pow_succ', Matrix.mul_assoc]
      refine (entry_bound T (T^j*b) _ _ ht ih i l).trans ?_
      calc
        _ ≤ 2^d*(2^h*2^(j*(d+h)+h)) := Nat.mul_le_mul_right _ dim
        _ = _ := by simp only [← pow_add]; congr 1; ring
  unfold observed
  rw [Matrix.mul_assoc]
  refine (entry_bound a (T^n*b) _ _ ha (orbit n) 0 0).trans ?_
  calc
    _ ≤ 2^d*(2^h*2^(n*(d+h)+h)) := Nat.mul_le_mul_right _ dim
    _ = _ := by simp only [← pow_add]; congr 1; ring

theorem product_bits {k : ℕ} (a : Matrix (Fin 1) (Fin k) ℤ)
    (T : Matrix (Fin k) (Fin k) ℤ) (b : Matrix (Fin k) (Fin 1) ℤ) (d h N : ℕ)
    (dim : k ≤ 2^d) (ha : ∀ i j, (a i j).natAbs ≤ 2^h)
    (ht : ∀ i j, (T i j).natAbs ≤ 2^h) (hb : ∀ i j, (b i j).natAbs ≤ 2^h)
    (ns : List ℕ) (bounded : ∀ n ∈ ns, n ≤ N) :
    (productAt a T b ns).natAbs ≤ 2^(ns.length*((N+1)*(d+h)+h)) := by
  rw [productAt_eq]
  induction ns with
  | nil => simp
  | cons n ns ih =>
    simp only [List.map_cons, List.prod_cons, Int.natAbs_mul, List.length_cons]
    rw [Nat.succ_mul ns.length, pow_add]
    have hn := bounded n (by simp)
    have term := observation_bits a T b d h dim ha ht hb n
    have expLe : (n+1)*(d+h)+h ≤ (N+1)*(d+h)+h := by gcongr
    have tail := ih (fun j hj => bounded j (by simp [hj]))
    exact (Nat.mul_le_mul (term.trans (Nat.pow_le_pow_right (by decide) expLe)) tail).trans_eq
      (Nat.mul_comm ..)

end SkolemIsolation
