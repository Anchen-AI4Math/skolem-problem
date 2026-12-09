import Std

namespace CRTProgressions

-- Local exclusion of three consecutive points on a nonconstant progression.
-- Shifting the index by two sends the two admissible residues to 0 and 1.
theorem local_rigidity {p n h : Nat} (hp : 2 < p)
    (hx : n % p ≤ 1) (hy : (n+h) % p ≤ 1) (hz : (n+h+h) % p ≤ 1) :
    h % p = 0 := by
  have mid : (n % p + (n+h+h) % p) % p =
      ((n+h) % p + (n+h) % p) % p := by
    rw [← Nat.add_mod, ← Nat.add_mod]
    congr 1
    omega
  rw [Nat.mod_eq_of_lt (by omega : n % p + (n+h+h) % p < p),
      Nat.mod_eq_of_lt (by omega : (n+h) % p + (n+h) % p < p)] at mid
  have same : (n+h) % p = n % p := by omega
  rw [Nat.add_mod] at same
  have hlt := Nat.mod_lt h (by omega : p > 0)
  by_cases small : n % p + h % p < p
  · rw [Nat.mod_eq_of_lt small] at same
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : p ≤ n % p + h % p),
        Nat.mod_eq_of_lt (by omega : n % p + h % p - p < p)] at same
    omega

-- Integer numerator, equal to three times the sequence with initial terms 1,7,35.
def numerator (n : Nat) : Int := 8 * (4:Int)^n - 6 * (2:Int)^n + 1

theorem numerator_factorization (n : Nat) :
    numerator n = ((2:Int)^(n+1)-1) * (2^(n+2)-1) := by
  have h : (4:Int)^n = (2:Int)^n * 2^n := by
    induction n with
    | zero => decide
    | succ n ih => simp only [Int.pow_succ, ih]; grind
  simp only [numerator, h, Int.pow_succ]
  grind

theorem recurrence (n : Nat) :
    numerator (n+3) = 7*numerator (n+2) - 14*numerator (n+1) + 8*numerator n := by
  simp only [numerator, Int.pow_succ]
  grind

end CRTProgressions
