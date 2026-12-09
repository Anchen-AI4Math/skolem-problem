import Std

namespace FixedModuli

-- Choosing a+1=2q makes two consecutive increments cancel modulo q.
def value (q a : Nat) : Nat → Nat
  | 0 => q
  | n+1 => value q a n + a^n

theorem positive (q a n : Nat) (hq : 0 < q) : 0 < value q a n := by
  induction n with
  | zero => exact hq
  | succ n ih => simp only [value]; omega

theorem pair (q a n : Nat) (ha : a+1 = 2*q) :
    value q a (n+2) = value q a n + (a^n * 2)*q := by
  simp only [value, Nat.pow_succ, Nat.add_assoc]
  rw [Nat.mul_assoc, ← ha, Nat.mul_add, Nat.mul_one, Nat.add_comm (a^n)]

theorem even_residue (q a m : Nat) (ha : a+1 = 2*q) :
    value q a (2*m) % q = 0 := by
  induction m with
  | zero => simp [value]
  | succ m ih => simpa [Nat.mul_succ, pair q a (2*m) ha, Nat.add_mod] using ih

theorem odd_residue (q a m : Nat) (hq : 1 < q) (ha : a+1 = 2*q) :
    value q a (2*m+1) % q = 1 := by
  induction m with
  | zero => simp [value, Nat.mod_eq_of_lt hq]
  | succ m ih =>
    rw [show 2*(m+1)+1 = (2*m+1)+2 by omega, pair q a (2*m+1) ha]
    simpa [Nat.add_mod] using ih

theorem order_two (q a n : Nat) :
    value q a (n+2) + a * value q a n = (a+1) * value q a (n+1) := by
  simp only [value, Nat.pow_succ, Nat.add_mul, Nat.mul_add, Nat.one_mul]
  rw [Nat.mul_comm (a^n) a]
  omega

end FixedModuli
