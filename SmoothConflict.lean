import Std

namespace SmoothConflict

-- A cyclic table certifies that an integer trajectory misses zero at every index.
theorem cycle_certificate (u : Nat → Int) (period : Nat) (m : Int)
    (table : Nat → Int) (a b : Int)
    (first : u 0 % m = table (0 % period)) (second : u 1 % m = table (1 % period))
    (step : ∀ n, u (n+2) % m = (a * (u n % m) + b * (u (n+1) % m)) % m)
    (next : ∀ n, (a * table (n % period) + b * table ((n+1) % period)) % m
                      = table ((n+2) % period))
    (avoids : ∀ n, table (n % period) ≠ 0) (n : Nat) : u n ≠ 0 := by
  have orbit : ∀ j, u j % m = table (j % period) ∧
                       u (j+1) % m = table ((j+1) % period) := by
    intro j
    induction j with
    | zero => exact ⟨first, second⟩
    | succ j ih => exact ⟨ih.2, by rw [step j, ih.1, ih.2, next]⟩
  intro zero
  have eq := (orbit n).1
  rw [zero, Int.zero_emod] at eq
  exact avoids n eq.symm

private def tab (i : Nat) : Int := [50,51,53,57,65,81,28,7].getD i 0

theorem no_integer_zero (u : Nat → Int) (k : Int) (hx : u 0 = -35) (hy : u 1 = -34)
    (rec : ∀ n, u (n+2) = (-2-85*k)*u n + 3*u (n+1)) (n : Nat) : u n ≠ 0 := by
  apply cycle_certificate u 8 85 tab (-2) 3 (by rw [hx]; decide) (by rw [hy]; decide) _ _ _ n
  · intro j
    rw [rec j, show (-2-85*k)*u j = -2*u j-85*(k*u j) by grind]
    omega
  · intro j
    have step : ∀ i : Fin 8, (-2*tab i.val + 3*tab ((i.val+1)%8)) % 85 =
                      tab ((i.val+2)%8) := by decide
    simpa [Nat.mod_add_mod] using step ⟨j%8, by omega⟩
  · intro j
    have avoids : ∀ i : Fin 8, tab i.val ≠ 0 := by decide
    exact avoids ⟨j%8, by omega⟩

end SmoothConflict
