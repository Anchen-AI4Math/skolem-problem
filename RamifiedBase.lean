import Std

namespace RamifiedBase

-- For B = 2*l mod h and A = -l² mod h, track u and u(next)-l*u.
-- No prime or squarefree hypothesis on h.
theorem linear_phase (u : Nat → Int) (h l i j : Int)
    (rec : ∀ n, u (n+2) = (-l^2+h*i)*u n+(2*l+h*j)*u (n+1))
    (n : Nat) :
    ∃ c d : Int,
      u (n+1)-l*u n = l^n*(u 1-l*u 0)+h*c ∧
      l*u n = l^n*(l*u 0+(n:Int)*(u 1-l*u 0))+h*d := by
  induction n with
  | zero => exact ⟨0,0,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨c,d,hc,hd⟩ := ih
    refine ⟨l*c+i*u n+j*u (n+1), l*(c+d), ?_, ?_⟩
    · rw [rec n]
      simp only [Int.pow_succ]
      grind
    · simp only [Int.natCast_succ, Int.pow_succ]
      grind

-- A six-state modular certificate for an infinite family of integer LRS.
private def inCycle (x y : Int) : Prop :=
  (x % 9 = 3 ∧ y % 9 = 4) ∨ (x % 9 = 4 ∧ y % 9 = 1) ∨
  (x % 9 = 1 ∧ y % 9 = 6) ∨ (x % 9 = 6 ∧ y % 9 = 5) ∨
  (x % 9 = 5 ∧ y % 9 = 8) ∨ (x % 9 = 8 ∧ y % 9 = 3)

theorem no_integer_zero (u : Nat → Int) (k : Int) (hx : u 0 = 3) (hy : u 1 = 4)
    (rec : ∀ n, u (n+2) = -(9*k+1)*u n + u (n+1)) (n : Nat) : u n ≠ 0 := by
  have orbit : ∀ j, inCycle (u j) (u (j+1)) := by
    intro j
    induction j with
    | zero => simp [inCycle, hx, hy]
    | succ j ih =>
      change inCycle (u (j+1)) (u (j+2))
      rw [rec j, show -(9*k+1)*u j = -(9*(k*u j))-u j by grind]
      have hm : (-(9*(k*u j))-u j+u (j+1)) % 9 =
          (u (j+1) % 9 - u j % 9) % 9 := by
        rw [← Int.sub_emod]
        omega
      unfold inCycle at ih ⊢
      rw [hm]
      rcases ih with ⟨f,g⟩ | ⟨f,g⟩ | ⟨f,g⟩ | ⟨f,g⟩ | ⟨f,g⟩ | ⟨f,g⟩ <;>
        simp [f,g]
  have hn := orbit n
  unfold inCycle at hn
  omega

end RamifiedBase
