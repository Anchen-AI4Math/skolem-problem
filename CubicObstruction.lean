import Std

namespace CubicObstruction

private theorem triple (x : Int) (h : x*x % 3 = 0) : ∃ y, x=3*y := by
  rw [Int.mul_emod] at h
  have r : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
  rcases r with a|a|a
  · exact ⟨x/3, by omega⟩
  · simp [a] at h
  · simp [a] at h

theorem nonsquare (s : Nat) (x k : Int) : x*x ≠ 3*9^s*(1+3*k) := by
  induction s generalizing x with
  | zero =>
    intro eq
    have mod3 : x*x % 3 = 0 := by rw [eq]; simp
    obtain ⟨y,rfl⟩ := triple x mod3
    simp only [Int.pow_zero, Int.mul_one] at eq
    have h : 9*(y*y) = 3+9*k := by grind
    omega
  | succ s ih =>
    intro eq
    have mod3 : x*x % 3 = 0 := by
      rw [eq, Int.mul_assoc]
      simp
    obtain ⟨y,rfl⟩ := triple x mod3
    apply ih y
    rw [Int.pow_succ] at eq
    grind

private def sample (t : Int) (n : Nat) : Int := ((4:Int)^n-1)^2-t

private theorem recurrence (t : Int) (n : Nat) :
    sample t (n+3) = 64*sample t n -84*sample t (n+1) +21*sample t (n+2) := by
  simp only [sample, Int.pow_succ]
  grind

-- The actual cubic recurrence may differ arbitrarily far from the model over Z.
theorem no_integer_zero (s : Nat) (u : Nat → Int)
    (start0 : u 0 = -(3*9^s)) (start1 : u 1 = 9-3*9^s)
    (start2 : u 2 = 225-3*9^s+9*9^s)
    (rec : ∀ n, u (n+3) = (64+2*(9*9^s))*u n - 84*u (n+1) +
                            (21+9*9^s)*u (n+2)) (n : Nat) : u n ≠ 0 := by
  let t : Int := 3*9^s
  let m : Int := 9*9^s
  let P := fun j => ∃ z : Int, u j = sample t j + m*z
  have orbit : ∀ j, P j ∧ P (j+1) ∧ P (j+2) := by
    intro j
    induction j with
    | zero =>
      refine ⟨⟨0,?_⟩,⟨0,?_⟩,⟨1,?_⟩⟩ <;> simp [start0,start1,start2,sample,t,m] <;> grind
    | succ j ih =>
      obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := ih
      refine ⟨⟨b,hb⟩,⟨c,hc⟩,⟨64*a-84*b+21*c+2*u j+u (j+2),?_⟩⟩
      change u (j+3) = sample t (j+3) + m*_
      rw [rec j, recurrence t j]
      change (64+2*m)*u j - 84*u (j+1) + (21+m)*u (j+2) = _
      grind
  obtain ⟨z,hz⟩ := (orbit n).1
  intro zero
  rw [zero] at hz
  apply nonsquare s ((4:Int)^n-1) (-z)
  simp only [sample,t,m] at hz
  grind

end CubicObstruction
