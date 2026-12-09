import Std

namespace PhaseLift

-- Coefficients in Z[t]/(t²-bt-a).
def mul (a b : Int) (x y : Int × Int) : Int × Int :=
  (x.1*y.1+a*x.2*y.2, x.1*y.2+x.2*y.1+b*x.2*y.2)

def iterate (a b h v : Int) : Nat → Int × Int
  | 0 => (1,0)
  | n+1 => mul a b (iterate a b h v n) (1,h*v)

-- Exact integer witnesses for the terms that vanish at the next precision.
theorem first_order (a b h v : Int) (n : Nat) :
    ∃ k l : Int, (iterate a b h v n).1 = 1+h^2*k ∧
                 (iterate a b h v n).2 = (n:Int)*h*v+h^2*l := by
  induction n with
  | zero => exact ⟨0,0,by simp [iterate],by simp [iterate]⟩
  | succ n ih =>
    obtain ⟨k,l,hk,hl⟩ := ih
    refine ⟨k+a*((n:Int)*v^2+h*l*v), l+h*k*v+b*((n:Int)*v^2+h*l*v), ?_, ?_⟩ <;>
      simp only [iterate, mul, hk, hl, Int.natCast_succ] <;> grind

theorem digit_equation (a b h v s z : Int) (n : Nat) :
    h^2 ∣ (mul a b (s,h*z) (iterate a b h v n)).2 - h*(z+(n:Int)*v*s) := by
  obtain ⟨k,l,hk,hl⟩ := first_order a b h v n
  refine ⟨s*l+h*z*k+b*z*((n:Int)*v+h*l), ?_⟩
  simp only [mul, hk, hl]
  grind

end PhaseLift
