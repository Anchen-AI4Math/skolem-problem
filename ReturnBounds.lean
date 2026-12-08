import Std

namespace ReturnBounds

-- Fundamental trajectory for the quadratic recurrence, from (0,1).
def state (a b : Int) : Nat → Int × Int
  | 0 => (0,1)
  | n+1 => let s := state a b n; (s.2, a*s.1+b*s.2)

theorem sixth (a b : Int) :
    (state a b 6).1 = b*(a+b^2)*(3*a+b^2) := by
  simp [state]
  grind

-- Every invertible inert binary companion at 2 has scalar sixth power mod 8.
theorem inert_sixth (a b : Int) (ha : a%2=1) (hb : b%2=1) :
    (state a b 6).1 % 8 = 0 := by
  rw [sixth]
  let h := b/2
  have hb' : b = 2*h+1 := by dsimp [h]; omega
  have sq : b^2 = 4*(h^2+h)+1 := by rw [hb']; grind
  let i := a/4
  have cases : a=4*i+1 ∨ a=4*i+3 := by dsimp [i]; omega
  rcases cases with ha' | ha'
  · have eq : b*(a+b^2)*(3*a+b^2) =
          (b*(2*i+2*(h^2+h)+1)*(3*i+(h^2+h)+1))*8 := by
        rw [ha',sq]
        grind
    simp [eq]
  · have eq : b*(a+b^2)*(3*a+b^2) =
          (b*(i+(h^2+h)+1)*(6*i+2*(h^2+h)+5))*8 := by
        rw [ha',sq]
        grind
    simp [eq]

-- If the first positive rank is d, the shifted sequence has a survivor at d-1.
theorem shifted_survivor (f : Nat → Int) (m : Int) (d N M : Nat)
    (hit : f d % m = 0) (hd : 0 < d) (linear : d ≤ 2*M)
    (window : 2*M ≤ N+1) : ∃ n ≤ N, f (n+1) % m = 0 := by
  refine ⟨d-1, by omega, ?_⟩
  simpa [show d-1+1=d by omega] using hit

end ReturnBounds
