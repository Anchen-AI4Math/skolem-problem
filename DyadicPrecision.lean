import Std

namespace DyadicPrecision

-- The tail of a translated Hasse coefficient.  Each weight can be any integer,
-- in particular a binomial coefficient times a power of the translation.
def weighted (xs : List (Int × Int)) : Int :=
  match xs with
  | [] => 0
  | (c,w)::rest => c*w + weighted rest

theorem weighted_dvd (m : Int) (xs : List (Int × Int))
    (high : ∀ v ∈ xs, m ∣ v.1) : m ∣ weighted xs := by
  induction xs with
  | nil => simp [weighted]
  | cons hd rest ih =>
    obtain ⟨c,w⟩ := hd
    obtain ⟨a,ha⟩ := high (c,w) (by simp)
    obtain ⟨b,hb⟩ := ih (by intro v hv; exact high v (by simp [hv]))
    exact ⟨a*w+b, by simp only [weighted]; change c = m*a at ha; rw [ha,hb]; grind⟩

-- Pulling back X=z+2^l Y cannot erase the highest minimally valued coefficient
-- of index J before precision v+l*J+1.
theorem surviving_coefficient (v l J : Nat) (a : Int) (xs : List (Int × Int))
    (high : ∀ t ∈ xs, (2:Int)^(v+1) ∣ t.1) :
    ¬(2:Int)^(v+l*J+1) ∣ (2:Int)^(l*J)*(2^v*(2*a+1)+weighted xs) := by
  obtain ⟨b,hb⟩ := weighted_dvd _ xs high
  intro erased
  obtain ⟨c,hc⟩ := erased
  rw [hb,Int.pow_succ,Int.pow_succ,Int.pow_add] at hc
  have h : (2:Int)^(l*J)*2^v*(2*a+1+2*b-2*c) = 0 := by grind
  have pos1 : (2:Int)^(l*J) > 0 := Int.pow_pos (by decide)
  have pos2 : (2:Int)^v > 0 := Int.pow_pos (by decide)
  have term : 2*a+1+2*b-2*c=0 := by
    rcases Int.mul_eq_zero.mp h with left|right
    · rcases Int.mul_eq_zero.mp left with h1|h2 <;> omega
    · exact right
  omega

-- For two modes, if one Hankel component has rank one and the other vanishes
-- modulo m, then the full determinant vanishes modulo m.
theorem rank_one_precision (m x y z a b c : Int) (mode : x*z=y*y) :
    m ∣ (x+m*a)*(z+m*c)-(y+m*b)^2 := by
  refine ⟨x*c+z*a+m*a*c-2*y*b-m*b^2,?_⟩
  grind

end DyadicPrecision
