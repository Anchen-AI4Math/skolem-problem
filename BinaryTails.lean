import Std

namespace BinaryTails

def orbit (a b x y : Int) : Nat → Int × Int
  | 0 => (x,y)
  | n+1 =>
    let s := orbit a b x y n
    (s.2, a*s.1+b*s.2)

-- Determinant of two trajectories. The second can be the fundamental solution.
theorem casoratian (a b x y v w : Int) (n : Nat) :
    (orbit a b x y n).1 * (orbit a b v w n).2 -
    (orbit a b x y n).2 * (orbit a b v w n).1 =
    (-a)^n * (x*w-y*v) := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
    simp only [orbit, Int.pow_succ]
    grind

-- When p divides both coefficients, every pair of steps gains a factor p.
theorem nilpotent_pairs (p c d x y : Int) (e : Nat) :
    p^e ∣ (orbit (p*c) (p*d) x y (2*e)).1 ∧
    p^e ∣ (orbit (p*c) (p*d) x y (2*e)).2 := by
  induction e with
  | zero => simp
  | succ e ih =>
    obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := ih
    rw [Nat.mul_succ]
    simp only [orbit, Int.pow_succ]
    constructor
    · exact ⟨c*s+d*t, by rw [hs, ht]; grind⟩
    · exact ⟨c*t+p*d*(c*s+d*t), by rw [hs, ht]; grind⟩

theorem sharp_pair (e : Nat) :
    orbit 2 0 0 1 (2*e) = (0,(2:Int)^e) := by
  induction e with
  | zero => decide
  | succ e ih =>
    rw [Nat.mul_succ]
    simp [orbit, ih, Int.pow_succ, Int.mul_comm]

-- Bezout representatives make residues v and w units modulo m.
theorem unit_transfer (m x y v w : Int)
    (hv : ∃ s t : Int, s*v+t*m=1) (hw : ∃ s t : Int, s*w+t*m=1)
    (hd : m ∣ x*w-y*v) : (m ∣ x ↔ m ∣ y) := by
  obtain ⟨s,t,hs⟩ := hv
  obtain ⟨s',t',hs'⟩ := hw
  obtain ⟨k,hk⟩ := hd
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨s*(r*w-k)+t*y, ?_⟩
    calc
      y = (s*v+t*m)*y := by rw [hs]; simp
      _ = s*(x*w-(x*w-y*v))+t*m*y := by grind
      _ = m*(s*(r*w-k)+t*y) := by rw [hk,hr]; grind
  · rintro ⟨r, hr⟩
    refine ⟨s'*(k+r*v)+t'*x, ?_⟩
    calc
      x = (s'*w+t'*m)*x := by rw [hs']; simp
      _ = s'*((x*w-y*v)+y*v)+t'*m*x := by grind
      _ = m*(s'*(k+r*v)+t'*x) := by rw [hk,hr]; grind

end BinaryTails
