import CandidateTest
import Mathlib.NumberTheory.Chebyshev

namespace SkolemIsolation

/-- Every w-bit word selects one modulus in [1,2^w], by adding one. -/
def goodModuli (w z : ℕ) := (Finset.Icc 1 (2^w)).filter (fun q => ¬ q ∣ z)

/-- The non-divisors cannot be too rare: the least common multiple of the
entire pool divides z times the product of the non-divisors. -/
theorem modulus_density (w z B : ℕ) (pos : 0 < z) (height : z ≤ 2^B) :
    2^w ≤ (w+1) + B + w*(goodModuli w z).card := by
  let G := goodModuli w z
  have mem (q : ℕ) : q ∈ G ↔ (1 ≤ q ∧ q ≤ 2^w) ∧ ¬q ∣ z := by
    simp [G, goodModuli]
  have prodpos : 0 < ∏ q ∈ G, q := Finset.prod_pos fun q h => ((mem q).mp h).1.1
  have dvd : Nat.lcmUpto (2^w) ∣ z * ∏ q ∈ G, q := by
    apply Finset.lcm_dvd
    intro q hq
    by_cases h : q ∣ z
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ ((mem q).mpr ⟨Finset.mem_Icc.mp hq,h⟩)) _
  have small : ∏ q ∈ G, q ≤ (2^w)^G.card := by
    calc
      _ ≤ ∏ _q ∈ G, 2^w := Finset.prod_le_prod' fun q h => ((mem q).mp h).1.2
      _ = _ := by simp
  have plus : 2^w+1 ≤ 2^(w+1) := by
    rw [pow_succ]; have := Nat.two_pow_pos w; omega
  have all : 2^(2^w) ≤ 2^((w+1)+B+w*G.card) := calc
    _ ≤ (2^w+1) * Nat.lcmUpto (2^w) := Chebyshev.two_pow_le_mul_lcmUpto _
    _ ≤ 2^(w+1) * (2^B * (2^w)^G.card) :=
      Nat.mul_le_mul plus ((Nat.le_of_dvd (Nat.mul_pos pos prodpos) dvd).trans
        (Nat.mul_le_mul height small))
    _ = _ := by rw [← pow_mul, ← pow_add, ← pow_add]; simp only [Nat.add_assoc]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp all

/-- An elementary count for independent draws with replacement. If r+1
draws have expected successes at least one, at most half the tuples miss. -/
private theorem first_order (x g r : ℕ) :
    x^(r+1)+(r+1)*g*x^r ≤ (x+g)^(r+1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    calc
      _ ≤ (x^(r+1)+(r+1)*g*x^r)*(x+g) := by
        simp only [pow_succ]
        nlinarith [Nat.zero_le ((r+1)*g^2*x^r)]
      _ ≤ _ := by simpa only [pow_succ (x+g) (r+1)] using Nat.mul_le_mul_right (x+g) ih

theorem half_miss (x g r : ℕ) (enough : x ≤ (r+1)*g) :
    2*x^(r+1) ≤ (x+g)^(r+1) := by
  have weight := Nat.mul_le_mul_right (x^r) enough
  have bound := first_order x g r
  rw [pow_succ x] at bound ⊢
  nlinarith

def sampleWidth (B : ℕ) := B.log2 + 5

private theorem room (B : ℕ) :
    2*(sampleWidth B + 1 + B) ≤ 2^(sampleWidth B) := by
  have hb := Nat.lt_log2_self (n := B)
  rw [pow_succ] at hb
  have aux (j : ℕ) : j+1 ≤ 2^j := by
    induction j with
    | zero => decide
    | succ j ih => rw [pow_succ]; omega
  have hlog := aux B.log2
  unfold sampleWidth
  rw [pow_add]
  norm_num
  omega

/-- One word per trial, sampled uniformly with replacement. The set counts
all tuples for which the nonzero integer passes every divisibility test. -/
def missedTuples (w r z : ℕ) : Finset (Fin r → ℕ) :=
  Fintype.piFinset (fun _ => (Finset.Icc 1 (2^w)).filter (· ∣ z))

theorem uniform_words_error (z B : ℕ) (pos : 0 < z) (height : z ≤ 2^B) :
    let w := sampleWidth B
    2 * (missedTuples w (2*w) z).card ≤ (2^w)^(2*w) := by
  let w := sampleWidth B
  let P := Finset.Icc 1 (2^w)
  let x := (P.filter (· ∣ z)).card
  let g := (goodModuli w z).card
  have partition : x+g = 2^w := by
    change (P.filter (· ∣ z)).card + (P.filter (fun n => ¬n ∣ z)).card = _
    rw [Finset.card_filter_add_card_filter_not]
    simp [P]
  have density : 2^w ≤ w+1+B+w*g := modulus_density w z B pos height
  have space : 2*(w+1+B) ≤ 2^w := room B
  have enough : x ≤ (2*w)*g := by rw [Nat.mul_assoc]; omega
  have wt : 0 < 2*w := by simp [w,sampleWidth]
  have halves := half_miss x g (2*w-1)
  rw [show 2*w-1+1 = 2*w by omega, partition] at halves
  simpa [missedTuples, w, x, P] using halves enough

end SkolemIsolation
