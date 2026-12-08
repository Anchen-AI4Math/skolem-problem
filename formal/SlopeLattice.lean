import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic

namespace SkolemLattice

/-- A coefficient of valuation v permits division by the change in floor weight. -/
theorem floor_cost {x y t v : ℕ} (ht : 0 < t) (slope : y ≤ x+t*v) :
    y/t - x/t ≤ v := by
  have h := Nat.div_le_div_right (c := t) slope
  rw [Nat.mul_comm t v, Nat.add_mul_div_right _ _ ht] at h
  omega

/-- On an odd normalized entry, the output remainder weakly decreases.
It is unchanged exactly when the input coefficient lies on the lowest face. -/
theorem odd_entry_grade {x y t v : ℕ} (slope : y ≤ x+t*v)
    (odd_entry : y/t = x/t+v) :
    y%t ≤ x%t ∧ (y%t = x%t ↔ y = x+t*v) := by
  have hx := Nat.mod_add_div x t
  have hy := Nat.mod_add_div y t
  rw [odd_entry, Nat.mul_add] at hy
  omega

/-- Filtered maps with identical induced maps on each graded piece.
The source and target coordinate weights may change at every step. -/
structure Agree {ι R : Type*} [Zero R] (src dst : ι → ℕ)
    (A B : Matrix ι ι R) : Prop where
  left : ∀ i j, src j < dst i → A i j = 0
  right : ∀ i j, src j < dst i → B i j = 0
  equal : ∀ i j, dst i = src j → A i j = B i j

section Matrices
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

omit [DecidableEq ι] in
private theorem filtered_mul {a b c : ι → ℕ} {U V : Matrix ι ι R}
    (hu : ∀ i j, b j < c i → U i j = 0)
    (hv : ∀ i j, a j < b i → V i j = 0) :
    ∀ i j, a j < c i → (U*V) i j = 0 := by
  intro i j h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases zero : b k < c i
  · rw [hu i k zero, zero_mul]
  · rw [hv k j (by omega), mul_zero]

omit [DecidableEq ι] in
theorem Agree.mul {a b c : ι → ℕ} {U U' V V' : Matrix ι ι R}
    (hu : Agree b c U U') (hv : Agree a b V V') :
    Agree a c (U*V) (U'*V') where
  left := filtered_mul hu.left hv.left
  right := filtered_mul hu.right hv.right
  equal := by
    intro i j ij
    simp only [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rcases lt_trichotomy (b k) (c i) with h | h | h
    · simp only [hu.left i k h, hu.right i k h, zero_mul]
    · rw [hu.equal i k h.symm, hv.equal k j (h.trans ij)]
    · simp only [hv.left k j (by omega), hv.right k j (by omega), mul_zero]

theorem Agree.charpoly {g : ι → ℕ} {A B : Matrix ι ι R} (h : Agree g g A B) :
    A.charpoly = B.charpoly := by
  have ha : A.BlockTriangular g := fun _ _ hh => h.left _ _ hh
  have hb : B.BlockTriangular g := fun _ _ hh => h.right _ _ hh
  rw [ha.charpoly, hb.charpoly]
  apply Finset.prod_congr rfl
  intro q _
  have blocks : A.toSquareBlock g q = B.toSquareBlock g q := by
    ext i j
    exact h.equal _ _ (i.property.trans j.property.symm)
  rw [blocks]

def transfer (step : ℕ → Matrix ι ι R) : ℕ → Matrix ι ι R
  | 0 => 1
  | n+1 => step n * transfer step n

/-- A full period has the characteristic polynomial of the critical transfer power. -/
theorem period_charpoly (g : ℕ → ι → ℕ) (step : ℕ → Matrix ι ι R)
    (T : Matrix ι ι R) (period : ℕ) (closed : g period = g 0)
    (edge : ∀ n, Agree (g n) (g (n+1)) (step n) T) :
    (transfer step period).charpoly = (T^period).charpoly := by
  have path (n : ℕ) : Agree (g 0) (g n) (transfer step n) (T^n) := by
    induction n with
    | zero =>
      simp only [transfer, pow_zero]
      have hz : ∀ i j, g 0 j < g 0 i → (1 : Matrix ι ι R) i j = 0 := by
        intro i j h
        have hne : i ≠ j := by rintro rfl; omega
        simp [hne]
      exact ⟨hz,hz,fun _ _ _ => rfl⟩
    | succ n ih => simpa only [transfer, pow_succ'] using (edge n).mul ih
  have cycle := path period
  rw [closed] at cycle
  exact cycle.charpoly

end Matrices
/-- The reduction of a nonzero integer coefficient after exact division by its
floor-weight cost is odd precisely at equality of the two quotient weights. -/
def liveBit (x y t v : ℕ) : ZMod 2 := if y/t = x/t+v then 1 else 0

/-- Exact integer division in the normalized companion and its bit after reduction. -/
theorem divided_entry {x y t v : ℕ} (ht : 0<t) (hxy : x≤y) (hs : y≤x+t*v)
    (c : ℤ) (odd : (c : ZMod 2) = 1) :
    let cost := y/t-x/t
    ((2:ℤ)^cost ∣ 2^v*c) ∧
      ((((2:ℤ)^v*c)/2^cost : ℤ) : ZMod 2) = liveBit x y t v := by
  let cost := y/t-x/t
  have hc : cost ≤ v := floor_cost ht hs
  have hq : x/t ≤ y/t := Nat.div_le_div_right hxy
  have copy : (2:ℤ)^v*c = 2^cost*(2^(v-cost)*c) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hc]
  change _ ∣ _ ∧ _ = _
  constructor
  · exact ⟨_,copy⟩
  · change ((((2:ℤ)^v*c)/2^cost : ℤ) : ZMod 2) = _
    rw [copy, Int.mul_ediv_cancel_left _ (by positivity)]
    push_cast
    by_cases h : y/t=x/t+v
    · have hz : v-cost=0 := by dsimp [cost]; omega
      simp [liveBit,h,hz,odd]
    · have hz : v-cost≠0 := by dsimp [cost] at *; omega
      simp only [liveBit, if_neg h, show (2:ZMod 2)=0 by decide, zero_pow hz, zero_mul]


def faceBit (x y t v : ℕ) : ZMod 2 := if y = x+t*v then 1 else 0

theorem entry_agreement {x y t v : ℕ} (ht : 0 < t) (hs : y ≤ x+t*v) :
    (x%t < y%t → liveBit x y t v = 0 ∧ faceBit x y t v = 0) ∧
    (x%t = y%t → liveBit x y t v = faceBit x y t v) := by
  have onFace (h : y=x+t*v) : y/t = x/t+v := by
    rw [h, Nat.mul_comm t v, Nat.add_mul_div_right _ _ ht]
  constructor
  · intro backwards
    have dead : ¬ y/t = x/t+v := fun h => (not_le_of_gt backwards) (odd_entry_grade hs h).1
    have away : ¬ y=x+t*v := fun h => dead (onFace h)
    simp [liveBit, faceBit, dead, away]
  · intro same
    have iff : y/t = x/t+v ↔ y=x+t*v :=
      ⟨fun h => (odd_entry_grade hs h).2.mp same.symm, onFace⟩
    simp only [liveBit, faceBit, iff]

/-- One step of the scalar recurrence; zero coefficients use none. -/
def companion {k : ℕ} (bottom : Fin (k+1) → ZMod 2) :
    Matrix (Fin (k+1)) (Fin (k+1)) (ZMod 2) :=
  fun i j => Fin.lastCases (bottom j) (fun q => if q.succ=j then 1 else 0) i

def grade {k : ℕ} (s t n : ℕ) (i : Fin (k+1)) := (s*(n+i.val))%t

def actual {k : ℕ} (s t n : ℕ) (v : Fin (k+1) → Option ℕ) :=
  companion (fun j => (v j).elim 0 (liveBit (s*(n+j.val)) (s*(n+(k+1))) t))

def critical {k : ℕ} (s t : ℕ) (v : Fin (k+1) → Option ℕ) :=
  companion (fun j => (v j).elim 0 (fun b => if s*(k+1-j.val)=t*b then 1 else 0))

theorem companion_agreement {k s t : ℕ} (ht : 0<t) (v : Fin (k+1) → Option ℕ)
    (hs : ∀ j b, v j=some b → s*(k+1-j.val) ≤ t*b) (n : ℕ) :
    Agree (grade (k:=k) s t n) (grade s t (n+1)) (actual s t n v) (critical s t v) := by
  have bottom (j : Fin (k+1)) :
      (grade s t n j < grade s t (n+1) (Fin.last k) →
       actual s t n v (Fin.last k) j = 0 ∧ critical s t v (Fin.last k) j = 0) ∧
      (grade s t n j = grade s t (n+1) (Fin.last k) →
       actual s t n v (Fin.last k) j = critical s t v (Fin.last k) j) := by
    cases h : v j with
    | none => simp [actual, critical, companion, h]
    | some b =>
      have add : s*(n+(k+1)) = s*(n+j.val)+s*(k+1-j.val) := by
        rw [← Nat.mul_add]; congr 1; omega
      have hbound : s*(n+(k+1)) ≤ s*(n+j.val)+t*b := by
        rw [add]; exact Nat.add_le_add_left (hs _ _ h) _
      have calcBit := entry_agreement ht hbound
      simpa [actual, critical, companion, grade, h, faceBit, add,
        show n+1+k=n+(k+1) by omega] using calcBit
  have shift (i : Fin k) (j : Fin (k+1)) (bad : grade s t n j < grade s t (n+1) i.castSucc) :
      i.succ ≠ j := by
    rintro rfl
    simp [grade, show n+1+i.val=n+(i.val+1) by omega] at bad
  constructor
  · intro i
    induction i using Fin.lastCases with
    | last => exact fun j h => ((bottom j).1 h).1
    | cast i => exact fun j h => by simp [actual, companion, shift i j h]
  · intro i
    induction i using Fin.lastCases with
    | last => exact fun j h => ((bottom j).1 h).2
    | cast i => exact fun j h => by simp [critical, companion, shift i j h]
  · intro i
    induction i using Fin.lastCases with
    | last => exact fun j h => (bottom j).2 h.symm
    | cast i => exact fun j _ => by simp [actual, critical, companion]

/-- Every starting phase has the same residual characteristic, computed by
powering the critical companion. This is the ambient, unminimized transfer. -/
theorem slope_charpoly {k s t : ℕ} (ht : 0<t) (v : Fin (k+1) → Option ℕ)
    (hs : ∀ j b, v j=some b → s*(k+1-j.val) ≤ t*b) (r : ℕ) :
    (transfer (fun n => actual s t (r+n) v) t).charpoly = ((critical s t v)^t).charpoly := by
  apply period_charpoly (fun n => grade (k:=k) s t (r+n))
  · funext i
    unfold grade
    rw [show r+t+i.val = (r+0+i.val)+t by omega, Nat.mul_add, Nat.add_mul_mod_self_right]
  · intro n
    simpa [Nat.add_assoc] using companion_agreement ht v hs (r+n)

end SkolemLattice
