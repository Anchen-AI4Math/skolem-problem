import SlopeSelection
import MinimumOrder
import PhaseAssembly
import Mathlib.Tactic

namespace SkolemIsolation

open SkolemPrecision SkolemLattice

/-- A finite proof tree for candidate isolation. Leaf bounds are explicit.
Its slope and intercept are independent of the inclusive query window.
The tree is a mathematical specification, not an executable algorithm. -/
inductive IsolationPlan : (ℕ → ℤ) → ℕ → ℕ → Prop where
  | witness (u : ℕ → ℤ) (m : ℕ) (zero : u m=0) :
      IsolationPlan u 0 m
  | regular (u : ℕ → ℤ) (k e : ℕ)
      (cover : ∀ N, ∃ ns : List ℕ,
        ns.length ≤ k*(e+(N.log2+1)*(2*(k-1))+1)+2*(k-1) ∧
        (∀ n∈ns, n≤N) ∧ ∀ n≤N, u n=0 → n∈ns) :
      IsolationPlan u (k*(2*(k-1))) (k*(e+1)+2*(k-1))
  | phase (u : ℕ → ℤ) (step A B : ℕ) (pos : 0<step)
      (children : ∀ z : Fin step, IsolationPlan (fun j => u (z.val+step*j)) A B) :
      IsolationPlan u (step*A) (step*B)
  | weaken {u : ℕ → ℤ} {A B A' B' : ℕ}
      (p : IsolationPlan u A B) (ha : A≤A') (hb : B≤B') :
      IsolationPlan u A' B'
  | transport {u v : ℕ → ℤ} {A B : ℕ}
      (p : IsolationPlan u A B) (zeros : ∀ n, u n=0 ↔ v n=0) :
      IsolationPlan v A B

def WindowOutcome (u : ℕ → ℤ) (N B : ℕ) : Prop :=
  (∃ n≤N, u n=0) ∨
    ∃ ns : List ℕ, ns.length≤B ∧ (∀ n∈ns, n≤N) ∧
      ∀ n≤N, u n=0 → n∈ns

private theorem log2_mono_of_le {x y : ℕ} (h : x≤y) : x.log2≤y.log2 := by
  by_cases zero : x=0
  · simp [zero]
  · have ny : y≠0 := by omega
    exact (Nat.le_log2 ny).mpr ((Nat.log2_self_le zero).trans h)

/-- Proof-tree soundness includes small windows before a known zero
witness, and transports both witnesses and covers through exact scaling. -/
theorem IsolationPlan.sound {u : ℕ → ℤ} {A B : ℕ}
    (p : IsolationPlan u A B) :
    ∀ N, WindowOutcome u N (A*(N.log2+1)+B) := by
  induction p with
  | witness u m zero =>
    intro N
    by_cases bound : m≤N
    · exact Or.inl ⟨m,bound,zero⟩
    · refine Or.inr ⟨List.range (N+1),?_,?_,?_⟩
      · simp only [List.length_range,zero_mul,zero_add]
        omega
      · intro n hn
        have := List.mem_range.mp hn
        omega
      · intro n hn _
        exact List.mem_range.mpr (by omega)
  | regular u k e cover =>
    intro N
    obtain ⟨ns,cap,small,complete⟩ := cover N
    have eq : k*(e+(N.log2+1)*(2*(k-1))+1)+2*(k-1) =
        (k*(2*(k-1)))*(N.log2+1)+(k*(e+1)+2*(k-1)) := by ring
    exact Or.inr ⟨ns,cap.trans_eq eq,small,complete⟩
  | phase u step A B pos children ih =>
    intro N
    let cap := A*(N.log2+1)+B
    have outcomes : ∀ z<step, z≤N → PhaseOutcome u N step cap z := by
      intro z hz hzN
      let W := phaseWindow N step z
      have hw : W≤N := (Nat.div_le_self _ _).trans (Nat.sub_le ..)
      have lg := log2_mono_of_le hw
      have hb : A*(W.log2+1)+B≤cap :=
        Nat.add_le_add_right (Nat.mul_le_mul_left A (Nat.add_le_add_right lg 1)) B
      rcases ih ⟨z,hz⟩ W with ⟨n,hn,zero⟩ | ⟨ns,len,small,complete⟩
      · exact Or.inl ⟨n,hn,zero⟩
      · exact Or.inr ⟨ns,len.trans hb,complete⟩
    rcases assemble_phase_outcomes u N step cap pos outcomes with w | ⟨ns,len,small,complete⟩
    · exact Or.inl w
    · refine Or.inr ⟨ns,?_,small,complete⟩
      simpa only [cap,Nat.mul_add,Nat.mul_assoc] using len
  | @weaken u A B A' B' p ha hb ih =>
    intro N
    rcases ih N with w | ⟨ns,len,small,complete⟩
    · exact Or.inl w
    · exact Or.inr ⟨ns,len.trans (Nat.add_le_add (Nat.mul_le_mul_right _ ha) hb),small,complete⟩
  | @transport u v A B p zeros ih =>
    intro N
    rcases ih N with ⟨n,hn,hz⟩ | ⟨ns,len,small,complete⟩
    · exact Or.inl ⟨n,hn,(zeros n).mp hz⟩
    · exact Or.inr ⟨ns,len,small,fun n hn hz => complete n hn ((zeros n).mpr hz)⟩

/-- All children of a fixed residue partition have common finite constants.
The sums are a deliberately coarse budget; sharpening them requires
the amortized stride and height arguments of the paper. -/
theorem phase_plan_exists (u : ℕ → ℤ) (step : ℕ) (pos : 0<step)
    (children : ∀ z : Fin step, ∃ A B, IsolationPlan (fun j => u (z.val+step*j)) A B) :
    ∃ A B, IsolationPlan u A B := by
  classical
  choose A B plans using children
  let X := ∑ z, A z
  let Y := ∑ z, B z
  refine ⟨step*X,step*Y,IsolationPlan.phase u step X Y pos ?_⟩
  intro z
  have ax : A z≤X := Finset.single_le_sum (fun i _ => Nat.zero_le (A i)) (Finset.mem_univ z)
  have by' : B z≤Y := Finset.single_le_sum (fun i _ => Nat.zero_le (B i)) (Finset.mem_univ z)
  exact IsolationPlan.weaken (plans z) ax by'

/-- A surviving integer matrix phase either drops order, handled by the
strictly lower-order hypothesis, or has a certified regular cover. -/
theorem matrix_phase_plan {k : ℕ} (C : Matrix (Fin k) (Fin k) ℤ)
    (a : Matrix (Fin 1) (Fin k) ℤ) (b : Matrix (Fin k) (Fin 1) ℤ)
    (survives : (reduceMatrix 2 C)^k≠0)
    (lower : ∀ r<k, ∀ (u : ℕ → ℤ) (c : Fin r → ℤ),
      (∀ n, u (n+r)=∑ i, c i*u (n+i.val)) → ∃ A B, IsolationPlan u A B) :
    ∃ A B, IsolationPlan (observed a C b) A B := by
  let step := 2*binaryPeriod (reduceMatrix 2 C)
  have positive : 0<step := by
    have h := (binaryPeriod_spec (reduceMatrix 2 C)).1
    dsimp [step]
    omega
  apply phase_plan_exists (observed a C b) step positive
  intro z
  let y := fun j => observed a C b (z.val+step*j)
  let e := (hankel k y).det.natAbs.log2
  by_cases singular : (hankel k y).det=0
  · obtain ⟨r,hr,c,law⟩ := singular_integer_phase_drop a C b z.val step singular
    exact lower r hr y c law
  · refine ⟨k*(2*(k-1)),k*(e+1)+2*(k-1),IsolationPlan.regular y k e ?_⟩
    intro N
    obtain ⟨ns,cap,small,cover⟩ := regular_integer_phase C a b z.val N survives singular
    refine ⟨ns,?_,small,cover⟩
    exact cap.trans (Nat.add_le_add_right (min_le_right _ _) _)

/-- Close the mathematical recursion by strong induction on recurrence
order, including redundant input descriptions, zero-order recurrences,
and all-zero feedback. No external Skolem bound is assumed. -/
theorem recurrence_isolation_plan : ∀ (d : ℕ) (u : ℕ → ℤ) (a : Fin d → ℤ),
    (∀ n, u (n+d)=∑ i, a i*u (n+i.val)) → ∃ A B, IsolationPlan u A B := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro u a law
    cases d with
    | zero =>
      have hz : u 0=0 := by simpa using law 0
      exact ⟨0,0,IsolationPlan.witness u 0 hz⟩
    | succ k =>
      by_cases live : ∃ i, a i≠0
      · obtain ⟨D⟩ := slopeData_exists a live
        apply phase_plan_exists u D.t D.positive
        intro r
        obtain ⟨A,B,p⟩ := matrix_phase_plan (D.matrix r.val) (firstRow k)
          (D.state u r.val) (D.survives r.val) ih
        exact ⟨A,B,IsolationPlan.transport p (D.phase_zeros u law r.val)⟩
      · have zero (i : Fin (k+1)) : a i=0 := by
          by_contra h
          exact live ⟨i,h⟩
        have hz : u (k+1)=0 := by simpa [zero] using law 0
        exact ⟨0,k+1,IsolationPlan.witness u (k+1) hz⟩

/-- A window-independent proof-tree budget controls each finite query.
This is not the claimed uniform single-exponential bit bound: the
tree constants must still be bounded in terms of encoded input size. -/
theorem recurrence_log_cover {d : ℕ} (u : ℕ → ℤ) (a : Fin d → ℤ)
    (law : ∀ n, u (n+d)=∑ i, a i*u (n+i.val)) :
    ∃ A B, IsolationPlan u A B ∧ ∀ N, WindowOutcome u N (A*(N.log2+1)+B) := by
  obtain ⟨A,B,p⟩ := recurrence_isolation_plan d u a law
  exact ⟨A,B,p,p.sound⟩

end SkolemIsolation
