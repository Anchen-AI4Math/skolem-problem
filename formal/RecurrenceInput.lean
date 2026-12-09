import BoundedDecision

namespace SkolemIsolation

open SkolemPrecision

/-- Chronological coefficients: u(n+k+1) is the dot product of a with
the window starting at n. This permits zero coefficients and redundant
orders, without a nonsingularity assumption on the transition. -/
def transition {k : ℕ} (a : Fin (k+1) → ℤ) : Matrix (Fin (k+1)) (Fin (k+1)) ℤ :=
  fun i => Fin.lastCases a (fun t j => if t.succ = j then 1 else 0) i

def initialColumn {k : ℕ} (v : Fin (k+1) → ℤ) : Matrix (Fin (k+1)) (Fin 1) ℤ :=
  fun i _ => v i

def firstRow (k : ℕ) : Matrix (Fin 1) (Fin (k+1)) ℤ :=
  fun _ j => if j = 0 then 1 else 0

theorem transition_window {k : ℕ} (a : Fin (k+1) → ℤ) (u : ℕ → ℤ)
    (rec : ∀ n, u (n+(k+1)) = ∑ i, a i*u (n+i.val)) (n : ℕ) :
    transition a * initialColumn (fun i => u (n+i.val)) =
      initialColumn (fun i => u ((n+1)+i.val)) := by
  ext i j
  induction i using Fin.lastCases with
  | last =>
    simpa [transition,initialColumn,Matrix.mul_apply,Nat.add_assoc,Nat.add_comm,
      Nat.add_left_comm] using (rec n).symm
  | cast i =>
    simp [transition, initialColumn, Matrix.mul_apply, ite_mul, Finset.sum_ite_eq,
      Nat.add_comm,Nat.add_left_comm]

theorem input_observation {k : ℕ} (a v : Fin (k+1) → ℤ) (u : ℕ → ℤ)
    (initial : ∀ i : Fin (k+1), u i.val = v i)
    (rec : ∀ n, u (n+(k+1)) = ∑ i, a i*u (n+i.val)) (n : ℕ) :
    observed (firstRow k) (transition a) (initialColumn v) n = u n := by
  have state (j : ℕ) : transition a ^ j * initialColumn v =
      initialColumn (fun i => u (j+i.val)) := by
    induction j with
    | zero => ext; simp [initialColumn,initial]
    | succ j ih => rw [pow_succ', Matrix.mul_assoc, ih, transition_window a u rec]
  unfold observed
  rw [Matrix.mul_assoc, state]
  simp [firstRow,initialColumn,Matrix.mul_apply,ite_mul]

theorem transition_height {k : ℕ} (a : Fin (k+1) → ℤ) (h : ℕ)
    (bound : ∀ i, (a i).natAbs ≤ 2^h) (i j) :
    ((transition a) i j).natAbs ≤ 2^h := by
  induction i using Fin.lastCases with
  | last => simpa [transition] using bound j
  | cast i => simp only [transition, Fin.lastCases_castSucc]; split <;> simp [Nat.one_le_two_pow]

/-- For any complete candidate generator, this specializes the error bound
to the original integer recurrence and its encoded coefficients. -/
theorem recurrence_decision {k : ℕ} (a v : Fin (k+1) → ℤ) (u : ℕ → ℤ)
    (initial : ∀ i : Fin (k+1), u i.val = v i)
    (rec : ∀ n, u (n+(k+1)) = ∑ i, a i*u (n+i.val))
    (N h : ℕ) (ha : ∀ i, (a i).natAbs ≤ 2^h) (hv : ∀ i, (v i).natAbs ≤ 2^h)
    (ns : List ℕ) (bounded : ∀ n ∈ ns, n ≤ N)
    (covers : (∃ n ≤ N, u n = 0) ↔ ∃ n ∈ ns, u n = 0) :
    let d := (k+1).log2+1
    let w := sampleWidth (ns.length*((N+1)*(d+h)+h))
    let Ω := draws w (2*w)
    let accept := acceptTuple (firstRow k) (transition a) (initialColumn v) ns
    ((∃ n ≤ N, u n = 0) → ∀ p ∈ Ω, accept p = true) ∧
    ((¬∃ n ≤ N, u n = 0) → 2*(Ω.filter (accept ·)).card ≤ Ω.card) := by
  have rowBound : ∀ i j, ((firstRow k) i j).natAbs ≤ 2^h := by
    intro i j; unfold firstRow; split <;> simp [Nat.one_le_two_pow]
  have toSeq := input_observation a v u initial rec
  have result := candidate_decision (firstRow k) (transition a) (initialColumn v) ((k+1).log2+1) h N
    (le_of_lt Nat.lt_log2_self) rowBound (transition_height a h ha) (fun i _ => hv i) ns bounded
    (by simpa only [toSeq] using covers)
  simpa only [toSeq] using result

/-- Fully specified finite modular traversal followed by the random test.
The traversal can retain the entire window; no sparse complexity bound is
claimed for this baseline. In particular, there is no cover hypothesis. -/
theorem sampled_recurrence_decision {k m : ℕ} [NeZero m] [Nontrivial (ZMod m)]
    (a v : Fin (k+1) → ℤ) (u : ℕ → ℤ)
    (initial : ∀ i : Fin (k+1), u i.val = v i)
    (rec : ∀ n, u (n+(k+1)) = ∑ i, a i*u (n+i.val))
    (N h : ℕ) (ha : ∀ i, (a i).natAbs ≤ 2^h) (hv : ∀ i, (v i).natAbs ≤ 2^h) :
    let ns := sampleCandidates (m := m) (firstRow k) (transition a) (initialColumn v) N
    let d := (k+1).log2+1
    let w := sampleWidth (ns.length*((N+1)*(d+h)+h))
    let Ω := draws w (2*w)
    let accept := acceptTuple (firstRow k) (transition a) (initialColumn v) ns
    ((∃ n ≤ N, u n = 0) → ∀ p ∈ Ω, accept p = true) ∧
    ((¬∃ n ≤ N, u n = 0) → 2*(Ω.filter (accept ·)).card ≤ Ω.card) := by
  apply recurrence_decision a v u initial rec N h ha hv
  · intro n hn; exact of_decide_eq_true (List.mem_filter.mp hn).2
  · simpa only [input_observation a v u initial rec] using
      sampleCandidates_spec (m := m) (firstRow k) (transition a) (initialColumn v) N

end SkolemIsolation
