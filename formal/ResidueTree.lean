import Std

namespace SkolemIsolation

/-- One child slot for each residue. An omitted residue costs no vertex. -/
inductive ResidueTree where
  | empty
  | leaf (indices : List Nat)
  | split (b : Nat) (child : Fin b → ResidueTree)

namespace ResidueTree

def leaves : ResidueTree → Nat
  | .empty => 0
  | .leaf _ => 1
  | .split b t => ((List.finRange b).map fun i => leaves (t i)).sum

def vertices : ResidueTree → Nat
  | .empty => 0
  | .leaf _ => 1
  | .split b t => 1 + ((List.finRange b).map fun i => vertices (t i)).sum

/-- Bounds the product of strides on every occupied path, including paths
ending at an internal vertex with no occupied children. -/
def Within (s H : Nat) : ResidueTree → Prop
  | .empty => True
  | .leaf _ => s ≤ H
  | .split b t => s ≤ H ∧ ∀ i, Within (s*b) H (t i)

def Fits (depth : Nat) : ResidueTree → Prop
  | .empty | .leaf _ => True
  | .split _ t => 0 < depth ∧ ∀ i, Fits (depth-1) (t i)

private theorem weightedSum {α : Type} (xs : List α) (f : α → Nat) (w cap : Nat)
    (h : ∀ i, w * f i ≤ cap) :
    w * (xs.map f).sum ≤ xs.length * cap := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simpa [Nat.mul_add, Nat.succ_mul, Nat.add_comm, Nat.add_left_comm] using
      Nat.add_le_add (h x) ih

/-- Cancel the nominal branching factor even when only some slots are used. -/
private theorem split_sum (b s cap : Nat) (f : Fin b → Nat)
    (h : ∀ i, (s*b) * f i ≤ cap) :
    s * ((List.finRange b).map f).sum ≤ cap := by
  cases b with
  | zero => simp [List.finRange]
  | succ b =>
    have bound := weightedSum (List.finRange (b+1)) f (s*(b+1)) cap h
    rw [List.length_finRange] at bound
    rw [Nat.mul_comm s (b+1), Nat.mul_assoc] at bound
    exact Nat.le_of_mul_le_mul_left bound (by omega)

theorem leaf_budget (t : ResidueTree) (s H : Nat) (h : t.Within s H) :
    s * t.leaves ≤ H := by
  induction t generalizing s with
  | empty => simp [leaves]
  | leaf => simpa [leaves, Within] using h
  | split b t ih => exact split_sum b s H _ (fun i => ih i _ (h.2 i))

theorem vertex_budget (t : ResidueTree) (s H depth : Nat)
    (h : t.Within s H) (fits : t.Fits depth) :
    s * t.vertices ≤ (depth+1)*H := by
  induction t generalizing s depth with
  | empty => simp [vertices]
  | leaf =>
    have : s ≤ H := h
    simp [vertices, Nat.succ_mul]; omega
  | split b t ih =>
    obtain ⟨pos, sub⟩ := fits
    cases depth with
    | zero => omega
    | succ d =>
      have bound := split_sum b s ((d+1)*H) (fun i => (t i).vertices)
        (fun i => ih i _ d (h.2 i) (sub i))
      change s * (1 + _) ≤ ((d+1)+1)*H
      rw [Nat.mul_add, Nat.mul_one, Nat.succ_mul, Nat.add_comm ((d+1)*H)]
      exact Nat.add_le_add h.1 bound

/-- Pull leaf indices back through the sampled subsequences. -/
def candidates : ResidueTree → List Nat
  | .empty => []
  | .leaf xs => xs
  | .split b t => (List.finRange b).flatMap fun i =>
      (candidates (t i)).map (fun j => i.val + b*j)

/-- The obligations for individual pruning and isolation steps. A split
reindexes the predicate; it does not assume completeness of its output. -/
def LeafChecks (needed : Nat → Prop) : ResidueTree → Prop
  | .empty => ∀ n, ¬needed n
  | .leaf xs => ∀ n, needed n → n ∈ xs
  | .split b t => 0 < b ∧ ∀ i, LeafChecks (fun j => needed (i.val + b*j)) (t i)

theorem collect_complete (t : ResidueTree) (needed : Nat → Prop)
    (checked : t.LeafChecks needed) (n : Nat) (hn : needed n) : n ∈ t.candidates := by
  induction t generalizing needed n with
  | empty => exact False.elim (checked n hn)
  | leaf xs => exact checked n hn
  | split b t ih =>
    let i : Fin b := ⟨n % b, Nat.mod_lt n checked.1⟩
    have decomp : i.val + b*(n/b) = n := Nat.mod_add_div n b
    apply List.mem_flatMap.mpr
    refine ⟨i, by simp, List.mem_map.mpr ⟨n/b, ?_, decomp⟩⟩
    exact ih i _ (checked.2 i) _ (decomp.symm ▸ hn)

def LeafLimit (k : Nat) : ResidueTree → Prop
  | .empty => True
  | .leaf xs => xs.length ≤ k
  | .split _ t => ∀ i, LeafLimit k (t i)

private theorem length_flatMap_bound {α β : Type} (xs : List α) (f : α → List β)
    (cost : α → Nat) (k : Nat) (h : ∀ x, (f x).length ≤ k * cost x) :
    (xs.flatMap f).length ≤ k * (xs.map cost).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simpa [Nat.mul_add] using Nat.add_le_add (h x) ih

theorem candidate_budget (t : ResidueTree) (k : Nat) (hk : t.LeafLimit k) :
    t.candidates.length ≤ k*t.leaves := by
  induction t with
  | empty => simp [candidates, leaves]
  | leaf xs => simpa [candidates, leaves, LeafLimit] using hk
  | split b t ih =>
    apply length_flatMap_bound
    intro i
    simpa using ih i (hk i)

/-- Assemble the global bounded-query correctness and output-size guarantees
from the local certificates, without counting distinctness of list entries. -/
theorem bounded_candidates (t : ResidueTree) (u : Nat → Int) (N H k : Nat)
    (checks : t.LeafChecks (fun n => n ≤ N ∧ u n = 0))
    (stride : t.Within 1 H) (limit : t.LeafLimit k) :
    let out := t.candidates.filter (· ≤ N)
    (∀ n, n ∈ out → n ≤ N) ∧
    (∀ n ≤ N, u n = 0 → n ∈ out) ∧ out.length ≤ k*H := by
  dsimp only
  refine ⟨fun n h => by simpa using (List.mem_filter.mp h).2, ?_, ?_⟩
  · intro n hn hz
    exact List.mem_filter.mpr ⟨collect_complete t _ checks n ⟨hn,hz⟩, by simpa⟩
  · have leaves_le : t.leaves ≤ H := by simpa using leaf_budget t 1 H stride
    exact Nat.le_trans (List.length_filter_le ..)
      (Nat.le_trans (candidate_budget t k limit) (Nat.mul_le_mul_left k leaves_le))

end ResidueTree
end SkolemIsolation
