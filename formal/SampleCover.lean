import HankelPrecision
import ResidueTree

namespace SkolemIsolation

open SkolemPrecision

/-- A pruned ball is certified by its common nonzero sample residue. -/
inductive SampleCover (m : ℕ) where
  | prune (value : ZMod m)
  | single
  | split (b : ℕ) (child : Fin b → SampleCover m)

namespace SampleCover

variable {m k : ℕ}

def tree : SampleCover m → ResidueTree
  | .prune _ => .empty
  | .single => .leaf [0]
  | .split b t => .split b (fun i => (t i).tree)

theorem single_limit (t : SampleCover m) : t.tree.LeafLimit 1 := by
  induction t with
  | prune => trivial
  | single => exact Nat.le_refl 1
  | split _ _ ih => exact ih

/-- The checker queries only k+1 terms at a pruned leaf. Both the origin
and the stride are measured in the original sequence. -/
def check (u : ℕ → ZMod m) (k N a s : ℕ) : SampleCover m → Bool
  | .prune c => decide (c ≠ 0) &&
      (List.finRange (k+1)).all (fun i => decide (u (a+s*i.val) = c))
  | .single => decide (N < a+s)
  | .split b t => decide (0 < b) &&
      (List.finRange b).all (fun i => check u k N (a+s*i.val) (s*b) (t i))

/-- Binary subdivision with an optional constant-sample prune. Fuel is a
depth bound; a failed prune never discards a progression. -/
def generate (u : ℕ → ZMod m) (k N : ℕ) : ℕ → ℕ → ℕ → SampleCover m
  | 0, _, _ => .single
  | d+1, a, s =>
    if N < a+s then .single
    else if check u k N a s (.prune (u a)) then .prune (u a)
    else .split 2 (fun i => generate u k N d (a+s*i.val) (s*2))

theorem generate_checked (u : ℕ → ZMod m) (k N depth a s : ℕ)
    (endOfWindow : N < a+s*2^depth) :
    check u k N a s (generate u k N depth a s) = true := by
  induction depth generalizing a s with
  | zero => simpa [generate, check] using endOfWindow
  | succ d ih =>
    simp only [generate]
    split
    · simpa [check] using ‹N < a+s›
    · split
      · assumption
      · apply Bool.and_eq_true_iff.mpr
        refine ⟨by decide, List.all_eq_true.mpr ?_⟩
        intro i _
        apply ih
        rw [pow_succ, ← Nat.mul_assoc] at endOfWindow
        have comm : s * 2^d * 2 = s * 2 * 2^d := by ac_rfl
        omega

/-- Evaluating the checker on an actual modular matrix orbit only needs
residue-ring arithmetic. -/
theorem sound [Nontrivial (ZMod m)]
    (row : Matrix (Fin 1) (Fin k) (ZMod m)) (T : Matrix (Fin k) (Fin k) (ZMod m))
    (col : Matrix (Fin k) (Fin 1) (ZMod m)) (t : SampleCover m) (N a s : ℕ)
    (ok : t.check (observed row T col) k N a s = true) :
    t.tree.LeafChecks (fun j => a+s*j ≤ N ∧ observed row T col (a+s*j) = 0) := by
  induction t generalizing a s with
  | prune c =>
    simp [check, List.all_eq_true] at ok
    have const := constant_samples row T col a s c (by
      intro j hj
      exact ok.2 ⟨j, by omega⟩)
    intro n hn
    exact ok.1 ((const n).symm.trans hn.2)
  | single =>
    simp [check] at ok
    intro n hn
    have le := hn.1
    cases n with
    | zero => simp
    | succ n => rw [Nat.mul_succ] at le; omega
  | split b t ih =>
    simp [check, List.all_eq_true] at ok
    refine ⟨ok.1, fun i => ?_⟩
    simpa only [Nat.mul_add, Nat.add_assoc, Nat.mul_assoc] using
      ih i (a+s*i.val) (s*b) (ok.2 i)

end SampleCover

theorem observed_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {k : ℕ} (a : Matrix (Fin 1) (Fin k) R) (T : Matrix (Fin k) (Fin k) R)
    (b : Matrix (Fin k) (Fin 1) R) (n : ℕ) :
    f (observed a T b n) = observed (a.map f) (T.map f) (b.map f) n := by
  change ((a*T^n*b).map f) 0 0 = _
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_pow]
  rfl

/-- An accepted finite sample certificate covers all bounded integer zeros
of the matrix observation. List length counts duplicates, if any. -/
theorem certified_integer_cover {m k : ℕ} [Nontrivial (ZMod m)]
    (a : Matrix (Fin 1) (Fin k) ℤ) (T : Matrix (Fin k) (Fin k) ℤ)
    (b : Matrix (Fin k) (Fin 1) ℤ) (N H : ℕ) (cert : SampleCover m)
    (ok : cert.check (fun n => ((observed a T b n : ℤ) : ZMod m)) k N 0 1 = true)
    (stride : cert.tree.Within 1 H) :
    let indices := cert.tree.candidates.filter (· ≤ N)
    (∀ n ≤ N, observed a T b n = 0 → n ∈ indices) ∧ indices.length ≤ H := by
  let f := Int.castRingHom (ZMod m)
  have hmap := observed_map f a T b
  change cert.check (fun n => f (observed a T b n)) k N 0 1 = true at ok
  simp_rw [hmap] at ok
  have checks := cert.sound (a.map f) (T.map f) (b.map f) N 0 1 ok
  simp only [Nat.one_mul, Nat.zero_add] at checks
  constructor
  · intro n hn hz
    apply List.mem_filter.mpr
    exact ⟨ResidueTree.collect_complete _ _ checks n
      ⟨hn, by rw [← hmap, hz, map_zero]⟩, by simpa⟩
  · have h := cert.tree.candidate_budget 1 cert.single_limit
    have v := cert.tree.leaf_budget 1 H stride
    simp only [Nat.one_mul] at h v
    exact le_trans (List.length_filter_le ..) (le_trans h v)

/-- A concrete finite traversal starting at the full window. Arbitrary
moduli can leave many survivors: this specification is for correctness. -/
def sampleCandidates {m k : ℕ} (a : Matrix (Fin 1) (Fin k) ℤ)
    (T : Matrix (Fin k) (Fin k) ℤ) (b : Matrix (Fin k) (Fin 1) ℤ)
    (N : ℕ) [NeZero m] : List ℕ :=
  let f := Int.castRingHom (ZMod m)
  let u := observed (a.map f) (T.map f) (b.map f)
  ((SampleCover.generate u k N (N.log2+1) 0 1).tree.candidates).filter (· ≤ N)

theorem sampleCandidates_spec {m k : ℕ} [NeZero m] [Nontrivial (ZMod m)]
    (a : Matrix (Fin 1) (Fin k) ℤ) (T : Matrix (Fin k) (Fin k) ℤ)
    (b : Matrix (Fin k) (Fin 1) ℤ) (N : ℕ) :
    (∃ n ≤ N, observed a T b n = 0) ↔
      ∃ n ∈ sampleCandidates (m := m) a T b N, observed a T b n = 0 := by
  let f := Int.castRingHom (ZMod m)
  let u := observed (a.map f) (T.map f) (b.map f)
  have window : N < 0+1*2^(N.log2+1) := by simpa using (Nat.lt_log2_self (n := N))
  have ok := SampleCover.generate_checked u k N (N.log2+1) 0 1 window
  have checked := SampleCover.sound (a.map f) (T.map f) (b.map f) _ N 0 1 ok
  simp only [Nat.one_mul, Nat.zero_add] at checked
  constructor
  · rintro ⟨n, hn, hz⟩
    refine ⟨n, List.mem_filter.mpr ⟨?_, by simpa⟩, hz⟩
    apply ResidueTree.collect_complete _ _ checked
    exact ⟨hn, by rw [← observed_map f, hz, map_zero]⟩
  · rintro ⟨n,hn,hz⟩
    exact ⟨n, by simpa using (List.mem_filter.mp hn).2, hz⟩

end SkolemIsolation
