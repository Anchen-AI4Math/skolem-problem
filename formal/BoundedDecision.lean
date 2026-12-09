import ModulusSampling
import ObservationHeight

namespace SkolemIsolation

open SkolemPrecision

/-- Run the actual modular product test once for every supplied modulus. -/
def acceptTuple {k r : ℕ} (a : Matrix (Fin 1) (Fin k) ℤ)
    (T : Matrix (Fin k) (Fin k) ℤ) (b : Matrix (Fin k) (Fin 1) ℤ)
    (ns : List ℕ) (draw : Fin r → ℕ) : Bool :=
  (List.finRange r).all fun i => passes (draw i) a T b ns

def draws (w r : ℕ) : Finset (Fin r → ℕ) :=
  Fintype.piFinset (fun _ => Finset.Icc 1 (2^w))

/-- One-sided correctness for any complete bounded candidate list. The
word size is computed from the input heights and list length, without ever
evaluating an exact term at a potentially enormous candidate index. -/
theorem candidate_decision {k : ℕ} (a : Matrix (Fin 1) (Fin k) ℤ)
    (T : Matrix (Fin k) (Fin k) ℤ) (b : Matrix (Fin k) (Fin 1) ℤ) (d h N : ℕ)
    (dim : k ≤ 2^d) (ha : ∀ i j, (a i j).natAbs ≤ 2^h)
    (ht : ∀ i j, (T i j).natAbs ≤ 2^h) (hb : ∀ i j, (b i j).natAbs ≤ 2^h)
    (ns : List ℕ) (bounded : ∀ n ∈ ns, n ≤ N)
    (covers : (∃ n ≤ N, observed a T b n = 0) ↔ ∃ n ∈ ns, observed a T b n = 0) :
    let w := sampleWidth (ns.length*((N+1)*(d+h)+h))
    let Ω := draws w (2*w)
    ((∃ n ≤ N, observed a T b n = 0) → ∀ v ∈ Ω, acceptTuple a T b ns v = true) ∧
    ((¬∃ n ≤ N, observed a T b n = 0) →
      2*(Ω.filter (acceptTuple a T b ns ·)).card ≤ Ω.card) := by
  let B := ns.length*((N+1)*(d+h)+h)
  let w := sampleWidth B
  let z := (productAt a T b ns).natAbs
  have htup (v : Fin (2*w) → ℕ) :
      acceptTuple a T b ns v = true ↔ ∀ i, v i ∣ z := by
    simp [acceptTuple, List.all_eq_true, passes_iff, z]
  have zero : z = 0 ↔ ∃ n ≤ N, observed a T b n = 0 := by
    simp only [z, Int.natAbs_eq_zero, productAt_eq, List.prod_eq_zero_iff, List.mem_map]
    exact covers.symm
  constructor
  · intro yes v _
    exact (htup v).mpr (fun i => by rw [zero.mpr yes]; exact dvd_zero _)
  · intro no
    have hp : 0 < z := Nat.pos_of_ne_zero (no ∘ zero.mp)
    have height := product_bits a T b d h N dim ha ht hb ns bounded
    have eq : ((draws w (2*w)).filter (acceptTuple a T b ns ·)) =
        missedTuples w (2*w) z := by
      ext v
      simp only [draws, missedTuples, Finset.mem_filter, Fintype.mem_piFinset, htup]
      exact ⟨fun ⟨p,q⟩ i => ⟨p i,q i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
    have size : (draws w (2*w)).card = (2^w)^(2*w) := by simp [draws]
    exact eq ▸ (size ▸ uniform_words_error z B hp height)

end SkolemIsolation
