import StrideCollision
import ResidueTree
import Mathlib.Tactic

namespace SkolemStride

/-- One valuation layer pays at most its weight for normalization and
at most twice the binary quotient size for its first stable stride. -/
structure LayerCharge where
  weight : ℕ
  positive : 0<weight
  normalize : ℕ
  first : ℕ
  normalize_le : normalize≤weight
  first_le : first≤2^(weight+1)

def LayerCharge.cost (c : LayerCharge) : ℕ := c.normalize*c.first

theorem LayerCharge.cost_le (c : LayerCharge) : c.cost≤8^c.weight := by
  have a : c.normalize≤2^c.weight :=
    c.normalize_le.trans (Nat.le_of_lt Nat.lt_two_pow_self)
  have b : c.first≤(4:ℕ)^c.weight := by
    apply c.first_le.trans
    rw [show (4:ℕ)=2^2 by decide,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by have := c.positive; omega)
  calc
    c.cost ≤ 2^c.weight*4^c.weight := Nat.mul_le_mul a b
    _ = 8^c.weight := by rw [←mul_pow]; norm_num

/-- Discarded layers cannot return, so a sum of weights bounded by d
pays at most 8^d for all first charges combined. -/
theorem layer_charges_product (charges : List LayerCharge) (d : ℕ)
    (mass : (charges.map LayerCharge.weight).sum≤d) :
    (charges.map LayerCharge.cost).prod≤8^d := by
  have product_bound : ∀ cs : List LayerCharge,
      (cs.map LayerCharge.cost).prod≤8^(cs.map LayerCharge.weight).sum := by
    intro cs
    induction cs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons,List.prod_cons,List.sum_cons,pow_add]
      exact Nat.mul_le_mul x.cost_le ih
  exact (product_bound charges).trans (Nat.pow_le_pow_right (by decide) mass)

/-- All earlier repeated dyadic strides divide the accumulated stride.
A later recursive collision bounds their product by the degree of the
field containing the root ratio. This uses the actual cyclotomic lemma,
not an assumed numerical bound on the earlier dyadic part. -/
theorem repeated_prefix_degree {F : Type*} [Field F] [Algebra ℚ F]
    [FiniteDimensional ℚ F] (x : F) {S e j : ℕ}
    (hS : S≠0) (prefix_dvd : 2^j ∣ S) (before : x^S≠1)
    (after : x^(S*2^e)=1) :
    2^j≤Module.finrank ℚ F := by
  have hj : j≤S.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hS).mp prefix_dvd
  exact (Nat.pow_le_pow_right (by decide) hj).trans
    (collision_stride x hS before after)

/-- The last recursive repeated stride and one terminal repeated stride
are each bounded by 4d. Earlier repetitions have already been charged
to the field degree. -/
theorem repeated_charges_product {F : Type*} [Field F] [Algebra ℚ F]
    [FiniteDimensional ℚ F] (x : F) {d S e j terminal : ℕ}
    (hS : S≠0) (prefix_dvd : 2^j ∣ S) (before : x^S≠1)
    (after : x^(S*2^e)=1) (degree : Module.finrank ℚ F≤d^2)
    (last_le : 2^e≤4*d) (terminal_le : terminal≤4*d) :
    2^j*2^e*terminal≤16*d^4 := by
  have prior := (repeated_prefix_degree x hS prefix_dvd before after).trans degree
  calc
    2^j*2^e*terminal ≤ d^2*(4*d)*(4*d) :=
      Nat.mul_le_mul (Nat.mul_le_mul prior last_le) terminal_le
    _ = 16*d^4 := by ring

theorem no_recursive_repeat {d terminal : ℕ} (pos : 0<d)
    (terminal_le : terminal≤4*d) : terminal≤16*d^4 := by
  have hd : d≤d^4 := by
    calc
      d = d^1 := by simp
      _ ≤ d^4 := Nat.pow_le_pow_right pos (by decide)
  exact terminal_le.trans ((Nat.mul_le_mul_left 4 hd).trans
    (Nat.mul_le_mul_right _ (by decide : 4≤16)))

/-- The arithmetic end of the paper's amortized path calculation.
The two charge lists must be extracted from the actual spectral path;
this theorem does not assert that extraction. -/
theorem amortized_path_product (charges : List LayerCharge) (d repeated stride : ℕ)
    (mass : (charges.map LayerCharge.weight).sum≤d)
    (repeatCap : repeated≤16*d^4)
    (account : stride≤(charges.map LayerCharge.cost).prod*repeated) :
    stride≤16*d^4*8^d := by
  calc
    stride ≤ (charges.map LayerCharge.cost).prod*repeated := account
    _ ≤ 8^d*(16*d^4) := Nat.mul_le_mul (layer_charges_product charges d mass) repeatCap
    _ = _ := Nat.mul_comm ..

open SkolemIsolation

/-- Once the path-accounting invariant is derived from a recurrence,
the existing tree theorem supplies these exact single-exponential
leaf, vertex and candidate bounds. -/
theorem amortized_tree_budget (tree : ResidueTree) (d K : ℕ)
    (within : tree.Within 1 (16*d^4*8^d))
    (fits : tree.Fits (2*d)) (limit : tree.LeafLimit K) :
    tree.leaves≤16*d^4*8^d ∧
      tree.vertices≤(2*d+1)*(16*d^4*8^d) ∧
      tree.candidates.length≤K*(16*d^4*8^d) := by
  have leaves : tree.leaves≤16*d^4*8^d := by
    simpa using tree.leaf_budget 1 (16*d^4*8^d) within
  have vertices : tree.vertices≤(2*d+1)*(16*d^4*8^d) := by
    simpa using tree.vertex_budget 1 (16*d^4*8^d) (2*d) within fits
  exact ⟨leaves,vertices,(tree.candidate_budget K limit).trans (Nat.mul_le_mul_left K leaves)⟩

end SkolemStride
