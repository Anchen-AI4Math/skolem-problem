import EffectiveDegree
import RecurrenceInput
import Mathlib.Tactic

namespace SkolemIsolation

open SkolemPrecision

/-- Lift local lists through the actual residue partition. -/
def assemblePhases (step : ℕ) (localLists : ℕ → List ℕ) : ℕ → List ℕ
  | 0 => []
  | count+1 => assemblePhases step localLists count ++
      (localLists count).map (fun j => count+step*j)

theorem mem_assemblePhases (step : ℕ) (localLists : ℕ → List ℕ)
    (count n : ℕ) : n ∈ assemblePhases step localLists count ↔
      ∃ z < count, ∃ j ∈ localLists z, z+step*j = n := by
  induction count with
  | zero => simp [assemblePhases]
  | succ count ih =>
    simp only [assemblePhases, List.mem_append, ih, List.mem_map]
    constructor
    · rintro (⟨z, hz, j, hj, eq⟩ | ⟨j, hj, eq⟩)
      · exact ⟨z, by omega, j, hj, eq⟩
      · exact ⟨count, by omega, j, hj, eq⟩
    · rintro ⟨z, hz, j, hj, eq⟩
      by_cases small : z < count
      · exact Or.inl ⟨z, small, j, hj, eq⟩
      · have same : z = count := by omega
        subst z
        exact Or.inr ⟨j, hj, eq⟩

theorem assemblePhases_length (step : ℕ) (localLists : ℕ → List ℕ)
    (count B : ℕ) (cap : ∀ z < count, (localLists z).length ≤ B) :
    (assemblePhases step localLists count).length ≤ count*B := by
  induction count with
  | zero => simp [assemblePhases]
  | succ count ih =>
    simp only [assemblePhases, List.length_append, List.length_map, Nat.succ_mul]
    exact Nat.add_le_add (ih (fun z hz => cap z (by omega))) (cap count (by omega))

/-- Inclusive local bound; phases with z>N are excluded separately. -/
def phaseWindow (N step z : ℕ) := (N-z)/step

theorem phase_index_bound (N step z j : ℕ) (pos : 0 < step) (hz : z ≤ N)
    (hj : j ≤ phaseWindow N step z) : z+step*j ≤ N := by
  have h := (Nat.le_div_iff_mul_le pos).mp hj
  rw [Nat.mul_comm] at h
  dsimp [phaseWindow] at h
  omega

theorem index_in_phase (N step n : ℕ) (pos : 0 < step) (hn : n ≤ N) :
    n%step < step ∧ n%step ≤ N ∧ n/step ≤ phaseWindow N step (n%step) ∧
      n%step+step*(n/step)=n := by
  have eq := Nat.mod_add_div n step
  have hz : n%step ≤ N := by omega
  have hj : n/step ≤ phaseWindow N step (n%step) := by
    unfold phaseWindow
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [Nat.mul_comm]
    omega
  exact ⟨Nat.mod_lt _ pos, hz, hj, eq⟩

theorem assemble_phase_covers (u : ℕ → ℤ) (N step B : ℕ) (pos : 0 < step)
    (localLists : ℕ → List ℕ) (cap : ∀ z < step, (localLists z).length ≤ B)
    (covers : ∀ z < step, z ≤ N → ∀ j ≤ phaseWindow N step z,
      u (z+step*j) = 0 → j ∈ localLists z) :
    let ns := (assemblePhases step localLists step).filter (· ≤ N)
    ns.length ≤ step*B ∧ (∀ n ∈ ns, n ≤ N) ∧
      (∀ n ≤ N, u n = 0 → n ∈ ns) := by
  refine ⟨(List.length_filter_le ..).trans (assemblePhases_length step localLists step B cap),
    fun n hn => by simpa using (List.mem_filter.mp hn).2, ?_⟩
  intro n hn zero
  obtain ⟨hz, hzN, hj, eq⟩ := index_in_phase N step n pos hn
  have member := covers (n%step) hz hzN (n/step) hj (eq.symm ▸ zero)
  apply List.mem_filter.mpr
  exact ⟨(mem_assemblePhases step localLists step n).mpr
    ⟨n%step, hz, n/step, member, eq⟩, by simpa⟩

/-- Exact witness or bounded candidate list, including the identically zero case. -/
def PhaseOutcome (u : ℕ → ℤ) (N step B z : ℕ) : Prop :=
  (∃ j ≤ phaseWindow N step z, u (z+step*j) = 0) ∨
    ∃ ns : List ℕ, ns.length ≤ B ∧
      ∀ j ≤ phaseWindow N step z, u (z+step*j) = 0 → j ∈ ns

theorem assemble_phase_outcomes (u : ℕ → ℤ) (N step B : ℕ) (pos : 0 < step)
    (localResults : ∀ z < step, z ≤ N → PhaseOutcome u N step B z) :
    (∃ n ≤ N, u n = 0) ∨
      ∃ ns : List ℕ, ns.length ≤ step*B ∧ (∀ n ∈ ns, n ≤ N) ∧
        ∀ n ≤ N, u n = 0 → n ∈ ns := by
  classical
  by_cases allLists : ∀ z < step, z ≤ N → ∃ ns : List ℕ,
      ns.length ≤ B ∧ ∀ j ≤ phaseWindow N step z, u (z+step*j) = 0 → j ∈ ns
  · let localLists := fun z => if h : z < step ∧ z ≤ N then
        (allLists z h.1 h.2).choose else []
    have cap (z : ℕ) (hz : z < step) : (localLists z).length ≤ B := by
      by_cases hzN : z ≤ N
      · simpa only [localLists, dif_pos (And.intro hz hzN)] using
          (allLists z hz hzN).choose_spec.1
      · simp [localLists, hzN]
    have cover (z : ℕ) (hz : z < step) (hzN : z ≤ N) (j : ℕ)
        (hj : j ≤ phaseWindow N step z) (zero : u (z+step*j) = 0) :
        j ∈ localLists z := by
      simpa only [localLists, dif_pos (And.intro hz hzN)] using
        (allLists z hz hzN).choose_spec.2 j hj zero
    exact Or.inr ⟨_, assemble_phase_covers u N step B pos localLists cap cover⟩
  · left
    by_contra no
    apply allLists
    intro z hz hzN
    rcases localResults z hz hzN with ⟨j, hj, zero⟩ | cert
    · exact (no ⟨z+step*j, phase_index_bound N step z j pos hzN hj, zero⟩).elim
    · exact cert

/-- Compose regular phases with a strictly lower-order solver. The latter
and the uniform precision bound are explicit obligations. -/
theorem binary_phase_step {k : ℕ} (C : Matrix (Fin k) (Fin k) ℤ)
    (a : Matrix (Fin 1) (Fin k) ℤ) (b : Matrix (Fin k) (Fin 1) ℤ)
    (N Emax R : ℕ) (survives : (reduceMatrix 2 C)^k ≠ 0)
    (precisionBound : ∀ z < 2*binaryPeriod (reduceMatrix 2 C), z ≤ N →
      let step := 2*binaryPeriod (reduceMatrix 2 C)
      let y := fun j => observed a C b (z+step*j)
      (hankel k y).det.natAbs.log2+
        ((phaseWindow N step z).log2+1)*(2*(k-1))+1 ≤ Emax)
    (descend : ∀ z < 2*binaryPeriod (reduceMatrix 2 C), z ≤ N →
      ∀ r < k, ∀ c : Fin r → ℤ,
      (∀ j, observed a C b (z+2*binaryPeriod (reduceMatrix 2 C)*(j+r)) =
        ∑ i, c i*observed a C b (z+2*binaryPeriod (reduceMatrix 2 C)*(j+i.val))) →
      PhaseOutcome (observed a C b) N (2*binaryPeriod (reduceMatrix 2 C)) R z) :
    let step := 2*binaryPeriod (reduceMatrix 2 C)
    (∃ n ≤ N, observed a C b n = 0) ∨
      ∃ ns : List ℕ, ns.length ≤ step*max R (k*Emax+2*(k-1)) ∧
        (∀ n ∈ ns, n ≤ N) ∧ (∀ n ≤ N, observed a C b n = 0 → n ∈ ns) := by
  intro step
  have positive : 0 < step := by
    have hp := (binaryPeriod_spec (reduceMatrix 2 C)).1
    dsimp [step]
    omega
  apply assemble_phase_outcomes (observed a C b) N step
    (max R (k*Emax+2*(k-1))) positive
  intro z hz hzN
  let W := phaseWindow N step z
  rcases integer_phase_alternatives C a b z W survives with
    ⟨_, r, hr, c, law⟩ | ⟨_, ns, size, _, cover⟩
  · rcases descend z hz hzN r hr c law with witness | ⟨ns, hs, hc⟩
    · exact Or.inl witness
    · exact Or.inr ⟨ns, hs.trans (le_max_left _ _), hc⟩
  · right
    refine ⟨ns, ?_, cover⟩
    let y := fun j => observed a C b (z+step*j)
    let E := (hankel k y).det.natAbs.log2+(W.log2+1)*(2*(k-1))+1
    have hE : E ≤ Emax := precisionBound z hz hzN
    have hsize : ns.length ≤ min (W+1) (k*E)+2*(k-1) := size
    exact hsize.trans ((Nat.add_le_add_right
      ((min_le_right _ _).trans (Nat.mul_le_mul_left k hE)) _).trans (le_max_right _ _))

theorem assembled_candidate_decision {k : ℕ}
    (a : Matrix (Fin 1) (Fin k) ℤ) (T : Matrix (Fin k) (Fin k) ℤ)
    (b : Matrix (Fin k) (Fin 1) ℤ) (N d h : ℕ)
    (dim : k ≤ 2^d) (ha : ∀ i j, (a i j).natAbs ≤ 2^h)
    (ht : ∀ i j, (T i j).natAbs ≤ 2^h) (hb : ∀ i j, (b i j).natAbs ≤ 2^h)
    (ns : List ℕ) (bounded : ∀ n ∈ ns, n ≤ N)
    (cover : ∀ n ≤ N, observed a T b n = 0 → n ∈ ns) :
    let w := sampleWidth (ns.length*((N+1)*(d+h)+h))
    let Ω := draws w (2*w)
    ((∃ n ≤ N, observed a T b n = 0) → ∀ v ∈ Ω, acceptTuple a T b ns v = true) ∧
    ((¬∃ n ≤ N, observed a T b n = 0) →
      2*(Ω.filter (acceptTuple a T b ns ·)).card ≤ Ω.card) := by
  apply candidate_decision a T b d h N dim ha ht hb ns bounded
  constructor
  · rintro ⟨n, hn, hz⟩
    exact ⟨n, cover n hn hz, hz⟩
  · rintro ⟨n, hn, hz⟩
    exact ⟨n, bounded n hn, hz⟩

end SkolemIsolation
