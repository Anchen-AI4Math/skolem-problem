import NormalizationBridge
import DyadicRootCover
import PhaseAssembly
import Mathlib.Tactic

namespace SkolemLattice

open SkolemIsolation SkolemPrecision

/-- Every nonzero integer has a finite dyadic valuation and an odd part.
The same log2 certificate used for polynomial content works for integers. -/
theorem integer_dyadic_split (a : ℤ) (nz : a ≠ 0) :
    ∃ e : ℕ, ∃ w : ℤ, a=(2:ℤ)^e*w ∧ (w : ZMod 2)=1 := by
  have finite : FiniteMultiplicity (2:ℤ) a := by
    refine ⟨a.natAbs.log2, fun hd => ?_⟩
    have d := Int.natAbs_dvd_natAbs.mpr hd
    simp only [Int.natAbs_pow, show (2:ℤ).natAbs=2 by decide] at d
    exact (Nat.lt_log2_self (n := a.natAbs)).not_ge
      (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) d)
  obtain ⟨w,eq,primitive⟩ := finite.exists_eq_pow_mul_and_not_dvd
  refine ⟨_,w,eq,?_⟩
  have odd : (w : ZMod 2) ≠ 0 :=
    fun h => primitive ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h)
  generalize hx : (w : ZMod 2) = x at *
  fin_cases x
  · exact (odd rfl).elim
  · rfl

theorem coefficient_dyadic_data {k : ℕ} (a : Fin (k+1) → ℤ) :
    ∃ v : Fin (k+1) → Option ℕ, ∃ w : Fin (k+1) → ℤ,
      (∀ i, a i=dyadicCoeff v w i) ∧
      (∀ i b, v i=some b → (w i : ZMod 2)=1) ∧
      ∀ i, v i=none ↔ a i=0 := by
  classical
  have each (i : Fin (k+1)) : ∃ e : Option ℕ, ∃ z : ℤ,
      a i=e.elim 0 (fun b => (2:ℤ)^b*z) ∧
      (∀ b, e=some b → (z : ZMod 2)=1) ∧
      (e=none ↔ a i=0) := by
    by_cases zero : a i=0
    · exact ⟨none,0,by simp [zero],by simp,by simp [zero]⟩
    · obtain ⟨b,z,eq,odd⟩ := integer_dyadic_split (a i) zero
      exact ⟨some b,z,eq,fun _ _ => odd,by simp [zero]⟩
  choose v w spec using each
  exact ⟨v,w,fun i => (spec i).1,fun i b hb => (spec i).2.1 b hb,
    fun i => (spec i).2.2⟩

/-- A minimum rational slope, reduced to lowest terms. Its denominator is
at most the supplied order, including slope zero (denominator one). -/
theorem minimum_slope_exists {k : ℕ} (v : Fin (k+1) → Option ℕ)
    (live : ∃ i, v i ≠ none) :
    ∃ s t : ℕ, 0<t ∧ t≤k+1 ∧ t.Coprime s ∧
      (∀ i b, v i=some b → s*(k+1-i.val) ≤ t*b) ∧
      (faceIndices s t v).Nonempty := by
  classical
  let F := Finset.univ.filter (fun i : Fin (k+1) => v i ≠ none)
  let score := fun i : Fin (k+1) =>
    ((v i).getD 0 : ℚ)/((k+1-i.val : ℕ):ℚ)
  obtain ⟨j,hj⟩ := live
  have ne : F.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  obtain ⟨i,hi,minimum⟩ := F.exists_min_image score ne
  have livei : v i ≠ none := (Finset.mem_filter.mp hi).2
  obtain ⟨b,hb⟩ : ∃ b, v i=some b := by
    cases h : v i with
    | none => exact (livei h).elim
    | some b => exact ⟨b,by simp [h]⟩
  let d := k+1-i.val
  let g := b.gcd d
  let s := b/g
  let t := d/g
  have dp : 0<d := by dsimp [d]; have := i.isLt; omega
  have gp : 0<g := Nat.gcd_pos_of_pos_right b dp
  have gb : g*s=b := Nat.mul_div_cancel' (Nat.gcd_dvd_left b d)
  have gd : g*t=d := Nat.mul_div_cancel' (Nat.gcd_dvd_right b d)
  have tp : 0<t := Nat.div_gcd_pos_of_pos_right b dp
  have tk : t≤k+1 := (Nat.div_le_self d g).trans (Nat.sub_le ..)
  have cop : t.Coprime s := by
    change Nat.gcd (d/g) (b/g)=1
    rw [Nat.gcd_comm]
    exact Nat.gcd_div_gcd_div_gcd_of_pos_right dp
  have bound (j : Fin (k+1)) (c : ℕ) (hj : v j=some c) :
      s*(k+1-j.val) ≤ t*c := by
    have mem : j ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [hj]⟩
    have h := minimum j mem
    have ratio : (b:ℚ)/(d:ℚ) ≤ (c:ℚ)/((k+1-j.val : ℕ):ℚ) := by
      simpa [score,hb,hj,d] using h
    have jp : 0 < k+1-j.val := by have := j.isLt; omega
    have cross : b*(k+1-j.val) ≤ c*d := by
      exact_mod_cast (div_le_div_iff₀ (by exact_mod_cast dp : (0:ℚ)<d)
        (by exact_mod_cast jp : (0:ℚ)<((k+1-j.val : ℕ):ℚ))).mp ratio
    apply Nat.le_of_mul_le_mul_left (c := g) _ gp
    calc
      g*(s*(k+1-j.val)) = b*(k+1-j.val) := by rw [←Nat.mul_assoc,gb]
      _ ≤ c*d := cross
      _ = g*(t*c) := by rw [←Nat.mul_assoc,gd,Nat.mul_comm c d]
  have hit : s*(k+1-i.val)=t*b := by
    change s*d=t*b
    calc
      s*d = s*(g*t) := by rw [gd]
      _ = t*(g*s) := by ring
      _ = t*b := by rw [gb]
  refine ⟨s,t,tp,tk,cop,bound,⟨i,?_⟩⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  change feedback s t v i ≠ 0
  unfold feedback
  rw [hb]
  simp [hit]

/-- Normalization data extracted from an arbitrary nonzero feedback vector.
This is an existence specification; selecting it effectively and accounting
for bit time are subsequent refinement obligations. -/
structure SlopeData {k : ℕ} (a : Fin (k+1) → ℤ) where
  s : ℕ
  t : ℕ
  valuations : Fin (k+1) → Option ℕ
  oddPart : Fin (k+1) → ℤ
  positive : 0<t
  denominator : t≤k+1
  coprime : t.Coprime s
  coeff : ∀ i, a i=dyadicCoeff valuations oddPart i
  odd : ∀ i b, valuations i=some b → (oddPart i : ZMod 2)=1
  slope : ∀ i b, valuations i=some b → s*(k+1-i.val) ≤ t*b
  face : (faceIndices s t valuations).Nonempty

theorem slopeData_exists {k : ℕ} (a : Fin (k+1) → ℤ)
    (live : ∃ i, a i ≠ 0) : Nonempty (SlopeData a) := by
  obtain ⟨v,w,coeff,odd,none⟩ := coefficient_dyadic_data a
  obtain ⟨i,hi⟩ := live
  obtain ⟨s,t,tp,tk,cop,bound,face⟩ :=
    minimum_slope_exists v ⟨i,fun h => hi ((none i).mp h)⟩
  exact ⟨⟨s,t,v,w,tp,tk,cop,coeff,odd,bound,face⟩⟩

def SlopeData.matrix {k : ℕ} {a : Fin (k+1) → ℤ} (D : SlopeData a) (r : ℕ) :=
  normPhaseMatrix D.s D.t D.valuations D.oddPart r

def SlopeData.state {k : ℕ} {a : Fin (k+1) → ℤ} (D : SlopeData a)
    (u : ℕ → ℤ) (r : ℕ) := normState D.s D.t D.valuations D.oddPart u r

theorem SlopeData.phase_zeros {k : ℕ} {a : Fin (k+1) → ℤ} (D : SlopeData a)
    (u : ℕ → ℤ) (law : ∀ n, u (n+(k+1))=∑ i, a i*u (n+i.val))
    (r j : ℕ) :
    observed (firstRow k) (D.matrix r) (D.state u r) j=0 ↔ u (r+D.t*j)=0 := by
  apply normPhase_zeros D.positive D.valuations D.oddPart u D.slope
  intro n
  simpa only [←D.coeff] using law n

theorem SlopeData.survives {k : ℕ} {a : Fin (k+1) → ℤ} (D : SlopeData a) (r : ℕ) :
    (reduceMatrix 2 (D.matrix r))^(k+1) ≠ 0 :=
  normPhase_survives D.positive D.coprime D.valuations D.oddPart D.slope D.odd D.face r

/-- Compose bounded covers on the normalized integer matrix phases. The
normalization stride factor is at most the original recurrence order.
The child cover solver is an explicit premise; no circular recursion. -/
theorem normalization_phase_assembly {k : ℕ} {a : Fin (k+1) → ℤ} (D : SlopeData a)
    (u : ℕ → ℤ) (law : ∀ n, u (n+(k+1))=∑ i, a i*u (n+i.val))
    (N B : ℕ)
    (next : ∀ r < D.t, r ≤ N →
      let y := observed (firstRow k) (D.matrix r) (D.state u r)
      let W := phaseWindow N D.t r
      (∃ j ≤ W, y j=0) ∨
        ∃ ns : List ℕ, ns.length≤B ∧ ∀ j≤W, y j=0 → j∈ns) :
    (∃ n≤N, u n=0) ∨ ∃ ns : List ℕ, ns.length≤(k+1)*B ∧
      (∀ n∈ns, n≤N) ∧ ∀ n≤N, u n=0 → n∈ns := by
  have outcomes : ∀ r < D.t, r ≤ N → PhaseOutcome u N D.t B r := by
    intro r hr hrN
    rcases next r hr hrN with ⟨j,hj,hz⟩ | ⟨ns,cap,cover⟩
    · exact Or.inl ⟨j,hj,(D.phase_zeros u law r j).mp hz⟩
    · exact Or.inr ⟨ns,cap,fun j hj hz => cover j hj ((D.phase_zeros u law r j).mpr hz)⟩
  rcases assemble_phase_outcomes u N D.t B D.positive outcomes with witness | ⟨ns,cap,small,cover⟩
  · exact Or.inl witness
  · exact Or.inr ⟨ns,cap.trans (Nat.mul_le_mul_right B D.denominator),small,cover⟩

/-- All-zero feedback either produces the explicit zero at the recurrence
order, or leaves only a window shorter than the supplied order. -/
theorem zero_feedback_outcome {k : ℕ} (a : Fin (k+1) → ℤ) (u : ℕ → ℤ)
    (law : ∀ n, u (n+(k+1))=∑ i, a i*u (n+i.val))
    (zero : ∀ i, a i=0) (N : ℕ) :
    (∃ n≤N, u n=0) ∨ ∃ ns : List ℕ, ns.length≤k+1 ∧
      (∀ n∈ns, n≤N) ∧ ∀ n≤N, u n=0 → n∈ns := by
  by_cases h : k+1≤N
  · exact Or.inl ⟨k+1,h,by simpa [zero] using law 0⟩
  · refine Or.inr ⟨List.range (N+1),?_,?_,?_⟩
    · simp only [List.length_range]; omega
    · intro n hn
      have := List.mem_range.mp hn
      omega
    · intro n hn _
      exact List.mem_range.mpr (by omega)

end SkolemLattice
