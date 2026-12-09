import SlopeSelection
import Mathlib.Data.Nat.Find
import Mathlib.Tactic

namespace SkolemLattice

/-- Find the greatest dyadic exponent by a bounded scan. The scan has at
most log2 |a| + 1 iterations; it never enumerates all divisors of |a|. -/
def computedExponent (a : ℤ) : ℕ :=
  Nat.findGreatest (fun e => (2:ℤ)^e ∣ a) a.natAbs.log2

def computedValuation (a : ℤ) : Option ℕ :=
  if a=0 then none else some (computedExponent a)

def computedOddPart (a : ℤ) : ℤ := a / (2:ℤ)^computedExponent a

theorem exponent_upper (a : ℤ) : computedExponent a≤a.natAbs.log2 :=
  Nat.findGreatest_le _

theorem exponent_divides (a : ℤ) : (2:ℤ)^computedExponent a ∣ a := by
  unfold computedExponent
  exact Nat.findGreatest_spec (m := 0) (Nat.zero_le _) (show (2:ℤ)^0 ∣ a from by simp)

private theorem divides_exponent_le (a : ℤ) (nz : a≠0) (e : ℕ)
    (hd : (2:ℤ)^e ∣ a) : e≤a.natAbs.log2 := by
  have h := Int.natAbs_dvd_natAbs.mpr hd
  simp only [Int.natAbs_pow,show (2:ℤ).natAbs=2 by decide] at h
  exact (Nat.le_log2 (Int.natAbs_ne_zero.mpr nz)).mpr
    (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) h)

theorem exponent_maximal (a : ℤ) (nz : a≠0) (e : ℕ)
    (hd : (2:ℤ)^e ∣ a) : e≤computedExponent a := by
  unfold computedExponent
  exact Nat.le_findGreatest (divides_exponent_le a nz e hd) hd

theorem computed_factorization (a : ℤ) :
    a=(2:ℤ)^computedExponent a*computedOddPart a := by
  obtain ⟨q,hq⟩ := exponent_divides a
  have div := congrArg (fun n : ℤ => n / (2:ℤ)^computedExponent a) hq
  change computedOddPart a = ((2:ℤ)^computedExponent a*q)/(2:ℤ)^computedExponent a at div
  rw [Int.mul_ediv_cancel_left _ (by positivity)] at div
  rw [div]
  exact hq

theorem computed_odd (a : ℤ) (nz : a≠0) : (computedOddPart a : ZMod 2)=1 := by
  have notDiv : ¬(2:ℤ) ∣ computedOddPart a := by
    rintro ⟨q,hq⟩
    have h : (2:ℤ)^(computedExponent a+1) ∣ a := by
      refine ⟨q,?_⟩
      calc
        a=(2:ℤ)^computedExponent a*computedOddPart a := computed_factorization a
        _=(2:ℤ)^(computedExponent a+1)*q := by rw [hq,pow_succ,mul_assoc]
    have bad := exponent_maximal a nz _ h
    omega
  have odd : (computedOddPart a : ZMod 2) ≠ 0 :=
    fun h => notDiv ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h)
  generalize hx : (computedOddPart a : ZMod 2)=x at *
  fin_cases x
  · exact (odd rfl).elim
  · rfl

theorem computedValuation_none (a : ℤ) : computedValuation a=none ↔ a=0 := by
  unfold computedValuation
  split <;> simp_all

theorem computedValuation_some (a : ℤ) (e : ℕ) (h : computedValuation a=some e) :
    a≠0 ∧ e=computedExponent a := by
  unfold computedValuation at h
  split at h
  · contradiction
  · rename_i nz
    exact ⟨nz,(Option.some.inj h).symm⟩

/-- Deterministic minimum of a finite list of rational scores. Ties select
the leftmost index. All data are executable, without classical choice. -/
def leastScore {α : Type*} (score : α → ℚ) : List α → Option α
  | [] => none
  | x::xs => match leastScore score xs with
    | none => some x
    | some y => if score x≤score y then some x else some y

theorem leastScore_none {α : Type*} (score : α → ℚ) (xs : List α) :
    leastScore score xs=none ↔ xs=[] := by
  cases xs with
  | nil => simp [leastScore]
  | cons x xs =>
    cases eq : leastScore score xs with
    | none => simp [leastScore,eq]
    | some y => by_cases h : score x≤score y <;> simp [leastScore,eq,h]

theorem leastScore_spec {α : Type*} (score : α → ℚ) (xs : List α) (i : α)
    (h : leastScore score xs=some i) :
    i∈xs ∧ ∀ j∈xs, score i≤score j := by
  induction xs generalizing i with
  | nil => simp [leastScore] at h
  | cons x xs ih =>
    cases eq : leastScore score xs with
    | none =>
      have empty := (leastScore_none score xs).mp eq
      subst xs
      have same : x=i := by simpa [leastScore] using h
      subst i
      simp
    | some y =>
      have tail := ih y eq
      by_cases le : score x≤score y
      · have same : x=i := by simpa [leastScore,eq,le] using h
        subst i
        refine ⟨by simp,?_⟩
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact le_rfl
        · exact le.trans (tail.2 j hj)
      · have same : y=i := by simpa [leastScore,eq,le] using h
        subst i
        refine ⟨by simp [tail.1],?_⟩
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact le_of_not_ge le
        · exact tail.2 j hj

def liveCoefficients {k : ℕ} (a : Fin (k+1) → ℤ) : List (Fin (k+1)) :=
  (List.finRange (k+1)).filter (fun i => decide (a i≠0))

def slopeScore {k : ℕ} (a : Fin (k+1) → ℤ) (i : Fin (k+1)) : ℚ :=
  (computedExponent (a i):ℚ)/((k+1-i.val : ℕ):ℚ)

def chosenSlopeIndex {k : ℕ} (a : Fin (k+1) → ℤ) : Option (Fin (k+1)) :=
  leastScore (slopeScore a) (liveCoefficients a)

theorem liveCoefficients_mem {k : ℕ} (a : Fin (k+1) → ℤ) (i : Fin (k+1)) :
    i∈liveCoefficients a ↔ a i≠0 := by simp [liveCoefficients]

theorem chosenSlopeIndex_none {k : ℕ} (a : Fin (k+1) → ℤ) :
    chosenSlopeIndex a=none ↔ ∀ i, a i=0 := by
  rw [chosenSlopeIndex,leastScore_none]
  constructor
  · intro empty i
    by_contra h
    have mem := (liveCoefficients_mem a i).mpr h
    rw [empty] at mem
    simp at mem
  · intro h
    simp [liveCoefficients,h]

/-- Reify the selected index as the existing fully certified SlopeData.
Only proof fields refer to the correctness lemmas; the stored data are
obtained by the finite scan, integer division and gcd. -/
def slopeDataAt {k : ℕ} (a : Fin (k+1) → ℤ) (i : Fin (k+1))
    (chosen : chosenSlopeIndex a=some i) : SlopeData a := by
  let v := fun j => computedValuation (a j)
  let w := fun j => computedOddPart (a j)
  let b := computedExponent (a i)
  let d := k+1-i.val
  let g := b.gcd d
  let s := b/g
  let t := d/g
  have minimum := leastScore_spec (slopeScore a) (liveCoefficients a) i chosen
  have livei := (liveCoefficients_mem a i).mp minimum.1
  have hb : v i=some b := by simp [v,b,computedValuation,livei]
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
  have coeff (j : Fin (k+1)) : a j=dyadicCoeff v w j := by
    by_cases zero : a j=0
    · simp [dyadicCoeff,v,computedValuation,zero]
    · simpa [dyadicCoeff,v,w,computedValuation,zero] using computed_factorization (a j)
  have odd (j : Fin (k+1)) (e : ℕ) (he : v j=some e) : (w j : ZMod 2)=1 :=
    computed_odd (a j) (computedValuation_some (a j) e he).1
  have bound (j : Fin (k+1)) (c : ℕ) (hj : v j=some c) :
      s*(k+1-j.val) ≤ t*c := by
    obtain ⟨livej,ec⟩ := computedValuation_some (a j) c hj
    have ratio : (b:ℚ)/(d:ℚ) ≤ (c:ℚ)/((k+1-j.val : ℕ):ℚ) := by
      rw [ec]
      exact minimum.2 j ((liveCoefficients_mem a j).mpr livej)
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
  have face : (faceIndices s t v).Nonempty := by
    refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    change feedback s t v i≠0
    unfold feedback
    rw [hb]
    simp [hit]
  exact ⟨s,t,v,w,tp,tk,cop,coeff,odd,bound,face⟩

/-- Complete executable slope selection: none exactly on all-zero feedback. -/
def computeSlopeData {k : ℕ} (a : Fin (k+1) → ℤ) : Option (SlopeData a) :=
  match h : chosenSlopeIndex a with
  | none => none
  | some i => some (slopeDataAt a i h)

theorem computeSlopeData_none {k : ℕ} (a : Fin (k+1) → ℤ) :
    computeSlopeData a=none ↔ ∀ i, a i=0 := by
  unfold computeSlopeData
  split
  · rename_i eq
    exact ⟨fun _ => (chosenSlopeIndex_none a).mp eq,fun _ => rfl⟩
  · rename_i i eq
    have nz := (liveCoefficients_mem a i).mp
      (leastScore_spec (slopeScore a) (liveCoefficients a) i eq).1
    exact ⟨fun h => by contradiction,fun zero => (nz (zero i)).elim⟩

-- Executable regression checks. These evaluate data, not new axioms.
#guard computedExponent (-40) == 3
#guard computedOddPart (-40) == -5
#guard (computeSlopeData (fun _ : Fin 2 => 0)).isNone
#guard ((computeSlopeData (![2,4] : Fin 2 → ℤ)).map (fun D => (D.s,D.t))) == some (1,2)
#guard ((computeSlopeData (![-8,0] : Fin 2 → ℤ)).map (fun D => (D.s,D.t))) == some (3,2)
#guard ((computeSlopeData (![0,-1] : Fin 2 → ℤ)).map (fun D => (D.s,D.t))) == some (0,1)

end SkolemLattice
