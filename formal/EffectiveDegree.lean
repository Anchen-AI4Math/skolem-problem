import FiniteInterpolation
import DyadicRootCover
import ProjectorLift
import ProjectedHankel
import BinaryPeriod
import IntegralDescent

namespace SkolemIsolation

open Polynomial SkolemPrecision
open scoped Polynomial

/-- Divisibility of the interpolant's values transfers to its binomial
coefficients by forward substitution in the unit triangular Pascal matrix. -/
private theorem differences_dvd (E c : ℕ) (v : ℕ → ZMod (2^E))
    (values : ∀ n : ℕ, (2 : ZMod (2^E))^c ∣ (mahlerPoly E v).eval (n : ZMod (2^E)))
    (j : ℕ) : (2 : ZMod (2^E))^c ∣ 4^j * v j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j < E
    · let term := fun i => (4 : ZMod (2^E))^i * v i * j.choose i
      have trunc : ∑ i ∈ Finset.range E, term i = ∑ i ∈ Finset.range (j+1), term i := by
        symm
        apply Finset.sum_subset_zero_on_sdiff (Finset.range_mono hj)
        · intro i hi
          have hji : j < i := by simpa using (Finset.mem_sdiff.mp hi).2
          simp [term, Nat.choose_eq_zero_of_lt hji]
        · simp
      have total := values j
      rw [mahler_eval] at total
      change _ ∣ ∑ i ∈ Finset.range E, term i at total
      rw [trunc, Finset.sum_range_succ] at total
      have lower : (2 : ZMod (2^E))^c ∣ ∑ i ∈ Finset.range j, term i :=
        Finset.dvd_sum fun i hi => dvd_mul_of_dvd_left (ih i (Finset.mem_range.mp hi)) _
      simpa [term] using (dvd_add_right lower).mp total
    · have hd : 2^E ∣ 4^j := (pow_dvd_pow 2 (by omega : E ≤ j)).trans
          (pow_dvd_pow_of_dvd (by decide : 2 ∣ 4) j)
      have z : (4 : ZMod (2^E))^j = 0 := by
        exact_mod_cast (ZMod.natCast_eq_zero_iff (4^j) (2^E)).mpr hd
      simp [z]

private theorem scaled_orbit_dvd {R : Type*} [CommRing R] [Nontrivial R] {k : ℕ}
    (a : Matrix (Fin 1) (Fin k) R) (D : Matrix (Fin k) (Fin k) R)
    (b : Matrix (Fin k) (Fin 1) R) (c : ℕ)
    (initial : ∀ i : Fin k, (2:R)^c ∣ 4^i.val * observed a D b i.val)
    (n : ℕ) : (2:R)^c ∣ 2^(2*(k-1)) * observed a D b n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < k
    · have hpow : (4:R)^n ∣ 2^(2*(k-1)) := by
        rw [show (4:R) = 2^2 by norm_num, ← pow_mul]
        apply pow_dvd_pow; omega
      exact (initial ⟨n,small⟩).trans (mul_dvd_mul_right hpow _)
    · let t := n-k
      have eq : n = t+k := by dsimp [t]; omega
      rw [eq, orbit_rec, Finset.mul_sum]
      apply Finset.dvd_sum
      intro i _
      rw [mul_left_comm]
      exact dvd_mul_of_dvd_right (ih (t+i.val) (by have := i.isLt; omega)) _

private theorem falling_degree {R : Type*} [CommRing R] (n : ℕ) :
    (descPochhammer R n).natDegree ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right]
    exact natDegree_mul_le.trans (by
      have h : (X - (n : R[X])).natDegree ≤ 1 :=
        ((X : R[X]).natDegree_sub_le (n : R[X])).trans
          (max_le natDegree_X_le (by rw [natDegree_natCast]; decide))
      omega)

/-- In a k-dimensional orbit, every coefficient above 2(k-1) carries
one more factor of two than any common dyadic divisor of all values. -/
theorem high_coeff_dvd {E k : ℕ} [Nontrivial (ZMod (2^E))]
    (a : Matrix (Fin 1) (Fin k) (ZMod (2^E)))
    (D : Matrix (Fin k) (Fin k) (ZMod (2^E)))
    (b : Matrix (Fin k) (Fin 1) (ZMod (2^E))) (c : ℕ)
    (values : ∀ n : ℕ, (2:ZMod (2^E))^c ∣ (mahlerPoly E (observed a D b)).eval (n:ZMod (2^E)))
    (i : ℕ) (hi : 2*(k-1) < i) :
    (2:ZMod (2^E))^(c+1) ∣ (mahlerPoly E (observed a D b)).coeff i := by
  let K := 2*(k-1)
  simp only [mahlerPoly, finsetSum_coeff, coeff_C_mul]
  apply Finset.dvd_sum
  intro j _
  by_cases small : j ≤ K
  · rw [coeff_eq_zero_of_natDegree_lt ((falling_degree j).trans_lt (lt_of_le_of_lt small hi)), mul_zero]
    exact dvd_zero _
  · have d := scaled_orbit_dvd a D b c
        (fun t => differences_dvd E c _ values t.val) j
    obtain ⟨x,hx⟩ := d
    change 2^K * observed a D b j = 2^c*x at hx
    obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (show K+1 ≤ j by omega)
    refine ⟨2^s * weight E j * x * (descPochhammer _ j).coeff i, ?_⟩
    calc
      _ = 2^(K+1+s) * weight E j * observed a D b j * (descPochhammer _ j).coeff i :=
        by rw [← hs]
      _ = (2^K * observed a D b j) * (2 * 2^s * weight E j * (descPochhammer _ j).coeff i) := by
        rw [pow_add, pow_succ]; ring
      _ = _ := by rw [hx, pow_succ]; ring

private theorem even_of_residue {E c : ℕ} (hc : c < E) (z : ℤ)
    (h : (2:ZMod (2^E))^(c+1) ∣ 2^c * (z : ZMod (2^E))) : (2:ℤ) ∣ z := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨w,rfl⟩ := ZMod.intCast_surjective v
  have eq : (((2:ℤ)^c*z : ℤ) : ZMod (2^E)) = (((2:ℤ)^(c+1)*w : ℤ) : ZMod (2^E)) := by
    push_cast; exact hv
  have diff := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp eq
  push_cast at diff
  have hd : (2:ℤ)^(c+1) ∣ 2^(c+1)*w - 2^c*z := (pow_dvd_pow 2 hc).trans diff
  have both : (2:ℤ)^(c+1) ∣ 2^c*z := (dvd_sub_right (dvd_mul_right _ w)).mp hd
  obtain ⟨t,ht⟩ := both
  exact ⟨t, mul_left_cancel₀ (show (2:ℤ)^c ≠ 0 by positivity)
    (by rw [ht,pow_succ,mul_assoc])⟩

/-- Every integral lift, after dividing by its dyadic content, obeys the
same rank bound. Equality of mapped polynomials is essential here. -/
theorem effective_degree {E k : ℕ} [Nontrivial (ZMod (2^E))]
    (a : Matrix (Fin 1) (Fin k) (ZMod (2^E)))
    (D : Matrix (Fin k) (Fin k) (ZMod (2^E)))
    (b : Matrix (Fin k) (Fin 1) (ZMod (2^E))) (c : ℕ) (Q : ℤ[X]) (hc : c < E)
    (lifted : (C ((2:ℤ)^c)*Q).map (Int.castRingHom (ZMod (2^E))) =
      mahlerPoly E (observed a D b)) :
    (modTwo Q).natDegree ≤ 2*(k-1) := by
  have hp : C ((2:ZMod (2^E))^c)*Q.map (Int.castRingHom (ZMod (2^E))) =
      mahlerPoly E (observed a D b) := by
    rw [Polynomial.map_mul, map_C] at lifted
    simpa only [map_pow, map_ofNat] using lifted
  have values (n : ℕ) : (2 : ZMod (2^E))^c ∣ (mahlerPoly E (observed a D b)).eval (n:ZMod (2^E)) := by
    rw [←hp,eval_mul,eval_C]; exact dvd_mul_right _ _
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have high := high_coeff_dvd a D b c values i hi
  rw [←hp, coeff_C_mul, coeff_map] at high
  rw [modTwo, coeff_map]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (even_of_residue hc _ high)

private theorem observation_eval {E k : ℕ}
    (a : Matrix (Fin 1) (Fin k) (ZMod (2^E)))
    (D : Matrix (Fin k) (Fin k) (ZMod (2^E)))
    (b : Matrix (Fin k) (Fin 1) (ZMod (2^E))) (n : ℕ) :
    (mahlerPoly E (observed a D b)).eval (n:ZMod (2^E)) =
      observed a (1+4 • D) b n := by
  let obs : Matrix (Fin k) (Fin k) (ZMod (2^E)) →+ ZMod (2^E) :=
    { toFun := fun M => (a*M*b) 0 0
      map_zero' := by simp
      map_add' := by intro M Q; simp [Matrix.mul_add, Matrix.add_mul] }
  exact stride_interpolant E D obs n

/-- Sparse cover for an actual stable matrix stride. A single observation
visible at precision t+1 pays for the normalization. No interpolation
polynomial, content, degree bound, or zero cover is supplied as input. -/
theorem stable_window_cover {E k : ℕ} [Nontrivial (ZMod (2^E))]
    (a : Matrix (Fin 1) (Fin k) (ZMod (2^E)))
    (D : Matrix (Fin k) (Fin k) (ZMod (2^E)))
    (b : Matrix (Fin k) (Fin 1) (ZMod (2^E))) (N t j : ℕ)
    (visible : ¬(2:ZMod (2^E))^(t+1) ∣ observed a (1+4 • D) b j)
    (precision : t+(N.log2+1)*(2*(k-1)) < E) :
    ∃ ns : List ℕ, ns.length ≤ 2*(k-1) ∧ (∀ n ∈ ns, n ≤ N) ∧
      ∀ n ≤ N, observed a (1+4 • D) b n = 0 → n ∈ ns := by
  let f := Int.castRingHom (ZMod (2^E))
  obtain ⟨P,hP⟩ := Polynomial.map_surjective f (ZMod.intCast_surjective (n := 2^E))
    (mahlerPoly E (observed a D b))
  have vals (n : ℕ) : f (P.eval (n:ℤ)) = observed a (1+4 • D) b n := by
    rw [← eval_map_apply, hP, map_natCast, observation_eval]
  have nz : P ≠ 0 := by
    rintro rfl
    apply visible
    rw [← vals]; simp
  obtain ⟨c,Q,hQ,primitive⟩ := primitive_factor P nz
  have valQ (n : ℕ) : (2:ZMod (2^E))^c * f (Q.eval (n:ℤ)) = observed a (1+4 • D) b n := by
    have hn := vals n
    rw [hQ, eval_mul, eval_C, map_mul, map_pow, map_ofNat] at hn
    exact hn
  have ct : c ≤ t := by
    by_contra! bad
    exact visible ((valQ j) ▸ dvd_mul_of_dvd_left (pow_dvd_pow _ bad) _)
  have degree := effective_degree a D b c Q (by omega) (hQ ▸ hP)
  let ns := (ballRoots Q (N.log2+1)).filter (· ≤ N)
  refine ⟨ns,(List.length_filter_le ..).trans ((ballRoots_length _ _ primitive).trans degree),
    fun n hn => of_decide_eq_true (List.mem_filter.mp hn).2, ?_⟩
  intro n hn hz
  have van : f ((2:ℤ)^c * Q.eval (n:ℤ)) = 0 := by
    rw [map_mul,map_pow,map_ofNat,valQ,hz]
  obtain ⟨w,hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp van
  push_cast at hw
  have hdiv : (2:ℤ)^(E-c) ∣ Q.eval (n:ℤ) := by
    refine ⟨w, mul_left_cancel₀ (show (2:ℤ)^c ≠ 0 by positivity) ?_⟩
    rw [hw, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : c ≤ E)]
  have bound := Nat.mul_le_mul_left (N.log2+1) degree
  exact List.mem_filter.mpr ⟨ballRoots_complete _ _ primitive (E-c) n (by omega)
    (hn.trans_lt Nat.lt_log2_self) hdiv, by simpa⟩

private theorem map_observed {R S : Type*} [CommRing R] [CommRing S] {k : ℕ}
    (f : R →+* S) (a : Matrix (Fin 1) (Fin k) R) (T : Matrix (Fin k) (Fin k) R)
    (b : Matrix (Fin k) (Fin 1) R) (n : ℕ) :
    f (observed a T b n) = observed (a.map f) (T.map f) (b.map f) n := by
  change ((a*T^n*b).map f) 0 0 = _
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_pow]
  rfl

/-- A low-precision Hankel determinant certifies visibility of the stable
component whenever the complementary observation has dimension below k.
The candidate list covers the high-precision stable component. -/
theorem hankel_stable_window_cover {E k r t : ℕ} [Nontrivial (ZMod (2^E))]
    [Nontrivial (ZMod (2^(t+1)))] (small : r < k)
    (a : Matrix (Fin 1) (Fin k) (ZMod (2^E))) (D : Matrix (Fin k) (Fin k) (ZMod (2^E)))
    (b : Matrix (Fin k) (Fin 1) (ZMod (2^E))) (N : ℕ)
    (precision : t+(N.log2+1)*(2*(k-1)) < E)
    (y : ℕ → ℤ) (c : Matrix (Fin 1) (Fin r) (ZMod (2^(t+1))))
    (T : Matrix (Fin r) (Fin r) (ZMod (2^(t+1)))) (v : Matrix (Fin r) (Fin 1) (ZMod (2^(t+1))))
    (nondiv : ¬((2^(t+1) : ℕ):ℤ) ∣ (hankel k y).det)
    (split : ∀ n, (y n : ZMod (2^(t+1))) =
      ZMod.castHom (pow_dvd_pow 2 (by omega : t+1 ≤ E)) _
        (observed a (1+4 • D) b n) + observed c T v n) :
    ∃ ns : List ℕ, ns.length ≤ 2*(k-1) ∧ (∀ n ∈ ns, n ≤ N) ∧
      ∀ n ≤ N, observed a (1+4 • D) b n = 0 → n ∈ ns := by
  let f := ZMod.castHom (pow_dvd_pow 2 (by omega : t+1 ≤ E)) (ZMod (2^(t+1)))
  let U := (1+4 • D)
  have parts (n : ℕ) : (y n : ZMod (2^(t+1))) =
      observed (a.map f) (U.map f) (b.map f) n + observed c T v n := by
    rw [←map_observed f a U b n]
    exact split n
  obtain ⟨j, hj⟩ := matrix_orbit_survivor small y (a.map f) (U.map f) (b.map f)
    c T v parts nondiv
  apply stable_window_cover a D b N t j.val _ precision
  rintro ⟨w,hw⟩
  apply hj
  rw [← map_observed f a U b j.val]
  change f (observed a (1+4 • D) b j.val) = 0
  rw [hw, map_mul, map_pow, map_ofNat]
  have van : (2 : ZMod (2^(t+1)))^(t+1) = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (2^(t+1)) (2^(t+1))).mpr (dvd_refl _)
  rw [van,zero_mul]

/-- Candidate budget for the original matrix progression past the transient
cutoff. Both the Hankel certificate and the candidate indices use the same
absolute phase origin z, even when z itself precedes the cutoff. -/
theorem tail_candidates_from_period {k r E t : ℕ} [Nontrivial (ZMod (2^E))]
    [Nontrivial (ZMod (2^(t+1)))] (C : Matrix (Fin k) (Fin k) ℤ)
    (h s z N : ℕ) (pos : 0<h) (room : E ≤ 2^s)
    (period : (reduceMatrix 2 C)^(k+h) = (reduceMatrix 2 C)^k)
    (precision : t+(N.log2+1)*(2*(k-1)) < E)
    (a : Matrix (Fin 1) (Fin k) (ZMod (2^E))) (b : Matrix (Fin k) (Fin 1) (ZMod (2^E)))
    (y : ℕ → ℤ) (small : r < k) (c : Matrix (Fin 1) (Fin r) (ZMod (2^(t+1))))
    (T : Matrix (Fin r) (Fin r) (ZMod (2^(t+1)))) (v : Matrix (Fin r) (Fin 1) (ZMod (2^(t+1))))
    (nondiv : ¬((2^(t+1) : ℕ):ℤ) ∣ (hankel k y).det) :
    let A := reduceMatrix (2^E) C
    let P := reduceMatrix (2^E) (refineProjector (C^(k*h)) s)
    let low := ZMod.castHom (pow_dvd_pow 2 (by omega : t+1 ≤ E)) (ZMod (2^(t+1)))
    (∀ n, (y n : ZMod (2^(t+1))) =
      low ((a*(A^(z+2*h*n)*P)*b) 0 0) + observed c T v n) →
    ∃ ns : List ℕ, ns.length ≤ 2*(k-1) ∧ (∀ n ∈ ns, n ≤ N) ∧
      ∀ n ≤ N, k*E ≤ z+2*h*n → observed a A b (z+2*h*n) = 0 → n ∈ ns := by
  intro A P low split
  obtain ⟨D,fixed,prog⟩ := projected_stride_from_period C h E s pos (by omega) room period
  let row := a*(A^z*P)
  have orbit (n : ℕ) : (a*(A^(z+2*h*n)*P)*b) 0 0 = observed row (1+4 • D) b n := by
    rw [prog z n]
    simp only [observed,row,Matrix.mul_assoc,A,P]
  have parts (n : ℕ) : (y n : ZMod (2^(t+1))) =
      low (observed row (1+4 • D) b n) + observed c T v n := by
    rw [←orbit,split n]
  obtain ⟨ns,size,bounds,cover⟩ :=
    hankel_stable_window_cover small row D b N precision y c T v nondiv parts
  refine ⟨ns,size,bounds,fun n hn late zero => cover n hn ?_⟩
  rw [←orbit,fixed _ late]
  exact zero

private theorem unit_of_odd_lift (v : ℤ) (t : ℕ) (bit : (v : ZMod 2) ≠ 0) :
    IsUnit (v : ZMod (2^(t+1))) := by
  let x : ZMod (2^(t+1)) := v
  let red := ZMod.castHom (show 2 ∣ 2^(t+1) from dvd_pow_self _ (by omega)) (ZMod 2)
  have hx := ZMod.natCast_zmod_val x
  have valbit : (x.val : ZMod 2) ≠ 0 := by
    have eq := congrArg red hx
    change red (x.val : ZMod (2^(t+1))) = red (v : ZMod (2^(t+1))) at eq
    rw [map_natCast,map_intCast] at eq
    exact eq ▸ bit
  change IsUnit x
  rw [←hx]
  exact (ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two (by omega : 0 < t+1)).mpr
    (fun h => valbit ((ZMod.natCast_eq_zero_iff ..).mpr h))

/-- A phase certificate using the base period, nonzero binary stable seed,
and the actual unprojected phase samples. No decomposition is supplied. -/
theorem certified_phase_cover {k E t : ℕ} [Nontrivial (ZMod (2^E))]
    [Nontrivial (ZMod (2^(t+1)))] (C : Matrix (Fin k) (Fin k) ℤ)
    (h s z N : ℕ) (pos : 0<h) (room : E ≤ 2^s)
    (period : (reduceMatrix 2 C)^(k+h) = (reduceMatrix 2 C)^k)
    (seed : (reduceMatrix 2 C)^(k*h) ≠ 0)
    (precision : t+(N.log2+1)*(2*(k-1)) < E)
    (a : Matrix (Fin 1) (Fin k) (ZMod (2^E))) (b : Matrix (Fin k) (Fin 1) (ZMod (2^E))) :
    let A := reduceMatrix (2^E) C
    let low := ZMod.castHom (pow_dvd_pow 2 (by omega : t+1 ≤ E)) (ZMod (2^(t+1)))
    (Matrix.of fun i j : Fin k => low (observed a A b (z+2*h*(i.val+j.val)))).det ≠ 0 →
    ∃ ns : List ℕ, ns.length ≤ 2*(k-1) ∧ (∀ n ∈ ns, n ≤ N) ∧
      ∀ n ≤ N, k*E ≤ z+2*h*n → observed a A b (z+2*h*n) = 0 → n ∈ ns := by
  intro A low cert
  let L := refineProjector (C^(k*h)) s
  let P := reduceMatrix (2^E) L
  have present : reduceMatrix 2 L ≠ 0 := by
    rw [show reduceMatrix 2 L = _ from projector_mod_base C 2 h s pos period]
    exact seed
  obtain ⟨i,j,bit⟩ : ∃ i j, reduceMatrix 2 L i j ≠ 0 := by
    by_contra! van
    exact present (by ext i j; exact van i j)
  have unit : IsUnit (low (P i j)) := by
    change IsUnit (low ((L i j : ℤ) : ZMod (2^E)))
    rw [map_intCast]
    exact unit_of_odd_lift _ _ bit
  let row := a*A^z
  let T := A^(2*h)
  have unprojected (n : ℕ) : observed row T b n = observed a A b (z+2*h*n) := by
    simp only [observed,row,T,pow_add,pow_mul,Matrix.mul_assoc]
  have det : (Matrix.of fun l m : Fin k =>
      observed (row.map low) (T.map low) (b.map low) (l.val+m.val)).det ≠ 0 := by
    simpa only [←map_observed low row T b, unprojected] using cert
  let f := low.mapMatrix (m := Fin k)
  obtain ⟨idem,comm,_⟩ := projector_from_period C 2 h E s pos (by omega) room period
  have idp : IsIdempotentElem (P.map low) := by
    change f P*f P=f P
    rw [←map_mul,idem.eq]
  have commute : Commute (T.map low) (P.map low) := (comm.pow_left (2*h)).map f
  obtain ⟨q,hq⟩ := projector_hankel_witness (row.map low) (T.map low) (P.map low)
    (b.map low) idp commute i j unit det
  rw [←Matrix.map_mul, ←map_observed low row T (P*b)] at hq
  obtain ⟨D,fixed,prog⟩ := projected_stride_from_period C h E s pos (by omega) room period
  let stableRow := a*(A^z*P)
  have spec (n : ℕ) : observed row T (P*b) n = observed stableRow (1+4 • D) b n := by
    calc
      _ = (a*(A^(z+2*h*n)*P)*b) 0 0 := by
        simp only [observed,row,T,pow_add,pow_mul,Matrix.mul_assoc]
      _ = _ := by rw [prog z n]; simp only [observed,stableRow,A,P,L,Matrix.mul_assoc]
  rw [spec] at hq
  have visible : ¬(2:ZMod (2^E))^(t+1) ∣ observed stableRow (1+4 • D) b q.val := by
    rintro ⟨w,hw⟩
    apply hq
    rw [hw,map_mul,map_pow,map_ofNat]
    have zero : (2:ZMod (2^(t+1)))^(t+1) = 0 := by
      exact_mod_cast (ZMod.natCast_eq_zero_iff (2^(t+1)) (2^(t+1))).mpr (dvd_refl _)
    rw [zero,zero_mul]
  obtain ⟨ns,size,bounds,cover⟩ := stable_window_cover stableRow D b N t q.val visible precision
  refine ⟨ns,size,bounds,fun n hn late zero => cover n hn ?_⟩
  have eq : observed row T (P*b) n = observed a A b (z+2*h*n) := by
    calc
      _ = (a*(A^(z+2*h*n)*P)*b) 0 0 := by
        simp only [observed,row,T,pow_add,pow_mul,Matrix.mul_assoc]
      _ = _ := by rw [fixed _ late]; rfl
  exact (spec n).symm.trans (eq.trans zero)

/-- Whole-window integer form. The simple prefix list costs at most kE
additional indices. Both phase tests concern the original integer data. -/
theorem integer_phase_cover {k E t : ℕ} [Nontrivial (ZMod (2^E))]
    [Nontrivial (ZMod (2^(t+1)))] (C : Matrix (Fin k) (Fin k) ℤ)
    (a : Matrix (Fin 1) (Fin k) ℤ) (b : Matrix (Fin k) (Fin 1) ℤ)
    (h s z N : ℕ) (pos : 0<h) (room : E ≤ 2^s)
    (period : (reduceMatrix 2 C)^(k+h) = (reduceMatrix 2 C)^k)
    (seed : (reduceMatrix 2 C)^(k*h) ≠ 0)
    (precision : t+(N.log2+1)*(2*(k-1)) < E)
    (cert : ¬((2^(t+1) : ℕ):ℤ) ∣ (hankel k (fun n => observed a C b (z+2*h*n))).det) :
    ∃ ns : List ℕ, ns.length ≤ min (N+1) (k*E) + 2*(k-1) ∧ (∀ n ∈ ns, n ≤ N) ∧
      ∀ n ≤ N, observed a C b (z+2*h*n) = 0 → n ∈ ns := by
  let f := Int.castRingHom (ZMod (2^E))
  let low := ZMod.castHom (pow_dvd_pow 2 (by omega : t+1 ≤ E)) (ZMod (2^(t+1)))
  let y := fun n => observed a C b (z+2*h*n)
  have orig (n : ℕ) : observed (a.map f) (reduceMatrix (2^E) C) (b.map f) (z+2*h*n) =
      f (y n) := (map_observed f a C b _).symm
  have smallDet : (Matrix.of fun i j : Fin k => low (observed (a.map f)
      (reduceMatrix (2^E) C) (b.map f) (z+2*h*(i.val+j.val)))).det ≠ 0 := by
    simp only [orig]
    let g := Int.castRingHom (ZMod (2^(t+1)))
    have eq (n : ℕ) : low (f (y n)) = g (y n) := map_intCast low _
    simp only [eq]
    change (g.mapMatrix (hankel k y)).det ≠ 0
    rw [←RingHom.map_det]
    exact fun hz => cert ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hz)
  obtain ⟨tail,size,bounds,cover⟩ := certified_phase_cover C h s z N pos room period seed
    precision (a.map f) (b.map f) smallDet
  let pre := List.range (min (N+1) (k*E))
  refine ⟨pre++tail, ?_, ?_, ?_⟩
  · simpa only [List.length_append,pre,List.length_range] using Nat.add_le_add_left size pre.length
  · intro n hn
    rcases List.mem_append.mp hn with hpre | htail
    · have := List.mem_range.mp hpre; omega
    · exact bounds _ htail
  · intro n hn zero
    apply List.mem_append.mpr
    by_cases cutoff : k*E ≤ z+2*h*n
    · right
      apply cover n hn cutoff
      rw [orig,show y n=0 from zero,map_zero]
    · left
      apply List.mem_range.mpr
      have stride : n ≤ 2*h*n := by simpa using Nat.mul_le_mul_right n (show 1 ≤ 2*h by omega)
      omega

/-- For a phase with a nonzero integer Hankel determinant and a surviving
binary component, choose the period and precision from the original data. -/
theorem regular_integer_phase {k : ℕ} (C : Matrix (Fin k) (Fin k) ℤ)
    (a : Matrix (Fin 1) (Fin k) ℤ) (b : Matrix (Fin k) (Fin 1) ℤ) (z N : ℕ)
    (survives : (reduceMatrix 2 C)^k ≠ 0) :
    let h := binaryPeriod (reduceMatrix 2 C)
    let y := fun n => observed a C b (z+2*h*n)
    let Δ := (hankel k y).det
    let E := Δ.natAbs.log2+(N.log2+1)*(2*(k-1))+1
    Δ ≠ 0 → ∃ ns : List ℕ, ns.length ≤ min (N+1) (k*E) + 2*(k-1) ∧
      (∀ n ∈ ns, n ≤ N) ∧ (∀ n ≤ N, y n = 0 → n ∈ ns) := by
  intro h y Δ E nz
  obtain ⟨positive,_,per⟩ := binaryPeriod_spec (reduceMatrix 2 C)
  have seed : (reduceMatrix 2 C)^(k*h) ≠ 0 := by
    intro gone
    have identity := (periodic_seed _ k h positive per).2
    rw [gone,mul_zero] at identity
    exact survives identity.symm
  let t := Δ.natAbs.log2
  have cert : ¬((2^(t+1):ℕ):ℤ) ∣ Δ := by
    intro divides
    have ab := Int.natAbs_dvd_natAbs.mpr divides
    simp only [Int.natAbs_natCast] at ab
    exact (Nat.lt_log2_self (n := Δ.natAbs)).not_ge
      (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) ab)
  have factE : 0 < E := by dsimp [E]; omega
  have : Fact (1 < 2^E) := ⟨Nat.one_lt_pow (by omega) (by decide)⟩
  have : Fact (1 < 2^(t+1)) := ⟨Nat.one_lt_pow (by omega) (by decide)⟩
  exact integer_phase_cover (E := E) (t := t) C a b h E z N positive
    (Nat.le_of_lt Nat.lt_two_pow_self) per seed (by dsimp [E,t]; omega) cert

/-- The two cases on an integer phase with a surviving binary component use
the same computed period, actual samples and window. A singular branch returns
a monic integer recurrence of smaller order, valid beyond the window as well. -/
theorem integer_phase_alternatives {k : ℕ} (C : Matrix (Fin k) (Fin k) ℤ)
    (a : Matrix (Fin 1) (Fin k) ℤ) (b : Matrix (Fin k) (Fin 1) ℤ) (z N : ℕ)
    (survives : (reduceMatrix 2 C)^k ≠ 0) :
    let h := binaryPeriod (reduceMatrix 2 C)
    let y := fun n => observed a C b (z+2*h*n)
    let Δ := (hankel k y).det
    let E := Δ.natAbs.log2+(N.log2+1)*(2*(k-1))+1
    (Δ = 0 ∧ ∃ r < k, ∃ c : Fin r → ℤ, ∀ n, y (n+r) = ∑ i, c i * y (n+i.val)) ∨
    (Δ ≠ 0 ∧ ∃ ns : List ℕ, ns.length ≤ min (N+1) (k*E) + 2*(k-1) ∧
      (∀ n ∈ ns, n ≤ N) ∧ ∀ n ≤ N, y n = 0 → n ∈ ns) := by
  intro h y Δ E
  by_cases zero : Δ = 0
  · exact Or.inl ⟨zero,singular_integer_phase_drop a C b z (2*h) zero⟩
  · exact Or.inr ⟨zero,regular_integer_phase C a b z N survives zero⟩

end SkolemIsolation
