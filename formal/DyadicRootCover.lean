import PolynomialBranch

namespace SkolemIsolation

open Polynomial
open scoped Polynomial

/-- Remove exactly the dyadic content. Abstract polynomial quotient data
are extracted by choice in this specification. -/
theorem primitive_factor (P : ℤ[X]) (hn : P ≠ 0) :
    ∃ c : ℕ, ∃ Q : ℤ[X], P = C ((2:ℤ)^c)*Q ∧ modTwo Q ≠ 0 := by
  let h := P.leadingCoeff.natAbs
  have nz : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hn
  have finite : FiniteMultiplicity (C (2:ℤ)) P := by
    refine ⟨h.log2, fun hd => ?_⟩
    rw [← map_pow] at hd
    have divides := (C_dvd_iff_dvd_coeff _ _).mp hd P.natDegree
    rw [coeff_natDegree] at divides
    have d := Int.natAbs_dvd_natAbs.mpr divides
    simp only [Int.natAbs_pow] at d
    have upper := Nat.le_of_dvd (Int.natAbs_pos.mpr nz) d
    exact (Nat.not_le_of_lt (Nat.lt_log2_self (n := h))) upper
  obtain ⟨Q, eq, primitive⟩ := finite.exists_eq_pow_mul_and_not_dvd
  refine ⟨_, Q, by simpa only [map_pow] using eq, fun erased => primitive ?_⟩
  apply (C_dvd_iff_dvd_coeff _ _).mpr
  intro i
  have z := congrArg (fun p : (ZMod 2)[X] => p.coeff i) erased
  simp only [modTwo, coeff_map, Int.coe_castRingHom, coeff_zero] at z
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp z

noncomputable def normalized (P : ℤ[X]) : ℕ × ℤ[X] :=
  if h : P = 0 then (0,0)
  else let cert := primitive_factor P h
       (cert.choose,cert.choose_spec.choose)

theorem normalized_spec (P : ℤ[X]) (h : P ≠ 0) :
    P = C ((2:ℤ)^(normalized P).1)*(normalized P).2 ∧ modTwo (normalized P).2 ≠ 0 := by
  simp only [normalized, dif_neg h]
  exact (primitive_factor P h).choose_spec.choose_spec

noncomputable def digitPoly (P : ℤ[X]) (a : ℕ) := (P.taylor (a : ℤ)).comp (C 2 * X)
noncomputable def branch (P : ℤ[X]) (a : ℕ) := normalized (digitPoly P a)

theorem branch_spec (P : ℤ[X]) (hp : modTwo P ≠ 0) (a : ℕ) :
    digitPoly P a = C ((2:ℤ)^(branch P a).1)*(branch P a).2 ∧
    modTwo (branch P a).2 ≠ 0 := by
  apply normalized_spec
  intro h
  have ht := (comp_C_mul_X_eq_zero_iff (r := (2:ℤ)) (by simp)).mp h
  have : P = 0 := (taylor_eq_zero _ _).mp ht
  simp [this, modTwo] at hp

/-- One representative in each surviving ball at the requested bit depth. -/
noncomputable def ballRoots (P : ℤ[X]) (depth : ℕ) : List ℕ :=
  if (modTwo P).natDegree = 0 then []
  else match depth with
  | 0 => [0]
  | d+1 =>
    ((ballRoots (branch P 0).2 d).map (fun j => 2*j)) ++
      ((ballRoots (branch P 1).2 d).map (fun j => 1+2*j))
termination_by depth

theorem ballRoots_length (d : ℕ) (P : ℤ[X]) (hp : modTwo P ≠ 0) :
    (ballRoots P d).length ≤ (modTwo P).natDegree := by
  induction d generalizing P with
  | zero => rw [ballRoots]; split <;> simp_all; omega
  | succ d ih =>
    rw [ballRoots]; split
    · simp
    · obtain ⟨e0,h0⟩ := branch_spec P hp 0
      obtain ⟨e1,h1⟩ := branch_spec P hp 1
      have budget := split_degree P _ _ _ _ hp (by simpa [digitPoly] using e0)
        (by simpa [digitPoly] using e1)
      simpa using (Nat.add_le_add (ih _ h0) (ih _ h1)).trans budget

private theorem constant_odd (P : ℤ[X]) (hp : modTwo P ≠ 0)
    (h : (modTwo P).natDegree = 0) (x : ℤ) : ¬ (2:ℤ) ∣ P.eval x := by
  intro hd
  have z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hd
  let f := Int.castRingHom (ZMod 2)
  have ez : (modTwo P).eval (f x) = 0 := (eval_map_apply ..).trans z
  have eq := eq_C_of_natDegree_eq_zero h
  rw [eq,eval_C] at ez
  exact hp (eq.trans (by rw [ez, map_zero]))

private theorem descend (P : ℤ[X]) (hp : modTwo P ≠ 0) (a j d E : ℕ)
    (room : (d+1)*(modTwo P).natDegree < E)
    (root : (2:ℤ)^E ∣ P.eval ((a+2*j : ℕ) : ℤ)) :
    let c := (branch P a).1
    let Q := (branch P a).2
    d*(modTwo Q).natDegree < E-c ∧ (2:ℤ)^(E-c) ∣ Q.eval (j : ℤ) := by
  obtain ⟨eq,_⟩ := branch_spec P hp a
  obtain ⟨vbound, dbound⟩ := child_budget _ _ _ _ hp eq
  have mult : (modTwo P).rootMultiplicity (a : ZMod 2) ≤ (modTwo P).natDegree := by
    rw [← count_roots]; exact (Multiset.count_le_card ..).trans (card_roots' _)
  have hc := vbound.trans mult
  have hd := Nat.mul_le_mul_left d (dbound.trans mult)
  rw [Nat.succ_mul] at room
  refine ⟨by omega, ?_⟩
  have valEq := congrArg (fun R : ℤ[X] => R.eval (j : ℤ)) eq
  simp only [digitPoly,eval_comp,eval_mul,eval_C,eval_X,taylor_eval] at valEq
  obtain ⟨b, hb⟩ := root
  push_cast at hb
  rw [add_comm (a:ℤ), valEq] at hb
  have rem : E = (branch P a).1 + (E-(branch P a).1) := by omega
  refine ⟨b, mul_left_cancel₀ (show (2:ℤ)^(branch P a).1 ≠ 0 by positivity) ?_⟩
  calc
    _ = 2^E * b := hb
    _ = _ := by conv_lhs => rw [rem, pow_add]; rw [mul_assoc]

/-- The list contains all modular roots in a binary window. Precision is
linear in bit depth times effective degree, including at multiple roots. -/
theorem ballRoots_complete (d : ℕ) (P : ℤ[X]) (hp : modTwo P ≠ 0) (E n : ℕ)
    (room : d*(modTwo P).natDegree < E) (window : n < 2^d)
    (root : (2:ℤ)^E ∣ P.eval (n:ℤ)) : n ∈ ballRoots P d := by
  have pos : 0 < E := by omega
  have active : (modTwo P).natDegree ≠ 0 := fun h =>
    constant_odd P hp h n ((dvd_pow_self _ (by omega : E ≠ 0)).trans root)
  induction d generalizing P n E with
  | zero =>
    have : n = 0 := by simpa using window
    rw [ballRoots, if_neg active, this]; simp
  | succ d ih =>
    rw [ballRoots, if_neg active]
    have small : n/2 < 2^d := by rw [pow_succ] at window; omega
    let a := n%2
    have sum : a+2*(n/2) = n := Nat.mod_add_div n 2
    obtain ⟨space,div⟩ := descend P hp a (n/2) d E room (sum.symm ▸ root)
    have hprim := (branch_spec P hp a).2
    have child := ih _ hprim _ _ space small div (by omega)
      (fun h => constant_odd _ hprim h _ ((dvd_pow_self _ (by omega)).trans div))
    by_cases even : a = 0
    · apply List.mem_append_left
      exact List.mem_map.mpr ⟨_, even ▸ child, by omega⟩
    · have odd : a = 1 := by dsimp [a] at *; omega
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨_, odd ▸ child, by simpa only [odd] using sum⟩

/-- Bounded-index interface for the interpolated branches of the Skolem
algorithm. The interpolation and its precision are explicit hypotheses. -/
theorem interpolated_cover (u : ℕ → ℤ) (P : ℤ[X]) (hp : modTwo P ≠ 0) (N E : ℕ)
    (room : (N.log2+1)*(modTwo P).natDegree < E)
    (interpolates : ∀ n ≤ N, (2:ℤ)^E ∣ u n - P.eval (n:ℤ)) :
    let ns := (ballRoots P (N.log2+1)).filter (· ≤ N)
    (∀ n ∈ ns, n ≤ N) ∧ (∀ n ≤ N, u n = 0 → n ∈ ns) ∧
      ns.length ≤ (modTwo P).natDegree := by
  refine ⟨fun n hn => by simpa using (List.mem_filter.mp hn).2, ?_, ?_⟩
  · intro n hn hz
    have h := interpolates n hn
    simp only [hz, zero_sub, dvd_neg] at h
    exact List.mem_filter.mpr ⟨ballRoots_complete _ _ hp _ n room
      (hn.trans_lt Nat.lt_log2_self) h, by simpa⟩
  · exact (List.length_filter_le ..).trans (ballRoots_length _ _ hp)

end SkolemIsolation
