import GlobalIsolation
import ResidueTree
import Mathlib.Tactic

namespace SkolemIsolation

open SkolemPrecision SkolemLattice

private theorem integer_map_observation {R S : Type*} [CommRing R] [CommRing S] {k : ℕ}
    (f : R →+* S) (a : Matrix (Fin 1) (Fin k) R) (T : Matrix (Fin k) (Fin k) R)
    (b : Matrix (Fin k) (Fin 1) R) (n : ℕ) :
    f (observed a T b n) = observed (a.map f) (T.map f) (b.map f) n := by
  change ((a*T^n*b).map f) 0 0 = _
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_pow]
  rfl

/-- The finite, exact prefix check is separate from the sparse tail.
In particular the candidate budget does not count the short prefix. -/
def zeroPrefix (y : ℕ → ℤ) (count : ℕ) : List ℕ :=
  (List.range count).filter (fun j => decide (y j = 0))

theorem zeroPrefix_spec (y : ℕ → ℤ) (count j : ℕ) :
    j ∈ zeroPrefix y count ↔ j < count ∧ y j = 0 := by
  simp [zeroPrefix]

/-- Integer version of the certified modular tail, before adding any
prefix indices. The separate cutoff is part of the theorem statement. -/
theorem integer_tail_cover {k E t : ℕ} [Nontrivial (ZMod (2^E))]
    [Nontrivial (ZMod (2^(t+1)))] (C : Matrix (Fin k) (Fin k) ℤ)
    (a : Matrix (Fin 1) (Fin k) ℤ) (b : Matrix (Fin k) (Fin 1) ℤ)
    (h s z N : ℕ) (pos : 0<h) (room : E ≤ 2^s)
    (period : (reduceMatrix 2 C)^(k+h) = (reduceMatrix 2 C)^k)
    (seed : (reduceMatrix 2 C)^(k*h) ≠ 0)
    (precision : t+(N.log2+1)*(2*(k-1)) < E)
    (cert : ¬((2^(t+1) : ℕ):ℤ) ∣
      (hankel k (fun n => observed a C b (z+2*h*n))).det) :
    ∃ ns : List ℕ, ns.length ≤ 2*(k-1) ∧ (∀ n ∈ ns, n ≤ N) ∧
      ∀ n ≤ N, k*E ≤ z+2*h*n → observed a C b (z+2*h*n) = 0 → n ∈ ns := by
  let f := Int.castRingHom (ZMod (2^E))
  let low := ZMod.castHom (pow_dvd_pow 2 (by omega : t+1 ≤ E)) (ZMod (2^(t+1)))
  let y := fun n => observed a C b (z+2*h*n)
  have orig (n : ℕ) : observed (a.map f) (reduceMatrix (2^E) C) (b.map f) (z+2*h*n) =
      f (y n) := (integer_map_observation f a C b _).symm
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
  refine ⟨tail,size,bounds,fun n hn late zero => cover n hn late ?_⟩
  rw [orig,show y n=0 from zero,map_zero]

/-- This is the sparse leaf used in the quantitative recursion. A prefix
zero yields an exact witness; if the prefix has no zero, the tail alone
covers every remaining true zero. -/
theorem regular_short_cover {k : ℕ} (C : Matrix (Fin k) (Fin k) ℤ)
    (a : Matrix (Fin 1) (Fin k) ℤ) (b : Matrix (Fin k) (Fin 1) ℤ) (z N : ℕ)
    (survives : (reduceMatrix 2 C)^k ≠ 0) :
    let h := binaryPeriod (reduceMatrix 2 C)
    let y := fun n => observed a C b (z+2*h*n)
    (hankel k y).det ≠ 0 → WindowOutcome y N (2*(k-1)) := by
  intro h y nz
  let Δ := (hankel k y).det
  let t := Δ.natAbs.log2
  let E := t+(N.log2+1)*(2*(k-1))+1
  obtain ⟨positive,_,per⟩ := binaryPeriod_spec (reduceMatrix 2 C)
  have seed : (reduceMatrix 2 C)^(k*h) ≠ 0 := by
    intro gone
    have identity := (periodic_seed _ k h positive per).2
    rw [gone,mul_zero] at identity
    exact survives identity.symm
  have cert : ¬((2^(t+1):ℕ):ℤ) ∣ Δ := by
    intro divides
    have ab := Int.natAbs_dvd_natAbs.mpr divides
    simp only [Int.natAbs_natCast] at ab
    exact (Nat.lt_log2_self (n := Δ.natAbs)).not_ge
      (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) ab)
  have factE : 0 < E := by dsimp [E]; omega
  have : Fact (1 < 2^E) := ⟨Nat.one_lt_pow (by omega) (by decide)⟩
  have : Fact (1 < 2^(t+1)) := ⟨Nat.one_lt_pow (by omega) (by decide)⟩
  let count := min (N+1) (k*E)
  cases hp : zeroPrefix y count with
  | cons m ms =>
    have mem : m ∈ zeroPrefix y count := by rw [hp]; simp
    obtain ⟨hm,zero⟩ := (zeroPrefix_spec y count m).mp mem
    exact Or.inl ⟨m,by dsimp [count] at hm; omega,zero⟩
  | nil =>
    obtain ⟨ns,size,bounds,cover⟩ := integer_tail_cover (E := E) (t := t)
      C a b h E z N positive (Nat.le_of_lt Nat.lt_two_pow_self) per seed
      (by dsimp [E]; omega) cert
    refine Or.inr ⟨ns,size,bounds,fun n hn zero => cover n hn ?_ zero⟩
    by_contra! early
    have stride : n ≤ 2*h*n := by
      simpa using Nat.mul_le_mul_right n (show 1 ≤ 2*h by omega)
    have member := (zeroPrefix_spec y count n).mpr
      ⟨by dsimp [count]; omega,zero⟩
    rw [hp] at member
    simp at member

namespace ResidueTree

theorem within_mono (tree : ResidueTree) (s H H' : ℕ)
    (h : tree.Within s H) (le : H ≤ H') : tree.Within s H' := by
  induction tree generalizing s with
  | empty => trivial
  | leaf xs => exact h.trans le
  | split b child ih => exact ⟨h.1.trans le,fun i => ih i _ (h.2 i)⟩

theorem within_scale (tree : ResidueTree) (s H c : ℕ)
    (h : tree.Within s H) : tree.Within (c*s) (c*H) := by
  induction tree generalizing s with
  | empty => trivial
  | leaf xs => exact Nat.mul_le_mul_left c h
  | split b child ih =>
    refine ⟨Nat.mul_le_mul_left c h.1,fun i => ?_⟩
    simpa only [Nat.mul_assoc] using ih i (s*b) (h.2 i)

theorem fits_mono (tree : ResidueTree) (d D : ℕ)
    (h : tree.Fits d) (le : d ≤ D) : tree.Fits D := by
  induction tree generalizing d D with
  | empty => trivial
  | leaf xs => trivial
  | split b child ih =>
    exact ⟨h.1.trans_le le,fun i => ih i _ _ (h.2 i) (Nat.sub_le_sub_right le 1)⟩

theorem limit_mono (tree : ResidueTree) (k K : ℕ)
    (h : tree.LeafLimit k) (le : k ≤ K) : tree.LeafLimit K := by
  induction tree with
  | empty => trivial
  | leaf xs => exact h.trans le
  | split b child ih => exact fun i => ih i (h i)

theorem checks_congr (tree : ResidueTree) (P Q : ℕ → Prop)
    (h : tree.LeafChecks P) (eq : ∀ n, Q n → P n) : tree.LeafChecks Q := by
  induction tree generalizing P Q with
  | empty => exact fun n hn => h n (eq n hn)
  | leaf xs => exact fun n hn => h n (eq n hn)
  | split b child ih => exact ⟨h.1,fun i => ih i _ _ (h.2 i) (fun j => eq (i.val+b*j))⟩

end ResidueTree

/-- An isolation result is either an exact witness or a certified finite
residue tree. The product and depth bounds constrain the actual tree,
not merely its output list. -/
def TreeOutcome (u : ℕ → ℤ) (N H D K : ℕ) : Prop :=
  (∃ n ≤ N, u n=0) ∨
    ∃ tree : ResidueTree, tree.Within 1 H ∧ tree.Fits D ∧ tree.LeafLimit K ∧
      tree.LeafChecks (fun n => n≤N ∧ u n=0)

theorem TreeOutcome.mono {u : ℕ → ℤ} {N H D K H' D' K' : ℕ}
    (o : TreeOutcome u N H D K) (h : H≤H') (d : D≤D') (k : K≤K') :
    TreeOutcome u N H' D' K' := by
  rcases o with w | ⟨tree,within,fits,limit,checks⟩
  · exact Or.inl w
  · exact Or.inr ⟨tree,tree.within_mono _ _ _ within h,tree.fits_mono _ _ fits d,
      tree.limit_mono _ _ limit k,checks⟩

theorem TreeOutcome.transport {u v : ℕ → ℤ} {N H D K : ℕ}
    (o : TreeOutcome u N H D K) (zeros : ∀ n, u n=0 ↔ v n=0) :
    TreeOutcome v N H D K := by
  rcases o with ⟨n,hn,hz⟩ | ⟨tree,within,fits,limit,checks⟩
  · exact Or.inl ⟨n,hn,(zeros n).mp hz⟩
  · exact Or.inr ⟨tree,within,fits,limit,tree.checks_congr _ _ checks
      (fun n h => ⟨h.1,(zeros n).mpr h.2⟩)⟩

theorem TreeOutcome.ofWindow {u : ℕ → ℤ} {N K : ℕ} (o : WindowOutcome u N K) :
    TreeOutcome u N 1 0 K := by
  rcases o with w | ⟨ns,len,_,cover⟩
  · exact Or.inl w
  · exact Or.inr ⟨.leaf ns,le_rfl,trivial,len,fun n h => cover n h.1 h.2⟩

/-- A split increases the depth by one and multiplies the path budget
by precisely its nominal stride. Empty windows need no child leaf. -/
theorem tree_phase_assembly (u : ℕ → ℤ) (N step H D K : ℕ) (pos : 0<step)
    (hp : 0<H)
    (children : ∀ z : Fin step, z.val≤N →
      TreeOutcome (fun j => u (z.val+step*j)) (phaseWindow N step z.val) H D K) :
    TreeOutcome u N (step*H) (D+1) K := by
  classical
  -- Select one of the supplied child results first. The branch below
  -- inspects only these finite tags, never the original zero predicate
  -- over the whole query interval.
  let W (z : Fin step) := {j : ℕ // z.val+step*j≤N ∧ u (z.val+step*j)=0}
  let T (z : Fin step) := {tree : ResidueTree // tree.Within 1 H ∧
    tree.Fits D ∧ tree.LeafLimit K ∧
    tree.LeafChecks (fun j => z.val+step*j≤N ∧ u (z.val+step*j)=0)}
  have result (z : Fin step) : Nonempty (Sum (W z) (T z)) := by
    by_cases hz : z.val≤N
    · rcases children z hz with ⟨j,hj,zero⟩ | ⟨tree,within,fits,limit,checks⟩
      · exact ⟨Sum.inl ⟨j,phase_index_bound N step z.val j pos hz hj,zero⟩⟩
      · refine ⟨Sum.inr ⟨tree,within,fits,limit,tree.checks_congr _ _ checks ?_⟩⟩
        intro j hj
        refine ⟨?_,hj.2⟩
        unfold phaseWindow
        apply (Nat.le_div_iff_mul_le pos).mpr
        rw [Nat.mul_comm]
        omega
    · exact ⟨Sum.inr ⟨.empty,trivial,trivial,trivial,fun j hj => hz (by omega)⟩⟩
  let pick (z : Fin step) : Sum (W z) (T z) := Classical.choice (result z)
  by_cases hit : ∃ z : Fin step, ∃ j : W z, pick z=Sum.inl j
  · obtain ⟨z,j,_⟩ := hit
    exact Or.inl ⟨z.val+step*j.val,j.property.1,j.property.2⟩
  · have right (z : Fin step) : Nonempty (T z) := by
      cases eq : pick z with
      | inl j => exact (hit ⟨z,j,eq⟩).elim
      | inr tree => exact ⟨tree⟩
    let chosen (z : Fin step) := Classical.choice (right z)
    let tree (z : Fin step) := (chosen z).val
    have cert (z : Fin step) := (chosen z).property
    refine Or.inr ⟨.split step tree,?_,?_,?_,?_⟩
    · refine ⟨Nat.succ_le_of_lt (Nat.mul_pos pos hp),fun i => ?_⟩
      simpa only [Nat.mul_one,one_mul] using (tree i).within_scale 1 H step (cert i).1
    · exact ⟨by omega,fun i => by simpa using (cert i).2.1⟩
    · exact fun i => (cert i).2.2.1
    · exact ⟨pos,fun i => (cert i).2.2.2⟩

/-- Explicit coarse path budget, before amortizing valuation layers. -/
def coarseStride (d : ℕ) : ℕ := 2^(d*(d+2))

theorem coarseStride_pos (d : ℕ) : 0<coarseStride d := by
  unfold coarseStride
  positivity

theorem coarseStride_mono {r d : ℕ} (h : r≤d) : coarseStride r≤coarseStride d :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul h (Nat.add_le_add_right h 2))

theorem coarseStride_succ (k : ℕ) :
    coarseStride (k+1)=2^(2*k+3)*coarseStride k := by
  unfold coarseStride
  rw [←pow_add]
  congr 1
  ring

theorem stride_local_bound (k t h : ℕ) (ht : t≤k+1) (hh : h≤2^(k+1)) :
    t*(2*h)*coarseStride k ≤ coarseStride (k+1) := by
  have tk : t≤2^(k+1) := ht.trans (Nat.le_of_lt Nat.lt_two_pow_self)
  rw [coarseStride_succ]
  apply Nat.mul_le_mul_right
  calc
    t*(2*h) ≤ 2^(k+1)*(2*2^(k+1)) :=
      Nat.mul_le_mul tk (Nat.mul_le_mul_left 2 hh)
    _ = 2^(2*k+3) := by rw [←pow_succ',←pow_add]; congr 1; omega

/-- Strict descent now gives a uniform bound on the actual residue tree.
No determinant-height or executable bit-cost claim is made here. -/
theorem recurrence_tree_coarse : ∀ (d : ℕ) (u : ℕ → ℤ) (a : Fin d → ℤ),
    (∀ n, u (n+d)=∑ i, a i*u (n+i.val)) → ∀ N,
    TreeOutcome u N (coarseStride d) (2*d) (2*d) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro u a law N
    cases d with
    | zero =>
      exact Or.inl ⟨0,Nat.zero_le _,by simpa using law 0⟩
    | succ k =>
      by_cases live : ∃ i, a i≠0
      · obtain ⟨S⟩ := slopeData_exists a live
        let t := S.t
        let H := coarseStride k
        have hp := coarseStride_pos k
        let Q := 2^(k+2)*H
        have qp : 0<Q := by dsimp [Q]; positivity
        have each (r : Fin t) (hr : r.val≤N) :
            TreeOutcome (fun j => u (r.val+t*j)) (phaseWindow N t r.val)
              Q (2*k+1) (2*(k+1)) := by
          let C := S.matrix r.val
          let a' := firstRow k
          let b' := S.state u r.val
          let y := observed a' C b'
          let W := phaseWindow N t r.val
          let h := binaryPeriod (reduceMatrix 2 C)
          let step := 2*h
          obtain ⟨positive,bound,_⟩ := binaryPeriod_spec (reduceMatrix 2 C)
          have hb : h≤2^(k+1) := bound.trans
            (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))
          have sp : 0<step := by dsimp [step,h]; omega
          have subout (z : Fin step) (hz : z.val≤W) :
              TreeOutcome (fun j => y (z.val+step*j)) (phaseWindow W step z.val)
                H (2*k) (2*(k+1)) := by
            let v := fun j => y (z.val+step*j)
            let M := phaseWindow W step z.val
            by_cases singular : (hankel (k+1) v).det=0
            · obtain ⟨m,hm,c,rec⟩ := singular_integer_phase_drop a' C b' z.val step singular
              have out := ih m hm v c rec M
              exact out.mono (coarseStride_mono (by omega))
                (Nat.mul_le_mul_left 2 (by omega)) (Nat.mul_le_mul_left 2 (by omega))
            · have out := regular_short_cover C a' b' z.val M (S.survives r.val) singular
              exact (TreeOutcome.ofWindow out).mono (by omega) (Nat.zero_le _) (by omega)
          have out := tree_phase_assembly y W step H (2*k) (2*(k+1)) sp hp subout
          have stepBound : step*H≤Q := by
            dsimp [step,Q]
            rw [pow_succ']
            exact Nat.mul_le_mul_right H (Nat.mul_le_mul_left 2 hb)
          exact (out.mono stepBound le_rfl le_rfl).transport (S.phase_zeros u law r.val)
        have out := tree_phase_assembly u N t Q (2*k+1) (2*(k+1)) S.positive qp each
        have cap : t*Q≤coarseStride (k+1) := by
          dsimp [Q,H]
          rw [pow_succ',←Nat.mul_assoc]
          exact stride_local_bound k t (2^(k+1)) S.denominator le_rfl
        exact out.mono cap (by omega) le_rfl
      · have zero (i : Fin (k+1)) : a i=0 := by
          by_contra h
          exact live ⟨i,h⟩
        have out := zero_feedback_outcome a u law zero N
        exact (TreeOutcome.ofWindow out).mono (by have := coarseStride_pos (k+1); omega)
          (Nat.zero_le _) (by omega)

/-- Quantitative bounded-query theorem: a witness or an actual certified
tree with explicit leaf, vertex and output bounds. -/
theorem recurrence_sparse_coarse {d : ℕ} (u : ℕ → ℤ) (a : Fin d → ℤ)
    (law : ∀ n, u (n+d)=∑ i, a i*u (n+i.val)) (N : ℕ) :
    (∃ n≤N, u n=0) ∨ ∃ tree : ResidueTree,
      tree.leaves≤coarseStride d ∧ tree.vertices≤(2*d+1)*coarseStride d ∧
      let ns := tree.candidates.filter (· ≤ N)
      ns.length≤2*d*coarseStride d ∧ (∀ n∈ns, n≤N) ∧
      ∀ n≤N, u n=0 → n∈ns := by
  rcases recurrence_tree_coarse d u a law N with w | ⟨tree,within,fits,limit,checks⟩
  · exact Or.inl w
  · have leaves := tree.leaf_budget 1 (coarseStride d) within
    have vertices := tree.vertex_budget 1 (coarseStride d) (2*d) within fits
    obtain ⟨bounds,cover,len⟩ := tree.bounded_candidates u N (coarseStride d) (2*d) checks within limit
    exact Or.inr ⟨tree,by simpa using leaves,by simpa using vertices,len,bounds,cover⟩

end SkolemIsolation
