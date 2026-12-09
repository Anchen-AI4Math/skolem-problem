# Formalization checkpoint — minimum order and phase assembly

Proof-source candidate, awaiting Lean kernel checking against the pinned Lean/Mathlib versions. Do not count these files as verified results until the build and axiom audit succeed.

- MinimumOrder.lean: rectangular Hankel rank obstruction, strict integral descent composed by strong induction, finite descending determinant scan, minimality, exact coefficient recovery, locality to the first 2k observations.
- PhaseAssembly.lean: correct inclusive phase window, original-index lifting and coverage, exact-witness alternative for zero branches, list cardinality, binary phase assembly with explicit lower-order solver and precision obligations, interface to one-sided random decision.
- FormalizationAudit.lean: transitive axiom reporting for the new endpoints.
- The new modules are included in the default Lake build.

The definitions using classical choice/determinants are mathematical specifications, not yet verified bit-time implementations. Fractional-slope normalization, full recursive closure, amortized stride and bit-cost bounds, and the separate paper propositions remain open. No external short-witness assertion is assumed here.

Run from formal/: lake exe cache get; lake build; lake env lean FormalizationAudit.lean. Inspect each printed axiom list for nonstandard axioms or sorryAx.

## Integer normalization bridge

NormalizationBridge.lean constructs the integral time-dependent companion using a certified slope and exact powers-of-two coefficient factorization. The lattice invariant identifies every weighted state coordinate with the corresponding original recurrence term, using a single common positive scaling factor. Periodicity then represents each normalized phase by an integer matrix power. The phase zero equivalence and reduction of the actual matrix modulo two connect this construction to ResidualFace.lean; the attained face supplies the nonzero stable-component premise of the binary phase theorem. These additions are proof-source candidates pending kernel checking. Still required: construct the minimum rational slope from arbitrary input coefficients, close the recursion with a global precision/candidate budget, and prove the executable bit bounds.

## Slope selection from arbitrary input

SlopeSelection.lean proves the existence of dyadic coefficient data, selects a minimum rational slope and reduces its denominator using gcd, proves the denominator is bounded by the recurrence order and the face is attained, and packages the phase zero equivalence and nonzero stable component for any nonzero feedback. It also covers all-zero feedback separately and lifts phase outcomes back to original indices. The selection is an existence specification pending executable refinement and kernel acceptance. The remaining principal correctness obligation is to compose the normalization and binary-phase steps with strict recursive descent; uniform size and time bounds remain separate.

## Global correctness tree

GlobalIsolation.lean introduces an inductive finite isolation plan with explicit regular leaves, exact witnesses, finite phase partitions and zero-equivalence transports. Strong induction strictly lowers the recurrence order on singular matrix phases and composes normalization and binary phase partitions. The soundness target gives a per-input, window-independent affine bound in the binary length of N. This is a specification-level proof tree, not the paper’s uniform FPT or executable algorithm: the plan constants are coarse and still need the amortized stride/height and bit-cost proofs. The module is pending kernel validation.

## Verified baseline (2026-12-09)

PR CI run [48265865188](https://github.com/Anchen-AI4Math/skolem-problem/actions/runs/48265865188) successfully built all five new proof modules and audited fifteen theorem endpoints, each using only `propext`, `Classical.choice`, `Quot.sound`. This supersedes the earlier pending-kernel status for those modules.

## Coarse uniform residue-tree bound

`UniformIsolation.lean` separates exact short-prefix checks from modular tail candidates, constructs a finite residue-tree certificate by strict order descent, and targets an explicit path product of `2^(d*(d+2))`, depth `2*d`, at most that many leaves, and a candidate bound `2*d*2^(d*(d+2))`. This is a proof-source candidate pending CI. The bound concerns the produced certificate and its candidate list, not the executable bit-time complexity. The valuation-layer amortization needed for the paper's sharper single-exponential bound remains open.

## Arithmetic amortization interface

`StrideAmortization.lean` charges each valuation layer at most `8^weight`, applies the existing cyclotomic collision bound to earlier repeated dyadic strides, and derives the arithmetic path cap `16*d^4*8^d` and resulting tree budgets. The spectral path-accounting invariant (that each actual step is classified and charged with total layer mass at most d, with collision witnesses in fields of degree at most d²) is still required. This is a proof-source candidate awaiting CI, not a verification of the unconditional single-exponential result.

UniformIsolation compiled successfully in CI run [48290660792](https://github.com/Anchen-AI4Math/skolem-problem/actions/runs/48290660792). That run failed only on the arithmetic charge module's power rewrite, corrected in the subsequent commit; the combined audit must still pass.

## Executable slope selection

`ExecutableSlope.lean` replaces the existential dyadic decomposition and minimum-ratio choice with a bounded greatest-exponent scan, exact integer division, a finite deterministic minimum of the nonzero coefficient scores, and gcd reduction. `computeSlopeData` returns certified normalization data (or none exactly for an all-zero coefficient vector). Its data fields are defined without `Classical.choice`; Lean compilation is pending. This does not yet certify the bit cost of the integer/rational operations or replace the remaining choices in the full recursive solver.

CI run [48291041698](https://github.com/Anchen-AI4Math/skolem-problem/actions/runs/48291041698) successfully built the coarse uniform and arithmetic amortization modules and audited 24 endpoints using only standard Lean axioms. The subsequent executable-slope changes integrate `computeSlopeData` into the quantitative recurrence-tree induction and add six executable regression guards, including negative, zero and fractional-slope cases. The newer changes require their own CI verification.
