# Formalization checkpoint — minimum order and phase assembly

Proof-source candidate, awaiting Lean kernel checking against the pinned Lean/Mathlib versions. Do not count these files as verified results until the build and axiom audit succeed.

- MinimumOrder.lean: rectangular Hankel rank obstruction, strict integral descent composed by strong induction, finite descending determinant scan, minimality, exact coefficient recovery, locality to the first 2k observations.
- PhaseAssembly.lean: correct inclusive phase window, original-index lifting and coverage, exact-witness alternative for zero branches, list cardinality, binary phase assembly with explicit lower-order solver and precision obligations, interface to one-sided random decision.
- FormalizationAudit.lean: transitive axiom reporting for the new endpoints.
- The new modules are included in the default Lake build.

The definitions using classical choice/determinants are mathematical specifications, not yet verified bit-time implementations. Fractional-slope normalization, full recursive closure, amortized stride and bit-cost bounds, and the separate paper propositions remain open. No external short-witness assertion is assumed here.

Run from formal/: lake exe cache get; lake build; lake env lean FormalizationAudit.lean. Inspect each printed axiom list for nonstandard axioms or sorryAx.
