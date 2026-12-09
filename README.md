# Bounded Skolem: dyadic candidate isolation

**Dyadic candidate isolation for Bounded Skolem and effective modular zero covers**

Yuxuan Xu · Wuhan University · [ORCID](https://orcid.org/0009-0001-8760-5277)

- [Preprint v2 on Zenodo · DOI 10.5281/zenodo.24992789](https://doi.org/10.5281/zenodo.24992789)
- [Original alphaXiv publication · AI Track](https://www.alphaxiv.org/abs/2612.dyadic-isolation-bounded-skolem-modular-zeros)
- [Lean and source snapshot linked from alphaXiv](https://github.com/Anchen-AI4Math/skolem-problem/tree/1a7e35d1fcc8325cd5a0e5d4928e73813f6cef0f)

The Lean files formalize component lemmas. The end-to-end bit-complexity argument is presented in the manuscript and has not undergone independent peer review. The extension to unbounded Skolem is conditional.

## Build the current Lean proofs

With Elan installed, run these commands from the repository root. The project pins both Lean and mathlib.

```sh
cd formal
lake exe cache get
lake build
```

For an integer matrix phase with a surviving component modulo two, the Lean development proves that a singular initial Hankel matrix yields a strictly lower-order integer recurrence. A nonsingular phase admits a bounded candidate list covering all zeros in the window. The development also verifies exact coefficient recovery by Cramer's rule and bounds the sizes of the determinants. The full algorithm's bit-time bound remains open in Lean.

- [Integer phase alternatives](formal/EffectiveDegree.lean)
- [Integral recurrence descent](formal/IntegralDescent.lean)
- [Hankel coefficient recovery and determinant bounds](formal/HankelRecovery.lean)
- [Theorem dependencies and remaining obligations](THEOREM_DAG.md)
