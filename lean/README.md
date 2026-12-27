# Formal proofs for Gaussian optimization

The Lean files accompany [version 4.0 of the paper](../paper.pdf) and check several steps in the proofs. The proof modules are unchanged from version 2.0. The classification, compactness, singular cases and stability results in Sections 11–15 are analytic proofs. The channel optimization and multiplicativity theorems as a whole are proved in the paper. Section 16 describes the scope of the formalization.

## Rebuilding the proofs

Use Lean 4.19.0 and mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b`. With elan, Git and Python 3.11 or later on the path, run the following in this directory.

```sh
lake update
lake exe cache get
lake env python verify.py --jobs 2 --report my-verification.txt
```

Alternatively, provide the matching dependency builds on `LEAN_PATH` and pass the Lean executable with `--lean`. The verifier copies the local sources to a fresh directory, builds all modules with warnings as errors and audits the named declarations with `#print axioms`. The ordinary library build is `lake build GaussianOpt`.

The [verification record](verification.txt) includes source hashes for the twelve proof modules and [aggregate import](GaussianOpt.lean). The 74 named theorems and lemmas and 41 named definitions, structures and types, including abbreviations, depend only on subsets of `propext`, `Classical.choice` and `Quot.sound`. Automatically generated declarations are outside this count.

## The comparison argument

* [Forms](GaussianOpt/Forms.lean) and [Variational](GaussianOpt/Variational.lean) describe real inner product spaces, paired linear maps and quadratic forms. `Spectrum.of_stationary` derives the variational representation by completing the square given its stationary point and value identities.
* [Comparison](GaussianOpt/Comparison.lean) and [Lifting](GaussianOpt/Lifting.lean) prove the comparison of quadratic forms in Section 3. For the case with an order above two, the implication for reciprocal secants attributed to Li in the paper is an explicit hypothesis.
* [Forcing](GaussianOpt/Forcing.lean) and [Uniqueness](GaussianOpt/Uniqueness.lean) prove the fixed-point conclusion in Section 5. The main entry is `GaussianOpt.comparison_system`. Its inputs specify the spectral identities, isometric lifts with row bounds, off-diagonal Gram products with positive margin and the fixed-point equation. Its conclusion is that all components vanish.

## Matrix identities and number states

* [Powers](GaussianOpt/Powers.lean), [Faces](GaussianOpt/Faces.lean) and [Entries](GaussianOpt/Entries.lean) treat real divided differences, complementary exponents and the identity for the ladder entries, including coincident arguments.
* [Mode](GaussianOpt/Mode.lean) checks the cancellation in a mode row. [Fock](GaussianOpt/Fock.lean) proves the consequence of the two number-basis recurrences for any finite number of modes with auxiliary blocks. See `fock_blocks` and `blocks_of_zero`.
* [Choi](GaussianOpt/Choi.lean) proves finite matrix pairings including the input transposes used in Sections 7 and 8.

The passage from a Gaussian covariance and the second variation at an optimizer to the comparison data, the operator domains and the infinite-dimensional limit arguments are treated analytically in the paper.
