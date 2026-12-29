# Formal proofs for Gaussian optimization

The Lean files accompany [version 4.0 of the paper](../paper.pdf) and check several steps in the proofs. The port to Lean 4.37.1 adapts six of the 13 modules distributed with versions 2.0 through 4.0 of the paper. All 115 audited declarations retain their original axiom dependencies. The classification, compactness, singular cases and stability results in Sections 11–15 are analytic proofs. The channel optimization and multiplicativity theorems as a whole are proved in the paper. Section 16 describes the scope of the formalization.

[GaussianOpt.lean](GaussianOpt.lean) imports the twelve proof modules.

## Lean 4.37.1

13 source files compiled with 0 warnings. The [record](verification-4.37.1.json) gives the source hashes, build order, warning counts and dependency revisions. The [toolchain](lean-toolchain) and [Lake configuration](lakefile.toml) fix Lean and [mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf).

All 115 axiom sets agree with the Lean 4.19.0 record.

The direct build used the default warning policy. The logs were checked separately for warnings. The earlier scripts and verification records refer to Lean 4.19.0. The current run used direct compilation and separate axiom checks.

From this directory, with Elan, Git and Python 3.11 or later installed, run

```sh
lake update
lake exe cache get
python verify-4.37.1.py
```

The [rebuild script](verify-4.37.1.py) checks the pinned revisions and source hashes, compiles the files in a fresh directory and compares the axiom reports by name. Use `python verify-4.37.1.py --inputs-only` for a source and configuration check without compilation. For the original commands and evidence, check out the [Lean 4.19.0 snapshot](https://github.com/GhoulRabbit/bosonic-schatten-norms/tree/429cd82e2a8177f6417955c05974b8990b3845b2).

## The comparison argument

* [Forms](GaussianOpt/Forms.lean) and [Variational](GaussianOpt/Variational.lean) describe real inner product spaces, paired linear maps and quadratic forms. `Spectrum.of_stationary` derives the variational representation by completing the square given its stationary point and value identities.
* [Comparison](GaussianOpt/Comparison.lean) and [Lifting](GaussianOpt/Lifting.lean) prove the comparison of quadratic forms in Section 3. For the case with an order above two, the implication for reciprocal secants attributed to Li in the paper is an explicit hypothesis.
* [Forcing](GaussianOpt/Forcing.lean) and [Uniqueness](GaussianOpt/Uniqueness.lean) prove the fixed-point conclusion in Section 5. The main entry is `GaussianOpt.comparison_system`. Its inputs specify the spectral identities, isometric lifts with row bounds, off-diagonal Gram products with positive margin and the fixed-point equation. Its conclusion is that all components vanish.

## Matrix identities and number states

* [Powers](GaussianOpt/Powers.lean), [Faces](GaussianOpt/Faces.lean) and [Entries](GaussianOpt/Entries.lean) treat real divided differences, complementary exponents and the identity for the ladder entries, including coincident arguments.
* [Mode](GaussianOpt/Mode.lean) checks the cancellation in a mode row. [Fock](GaussianOpt/Fock.lean) proves the consequence of the two number-basis recurrences for any finite number of modes with auxiliary blocks. See `fock_blocks` and `blocks_of_zero`.
* [Choi](GaussianOpt/Choi.lean) proves finite matrix pairings including the input transposes used in Sections 7 and 8.

The passage from a Gaussian covariance and the second variation at an optimizer to the comparison data, the operator domains and the infinite-dimensional limit arguments are treated analytically in the paper.
