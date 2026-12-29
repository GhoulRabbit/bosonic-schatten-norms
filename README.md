# Thermal maximizers and strong multiplicativity for bosonic Gaussian channels

Zirun Nie · Qiuzhen College, Tsinghua University · 27 December 2026 · Version 4.0

[Paper, 99 pages](paper.pdf) · [Source](paper.tex) · [Research page](https://ghoulrabbit.github.io/bosonic-schatten-norms/) · [v4.0](https://github.com/GhoulRabbit/bosonic-schatten-norms/tree/v4.0) · [v3.0](https://github.com/GhoulRabbit/bosonic-schatten-norms/tree/v3.0) · [v2.0](https://github.com/GhoulRabbit/bosonic-schatten-norms/tree/v2.0) · [v1.0](https://github.com/GhoulRabbit/bosonic-schatten-norms/tree/v1.0) · [Lean verification](lean/README.md)

**Lean 4.37.1.** [`lean-v4.37.1`](https://github.com/GhoulRabbit/bosonic-schatten-norms/tree/lean-v4.37.1) fixes the proof files and toolchain for this check. See [build instructions](lean/README.md) and the [Lean 4.19.0 snapshot](https://github.com/GhoulRabbit/bosonic-schatten-norms/tree/429cd82e2a8177f6417955c05974b8990b3845b2). The manuscript remains at version 4.0. Its statements and the scope of the formalization are unchanged. Historical checksums and version-specific scripts apply to the original snapshot.

## Attainment and sharp stability

Which inputs attain the Schatten norm of a bosonic Gaussian channel?

For 1 ≤ p < q ≤ ∞ the norm is finite and attained exactly under two conditions. The real noise kernel is symplectic. The gain kernel is zero for p > 1 and symplectic for p = 1. In suitable coordinates every maximizing state is a tensor product of an arbitrary state on discarded modes, a pure state on identity modes and a displacement of one centered Gaussian state on the rest.

With injective gain and positive definite real noise, all joint maximizers factor even with an arbitrary nonzero bounded completely positive map between separable trace classes of finite induced norm. Maximizing sequences are compact up to displacements and passage to a subsequence for matrix partners. For the channel alone the norm deficit controls distance to the optimal orbit with sharp power max(2,p). At equal orders 1 < p = q < ∞, nonzero attainment occurs precisely for reversible transmission of the whole input.

- [Theorem 1.3](paper.pdf#page=3) covers, in particular, the attenuator and amplifier families of [C18](https://openquantumproblems.com/p/C18).
- [Theorem 1.4](paper.pdf#page=4) separates noiseless modes from unpaired transmitted quadratures. [Lemma 13.1](paper.pdf#page=54) gives a scalar compression principle for general completely positive maps.
- [Theorems 13.2 and 13.3](paper.pdf#page=59) treat arbitrary gains at trace input and the equal-order norm.
- [Theorem 15.1](paper.pdf#page=76) gives the global stability bound. [Proposition 15.7](paper.pdf#page=87) identifies the intervals of limiting ratios.

## Gaussian inputs and strong multiplicativity

Can entangling the input of a bosonic Gaussian channel with that of a second channel increase the joint Schatten norm ratio? We prove that product inputs suffice, even if the second map is an arbitrary nonzero bounded completely positive map between trace classes on separable Hilbert spaces.

For every finite-mode bosonic Gaussian channel Φ and every 1 ≤ p, q ≤ ∞, the supremum of the output q-norm divided by the input p-norm can be taken over Gaussian states. When p = 1, pure Gaussian states suffice. There is no energy constraint and a supremum need not be attained.

$$
\|\Phi\otimes\Omega\|_{p\to q} = \|\Phi\|_{p\to q}\,\|\Omega\|_{p\to q}.
$$

For every finite-dimensional partner channel, minimum output Rényi entropies are additive at all orders from one to infinity, including the von Neumann entropy. The passage to order one uses a uniform estimate on thermal states that is independent of their mean energies.

## Product tests and covariance order

The proof combines two systems of inner products. One comes from the covariance of the Gaussian kernel, the other from the second variation at an unrestricted optimizer. Tensoring the corresponding isometries allows four inequalities to act on the same vectors. Together they force the number-basis recurrences that separate the Gaussian and auxiliary factors.

[Theorem 1.5](paper.pdf#page=5) treats positive Gaussian kernels tested against products of positive operators of unit Schatten norm. The orders satisfy either 1/sᵢ + 1/sⱼ ≥ 1 for all distinct i, j or ∑ᵢ 1/sᵢ ≤ 1. Every pair of orders belongs to one of these regions. The optimal value multiplies under tensoring with any positive trace-class kernel on auxiliary spaces.

[Theorem 8.1](paper.pdf#page=22) characterizes the corresponding weighted Hölder inequalities by a comparison between the joint covariance and the direct sum of the covariances of the normalized marginal powers. When the comparison fails, the best constant is infinite.

[Theorem 9.1](paper.pdf#page=25) classifies completely positive maps that take Gaussian inputs to multiples of Gaussian states. A map with one fixed normalized output can have a strictly smaller Gaussian supremum. The example uses a faithful effect.

## Earlier work and version history

The comparison of reciprocal secants is due to [Yonglong Li, Theorem 7](https://arxiv.org/abs/2612.28990). His sharp convolution theorem also yields the identical-channel case of [De Palma et al., Conjecture V.4](https://arxiv.org/abs/1803.02360), discussed in [C18](https://openquantumproblems.com/p/C18). [Gao and Adesso](https://arxiv.org/abs/2611.33955) obtained Gaussian optimality at p = 1 and the product formula for Gaussian partners.

[Version 1.0](https://github.com/GhoulRabbit/bosonic-schatten-norms/tree/v1.0), dated 19 December 2026, treated products of thermal channels with arbitrary partners for 1 < p ≤ 2 ≤ q < ∞ and p < q. The [appendix](paper.pdf#page=90) preserves the independent qubit proof. The [temperature argument](paper.pdf#page=27) also gives the sharp intermediate exponent for attenuation followed by amplification.

[Wren Aquila](https://github.com/wrenaquila7-sys/papers/blob/3fde78966036f825233eda3e36d8ea138c38f40d/papers/new-gaussian-channel-norms/main.pdf) gives the general norm and product formulas in a preprint of 20 December 2026, between the first and second versions here. [Yi Yu](https://doi.org/10.5281/zenodo.25509995) treats equality for entanglement-breaking channels and on an integer grid. [Table 1](paper.pdf#page=7) compares the precise hypotheses of earlier results.

[Version 2.0](https://github.com/GhoulRabbit/bosonic-schatten-norms/tree/v2.0), dated 23 December 2026, gives a proof of the general norm and product formulas. [Version 3.0](https://github.com/GhoulRabbit/bosonic-schatten-norms/tree/v3.0), dated 27 December, adds equality for invertible gain, positive definite noise, interior orders and matrix partners. Version 4.0 includes both and gives the classification and stability results above.

## Verification

Versions 2.0, 3.0 and 4.0 of the paper shipped with the same 13 Lean source files and four Python checks. The port to Lean 4.37.1 updates six of the Lean files and leaves the four Python checks unchanged. Sections 11–15 are proved on paper.

The Lean proofs verify the comparison under explicit spectral and Gram hypotheses, consequences of the number-basis recurrences and selected matrix identities. The construction of the hypotheses and the analytic arguments for the channel theorems are in the paper.

See the [Lean 4.37.1 instructions](lean/README.md) and [recorded results](lean/verification-4.37.1.json). Compile paper.tex with XeLaTeX, Times New Roman and TeX Gyre Termes Math. From a clean directory run XeLaTeX three times to stabilize the references.

Run the following from the repository root with assertions enabled. The first two scripts use standard Python. The last two also require NumPy, tested with version 2.3.5.

~~~sh
python check.py
python secants.py
python gram_tests.py
python pairings.py
~~~

The [expected output](checks.txt) includes exact tests of the one-mode formulas, spin weights and divided differences, followed by numerical Gram, Choi and ladder tests. The [Original checksums](https://github.com/GhoulRabbit/bosonic-schatten-norms/blob/429cd82e2a8177f6417955c05974b8990b3845b2/SHA256SUMS) records the SHA-256 hashes of the files.

## 玻色高斯信道的最优输入与最小输出熵

玻色高斯信道和另一条信道一起使用时，让两端的输入纠缠起来，能提高输出与输入的 Schatten 范数之比吗？对任意有限模玻色高斯信道，联合最优值恰好等于各自最优值的乘积，两个指数都可以从 1 取到无穷大。另一端甚至可以是迹类之间任意非零有界完全正映射。单独优化高斯信道时，在高斯态中取上确界就够了。由此得到高斯信道与任意有限维量子信道的最小输出熵可加性。

对任意有限模式的玻色高斯信道和 1 ≤ p < q ≤ ∞，第四版判定范数何时有限且能达到，并列出全部最优算子。实噪声核须为辛子空间。增益核在 p > 1 时须为零，在 p = 1 时须为辛子空间。这些条件合起来也充分。另给出有限等阶的取等判据、严格增阶时的直积分解和正定噪声下的尖锐稳定性估计。

## Citation

Zirun Nie (2026). Thermal maximizers and strong multiplicativity for bosonic Gaussian channels. Version 4.0, 27 December 2026. https://github.com/GhoulRabbit/bosonic-schatten-norms/tree/v4.0

## Acknowledgment

I asked for explicit proofs and reproducible checks. In revising the earlier paper I asked for the different ranges of the norm and equality theorems to be made explicit and for the strongest extension consistent with the original results. This led to a separate study of arbitrary gains, trace endpoints, the geometry of singular noise and stability. Astra, an AI assistant from OpenAI, identified the problem, compared the literature, developed the proofs and wrote the manuscript and verification programs.
