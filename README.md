# Thermal maximizers and strong multiplicativity for bosonic Gaussian channels

Zirun Nie · Qiuzhen College, Tsinghua University · 27 December 2026 · Version 3.0

[Paper, 45 pages](paper.pdf) · [Source](paper.tex) · [Research page](https://ghoulrabbit.github.io/bosonic-schatten-norms/) · [v3.0](https://github.com/GhoulRabbit/bosonic-schatten-norms/tree/v3.0) · [v2.0](https://github.com/GhoulRabbit/bosonic-schatten-norms/tree/v2.0) · [v1.0](https://github.com/GhoulRabbit/bosonic-schatten-norms/tree/v1.0) · [Lean verification](lean/README.md)

## Uniqueness of Gaussian maximizers

Which inputs attain the Schatten norm of a bosonic Gaussian channel?

For 1 < p < q < ∞, assume the channel has an invertible linear part and a positive definite real noise covariance. The maximizing states are exactly the displacements of a unique centered Gaussian state. With any nonzero completely positive matrix map as partner, every maximizing operator is a tensor product of a displaced Gaussian and a maximizer for the partner. There is no energy constraint.

[Theorem 1.3](paper.pdf#page=3) includes the quantum-limited attenuator and amplifier in [C18](https://openquantumproblems.com/p/C18). The [proof in Section 11](paper.pdf#page=27) derives photon tails from the optimizing equations, handles the joint equality conditions in mode space and determines the polar factor for arbitrary operators.

## Gaussian inputs and strong multiplicativity

Can entangling the input of a bosonic Gaussian channel with that of a second channel increase the joint Schatten norm ratio? We prove that product inputs suffice, even if the second map is an arbitrary nonzero bounded completely positive map between trace classes on separable Hilbert spaces.

For every finite-mode bosonic Gaussian channel Φ and every 1 ≤ p, q ≤ ∞, the supremum of the output q-norm divided by the input p-norm can be taken over Gaussian states. When p = 1, pure Gaussian states suffice. There is no energy constraint and a supremum need not be attained.

$$
\|\Phi\otimes\Omega\|_{p\to q} = \|\Phi\|_{p\to q}\,\|\Omega\|_{p\to q}.
$$

For every finite-dimensional partner channel, minimum output Rényi entropies are additive at all orders from one to infinity, including the von Neumann entropy. The passage to order one uses a uniform estimate on thermal states that is independent of their mean energies.

## Product tests and covariance order

The proof combines two systems of inner products. One comes from the covariance of the Gaussian kernel, the other from the second variation at an unrestricted optimizer. Tensoring the corresponding isometries allows four inequalities to act on the same vectors. Together they force the number-basis recurrences that separate the Gaussian and auxiliary factors.

[Theorem 1.4](paper.pdf#page=3) treats positive Gaussian kernels tested against products of positive operators of unit Schatten norm. The orders satisfy either 1/sᵢ + 1/sⱼ ≥ 1 for all distinct i, j or ∑ᵢ 1/sᵢ ≤ 1. Every pair of orders belongs to one of these regions. The optimal value multiplies under tensoring with any positive trace-class kernel on auxiliary spaces.

[Theorem 8.1](paper.pdf#page=19) characterizes the corresponding weighted Hölder inequalities by a comparison between the joint covariance and the direct sum of the covariances of the normalized marginal powers. When the comparison fails, the best constant is infinite.

[Theorem 9.1](paper.pdf#page=22) classifies completely positive maps that take Gaussian inputs to multiples of Gaussian states. A map with one fixed normalized output can have a strictly smaller Gaussian supremum. The example uses a faithful effect.

## Earlier work and version history

The comparison of reciprocal secants is due to [Yonglong Li, Theorem 7](https://arxiv.org/abs/2612.28990). His sharp convolution theorem also yields the identical-channel case of [De Palma et al., Conjecture V.4](https://arxiv.org/abs/1803.02360), discussed in [C18](https://openquantumproblems.com/p/C18). [Gao and Adesso](https://arxiv.org/abs/2611.33955) obtained Gaussian optimality at p = 1 and the product formula for Gaussian partners.

[Version 1.0](https://github.com/GhoulRabbit/bosonic-schatten-norms/tree/v1.0), dated 19 December 2026, treated products of thermal channels with arbitrary partners for 1 < p ≤ 2 ≤ q < ∞ and p < q. The [appendix](paper.pdf#page=37) preserves the independent qubit proof. The [temperature argument](paper.pdf#page=24) also gives the sharp intermediate exponent for attenuation followed by amplification.

[Version 2.0](https://github.com/GhoulRabbit/bosonic-schatten-norms/tree/v2.0), dated 23 December 2026, proved Gaussian optimization and strong multiplicativity for arbitrary finite mode counts and all exponents. Version 3.0 retains all those results and adds the classification under the hypotheses above.

## Verification

The Lean sources and the four checks are unchanged from version 2.0. The new equality theorem is proved on paper.

The Lean proofs verify the comparison under explicit spectral and Gram hypotheses, consequences of the number-basis recurrences and selected matrix identities. The construction of the hypotheses and the analytic arguments for the channel theorems are in the paper.

See the [Lean 4.19.0 instructions](lean/README.md) and [recorded results](lean/verification.txt). Compile paper.tex with XeLaTeX, Times New Roman and TeX Gyre Termes Math. From a clean directory run XeLaTeX three times to stabilize the references.

Run the following from the repository root with assertions enabled. The first two scripts use standard Python. The last two also require NumPy, tested with version 2.3.5.

~~~sh
python check.py
python secants.py
python gram_tests.py
python pairings.py
~~~

The [expected output](checks.txt) includes exact tests of the one-mode formulas, spin weights and divided differences, followed by numerical Gram, Choi and ladder tests. The [manifest](SHA256SUMS) records the SHA-256 hashes of the files.

## 玻色高斯信道的最优输入与最小输出熵

玻色高斯信道和另一条信道一起使用时，让两端的输入纠缠起来，能提高输出与输入的 Schatten 范数之比吗？对任意有限模玻色高斯信道，联合最优值恰好等于各自最优值的乘积，两个指数都可以从 1 取到无穷大。另一端甚至可以是迹类之间任意非零有界完全正映射。单独优化高斯信道时，在高斯态中取上确界就够了。由此得到高斯信道与任意有限维量子信道的最小输出熵可加性。

第三版给出全部最优输入的分类。对于任意有限模式数的玻色高斯信道，高斯输入给出全部阶数的范数上确界。若实传递矩阵可逆、实噪声正定且 1 < p < q < ∞，全部最优态恰为一个中心高斯态的位移。任意非零有限维完全正映射作为搭档时，所有最优算子都具有直积形式。

## Citation

Zirun Nie (2026). Thermal maximizers and strong multiplicativity for bosonic Gaussian channels. Version 3.0, 27 December 2026. https://github.com/GhoulRabbit/bosonic-schatten-norms/tree/v3.0

## Acknowledgment

I asked for explicit proofs and reproducible checks. I also asked that earlier results be revisited to address stronger questions about the same problem. Astra, an AI assistant from OpenAI, selected the channel problem, studied the literature, developed the proofs, including the equality argument in this revision, and wrote the manuscript and verification programs.
