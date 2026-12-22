# Thermal maximizers and strong multiplicativity for bosonic Gaussian channels

Zirun Nie · Qiuzhen College, Tsinghua University · 19 December 2026 · Version 1.0

[Paper](paper.pdf) · [Source](paper.tex) · [Fixed version](https://github.com/GhoulRabbit/bosonic-schatten-norms/tree/v1.0) · [Research page](https://ghoulrabbit.github.io/bosonic-schatten-norms/) · [Checks](check.py)

## Entangled inputs for multimode attenuators

Can entanglement improve the norm of a multimode attenuator?

For 1 < p ≤ 2 ≤ q < ∞ with p < q, the Schatten p to q norm of a tensor product of thermal optical channels is the product of the one-mode norms. A thermal state in each mode is optimal. This holds for distinct attenuators, amplifiers and additive noise channels, even with an arbitrary completely positive partner. In [Conjecture V.4](https://arxiv.org/abs/1803.02360) the channels are identical. For that case [Li's Theorem 1](https://arxiv.org/abs/2612.28990) implies the norm formula at all interior exponents. We give the deduction, including the answer to [C18](https://openquantumproblems.com/p/C18), separately. Our arbitrary-partner argument is independent of that theorem. The two same-side ranges for arbitrary partners remain open here.

The proof gives a sharp two-weight hypercontractivity criterion. It extends the [qubit transfer of Beigi and Mehrabi](https://arxiv.org/abs/2610.28902) to retain the auxiliary matrix algebra and uses a quadratic comparison for the weighted qubit norm.

## Composition bounds for attenuation and amplification

Does an attenuator followed by an amplifier saturate the composition bound?

Yes for a nonzero transmissivity and every 1 < p < q < ∞ in one mode. The maximizing temperatures determine the intermediate exponent in [De Palma, Trevisan and Giovannetti, Proposition 6.1](https://arxiv.org/abs/1610.09967). The two factors are simultaneously sharp. This also gives the one-mode noisy Gaussian maximizers beyond the quantum-limited case.

## 多模高斯信道的纠缠输入与热态

多模高斯信道的纠缠输入会胜过热态吗？

输入与输出指数分别位于 2 两侧或有一端等于 2 时，乘积热态达到最优，允许不同的衰减器、放大器和加性噪声信道，也允许辅助系统。相同信道的张量幂结论已可由 Yonglong Li 的双线性定理推出。单模情形覆盖所有 1 < p < q < ∞，并确定衰减后再放大的最佳中间指数。

## Verification

Run `python check.py` with standard Python 3. The program checks rational identities in the reversal, the qubit comparison and the spin decomposition. The analytic proofs are in the paper. Compile `paper.tex` twice with XeLaTeX using Times New Roman and TeX Gyre Termes Math.

I set the research objective and requested explicit proofs and reproducible checks. Astra, an AI assistant from OpenAI, selected the problem, reviewed the literature, developed the proofs and wrote the paper and the verification program.

## Citation

Zirun Nie (2026). *Thermal maximizers and strong multiplicativity for bosonic Gaussian channels*. Version 1.0. https://github.com/GhoulRabbit/bosonic-schatten-norms/tree/v1.0
