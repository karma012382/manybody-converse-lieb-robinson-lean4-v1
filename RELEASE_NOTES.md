# Version 1.0.0

Kangsu Kim · KΛRMA Research · ORCID [0009-0003-3133-8151](https://orcid.org/0009-0003-3133-8151) · [KARMA082@proton.me](mailto:KARMA082@proton.me)

30 December 2026 · DOI: https://doi.org/10.5281/zenodo.25779375 (concept DOI: https://doi.org/10.5281/zenodo.25779374) · Repository: https://github.com/karma012382/manybody-converse-lieb-robinson-lean4-v1

## Summary

- **Many-body converse Lieb–Robinson theorem and sharp cut quotient norm $2 J_{\mathrm{cut}}(H)$.** On arbitrary finite metric spaces, interaction diameter $\le R$ and $2 J_{\mathrm{cut}}(H) \le c$ are shown to be equivalent to the common local-unitary error bound $d_S(U) \le c t$ together with factorial localization $\delta_{S_{m-1}}((U \otimes \mathrm{id})X) \le \|X\| (c t)^m / m!$ for $m \ge 2$ (with only $d_S(U)$ and the $m = 2$ initial slope required for the converse). Every leading Taylor coefficient $(2J)^m / m!$ is attained by an explicit Pauli chain under the forward-cut budget.
- **Extreme-point ancilla reduction (`ManybodyConverse.extremePoint_rank_le`, `ManybodyConverse.bipartite_rank5_separator`).** The exact first-order commutator identity $\sup_{\|X\| \le 1} \|[(H - K) \otimes I_E, X]\| = 2 \min_{L \in \mathcal{A}_{S^c}} \|H - K - L\|$ holds for $\dim E = d_{S^c}$ via a complex Hermitian Pataki–Choi extreme-point rank bound ($r^2 \le d_{S^c}^2 \implies r \le d_{S^c}$) on bipartite partial-trace fibers, accompanied by an explicit $3 \times 2$ rank-$5$ dual maximizer showing why extreme-point replacement is essential.
- **Unbounded-body-size counterexamples and sharp $\Theta(b J R)$ velocity scaling.** At fixed local qubit dimension $2$ and per-site budget $\sup_x \sum_{Z \ni x} \|h_Z\| \le J$, row–column stabilizer grids yield transmission in time $T < 3\pi / (4J)$ (time-dependent) and $T = \pi \sqrt{m} / (2J)$ (static spin-$m/2$ chain), while non-positive unital local generators yield $O(\log m / J)$ transmission. Restricting interaction body size to $|Z| \le b$ restores a linear light cone with optimal uniform velocity $v_{\mathrm{opt}}(b) \in [\frac{4 \lfloor b/2 \rfloor}{\pi} J R, 2 e b J R] = \Theta(b J R)$.
- **Single-particle multichannel exact `arsinh` theorem and optimal rate $b_*(\lambda)$.** For $q$-channel propagation with Ky Fan $q$-norm cut budget $J_q$, range $\le R$ and $\beta_q(H) \le J_q$ are equivalent to $\sum_{i=1}^q \operatorname{arsinh}(m_i \sinh(k\mu)) \le J_q t \sinh\mu$, yielding the sharp uniform exponential rate $b_*(\lambda) = (J_q / q) \sinh(\lambda R)$ attained on the $q$-copy line $H = H_{\mathrm{line}} \otimes I_q$ with site space $\mathcal{H}_x = \mathbb{C}^q$.

## Verification

- Lean 4.37.1 with Mathlib v4.37.1 (`lake build ManybodyConverse ManybodyConverse.Axioms`): 15 verified declarations across four modules (`Spectral`, `Entropy`, `ExtremeRank`, `Propagation`) using only `[propext, Classical.choice, Quot.sound]` and zero `sorry`.
- Kernel replay via `leanchecker -v --fresh ManybodyConverse.Axioms` and `nanoda_bin` over `lean4export`.
- Exact integer and rational verifier `verify.py`: passes all checks with exit status `0` (and exits with status `1` under `--force-fail`).

## AI-Assistance Disclosure

This preprint has not been peer reviewed. Large language models (Claude Opus, Gemini, and GPT/Codex) were used in proof search, exact-integer verification, Lean 4 formalization, and drafting. KΛRMA Research directed the research, set the verification standards, reviewed all results, and takes full responsibility for the content.
