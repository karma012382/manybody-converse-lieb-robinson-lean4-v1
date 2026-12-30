# Converse Lieb–Robinson Theorems, Exact Multichannel Propagation, and Sharp Body-Size Velocity Scaling

Kangsu Kim · KΛRMA Research · ORCID [0009-0003-3133-8151](https://orcid.org/0009-0003-3133-8151) · [KARMA082@proton.me](mailto:KARMA082@proton.me)

30 December 2026 · v1.0.0 · DOI [10.5281/zenodo.25779375](https://doi.org/10.5281/zenodo.25779375) · [GitHub](https://github.com/karma012382/manybody-converse-lieb-robinson-lean4-v1)

## Overview

We establish two-way (converse) Lieb–Robinson characterizations, exact multichannel propagation inequalities, and sharp body-size velocity scaling for finite quantum dynamics on arbitrary finite metric spaces:

1. **Many-body converse Lieb–Robinson theorem and sharp cut quotient norm.** For time-dependent Hamiltonians $H(t)$ on a finite metric space $(\Lambda, d)$, exact-support interaction diameter $\le R$ and cut quotient norm $2 J_{\mathrm{cut}}(H) \le c$ are equivalent to the common local-unitary error bound $d_S(U) \le c t$ together with factorial localization $\delta_{S_{m-1}}((U \otimes \mathrm{id}_E) X) \le \|X\| (c t)^m / m!$ for all $m \ge 2$ (with only $d_S(U)$ and the $m = 2$ initial slope required in the converse). The exact first-order commutator identity holds with ancilla dimension $\dim E = d_{S^c}$ via a complex Hermitian extreme-point rank bound on bipartite partial-trace fibers, complemented by an explicit $3 \times 2$ rank-$5$ dual maximizer demonstrating why extreme-point reduction is needed.
2. **Velocity divergence at unbounded body size and sharp $\Theta(b J R)$ scaling.** With fixed local qubit dimension $2$ and per-site budget $\sup_x \sum_{Z \ni x} \|h_Z\| \le J$, row–column stabilizer grids transmit a single-qubit signal across distance $m R$ in time $T < 3\pi / (4J)$ (time-dependent) and $T = \pi \sqrt{m} / (2J)$ (static spin-$m/2$ chain), while relaxing positivity to unital adjoint-preserving local generators achieves transmission in time $O(\log m / J)$. Bounding interaction body size by $|Z| \le b$ restores a linear light cone with sharp two-sided optimal velocity scaling $v_{\mathrm{opt}}(b) \in [\frac{4 \lfloor b/2 \rfloor}{\pi} J R, 2 e b J R] = \Theta(b J R)$.
3. **Single-particle multichannel exact `arsinh` theorem and optimal exponential rate.** For $q$-channel propagation with Ky Fan $q$-norm cut budget $\beta_q(H) \le J_q$, interaction range $\le R$ and $\beta_q(H) \le J_q$ are equivalent to $\sum_{i=1}^q \operatorname{arsinh}(m_i \sinh(k\mu)) \le J_q t \sinh\mu$. This implies sharp multichannel geometric-mean and relative-entropy bounds and identifies the optimal size-uniform exponential rate $b_*(\lambda) = (J_q / q) \sinh(\lambda R)$, attained on the $q$-copy line $H = H_{\mathrm{line}} \otimes I_q$ with site space $\mathcal{H}_x = \mathbb{C}^q$.

## Formalization Scope

The 15 declarations in `ManybodyConverse` (`Spectral`, `Entropy`, `ExtremeRank`, and `Propagation`) are formalized in Lean 4.37.1 with Mathlib v4.37.1 (tag `v4.37.1`, commit `58f6e1ab`) using only the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`. They formalize the complex Hermitian Pataki–Choi extreme-point rank bound (`extremePoint_rank_le`), the $3 \times 2$ traceless-marginal split with rank-$5$ positive part (`bipartite_rank5_separator`), the purification-to-commutator step (`commutator_unitary_lower`), the finite-spectrum Ky Fan variational bound (`slot`, `support`), the $2 \times 2$ CS characteristic polynomial and `arsinh` singular-value factorization (`csPencil`, `reciprocalRoots`, `csArsinhRoots`), the `log sinh` concavity, multichannel geometric-mean, and `arcosh` Legendre entropy bounds (`logSinhTangent`, `entropyBound`, `multichannelGeomMean`, `multichannelArCoshGap`), the factorial-to-exponential tail conversion (`factorial_to_exponential`), and the non-positive amplification inequality (`nonpositive_amplification`). The continuous-time Duhamel, Hahn–Banach duality, measurable-selection, many-body $\Theta(b J R)$, and multichannel `arsinh` / Laurent-series proofs are presented in `MANUSCRIPT.md` / `MANUSCRIPT.pdf`.

## Contents

- `MANUSCRIPT.md`, `MANUSCRIPT.tex`, `MANUSCRIPT.pdf` — full mathematical exposition and proofs
- `ManybodyConverse.lean`, `ManybodyConverse/*.lean` — Lean 4.37.1 formalization (`Spectral`, `Entropy`, `ExtremeRank`, `Propagation`, `Axioms`)
- `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` — Lean 4.37.1 / Mathlib v4.37.1 project configuration and pinned manifest
- `verify.py` — exact integer and rational Python 3 verifier (standard library only)
- `replay_lean.py` — Lean 4.37.1 build, axiom check, `leanchecker --fresh`, and `lean4export` + `nanoda_bin` replay script
- `CITATION.cff`, `.zenodo.json`, `LICENSE`, `RELEASE_NOTES.md`, `SHA256SUMS.txt`

## Reproduction

### Exact arithmetic checks

```sh
python -I -B -X utf8 verify.py
python -I -B -X utf8 verify.py --force-fail
```

The normal run passes all exact integer and rational checks and exits with status `0`. The `--force-fail` control injects a single controlled failure and exits with status `1`.

### Lean 4.37.1 build and kernel replay

With Lean 4.37.1 (`elan`), `lake`, `leanchecker`, and `lean4export` + `nanoda_bin` on `PATH` (run `replay_lean.py --skip-nanoda` when `lean4export`/`nanoda_bin` are absent):

```sh
lake exe cache get
lake build ManybodyConverse ManybodyConverse.Axioms
lake env leanchecker -v --fresh ManybodyConverse.Axioms
```

Or via the replay script:

```sh
python -I -B -X utf8 replay_lean.py
```

### Checksums

```sh
sha256sum -c SHA256SUMS.txt
```

## AI-Assistance Disclosure

This preprint has not been peer reviewed. Large language models (Claude Opus, Gemini, and GPT/Codex) were used in proof search, exact-integer verification, Lean 4 formalization, and drafting. KΛRMA Research directed the research, set the verification standards, reviewed all results, and takes full responsibility for the content.

## License

Code, Lean 4 formalization, and verification scripts are licensed under the MIT License. Manuscript files (`MANUSCRIPT.md`, `MANUSCRIPT.tex`, and `MANUSCRIPT.pdf`) are licensed under CC BY 4.0. See `LICENSE`.

If you build on these results, please cite this release and let us know: https://thebenchmarque.com/karma-research#krForm
