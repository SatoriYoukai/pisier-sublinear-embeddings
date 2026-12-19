# Complete embeddings of row and column sums at every sublinear power

Siyuan Li

The [paper](main.pdf) ([LaTeX source](main.tex)) proves that for each fixed $0<\alpha<1$, each positive integer $n$ and every $1\le q<2$, the space $R_{q,k}+C_{q,k}$ with $k=\lfloor n^\alpha\rfloor$ embeds completely isomorphically into $\ell_q^n$. The distortion bound depends on $\alpha$ alone. One scalar matrix, up to normalization, works at every matrix level.

This answers the power-exponent part of [Pisier's question after Theorem 1.13](https://arxiv.org/pdf/0810.5705v2#page=14). Whether a fixed positive proportion of $n$ is attainable with uniformly bounded complete distortion remains open in this work.

## Guide to the paper

The proof first constructs one system of scalar functions on a finite set. The fourth-moment estimate in Section 3.1 tests a matrix tuple with reduced singular values while measuring the trace norm of the original tuple. The sparse mixing estimate in Section 3.2 lowers the upper cutoff on large singular values by a factor $2/\sqrt b$ at each step. Section 3.3 combines all the tests before the matrix coefficients are chosen. Section 4 converts the resulting rectangular trace bound into complete embeddings, including $q=1$.

The LaTeX source includes the bibliography and uses no external figures. To check the supplied files and then build the paper from this directory, run

~~~sh
sha256sum -c SHA256SUMS
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
~~~

The checksum for the supplied PDF applies to the distributed file. Rebuilding may change its metadata.

## Scope of formal verification

The [Lean project](lean/README.md) covers the finite-dimensional matrix estimates in Section 3 and their iteration along a prescribed sequence of scalar operators. It uses ordinary sums and traces. Dividing by the number of output points and by the row dimension gives the normalized mean and trace used in that section. For a rectangular matrix $X$, the trace divisor is its row dimension for both $XX^*$ and $X^*X$.

| Estimate | Lean statement |
| --- | --- |
| Regular incidence and the estimate for off-diagonal overlaps | [Pisier.Incidence.overlap](lean/Pisier/Incidence.lean) |
| Approximation of a rectangular product using two Gram errors | [Pisier.clip_product](lean/Pisier/Clip.lean) |
| Sparse mixing for the large singular values | [Pisier.sparse_step](lean/Pisier/Step.lean) |
| Fourth moment of the local character test | [Pisier.fourth_test](lean/Pisier/Fourth.lean) |
| Trace-norm detection from the energy of a bounded component | [Pisier.detect_small](lean/Pisier/Detect.lean) |
| Existence of a layer with a large mean trace norm | [Pisier.trajectory](lean/Pisier/Trajectory.lean) |
| Average over all the predetermined layers | [Pisier.trajectory_average](lean/Pisier/Average.lean) |

For the large singular values the hypotheses include a regular incidence system with the stated scalar mixing estimate, the two variance bounds and a spectral window. The conclusion allows arbitrary unit phases. For the local trace test, the component satisfies a pointwise upper bound and an inner product inequality with the original tuple. The formal [nuclear norm](lean/Pisier/Nuclear.lean) is a sum of square roots of eigenvalues, with a proof of its equality to the trace of the positive square root.

For the iteration, fix positive integers $r,b$ with $k\le b^r$ and use the [parameters](lean/Pisier/Parameters.lean) of Section 3. Each [layer](lean/Pisier/Advance.lean) has regular incidence, the scalar mixing bound on mean-zero functions and both scalar mean-square bounds of Section 2. The initial tuple has both variances at most one and normalized squared Hilbert–Schmidt norm at least $1/((r+1)\Gamma)$. Along the prescribed recursion, at least one of the $r+1$ tests has mean trace norm at least $\sigma^4/\sqrt{\Gamma J}$ after division by the row dimension. Averaging the tests gives a lower bound of $\sigma^4/((r+1)\sqrt{\Gamma J})$ before the common factor $\sqrt{r+1}$ in the paper.

The paper proves the existence of the scalar convolution system, the sample count and normalization, the passage from the rectangular trace estimate to operator spaces, and the final dimension theorem. No formal verification of the full embedding theorem is claimed.

## Reproducing the Lean checks

The [toolchain](lean/lean-toolchain) specifies Lean 4.33.1. The [package configuration](lean/lakefile.toml) pins Mathlib to revision 0df444a360eaa60ab8c11dca51a86af692955474, and the [manifest](lean/lake-manifest.json) records dependency revisions. A fresh installation requires network access to fetch dependencies.

With Lean managed by elan, run the following commands from this directory.

~~~sh
cd lean
sha256sum -c Local.sha256
sha256sum -c Trajectory.sha256
lake exe cache get
lake build Pisier
lake env lean Pisier.lean
~~~

The [entry point](lean/Pisier.lean) prints axiom dependencies. The only expected axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Disclosure

Siyuan Li set the research goals and acceptance criteria. OpenAI's Codex, using GPT models, developed the arguments, drafted the text, wrote the Lean code and performed internal checks. No independent human peer review is claimed.

