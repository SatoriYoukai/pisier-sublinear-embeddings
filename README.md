# Complete embeddings of row and column sums at every sublinear power

Siyuan Li

The [paper](main.pdf) ([LaTeX source](main.tex)) proves that for each fixed $0<\alpha<1$, each positive integer $n$ and every $1\le q<2$, the space $R_{q,k}+C_{q,k}$ with $k=\lfloor n^\alpha\rfloor$ embeds completely isomorphically into $\ell_q^n$. The distortion bound depends on $\alpha$ alone. One scalar matrix, up to normalization, works at every matrix level.

This answers the power-exponent part of [Pisier's question after Theorem 1.13](https://arxiv.org/pdf/0810.5705v2#page=14). Whether a fixed positive proportion of $n$ is attainable with uniformly bounded complete distortion remains open in this work.

## Guide to the paper

The proof first constructs one system of scalar functions on a finite set. The fourth-moment estimate in Section 3.1 tests a matrix tuple with reduced singular values while measuring the trace norm of the original tuple. The sparse mixing estimate in Section 3.2 multiplies the upper cutoff for large singular values by $2/\sqrt b$ at each step. Section 3.3 combines all the tests before the matrix coefficients are chosen. Section 4 converts the resulting rectangular trace bound into complete embeddings, including $q=1$.

The LaTeX source includes the bibliography and uses no external figures. To check the supplied files and then build the paper from this directory, run

~~~sh
sha256sum -c SHA256SUMS
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
~~~

The checksum for the supplied PDF applies to the distributed file. Rebuilding may change its metadata.

## Scope of formal verification

The [Lean project](lean/README.md) proves the deterministic implication from the [scalar hypotheses](lean/Frame/Scalar.lean) of Section 2 to the normalized array of Section 3. The main statement is [Pisier.equationR_of_scalar](lean/Frame/Equation.lean). The [input](lean/Frame/Array.lean) supplies a positive integer $C\le D_0\log(2k)$ and one scalar matrix at each depth. For a uniform bound in $k$, the paper supplies $D_0$ depending only on the chosen layer parameters.

For $k,r\ge 1$ and $b=\lceil k^{1/r}\rceil$, the formalization constructs one $M\times k$ complex matrix $F$ satisfying $F^*F=MI$ and proves the bound
$$
 M \le 64(r+1) k^{1+3/r} [D_0\log(2k)]^{r+1}.
$$
The same $F$ satisfies equation (R) for every pair of positive rectangular dimensions and every tuple obeying the two square-root conditions in that equation. The constant $h_r>0$ depends only on $r$. The trace in (R) is the ordinary trace. In the intermediate estimates the normalization divides by the row dimension of the input matrices for both left and right Gram matrices.

| Estimate | Lean statement |
| --- | --- |
| Regular incidence and the estimate for off-diagonal overlaps | [Pisier.Incidence.overlap](lean/Pisier/Incidence.lean) |
| Approximation of a rectangular product using two Gram errors | [Pisier.clip_product](lean/Pisier/Clip.lean) |
| Sparse mixing for the large singular values | [Pisier.sparse_step](lean/Pisier/Step.lean) |
| Fourth moment of the local character test | [Pisier.fourth_test](lean/Pisier/Fourth.lean) |
| Trace-norm detection from the energy of a bounded component | [Pisier.detect_small](lean/Pisier/Detect.lean) |
| Existence of a layer with a large mean trace norm | [Pisier.trajectory](lean/Pisier/Trajectory.lean) |
| Average over all the predetermined layers | [Pisier.trajectory_average](lean/Pisier/Average.lean) |
| Conversion of the scalar hypotheses into layers | [Pisier.ScalarBounds.toLayer](lean/Frame/Layer.lean) |
| Row replication and equal total weight | [Pisier.samples_mean](lean/Frame/Weights.lean) |
| Normalization by the inverse square root of the Gram matrix | [Pisier.normalize_stack](lean/Frame/Assembly.lean) |
| Exact row count and a single frame for all dimensions | [Pisier.frame_from_scalar](lean/Frame/Result.lean) |
| Sample bound and equation (R) | [Pisier.equationR_of_scalar](lean/Frame/Equation.lean) |

For the large singular values the hypotheses include a regular incidence system with the stated scalar mixing estimate, the two variance bounds and a spectral window. The conclusion allows arbitrary unit phases. For the local trace test, the component satisfies a pointwise upper bound and an inner product inequality with the original tuple. The formal [nuclear norm](lean/Pisier/Nuclear.lean) is a sum of square roots of eigenvalues, with a proof of its equality to the trace of the positive square root.

For the iteration, fix positive integers $r,b$ with $k\le b^r$ and use the [parameters](lean/Pisier/Parameters.lean) of Section 3. Each [layer](lean/Pisier/Advance.lean) has regular incidence, the scalar mixing bound on mean-zero functions and both scalar mean-square bounds of Section 2. The initial tuple has both variances at most one and normalized squared Hilbert–Schmidt norm at least $1/((r+1)\Gamma)$. Along the prescribed recursion, at least one of the $r+1$ tests has mean trace norm at least $\sigma^4/\sqrt{\Gamma J}$ after division by the row dimension. Averaging the tests gives a lower bound of $\sigma^4/((r+1)\sqrt{\Gamma J})$ before the common factor $\sqrt{r+1}$ in the paper.

The extension also proves that the normalized change of coordinates gives the required initial tuple. Replicating each row of the test at depth $t$ exactly $C^{r-t}$ times gives $M=8b^3(r+1)kC^{r+1}$. The common scaling converts the mean bound into $h_r=\sigma^4/(\sqrt{r+1}\sqrt{\Gamma J})$.

The existence proof for the scalar convolution systems, the transfer to operator spaces and the final dimension theorem remain on paper. The formal result is conditional on the scalar input. The paper and its LaTeX source are unchanged in this extension.

## Reproducing the Lean checks

The [toolchain](lean/lean-toolchain) specifies Lean 4.33.1. The [package configuration](lean/lakefile.toml) pins Mathlib to revision 0df444a360eaa60ab8c11dca51a86af692955474, and the [manifest](lean/lake-manifest.json) records dependency revisions. A fresh installation requires network access to fetch dependencies.

With Lean managed by elan, run the following commands from this directory.

~~~sh
cd lean
sha256sum -c Frame.sha256
lake exe cache get
lake build Frame
lake env lean Frame.lean
lake env lean Pisier.lean
~~~

The [frame entry point](lean/Frame.lean) and [matrix estimates entry point](lean/Pisier.lean) print axiom dependencies for 23 and 30 declarations respectively. The only expected axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Disclosure

Siyuan Li set the research goals and acceptance criteria. OpenAI's Codex, using GPT models, developed the arguments, drafted the text, wrote the Lean code and performed internal checks. No independent human peer review is claimed.

