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

## What Lean proves

The main formal result is [`Pisier.equationR_eventually`](lean/Scalar/Equation.lean). For each fixed integer $r\ge3$ there are constants $h_r>0$, $D>0$ and an integer $K>0$ such that for every integer $k\ge K$ there is one complex $M\times k$ matrix $F$ with
$$
 F^*F=MI_k,\qquad 0<M\le64(r+1)k^{1+3/r}[D\log(2k)]^{r+1}.
$$
For this same $F$, every pair of positive dimensions $d,e$ and every tuple of $k$ complex $d\times e$ matrices satisfy the implication
$$
 \left(\sum_i X_i X_i^*\right)^{1/2}=I_d,\quad
 \left(\sum_i X_i^*X_i\right)^{1/2}\le I_e
 \quad\Longrightarrow\quad
 \frac{1}{M}\sum_s\operatorname{Tr}\left|\sum_i F_{si}X_i\right|\ge h_r d .
$$
This is equation (R) in the paper. The trace is the ordinary trace and $|Z|=(Z^*Z)^{1/2}$. The constants are fixed before choosing $k$, and the matrix is fixed before choosing $d,e$ and the tuple.

Lean now proves the existence of the scalar systems required by the [deterministic frame theorem](lean/Frame/Equation.lean) in this range. The proof samples with replacement, then selects masks with distinct positions while meeting all the Fourier estimates. The paper uses sampling without replacement and proves a wider statement in Section 2. The [formal proof guide](lean/README.md) explains the difference and records the constants.

The formal result covers $r\ge3$ and sufficiently large $k$. It does not establish the full range of the scalar lemma, the remaining small widths, the operator-space transfer in Section 4, or the final embedding theorem. The paper and its LaTeX source are unchanged.

| Step | Lean statement |
| --- | --- |
| Exponential moment of the normalized squared sum | [`Pisier.Scalar.walk`](lean/Scalar/Walk.lean) |
| Simultaneous selection with no repeated positions | [`Pisier.Scalar.samples_exist`](lean/Scalar/Sampling.lean) |
| Fourier estimates for the signed convolution and the squared moduli | [`Pisier.Scalar.scalar_bounds`](lean/Scalar/Bounds.lean) |
| Scalar systems for every required depth | [`Pisier.scalarInput_eventually`](lean/Scalar/Existence.lean) |
| Sparse mixing and local trace detection | [`Pisier.sparse_step`](lean/Pisier/Step.lean), [`Pisier.detect_small`](lean/Pisier/Detect.lean) |
| Equal-weight average of all predetermined tests | [`Pisier.trajectory_average`](lean/Pisier/Average.lean) |
| Normalization of the replicated tests | [`Pisier.normalize_stack`](lean/Frame/Assembly.lean) |
| Sample count and rectangular estimate from the scalar hypotheses | [`Pisier.equationR_of_scalar`](lean/Frame/Equation.lean) |
| Unconditional rectangular estimate for fixed $r\ge3$ and large $k$ | [`Pisier.equationR_eventually`](lean/Scalar/Equation.lean) |

## Reproducing the Lean checks

The [toolchain](lean/lean-toolchain) specifies Lean 4.33.1. The [package configuration](lean/lakefile.toml) pins Mathlib to revision `0df444a360eaa60ab8c11dca51a86af692955474`, and the [dependency lock](lean/lake-manifest.json) records all dependency revisions. The three libraries share one project. A fresh installation requires network access to fetch dependencies.

In a clean checkout, with Elan, Git and `sha256sum` available, run these commands from the repository root before rebuilding the PDF.

~~~sh
sha256sum -c SHA256SUMS
cd lean
sha256sum -c Scalar.sha256
lake exe cache get
lake build Scalar
lake env lean Scalar.lean
lake env lean Frame.lean
lake env lean Pisier.lean
~~~

The [scalar](lean/Scalar.lean), [frame](lean/Frame.lean) and [matrix](lean/Pisier.lean) entry points print axiom dependencies for 24, 23 and 30 declarations respectively. The only expected axioms are `propext`, `Classical.choice` and `Quot.sound`. The [Lean checksum list](lean/Scalar.sha256) covers all 71 Lean source files, project configuration, toolchain, dependency lock and proof guide.

## Disclosure

Siyuan Li set the research goals and acceptance criteria. OpenAI's Codex, using GPT models, developed the arguments, drafted the text, wrote the Lean code and performed internal checks. No independent human peer review is claimed.
