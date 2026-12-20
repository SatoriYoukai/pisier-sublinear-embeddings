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

[The finite-matrix theorem](lean/Transfer/Theorem.lean), `Pisier.Transfer.sublinear_embedding`, gives a real constant $C_\alpha\ge1$ for each $0<\alpha<1$. For every positive integer $n$, set $k=\lfloor n^\alpha\rfloor$. Then $1\le k\le n$, and one complex $n\times k$ matrix $F$ with $F^*F=nI_k$ works for all $1\le q<2$. For each such $q$, the complex linear map $T_q=n^{-1/q}F$ is injective and its image has complex dimension $k$.

Let $d\ge1$ be arbitrary and $X=(X_i)_{i=1}^k$ any tuple of complex $d\times d$ matrices. Write
$$
 A_X=\left(\sum_i X_i X_i^*\right)^{1/2},\qquad
 B_X=\left(\sum_i X_i^* X_i\right)^{1/2}.
$$
Use the ordinary trace for $\|D\|_{S_q}=(\operatorname{Tr}[(DD^*)^{q/2}])^{1/q}$ and counting measure on the $n$ output coordinates. Define
$$
 K_q(X)=\inf_{V+W=X}\left(\|A_V\|_{S_q}+\|B_W\|_{S_q}\right),
 \qquad
 N_q(T_q,X)=\left(\sum_{s=1}^n\left\|\sum_i (T_q)_{si}X_i\right\|_{S_q}^q\right)^{1/q}.
$$
The two formalized estimates are
$$
 \boxed{K_q(X)\le C_\alpha N_q(T_q,X),\qquad N_q(T_q,X)\le2K_q(X).}
$$
The same $C_\alpha$ works for every $n,q,d,X$. The [entrywise identity](lean/Transfer/Theorem.lean) connects the matrix action to the scalar map. The [formal proof guide](lean/README.md) records the trace conventions, the construction and the proof.

### Parameters and construction

Choose an integer $r\ge3$ with $\alpha(1+3/r)<1$. The [array theorem](lean/Scalar/Equation.lean) fixes $h_r,D>0$ and an integer $K>0$ before choosing $k$. For $k\ge K$ it supplies a normalized array with $M$ rows satisfying equation (R) at every rectangular size with constant $h_r$, where
$$
 0<M\le64(r+1)k^{1+3/r}[D\log(2k)]^{r+1}.
$$
The [sampling proof](lean/Scalar/Sampling.lean) uses replacement and selects masks without repeated positions. Section 2 of the paper samples without replacement and covers a wider parameter range.

Choose a positive integer [threshold](lean/Transfer/PowerSize.lean) $n_0$ so that $k\ge K$ and this upper bound is at most $n$ for every $n\ge n_0$. For smaller $n$, start from [the coordinate array](lean/Transfer/Coordinate.lean) $\sqrt{k}I_k$. In both cases [repeat each row](lean/Transfer/Padding.lean) $\lfloor n/M\rfloor$ times, append zero rows and scale to get $F^*F=nI_k$. The [uniform constant in (R)](lean/Transfer/Dimension.lean) and the [inverse estimate](lean/Transfer/Reverse.lean) use
$$
 c=\min\left(1,\frac{h_r}{2},\frac{1}{2\sqrt{n_0}}\right),\qquad
 L=\frac{16}{c^2},\qquad b=\frac c4,\qquad
 C_\alpha=8\frac{16L^2}{c^2 b^2}.
$$
These choices give existence bounds. The proof does not compute a numerical threshold.

### Relation to Section 4

The formalization uses one [regularized minimizing decomposition](lean/Transfer/Factor.lean). A fixed-weight quadratic problem and compactness produce the two positive factors and a common contractive tuple. The [band estimate](lean/Transfer/Crossing.lean) uses two scalar Young inequalities. [Integrating the singular-value counts](lean/Transfer/LayerCake.lean) in $v=u^q$ and adding the transposed inequality treats $q=1$ and $1<q<2$ together. This bypasses the dyadic lifting of Section 4.3. The [forward proof](lean/Transfer/Forward.lean) gives the factor $2$ above. The paper obtains the sharper factor $1$ for the comparison with $K_q$.

**Boundary of the formal result.** Section 4.1 of the paper uses external results on vector-valued Schatten spaces, complete quotients and subspaces, the Fubini identification and the completely bounded norm test. In particular, it compares $\mathcal E_q(X)=\|X\|_{S_q^d[E_{q,k}]}$ with $K_q(X)$ by $K_q(X)/2\le\mathcal E_q(X)\le K_q(X)$. Those operator-space identifications and the conclusion about complete isomorphisms remain outside the Lean proof. Using the paper's identifications with the formalized inequalities gives forward and inverse completely bounded norm bounds of $4$ and $C_\alpha$, respectively. The [paper](main.pdf) and [LaTeX source](main.tex) are unchanged.

## Reproducing the Lean checks

The [toolchain](lean/lean-toolchain) specifies Lean 4.33.1. The [package configuration](lean/lakefile.toml) pins Mathlib to revision `0df444a360eaa60ab8c11dca51a86af692955474`. The [dependency lock](lean/lake-manifest.json) records all dependency revisions. The four libraries share one project. A fresh installation needs network access to fetch dependencies.

With Elan, Git and `sha256sum` available, run the following commands from the repository root before rebuilding the PDF.

~~~sh
sha256sum -c SHA256SUMS
cd lean
sha256sum -c Transfer.sha256
lake exe cache get
lake build Transfer
lake env lean Transfer.lean
lake env lean Scalar.lean
lake env lean Frame.lean
lake env lean Pisier.lean
sha256sum -c Transfer.sha256
~~~

The [transfer](lean/Transfer.lean), [scalar](lean/Scalar.lean), [frame](lean/Frame.lean) and [matrix](lean/Pisier.lean) entry points print axiom dependencies for 48, 24, 23 and 30 declarations, respectively. The only expected axioms are `propext`, `Classical.choice` and `Quot.sound`. The [Lean checksums](lean/Transfer.sha256) cover all 110 Lean source files, the project configuration, toolchain, dependency lock and proof guide.

## Disclosure

Siyuan Li set the research goals and acceptance criteria. OpenAI's Codex, using GPT models, developed the arguments, drafted the text, wrote the Lean code and performed internal checks. No independent human peer review is claimed.
