# One normalized array for all rectangular dimensions

[`Pisier.equationR_eventually`](Scalar/Equation.lean) proves the finite matrix estimate (R) unconditionally for each fixed integer $r\ge3$ and all sufficiently large widths $k$. It combines a finite sampling argument with the deterministic construction in [`Pisier.equationR_of_scalar`](Frame/Equation.lean).

## Quantifiers and normalizations

Given $r\ge3$, there are $D>0$ and an integer $K>0$ such that for every integer $k\ge K$ there exist a positive integer $M$ and one $F\in\mathbb C^{M\times k}$ satisfying
$$
 M\le 64(r+1)k^{1+3/r}[D\log(2k)]^{r+1},\qquad F^*F=MI_k .
$$
For all positive rectangular dimensions $d,e$ and all $k$-tuples of complex $d\times e$ matrices,
$$
 \left(\sum_i X_iX_i^*\right)^{1/2}=I_d,\quad
 \left(\sum_i X_i^*X_i\right)^{1/2}\le I_e
 \quad\Longrightarrow\quad
 \frac{1}{M}\sum_s \operatorname{Tr}\left|\sum_i F_{si}X_i\right|\ge h_r d .
$$
Here $|Z|=(Z^*Z)^{1/2}$ and $\operatorname{Tr}$ is the ordinary trace, evaluated by its real part on positive matrices. The [lower bound](Frame/Result.lean) $h_r=\sigma^4/(\sqrt{r+1}\sqrt{J\Gamma})$ is [positive](Frame/Statement.lean). Write $\Gamma=2^r$, $\sigma=1/(100\Gamma^3\sqrt{r+1})$, $\varepsilon=\sigma^4/(2\Gamma)$ and $J=2[\Gamma^2+(1+\varepsilon)(2\Gamma/\sigma^2)^2\Gamma]$. See the [parameter definitions](Pisier/Parameters.lean).

The constants and $K$ are chosen before $k$. The same $F$ serves every pair of dimensions and every tuple. The theorem covers this large-width range of the array proposition in Section 3 of the paper. The extension does not formalize the cases $r=1,2$ or all smaller $k$, the operator-space transfer, or the final embedding theorem. It gives no linear-proportion conclusion.

## Proof of scalar existence

All averages are finite uniform sums. The proof uses sampling with replacement and excludes collisions during selection. It therefore has a different range and choice of constants from the sampling proof in Section 2 of the paper.

1. For $b=\lceil k^{1/r}\rceil$ and $N=kC^t$, a [sample](Scalar/Basic.lean) consists of $b$ independent pairs in $\mathbb Z/N\mathbb Z\times\{+1,-1\}$. Test the sum of the signed character values at every frequency, and the unsigned sum at every nonzero frequency. The unsigned zero-frequency slot duplicates the signed zero-frequency test. This keeps [every tested summand](Scalar/Trials.lean) centered and of modulus one.
2. For a centered unit summand $Y$, let $S_n$ be the sum of $n$ independent copies. Put $a_n=1/[16(b+n)]$. The [one-step estimate](Scalar/WalkStep.lean) uses $a_{n+1}+4a_{n+1}^2\le a_n$. After averaging over the new summand, the increase in the exponential moment from $a_n|S_n|^2$ to $a_{n+1}|S_{n+1}|^2$ is bounded by a factor $e^{1/(16b)}$. Thus [`walk`](Scalar/Walk.lean) gives $\mathbb E X=1$ and $\mathbb E e^{X/32}\le e^{1/16}$ for $X=|S_b|^2/b$.
3. Put $\delta=\min(\varepsilon,1/2)$. A [pointwise exponential bound](Scalar/Tilt.lean) gives positive $t_0,\lambda$, independent of $N,b$, such that $\mathbb E\exp(t_0[s(X-1)-\delta])\le e^{-\lambda}$ for either sign $s$. There are $4N$ tests in total.
4. Write $g$ for the indicator that all spatial coordinates of a sample are distinct. The [collision bound](Scalar/Collision.lean) gives $\mathbb E g\ge1-b^2/N$. Suppose $\mathbb E g\ge e^{-\lambda/2}$ and $4N<e^{\lambda C/2}$. If all choices of $C$ distinct-coordinate samples failed, the product of their indicators would be bounded pointwise by the sum, over tests, of the products of the associated exponentials. Averaging would give $e^{-\lambda C/2}\le 4N e^{-\lambda C}$. The [selection lemma](Scalar/Choice.lean) and [its application](Scalar/Sampling.lean) therefore produce one choice satisfying all the tests and avoiding all collisions.
5. [Rounding](Scalar/Rounding.lean) and [Constants](Scalar/Constants.lean) choose $C=\lceil A\log(2k)\rceil$, where $A=2(2r+2)/\lambda$. For sufficiently large $k$, $C\le (A+2)\log(2k)\le(2k)^2$. This makes $4kC^t<e^{\lambda C/2}$ simultaneously for $0\le t\le r$. The restriction $r\ge3$ gives $b^3\le8k$, hence $b^2/N\le 8/b$. Increasing $K$ makes $8/b\le 1-e^{-\lambda/2}$. One value of $C$ works for all depths. The masks may be chosen separately at each depth.
6. [Convolution](Scalar/Convolution.lean) builds the sparse signed matrix and its squared-modulus matrix. [Fourier orthogonality](Scalar/Parseval.lean) and [multiplier normalization](Scalar/Frequency.lean) give the mean, mixing and two-sided mean-square bounds in [ScalarBounds](Frame/Scalar.lean) via [scalar_bounds](Scalar/Bounds.lean). [Numbering](Scalar/Numbering.lean) transfers them to consecutive finite indices. [scalarInput_eventually](Scalar/Existence.lean) discharges all the scalar existence requirements of the deterministic estimate.

## Deterministic construction

The [trajectory](Pisier/Trajectory.lean) combines [trace detection](Pisier/Detect.lean) and [sparse mixing](Pisier/Step.lean). The [replication scheme](Frame/Weights.lean) uses $C^{r-t}$ copies per row at depth $t$, with $M=8b^3(r+1)kC^{r+1}$ rows in total. For the unscaled test matrix $R$, the [assembly](Frame/Assembly.lean) uses $T=\sqrt{M/(r+1)}(R^*R)^{-1/2}$ and $F=\sqrt{r+1}\,RT$. The [initial bounds](Frame/Input.lean) for $TX$ permit application of [trajectory_average](Pisier/Average.lean). The [trace estimate](Frame/Trace.lean) includes the common scaling $\sqrt{r+1}$ and yields $h_r$.

## Rebuild

Use Lean 4.33.1 and the pinned Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. In a clean copy of this directory, with Elan and Git available, run

```sh
sha256sum -c Scalar.sha256
lake exe cache get
lake build Scalar
lake env lean Scalar.lean
lake env lean Frame.lean
lake env lean Pisier.lean
```

The cache command fetches third-party build artifacts. The [sampling](Scalar.lean), [frame](Frame.lean) and [matrix](Pisier.lean) entry points request axiom reports for 24, 23 and 30 declarations respectively. The permitted dependencies are `propext`, `Classical.choice` and `Quot.sound`. The [checksum list](Scalar.sha256) covers all source files, the project configuration, the dependency lock, the toolchain pin and this document.
