# Deterministic matrix estimates for the power-exponent construction

The main result of this Lean project is [trajectory_average](Pisier/Average.lean). For a fixed chain of scalar layers satisfying the incidence and Bessel bounds, it gives a dimension-independent lower bound for the average of their trace tests on every admissible trajectory. The input is a family satisfying the recursion. Starting from the initial tuple, its values up to layer $r$ are obtained by applying the prescribed transition maps in succession. The output spaces and the coefficients of the tests are fixed before choosing the tuple.

## Reproduce the checks

The project uses [Lean 4.33.1](lean-toolchain), [Mathlib at a fixed revision](lakefile.toml) and the transitive dependency revisions in [lake-manifest.json](lake-manifest.json). With elan and the standard Lake tooling installed, run the following commands in this directory. The first build may download the compiler, dependencies and the Mathlib cache.

```sh
sha256sum -c Local.sha256
sha256sum -c Trajectory.sha256
lake exe cache get
lake build Pisier
lake env lean Pisier.lean
```

[Local.sha256](Local.sha256) covers the 23 local-estimate modules and three project configuration files. [Trajectory.sha256](Trajectory.sha256) authenticates that list, the ten additional Lean files including the entry point, and this guide. Checksums are for the original file bytes. [Pisier.lean](Pisier.lean) requests the five main statements and prints axiom dependencies for 30 results. The expected dependencies are `propext`, `Classical.choice` and `Quot.sound`.

## What is proved

For a rectangular complex matrix $X$ with row dimension $D$, [hs](Pisier/Basic.lean) is $\operatorname{Re}\operatorname{Tr}(XX^*)$, the **square** of the Hilbert–Schmidt norm. [nuclear](Pisier/Nuclear.lean) is the sum of the square roots of the eigenvalues of $XX^*$. Its equality to the real trace of the positive square root is proved. [energy](Pisier/Metric.lean) divides the sum of the squared norms by the number of points and by $D$. The same row dimension normalizes both left and right Grams. All matrix inequalities are in the positive semidefinite order. In all statements about normalized averages, the row dimension and all numbers of input and output points are positive.

* [Incidence](Pisier/Incidence.lean) records row size $b$, common column degree $d$ and a mean-zero bound on **unnormalized** row sums. In counting measure the squared bound is $d(1+\varepsilon)$. The degree identity is $dN=Mb$ for $N$ input and $M$ output points. [Bessel](Pisier/Bessel.lean) records the scalar lower and upper mean-square bounds $1/2$ and $2$ for the signed sums divided by $\sqrt b$. They are lifted to matrices in the same module.
* [sparse_step](Pisier/Step.lean) takes input with both variances at most $\Gamma\ge0$ and singular values in $\{0\}\cup[L,H]$, with $0<L$ and $0\le H$. For arbitrary unit phases it constructs approximants with upper singular cutoff $2H/\sqrt b$ and normalized squared error at most $4(\varepsilon\Gamma+b(\Gamma/L)^2)$. The proof uses [balanced factors](Pisier/Factors.lean), [off-diagonal Gram blocks](Pisier/Pack.lean), a [projection estimate](Pisier/Gram.lean) and [spectral truncation](Pisier/Cut.lean).
* [fourth_test](Pisier/Fourth.lean) and [detect_small](Pisier/Detect.lean) use the actual [cyclic characters](Pisier/Characters.lean) on $8b^3$ points and the [Sidon identity](Pisier/Sidon.lean). For a component $Y$ with normalized squared energy at least $\rho\ge0$, both variances bounded by $\Gamma$, cutoff $L$ and $\operatorname{Re}\operatorname{Tr}(Y_iX_i^*)\ge\operatorname{Tr}(Y_iY_i^*)$, the mean trace norm of the test on $X$, divided by $D$, is at least $\rho^2/\sqrt{\Gamma J}$ whenever the denominator is positive. Here $X$ also has both variances bounded by $\Gamma$ and $J=2(\Gamma^2+(1+\varepsilon)L^2\Gamma/b)$. The formal inequality is cross-multiplied.
* [spectral_split](Pisier/Split.lean) constructs the components used by [Layer.advance](Pisier/Advance.lean). It proves the two Gram comparisons, the pairing estimate, the spectral window, vanishing of the large part at the last cutoff, and an error bound relative to every feasible competitor. This step supplies the local hypotheses during iteration.
* [trajectory](Pisier/Trajectory.lean) uses the explicit [parameters](Pisier/Parameters.lean) for positive integers $r,b$ with $k\le b^r$, where $k$ is the initial number of points. It assumes both initial variances are at most one and the initial normalized squared energy is at least $1/((r+1)\Gamma)$, where $\Gamma=2^r$. The matrix-valued arrays follow the prescribed scalar transitions. If a test fails to detect energy $\sigma^2$, the next approximation has root-mean-square error at most $2a+4\sigma$ given previous error $a$. The last cutoff forces one test to succeed.
* [trajectory_average](Pisier/Average.lean) concludes that the equally weighted average over the $r+1$ fixed tests is at least $\sigma^4/((r+1)\sqrt{\Gamma J})$ before the common scalar factor $\sqrt{r+1}$ used in the paper. Multiplying that bound by $\sqrt{r+1}$ gives $h_r=\sigma^4/(\sqrt{r+1}\sqrt{\Gamma J})$. This last rescaling belongs to the frame normalization in the paper.

The chain and initial bounds are hypotheses of the formal results. The [paper](../main.tex) supplies the scalar convolution construction, normalization of the frame, sample count, passage to the natural operator spaces and the dimension theorem. These parts remain outside this Lean project. No claim of linear dimension follows from these estimates.
