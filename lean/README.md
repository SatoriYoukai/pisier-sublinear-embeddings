# Deterministic assembly of one normalized matrix

The entry [Frame.lean](Frame.lean) audits a separate extension of the matrix estimates in [Pisier.lean](Pisier.lean). It includes their sources. The main theorem [Pisier.equationR_of_scalar](Frame/Equation.lean) is a conditional version of the array proposition in Section 3 of the accompanying paper. It takes the scalar systems of Section 2 as input. Their existence remains to be formalized.

## Statement and scope

Fix integers $k,r\ge1$. Write $b=\lceil k^{1/r}\rceil$. The assumption [ScalarInput](Frame/Array.lean) supplies a single positive integer $C\le D_0\log(2k)$ and a [scalar system](Frame/Result.lean) for every $0\le t\le r$, with $N_t=kC^t$. In the Lean statement the name of the real parameter $D_0$ is `D`. To deduce a uniform asymptotic bound for fixed $r$, this parameter must be chosen independently of $k$.

Each system is a complex $N_{t+1}\times N_t$ matrix $U$ with [ScalarBounds](Frame/Scalar.lean). Its rows have exactly $b$ nonzero entries, each of modulus $1/\sqrt b$. For the entrywise matrix $P_{ji}=|U_{ji}|^2$, the column condition preserves means and the squared norm on mean-zero vectors is at most $(1+\varepsilon)/b$. The squared norm of $Uf$ lies between $\|f\|_2^2/2$ and $2\|f\|_2^2$. These norms use uniform probability on each index set. Only scalar vectors are tested in these hypotheses. The real signed systems in the paper are a special case of the permitted phases.

For example, take $k=r=b=2$, $C=D_0=1$ and the normalized two-by-two Hadamard matrix at each layer. Then $P$ averages both coordinates, and $U$ preserves the mean square norm. A nonzero rectangular test tuple consists of the two $2\times 3$ matrix units $E_{11},E_{22}$. This example checks consistency of the assumptions only.

Under these assumptions the theorem produces one matrix $F\in\mathbb C^{M\times k}$ with $F^*F=MI$,
$$
 0<M\le 64(r+1)k^{1+3/r}[D_0\log(2k)]^{r+1}.
$$
For this same $F$, all positive finite matrix dimensions $d,e$, and all complex $d\times e$ tuples $X=(X_i)_{i=1}^k$, it proves
$$
 \Big(\sum_i X_iX_i^*\Big)^{1/2}=I_d,\qquad
 \Big(\sum_i X_i^*X_i\Big)^{1/2}\le I_e
 \quad\Longrightarrow\quad
 \frac1M\sum_s\operatorname{Tr}\left|\sum_i F_{si}X_i\right|\ge h_r d .
$$
Here $|Z|=(Z^*Z)^{1/2}$, and the trace is the ordinary trace, evaluated in Lean by its real part on a positive matrix. The [closed expression](Frame/Result.lean) for $h_r$ is $\sigma^4/(\sqrt{r+1}\sqrt{J\Gamma})$, where $\Gamma=2^r$, $\sigma=1/(100\Gamma^3\sqrt{r+1})$, $\varepsilon=\sigma^4/(2\Gamma)$ and $J=2[\Gamma^2+(1+\varepsilon)(2\Gamma/\sigma^2)^2\Gamma]$. See the [parameter definitions](Pisier/Parameters.lean) and [positivity proof](Frame/Statement.lean).

## Proof map

1. [Support](Frame/Support.lean) and [Layer](Frame/Layer.lean) convert the scalar hypotheses into the regular incidence and phase data of [Trajectory](Pisier/Trajectory.lean).
2. [Basic](Frame/Basic.lean), [Represent](Frame/Represent.lean) and [Weights](Frame/Weights.lean) give a scalar matrix $R$ of replicated tests. Each test row at depth $t$ occurs $C^{r-t}$ times. Thus each depth receives weight $1/(r+1)$ and $M=8b^3(r+1)kC^{r+1}$.
3. [StackEnergy](Frame/StackEnergy.lean) and [Gram](Frame/Gram.lean) bound $R^*R$ between $M/(k(r+1))$ and $M\Gamma/k$ times the identity. [Normalize](Frame/Normalize.lean) and [Assembly](Frame/Assembly.lean) use $T=\sqrt{M/(r+1)}(R^*R)^{-1/2}$ and $F=\sqrt{r+1}\,RT$. This absorbs the paper's factor $\sqrt k$ into the normalization.
4. [Input](Frame/Input.lean) proves the two initial variance bounds and the energy lower bound for $TX$. [Trace](Frame/Trace.lean) applies [trajectory_average](Pisier/Average.lean) and the common scaling $\sqrt{r+1}$ to obtain $h_r$. [Reindex](Frame/Reindex.lean) transfers the result to consecutive finite indices. [Size](Frame/Size.lean) proves the ceiling and sample bounds. [Equation](Frame/Equation.lean) converts the square-root hypotheses and identifies the rectangular trace with $\operatorname{Tr}|Z|$.
5. For the exact row count with arbitrary positive $b,C$ satisfying $k\le b^r$, use [frame_from_scalar](Frame/Result.lean) and [FlatFrame.equationR](Frame/Equation.lean). This version requires the scalar matrices but no logarithmic estimate on $C$.

The project leaves the probabilistic construction of the scalar systems, the transfer to operator spaces, and the final dimension theorem outside its scope. It makes no assertion settling the linear proportion question.

## Rebuild

Use Lean 4.33.1 and the pinned Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. In a clean copy of this directory, with Elan and Git available, run

```sh
sha256sum -c Frame.sha256
lake exe cache get
lake build Frame
lake env lean Frame.lean
lake env lean Pisier.lean
```

The cache command fetches third-party build artifacts and can be omitted if those dependencies are built from source. The two entry files request axiom reports for 23 extension declarations and 30 earlier declarations. The allowed dependencies are `propext`, `Classical.choice` and `Quot.sound`. The [manifest](Frame.sha256) covers all Lean sources, project configuration, dependency lock, toolchain pin and this document.
