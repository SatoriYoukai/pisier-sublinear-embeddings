# The finite-matrix embedding theorem

[The main theorem](Transfer/Theorem.lean) is `Pisier.Transfer.sublinear_embedding`. Its two inequalities use the row-column functional of Section 4.1 of the paper. This package includes the array construction, the estimates for every finite matrix size, the scaling for counting measure and the exact dimension of the image.

## Statement

For every $0<\alpha<1$ there is a real $C\ge1$ such that for each positive integer $n$, writing $k=\lfloor n^\alpha\rfloor$, we have $1\le k\le n$ and there is one $F\in\mathbb C^{n\times k}$ with $F^*F=nI_k$. For every $1\le q<2$ set $T=n^{-1/q}F$. The complex linear map $x\mapsto Tx$ is injective and its range has complex dimension $k$. For every positive integer $d$ and every tuple $X=(X_i)_{i=1}^k$ of complex $d\times d$ matrices, put
$$
 R(X)=\sum_i X_i X_i^*,\qquad S(X)=\sum_i X_i^* X_i,\qquad
 m_q(D)=\operatorname{Tr}[(DD^*)^{q/2}].
$$
With ordinary trace and counting measure, define
$$
 K_q(X)=\inf_V\left\{(\operatorname{Tr}[R(V)^{q/2}])^{1/q}
       +(\operatorname{Tr}[S(X-V)^{q/2}])^{1/q}\right\},\qquad
 N_q(T,X)=\left(\sum_{s=1}^n m_q\left(\sum_i T_{si}X_i\right)\right)^{1/q}.
$$
Then
$$
 K_q(X)\le C N_q(T,X),\qquad N_q(T,X)\le 2K_q(X).
$$
The constant is uniform in $n,q,d,X$. The frame is chosen before $q,d,X$. The [definitions](Transfer/Basic.lean) use the real part of the trace of the continuous functional calculus on positive matrices. [The spectral formula](Transfer/Moments.lean) gives $m_q(D)=\sum_j s_j(D)^q$ and invariance under adjoint. The theorem permits any finite nonempty index type for $d$. [The entrywise identity](Transfer/Theorem.lean) identifies the matrix action with the same complex linear transformation on every entry.

**Scope.** The operator-space step is external. Section 4.1 of the paper identifies the vector-valued Schatten norms, compares the quotient norm with $K_q$, and invokes the completely bounded norm test. The Lean project does not formalize these identifications, the operator-space quotient, the completely bounded isomorphism, or the paper's sharper forward constant. It makes no claim about linear dimension growth or optimality.

## Proof and differences from the paper

1. For fixed $r\ge3$, [the scalar construction](Scalar/Equation.lean) gives (R) with a positive constant $h_r$ and $F^*F=MI_k$ for all sufficiently large $k$, with
   $$M\le64(r+1)k^{1+3/r}[D\log(2k)]^{r+1}.$$
   Here $D$ and the threshold precede $k$. The [sampling argument](Scalar/Sampling.lean) takes independent samples with replacement and excludes collisions. [Fourier bounds](Scalar/Bounds.lean) and [the deterministic iteration](Frame/Equation.lean) give the same array for all rectangular dimensions.
2. [Choose $r$](Transfer/PowerSize.lean) so that $\alpha(1+3/r)<1$. Eventually $M\le n$ at $k=\lfloor n^\alpha\rfloor$. [Repeat](Transfer/Padding.lean) each row $\lfloor n/M\rfloor$ times, append zero rows and multiply by $\sqrt{n/(M\lfloor n/M\rfloor)}$. Below the threshold use the [coordinate array](Transfer/Coordinate.lean) and the same padding procedure. This gives [one constant](Transfer/Dimension.lean) $0<c\le1$ for (R) with $n$ rows, uniformly in $n$.
3. The [upper bound](Transfer/Forward.lean) follows from the two [Gram identities](Transfer/ActGram.lean), concavity of the trace power and a [block matrix inequality](Transfer/Jensen.lean). The factor two avoids invoking the full Schatten triangle inequality.
4. For the reverse estimate, split $Z=U+V$ by [minimizing](Transfer/MinimumCost.lean) $\operatorname{Tr}\sqrt{R(U)+tI}+\operatorname{Tr}\sqrt{S(V)+tI}$ with $t>0$. Call the two square roots $A,B$. A [trace inequality](Transfer/QuadRoot.lean) freezes the inverse weights at the minimizer, so this split also minimizes $\operatorname{Tr}(A^{-1}R(U))+\operatorname{Tr}(B^{-1}S(V))$. [Stationarity](Transfer/QuadStationary.lean) yields $X_i=A^{-1}U_i=V_i B^{-1}$. [Compactness](Transfer/Minimum.lean) as $t\downarrow0$ gives a [factorization](Transfer/Factor.lean)
   $$ Z_i=AX_i+X_iB,\quad A,B\ge0,\quad R(X),S(X)\le I,\quad R(X)A=A,\quad S(X)B=B.$$
   This one split gives [the bound](Transfer/Split.lean) $K_q(Z)\le m_q(A)^{1/q}+m_q(B)^{1/q}$ for every relevant $q$.
5. Let $a_D(u)$ count singular values of $D$ strictly greater than $u$. Put $L=16/c^2$, $b=c/4$ and $Y_s=\sum_i F_{si}Z_i$. For each $u>0$ take the [spectral bands](Transfer/Bands.lean) $P=1_{(u,Lu]}(A)$ and $Q=1_{[0,Lu]}(B)$. Apply (R) to the [restriction to the range of $P$](Transfer/Projected.lean). The [Sylvester estimate](Transfer/Sylvester.lean), [compression bound](Transfer/Count.lean) and [two scalar Young inequalities](Transfer/Level.lean) give the [averaged estimate](Transfer/Crossing.lean)
   $$ a_A(u)-a_A(Lu)\le (4/c^2)a_B(Lu)+(16L^2/c^2)\mathbb E_s a_{Y_s}(bu). $$
6. [Integrate](Transfer/LayerCake.lean) in $v=u^q$ using finite sums of interval indicators. [Transpose](Transfer/Transpose.lean) to interchange $A$ and $B$ and add the two estimates. This [direct argument](Transfer/Reverse.lean) covers the endpoint and the open interval together, without dyadic lifting. With $W=4(16L^2/c^2)/b^2$, [absorption](Transfer/Absorb.lean) gives the constant $C=2W$. Finally [normalization](Transfer/Normalized.lean) identifies the average over the rows of $F$ with the sum over the rows of $T$.

## Rebuild

Use Lean 4.33.1 with the included toolchain, Lake configuration and dependency lock. Run the following commands from this directory with the Lean toolchain manager and Git available. The cache command downloads prebuilt dependencies.

~~~sh
sha256sum -c Transfer.sha256
lake exe cache get
lake build Transfer
lake env lean Transfer.lean
lake env lean Scalar.lean
lake env lean Frame.lean
lake env lean Pisier.lean
sha256sum -c Transfer.sha256
~~~

[Transfer.lean](Transfer.lean) prints the definitions, the theorem signatures and 48 axiom reports for the transfer. [Scalar.lean](Scalar.lean), [Frame.lean](Frame.lean) and [Pisier.lean](Pisier.lean) cover the underlying construction. All reported dependencies should lie in the set `propext`, `Classical.choice`, `Quot.sound`. The [checksum file](Transfer.sha256) covers all 110 Lean sources, the configuration, toolchain, dependency lock and this guide.
