---
name: Finite-dimensional unitary representations separate points of compact Hausdorff groups
kind: general
status: lean
lean: TopologyByExample.CompactGroup.exists_unitary_detector
concerns:
  properties: [compact, t2, admits-topological-group-structure]
---
## Statement

If $G$ is a [compact](../properties/compact.md)
[Hausdorff](../properties/t2.md) topological group and $x\ne 1$ in $G$,
there is a continuous homomorphism $\rho:G\to U(n)$ to a group of
complex unitary matrices with $\rho(x)\ne 1$.

## Proof

We find a finite-dimensional space of functions preserved by translation
on which translation by $x$ moves some vector.

*A compact operator commuting with translations.* Let $\mu$ be Haar
probability measure on $G$. Every nonempty open set has positive measure
because finitely many left translates cover $G$. On the complex Hilbert
space $L^2(G,\mu)$ the operators $L_a v(y)=v(a^{-1}y)$ are unitary and
$L_aL_b=L_{ab}$.

By [normality](compact-t2-implies-normal.md) and
[Urysohn's lemma](urysohns-lemma.md), choose a continuous real function
$f$ with $f(1)\ne f(x)$. Then $w=L_x f-f$ is nonzero at $x$ and hence
nonzero in $L^2$. Put
$$
Tv(y)=\int_G \overline{w(y^{-1}z)}v(z)\,d\mu(z).
$$
The kernel is continuous in $y$ uniformly over $z$ by compactness, and
$\int_G |v|\,d\mu\le\|v\|_2$. Thus $T$ maps the unit ball to a uniformly
bounded equicontinuous set of continuous functions, relatively compact
in the uniform norm by Arzelà–Ascoli and hence in $L^2$. Substituting
$az$ for $z$ gives $TL_a=L_aT$. Since $L_a^*=L_{a^{-1}}$, also $T^*$
commutes with every $L_a$.

*A finite-dimensional subspace.* The compact self-adjoint operator
$S=T^*T$ satisfies $L_x Sf-Sf=Sw\ne 0$, since $Tw$ is continuous with
$Tw(1)=\|w\|_2^2>0$ and $\langle w,Sw\rangle=\|Tw\|_2^2$.
By the spectral theorem the range of $S$ lies in the closed span of its
eigenspaces for nonzero eigenvalues. Each is finite-dimensional and
preserved by every $L_a$. On at least one of them, say $V$, the
operator $L_x$ differs from the identity.

For $v\in V$ the function $Tv$ is continuous, so its translates vary
continuously in the uniform norm by compactness. Thus $a\mapsto TL_a v$
is continuous in $L^2$. On $V$, the operator $T$ is injective since
$S$ has nonzero eigenvalue there, and its inverse on $T(V)$ is continuous
by finite dimensionality. Hence $a\mapsto L_a v$ is continuous. In an
orthonormal basis of $V$ the matrices of the restrictions $L_a|_V$ give
the required homomorphism. $\blacksquare$
