---
name: Embedding the Hilbert cube by ordered products of arcs
kind: general
status: lean
lean: TopologyByExample.CompactGroup.exists_cube_of_arcs
concerns:
  properties: [compact, t2, admits-topological-group-structure]
  spaces: [hilbert-cube]
---
## Statement

Let $H_0\supseteq H_1\supseteq\cdots$ be closed subgroups of a
[compact](../properties/compact.md) [Hausdorff](../properties/t2.md)
topological group $G$ with $\bigcap_n H_n=\{1\}$. Suppose each $H_n$
admits a continuous map $\gamma_n:[0,1]\to H_n$ whose values at
distinct parameters lie in distinct left cosets of $H_{n+1}$. Then
there is an embedding of the [Hilbert cube](../spaces/hilbert-cube/index.md)
into $G$ with closed image.

## Proof

For $x\in[0,1]^{\mathbb{N}}$, put $P_0(x)=1$ and
$P_{n+1}(x)=P_n(x)\gamma_n(x_n)$. Each $P_n$ is continuous. The cosets
$P_n(x)H_n$ are nested since $\gamma_n(x_n)\in H_n$ and $H_{n+1}\subseteq H_n$.
They are nonempty and closed in the compact space $G$, so have a common
point. If $y$ and $z$ are two such points, then $y^{-1}z\in H_n$ for every
$n$, so $y=z$. Call this unique point $f(x)$.

The graph of $f$ is closed, being the intersection of the closed sets
$$
\{(x,y):P_n(x)^{-1}y\in H_n\}.
$$
For any closed $B\subseteq G$, the part of this graph over $B$ in the
second coordinate is compact, so its projection $f^{-1}(B)$ is closed.
Thus $f$ is continuous.

If $x$ and $x'$ first differ at coordinate $n$, then $P_n(x)=P_n(x')$.
After cancelling that common factor, the cosets at stage $n+1$ become
$\gamma_n(x_n)H_{n+1}$ and $\gamma_n(x'_n)H_{n+1}$, which are disjoint.
Thus $f(x)\ne f(x')$. Compactness of the cube and the Hausdorff property
of $G$ now give a closed embedding. $\blacksquare$
