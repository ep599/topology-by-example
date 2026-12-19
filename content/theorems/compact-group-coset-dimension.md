---
name: Finite-dimensionality from a totally disconnected subgroup
kind: general
status: lean
lean: TopologyByExample.CompactGroup.FiniteCubeFibres.finiteDimensional
concerns:
  properties: [compact, t2, admits-topological-group-structure, totally-disconnected, finite-dimensional]
---
## Statement

Let $G$ be a [compact](../properties/compact.md)
[Hausdorff](../properties/t2.md) topological group with a
[totally disconnected](../properties/totally-disconnected.md) subgroup $H$.
If there is a continuous map $f:G\to[0,1]^d$ for some $d\in\mathbb{N}$
such that $f(x)=f(y)$ exactly when $x^{-1}y\in H$, then $G$ is
[finite-dimensional](../properties/finite-dimensional.md).

## Proof

Every nonempty fibre of $f$ is a left coset $xH$, homeomorphic to $H$ by
translation. Thus every fibre is totally disconnected. Since the cube
[has finite covering dimension](embeddable-in-euclidean-space-implies-finite-dimensional.md),
the [dimension bound for light maps](light-map-dimension-bound.md)
applies. $\blacksquare$
