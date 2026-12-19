---
name: Arcs in closed subgroups of compact Hausdorff groups
kind: general
status: lean
lean: TopologyByExample.CompactGroup.exists_arc_in_subgroup
concerns:
  properties: [compact, t2, admits-topological-group-structure, totally-disconnected]
---
## Statement

Let $H$ be a closed subgroup of a [compact](../properties/compact.md)
[Hausdorff](../properties/t2.md) topological group $G$. If $H$ is
[not totally disconnected](../properties/totally-disconnected.md),
there are a continuous homomorphism $\rho:G\to U(n)$ to a group of
complex unitary matrices and a continuous map $\gamma:[0,1]\to G$ with
image in $H$ such that $\gamma(0)=1$ and $\rho\circ\gamma$ is injective.

## Proof

By hypothesis $H$ has a connected subset containing two distinct points.
Translate it in $H$ to bring one of them to the identity. The other gives
a point $b\ne 1$ of the identity component of $H$.

Since [finite-dimensional unitary representations separate points of $G$](compact-group-unitary-representations-separate.md),
choose a continuous homomorphism $\rho:G\to U(n)$ with $\rho(b)\ne 1$.
The closed subgroup $H$ is compact. Applying the
[one-parameter subgroup theorem](compact-group-one-parameter-subgroup.md)
to $\rho|_H$ gives a continuous homomorphism $\mathbb{R}\to H$ whose
composite with $\rho$ is injective on $[0,1]$. Its restriction to this
interval starts at the identity and gives the required $\gamma$.
$\blacksquare$
