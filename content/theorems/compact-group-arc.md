---
name: Compact Hausdorff groups with a nontrivial connected component contain an arc
kind: general
status: lean
lean: TopologyByExample.CompactGroup.exists_arc
concerns:
  properties: [compact, t2, admits-topological-group-structure, totally-disconnected]
---
## Statement

If a [compact](../properties/compact.md) [Hausdorff](../properties/t2.md)
topological group $G$ is [not totally disconnected](../properties/totally-disconnected.md),
there is an embedding $\gamma:[0,1]\to G$ with closed image and
$\gamma(0)=1$.

## Proof

Apply the [theorem on arcs in closed subgroups](compact-group-arc-in-subgroup.md)
to $G$ itself. It gives a continuous map $\gamma:[0,1]\to G$ starting at
the identity and injective even after composition with a representation.
Thus $\gamma$ is injective. It is a closed embedding since the interval
is compact and $G$ is Hausdorff. $\blacksquare$
