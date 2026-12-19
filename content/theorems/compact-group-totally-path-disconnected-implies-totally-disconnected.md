---
name: Totally path disconnected compact Hausdorff groups are totally disconnected
kind: implication
hypotheses: [t2, compact, admits-topological-group-structure, totally-path-disconnected]
conclusion: totally-disconnected
status: lean
lean: TopologyByExample.CompactGroup.totallyDisconnected_of_totallyPathDisconnected
---
## Statement

A [compact](../properties/compact.md) [Hausdorff](../properties/t2.md)
space which [admits a topological group structure](../properties/admits-topological-group-structure.md)
and is [totally path disconnected](../properties/totally-path-disconnected.md)
is [totally disconnected](../properties/totally-disconnected.md).

## Proof

Choose a compatible group law. If a connected subset had two distinct
points, the [arc theorem for compact Hausdorff groups](compact-group-arc.md)
would give an embedding of $[0,1]$ in the space. This path would join
two distinct points, contrary to total path disconnectedness.
$\blacksquare$
