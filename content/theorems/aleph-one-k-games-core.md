---
name: Weak local compactness from $k$-covers at cardinality $\aleph_1$
kind: implication
hypotheses: [cardinality-aleph-one, core-compact, strategically-k-menger, k-rothberger]
conclusion: weakly-locally-compact
status: lean
lean: TopologyByExample.CoverGames.CompactBounds.core_of_alephOne
---
## Statement

Let $X$ have [cardinality $\aleph_1$](../properties/cardinality-aleph-one.md).
Suppose $X$ is [strategically $k$-Menger](../properties/strategically-k-menger.md)
and [$k$-Rothberger](../properties/k-rothberger.md).
If $X$ is [core-compact](../properties/core-compact.md), it is
[weakly locally compact](../properties/weakly-locally-compact.md).

## Proof

For each point take an open neighbourhood $V\ll X$. Every open cover
of $X$ has a finite subfamily covering $V$, so the
[compact bound theorem](compact-bounds-aleph-one.md) puts $V$
inside a compact neighbourhood of the point. $\blacksquare$
