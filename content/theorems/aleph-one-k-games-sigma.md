---
name: $\sigma$-compactness from $k$-covers at cardinality $\aleph_1$
kind: implication
hypotheses: [cardinality-aleph-one, sigma-relatively-compact, strategically-k-menger, k-rothberger]
conclusion: sigma-compact
status: lean
lean: TopologyByExample.CoverGames.CompactBounds.sigma_of_alephOne
---
## Statement

Let $X$ have [cardinality $\aleph_1$](../properties/cardinality-aleph-one.md).
Suppose $X$ is [strategically $k$-Menger](../properties/strategically-k-menger.md)
and [$k$-Rothberger](../properties/k-rothberger.md).
If $X$ is [$\sigma$-relatively compact](../properties/sigma-relatively-compact.md),
it is [$\sigma$-compact](../properties/sigma-compact.md).

## Proof

Choose a countable cover by relatively compact sets. The
[compact bound theorem](compact-bounds-aleph-one.md) enlarges each
member to a compact set, giving a countable compact cover. $\blacksquare$
