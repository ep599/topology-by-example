---
name: Weakly infinite-dimensional first-countable compact Hausdorff groups are finite-dimensional
kind: implication
hypotheses: [t2, compact, first-countable, admits-topological-group-structure, weakly-infinite-dimensional]
conclusion: finite-dimensional
status: lean
lean: TopologyByExample.CompactGroup.finiteDimensional_of_weaklyInfiniteDimensional
---
## Statement

A [first-countable](../properties/first-countable.md) [compact](../properties/compact.md)
[Hausdorff](../properties/t2.md) space which
[admits a topological group structure](../properties/admits-topological-group-structure.md)
and is [weakly infinite-dimensional](../properties/weakly-infinite-dimensional.md)
is [finite-dimensional](../properties/finite-dimensional.md).

## Proof

Weak infinite dimensionality passes to every closed subspace $C$.
Indeed, disjoint closed pairs in $C$ are closed pairs in the whole space.
Choose partitions for them with empty intersection. Intersecting the
partitions and their two open sides with $C$ gives partitions in $C$,
still with empty intersection.

Choose a compatible group operation. If the space were infinite-dimensional
it would [contain a closed copy of the Hilbert cube](compact-group-hilbert-cube.md),
which [fails to be weakly infinite-dimensional](../spaces/hilbert-cube/weakly-infinite-dimensional.md).
This contradicts the preceding observation. $\blacksquare$
