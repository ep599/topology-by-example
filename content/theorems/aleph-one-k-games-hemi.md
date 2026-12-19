---
name: Hemicompactness from $k$-covers at cardinality $\aleph_1$
kind: implication
hypotheses: [cardinality-aleph-one, markov-k-menger, k-rothberger]
conclusion: hemicompact
status: lean
lean: TopologyByExample.CoverGames.CompactBounds.hemi_of_alephOne
---
## Statement

Let $X$ have [cardinality $\aleph_1$](../properties/cardinality-aleph-one.md).
Suppose $X$ is [Markov $k$-Menger](../properties/markov-k-menger.md)
and [$k$-Rothberger](../properties/k-rothberger.md).
Then $X$ is [hemicompact](../properties/hemicompact.md).

## Proof

The [Markov strategy](markov-k-menger-relative-cofinal.md) gives a
countable family of relatively compact sets such that every compact
set lies in some member. A Markov strategy also works with full
information, so the [compact bound theorem](compact-bounds-aleph-one.md)
enlarges these sets to a cofinal family of compact sets. $\blacksquare$
