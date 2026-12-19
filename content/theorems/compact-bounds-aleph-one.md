---
name: Compact bounds from $k$-covers at cardinality $\aleph_1$
kind: general
concerns:
  properties: [cardinality-aleph-one, strategically-k-menger, k-rothberger]
status: lean
lean: TopologyByExample.CoverGames.CompactBounds.of_alephOne
---
## Statement

Let $X$ have [cardinality $\aleph_1$](../properties/cardinality-aleph-one.md)
and be both [strategically $k$-Menger](../properties/strategically-k-menger.md)
and [$k$-Rothberger](../properties/k-rothberger.md). If every open
cover of $X$ has a finite subfamily covering $B\subseteq X$, then $B$
lies in a compact subset of $X$.

## Proof

The space is [$k$-Menger](k-rothberger-implies-k-menger.md), hence
[$k$-Lindelöf](k-menger-implies-k-lindelof.md) and
[Lindelöf](k-lindelof-implies-lindelof.md). Thus every subsequence of
a sequence in $B$ has a [convergent subsequence](aleph-one-lindelof-subsequence.md).
The terms of the latter together with its limit form a compact set.
By the [compact bound for sequences](compact-bounds-sequences-k-games.md),
the whole original sequence has a compact bound.

If $B$ had no compact bound, the open sets missing at least one point
of $B$ would form a $k$-cover. Indeed the saturation of a compact set
is compact and so misses some point of $B$. Take a countable
$k$-subcover and choose a point of $B$ outside each member. A compact
bound for these points lies in no member of the subcover, a contradiction. $\blacksquare$
