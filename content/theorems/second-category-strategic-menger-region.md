---
name: A region with finite dense selections from open covers
kind: general
concerns:
  properties: [second-category, strategically-menger]
status: lean
lean: TopologyByExample.SatE.exists_open_finite_dense_of_secondCategory
---
## Statement

If $X$ is [strategically Menger](../properties/strategically-menger.md)
and of [second category](../properties/second-category.md), there
exists a nonempty open set $W$ such that every open cover of $X$
has a finite subfamily whose union is dense in $W$ after restriction
to $W$.

## Proof

Fix a winning strategy for the second player in the Menger game.
Suppose there is no such $W$. After any finite history, inside any
nonempty open set $O$, we can find a nonempty open subset missed by
the next response to some cover. Indeed, take a cover with no finite
subfamily dense on $O$ and remove the closure of the union of the
response.

Start with $X$ and the empty history. In each current open set take a
maximal disjoint family of nonempty open subsets as above, each labelled
by the history extended by its chosen cover. Maximality makes their
union dense in the parent set, since any open gap would admit another
such subset. Thus each successive level has dense open union in $X$.

Some point belongs to every level, since otherwise the closed nowhere
dense complements would cover $X$. Its unique sets at successive levels
give compatible histories, hence a play missing this point throughout,
contrary to the winning strategy. $\blacksquare$
