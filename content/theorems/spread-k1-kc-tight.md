---
name: Countable tightness from countable spread in KC $k_1$-spaces
kind: implication
hypotheses: [countable-spread, k1-space, kc-space]
conclusion: countable-tightness
status: lean
lean: TopologyByExample.CompactRadialLayers.tight_of_kc
---
## Statement

Suppose $X$ is both a [$k_1$-space](../properties/k1-space.md) and a
[KC space](../properties/kc-space.md). If $X$ has
[countable spread](../properties/countable-spread.md), it has
[countable tightness](../properties/countable-tightness.md).

## Proof

Given $S\subseteq X$, take $A$ to be the union of the closures of
countable subsets of $S$. A countable union of countable sets is
countable, so the closure of each countable subset of $A$ lies in $A$.
Apply the [countable spread lemma](countable-closures-compact-intersections.md)
to $A$. For every compact $K$, the intersection $A\cap K$ is
compact and hence closed by the KC property. Thus $A$ is closed
by the $k_1$ property.
As $S\subseteq A\subseteq\overline S$, this gives $A=\overline S$. $\blacksquare$
