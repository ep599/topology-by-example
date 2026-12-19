---
name: Countable tightness from countable spread in compactly generated spaces with a countable dispersion set
kind: implication
hypotheses: [countable-spread, k2-space, has-countable-dispersion-set]
conclusion: countable-tightness
status: lean
lean: TopologyByExample.CompactRadialLayers.tight_of_dispersion
---
## Statement

Suppose $X$ is [compactly generated](../properties/k2-space.md)
and has [a countable dispersion set](../properties/has-countable-dispersion-set.md). If $X$ has
[countable spread](../properties/countable-spread.md), it has
[countable tightness](../properties/countable-tightness.md).

## Proof

Given $S\subseteq X$, take $A$ to be the union of the closures of
countable subsets of $S$. A countable union of countable sets is
countable, so the closure of each countable subset of $A$ lies in $A$.
Apply the [countable spread lemma](countable-closures-compact-intersections.md)
to $A$. The resulting compact intersection and subsequence conditions
give closedness of $A$ by the
[dispersion set criterion](compact-tests-countable-dispersion.md).
As $S\subseteq A\subseteq\overline S$, this gives $A=\overline S$. $\blacksquare$
