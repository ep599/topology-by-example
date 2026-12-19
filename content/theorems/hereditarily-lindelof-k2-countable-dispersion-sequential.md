---
name: Sequentiality from hereditary Lindelöfness in compactly generated spaces with a countable dispersion set
kind: implication
hypotheses: [hereditarily-lindelof, k2-space, has-countable-dispersion-set]
conclusion: sequential
status: lean
lean: TopologyByExample.CompactRadialLayers.sequential_of_dispersion
---
## Statement

Suppose $X$ is [compactly generated](../properties/k2-space.md)
and has [a countable dispersion set](../properties/has-countable-dispersion-set.md).
If $X$ is [hereditarily Lindelöf](../properties/hereditarily-lindelof.md),
then $X$ is [sequential](../properties/sequential.md).

## Proof

Let $A$ be sequentially closed. Apply the
[hereditary Lindelöf lemma](sequentially-closed-compact-intersections.md)
to $A$. The resulting compact intersection and subsequence conditions
give closedness of $A$ by the
[dispersion set criterion](compact-tests-countable-dispersion.md). $\blacksquare$
