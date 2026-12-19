---
name: Sequentiality from hereditary Lindelöfness in KC $k_1$-spaces
kind: implication
hypotheses: [hereditarily-lindelof, k1-space, kc-space]
conclusion: sequential
status: lean
lean: TopologyByExample.CompactRadialLayers.sequential_of_kc
---
## Statement

Suppose $X$ is both a [$k_1$-space](../properties/k1-space.md) and a
[KC space](../properties/kc-space.md).
If $X$ is [hereditarily Lindelöf](../properties/hereditarily-lindelof.md),
then $X$ is [sequential](../properties/sequential.md).

## Proof

Let $A$ be sequentially closed. Apply the
[hereditary Lindelöf lemma](sequentially-closed-compact-intersections.md)
to $A$. For every compact $K$, the intersection $A\cap K$ is
compact and hence closed by the KC property. Thus $A$ is closed
by the $k_1$ property. $\blacksquare$
