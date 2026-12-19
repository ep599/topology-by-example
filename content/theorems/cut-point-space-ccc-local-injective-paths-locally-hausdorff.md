---
name: Local Hausdorffness from injective paths in cut-point spaces
kind: implication
hypotheses: [cut-point-space, countable-chain-condition, locally-injectively-path-connected]
conclusion: locally-hausdorff
status: lean
lean: TopologyByExample.CutPointSpace.locallyHausdorff_of_locallyInjectivelyPathConnected
---
## Statement

Every [locally injectively path connected](../properties/locally-injectively-path-connected.md)
[cut-point space](../properties/cut-point-space.md) satisfying the
[countable chain condition](../properties/countable-chain-condition.md)
is [locally Hausdorff](../properties/locally-hausdorff.md).

## Proof

Each point is [open or closed](cut-point-space-open-or-closed.md).
An isolated point is closed here. Indeed, if it specialised to a
different point, every injectively path connected neighbourhood of
that point would contain the isolated point. An injective path joining
them would pull the open singleton back to an open singleton of the
unit interval, which is impossible.

Thus the space is $T_1$. In any injectively path connected open
neighbourhood, distinct points are endpoints of an injective path
in the ambient space. Restrict their
[disjoint open neighbourhoods](cut-point-space-ccc-path-endpoints.md)
to conclude that the given neighbourhood is Hausdorff. $\blacksquare$
