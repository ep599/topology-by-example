---
name: Collectionwise Hausdorff cut-point spaces are $T_1$
kind: implication
hypotheses: [cut-point-space, collectionwise-hausdorff]
conclusion: t1
status: lean
lean: TopologyByExample.CutPointSpace.t1_of_collectionwiseHausdorff
---
## Statement

Every [collectionwise Hausdorff](../properties/collectionwise-hausdorff.md)
[cut-point space](../properties/cut-point-space.md)
is [$T_1$](../properties/t1.md).

## Proof

An isolated point would have
[two distinct closed specialisations](isolated-cut-two-closed-specialisations.md).
The two closed points form a closed discrete set, so they have disjoint
open neighbourhoods. Both neighbourhoods would contain the isolated point.
Thus the space [has no isolated points and is $T_1$](cut-point-space-without-isolated-points-t1.md). $\blacksquare$
