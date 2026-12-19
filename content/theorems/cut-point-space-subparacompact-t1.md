---
name: Subparacompact cut-point spaces are $T_1$
kind: implication
hypotheses: [cut-point-space, subparacompact]
conclusion: t1
status: lean
lean: TopologyByExample.CutPointSpace.t1_of_subparacompact
---
## Statement

Every [subparacompact](../properties/subparacompact.md)
[cut-point space](../properties/cut-point-space.md)
is [$T_1$](../properties/t1.md).

## Proof

An isolated point would have
[two distinct closed specialisations](isolated-cut-two-closed-specialisations.md).
By [subparacompactness](subparacompact-common-specialisation.md),
these two points would have a common specialisation, which is impossible
for distinct closed points.
Thus the space [has no isolated points and is $T_1$](cut-point-space-without-isolated-points-t1.md). $\blacksquare$
