---
name: Pseudonormal cut-point spaces are $T_1$
kind: implication
hypotheses: [cut-point-space, pseudonormal]
conclusion: t1
status: lean
lean: TopologyByExample.CutPointSpace.t1_of_pseudonormal
---
## Statement

Every [pseudonormal](../properties/pseudonormal.md)
[cut-point space](../properties/cut-point-space.md)
is [$T_1$](../properties/t1.md).

## Proof

An isolated point would have
[two distinct closed specialisations](isolated-cut-two-closed-specialisations.md).
Pseudonormality gives disjoint open neighbourhoods of the two closed
singletons. Both neighbourhoods would contain the isolated point.
Thus the space [has no isolated points and is $T_1$](cut-point-space-without-isolated-points-t1.md). $\blacksquare$
