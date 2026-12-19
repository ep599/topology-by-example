---
name: Injectively path connected cut-point spaces satisfying the countable chain condition are Hausdorff
kind: implication
hypotheses: [cut-point-space, countable-chain-condition, injectively-path-connected]
conclusion: t2
status: lean
lean: TopologyByExample.CutPointSpace.t2_of_injectivelyPathConnected
---
## Statement

Every [injectively path connected](../properties/injectively-path-connected.md)
[cut-point space](../properties/cut-point-space.md) satisfying the
[countable chain condition](../properties/countable-chain-condition.md)
is [Hausdorff](../properties/t2.md).

## Proof

A cut-point space has more than one point. No point can be isolated,
since an injective path from it to another point would have an open
singleton in the unit interval as the inverse image of that point.
Thus the space is [$T_1$](cut-point-space-without-isolated-points-t1.md).
Any two distinct points are the endpoints of an injective path, so
[they have disjoint open neighbourhoods](cut-point-space-ccc-path-endpoints.md). $\blacksquare$
