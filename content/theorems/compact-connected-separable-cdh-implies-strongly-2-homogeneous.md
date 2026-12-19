---
name: Compact connected separable countable dense homogeneous spaces are strongly 2-homogeneous
kind: implication
hypotheses: [compact, connected, separable, countable-dense-homogeneous]
conclusion: strongly-2-homogeneous
status: lean
lean: TopologyByExample.PolishSpaces.compact_connected_separable_cdh_stronglyTwoHomogeneous
---
## Statement

Every [compact](../properties/compact.md)
[connected](../properties/connected.md)
[separable](../properties/separable.md)
[countable dense homogeneous](../properties/countable-dense-homogeneous.md)
space is [strongly 2-homogeneous](../properties/strongly-2-homogeneous.md).

## Proof

[No cut-point space is compact](cut-point-space-implies-not-compact.md),
so the [ordered pair theorem](connected-separable-cdh-not-cut-point-space-implies-strongly-2-homogeneous.md)
applies. $\blacksquare$
