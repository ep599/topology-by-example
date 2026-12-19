---
name: Compact connected metrizable countable dense homogeneous spaces are strongly 2-homogeneous
kind: implication
hypotheses: [compact, connected, metrizable, countable-dense-homogeneous]
conclusion: strongly-2-homogeneous
status: lean
lean: TopologyByExample.PolishSpaces.compact_connected_metrizable_cdh_stronglyTwoHomogeneous
---
## Statement

Every [compact](../properties/compact.md)
[connected](../properties/connected.md)
[metrizable](../properties/metrizable.md)
[countable dense homogeneous](../properties/countable-dense-homogeneous.md)
space is [strongly 2-homogeneous](../properties/strongly-2-homogeneous.md).

## Proof

The space is Lindelöf by compactness and therefore
[separable by metrizability](lindelof-metrizable-implies-separable.md).
The [compact separable case](compact-connected-separable-cdh-implies-strongly-2-homogeneous.md)
gives the conclusion. $\blacksquare$
