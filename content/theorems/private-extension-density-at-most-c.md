---
name: Dense subsets of a private extension bound the original cardinality
kind: transfer
operator: private-extension
clauses:
  - [~result.density-at-most-c, arg1.cardinality-at-most-c]
status: lean
lean: TopologyByExample.PrivateExtension.density_le_iff
lean_proof: >-
  fun h ↦ (TopologyByExample.PrivateExtension.density_le_iff Cardinal.aleph0_le_continuum).mp h
---
## Statement

If the [private extension](../operators/private-extension.md) of $X$ has
[density at most continuum](../properties/density-at-most-c.md), then $X$
has [cardinality at most continuum](../properties/cardinality-at-most-c.md).

## Proof

Every dense set contains all isolated leaves. Choosing the first leaf
over each $x\in X$ gives an injection of $X$ into any such dense set.
$\blacksquare$

The converse follows from the [size bound for the private extension](private-extension-cardinality-at-most-c.md)
and the [density bound by cardinality](cardinality-at-most-c-implies-density-at-most-c.md).
