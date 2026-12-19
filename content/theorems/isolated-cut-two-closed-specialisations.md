---
name: Two closed specialisations of an isolated point in a cut-point space
kind: general
concerns:
  properties: [cut-point-space, has-isolated-point]
status: lean
lean: TopologyByExample.CutPointSpace.two_closed_specialisations
---
## Statement

In a [cut-point space](../properties/cut-point-space.md), every
[isolated point](../properties/has-isolated-point.md) has two distinct
closed specialisations.

## Proof

Let $p$ be isolated. Its complement is closed and disconnected, so
it splits into disjoint nonempty sets $A,B$ closed in the whole space.
Each meets $\overline{\{p\}}$. Otherwise one of them and the union of
the other with $\overline{\{p\}}$ disconnect the space.

Choose one point of $\overline{\{p\}}$ on each side. Neither is
isolated, since every neighbourhood of either contains $p$. Thus both
are closed by the [open or closed alternative](cut-point-space-open-or-closed.md). $\blacksquare$
