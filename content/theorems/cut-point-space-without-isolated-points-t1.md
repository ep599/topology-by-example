---
name: Cut-point spaces without isolated points are $T_1$
kind: implication
hypotheses: [cut-point-space, ~has-isolated-point]
conclusion: t1
status: lean
lean: TopologyByExample.CutPointSpace.t1_of_no_isolated
---
## Statement

Every [cut-point space](../properties/cut-point-space.md) without
[isolated points](../properties/has-isolated-point.md)
is [$T_1$](../properties/t1.md).

## Proof

Each singleton is [open or closed](cut-point-space-open-or-closed.md).
No singleton is open, so every singleton is closed. $\blacksquare$
