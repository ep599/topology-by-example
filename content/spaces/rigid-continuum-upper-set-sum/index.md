---
name: Rigid continuum upper-set sum
construction: base
conditions:
  - {condition: nonempty, status: lean, lean: instance}
  - {condition: nontrivial, status: lean, lean: instance}
lean:
  type: TopologyByExample.RigidContinuumUpperSetSum.Space
  module: TopologyByExample.Spaces.UpperSetSumExtent
forms:
  subject: the rigid continuum upper-set sum
---
## Definition

Let $\kappa$ be the least ordinal of cardinality $\mathfrak c$. Take a
separate copy of $[0,\alpha]$ for each $\alpha<\kappa$. A set is open
if its intersection with every copy is upward closed. This condition
is preserved under arbitrary unions and intersections.

## Description

Each copy is a clopen connected component. The component order types
are all different, which gives [rigidity](rigid.md). Their least points
form a [closed discrete set of cardinality $\mathfrak c$](closed-discrete-continuum.md).
Principal upper sets give a basis of the same size. For a larger index
set see the [rigid supercontinuum upper-set sum](../rigid-supercontinuum-upper-set-sum/index.md).
