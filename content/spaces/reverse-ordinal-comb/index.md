---
name: Reverse ordinal comb
construction: base
conditions:
  - {condition: nonempty, status: lean, lean: instance}
  - {condition: nontrivial, status: lean, lean: instance}
lean:
  type: TopologyByExample.ReverseOrdinalComb.Space
  module: TopologyByExample.Spaces.ReverseOrdinalComb
forms:
  subject: the reverse ordinal comb
---
## Definition

Let $\kappa$ be the least ordinal of cardinality $2^{2^{\mathfrak c}}$.
For each $\alpha<\kappa$ take a node $x_\alpha$ and a leaf $y_\alpha$,
all distinct. Write
$$
U_\alpha=\{x_\beta,y_\beta:\beta\le\alpha\}.
$$
A set is open if it contains $U_\alpha$ whenever it contains $x_\alpha$.
This condition is preserved by arbitrary unions and intersections.
The sets $U_\alpha$ are the smallest neighbourhoods of their respective
nodes, and each leaf is isolated.

## Description

The nested neighbourhoods of the nodes make the space [rigid](rigid.md).
Every sequence [converges to some node](sequentially-compact.md).
Yet no countable family of these neighbourhoods reaches all the isolated
leaves, so the space [fails to be weakly Lindelöf](weakly-lindelof.md).
