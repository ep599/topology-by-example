---
name: First countability for pointwise convergence on countable domains
kind: transfer
operator: pointwise-function-space
clauses:
  - [~arg1.countable, ~arg2.first-countable, result.first-countable]
status: lean
lean: TopologyByExample.PointwiseFunctionSpace.firstCountable
---
## Statement

For [countable](../properties/countable.md) $X$ and
[first countable](../properties/first-countable.md) $Y$, the
[pointwise function space](../operators/pointwise-function-space.md)
$C_p(X,Y)$ is first countable.

## Proof

At each $f$, choose a countable local base at every $f(x)$.
Restricting finitely many values to members of their respective bases
gives a local base at $f$. There are countably many finite sets of
coordinates and countably many choices for each set. $\blacksquare$
