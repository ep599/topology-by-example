---
name: Metrizability for pointwise convergence on countable domains
kind: transfer
operator: pointwise-function-space
clauses:
  - [~arg1.countable, ~arg2.metrizable, result.metrizable]
status: lean
lean: TopologyByExample.PointwiseFunctionSpace.metrizable
---
## Statement

For [countable](../properties/countable.md) $X$ and
[metrizable](../properties/metrizable.md) $Y$, the
[pointwise function space](../operators/pointwise-function-space.md)
$C_p(X,Y)$ is metrizable.

## Proof

Choose a compatible metric $d$ on $Y$ and an injection $j$ of $X$ into
$\mathbb N$. The sum of $2^{-j(x)}\min\{1,d(f(x),g(x))\}$ over $x \in X$
converges by comparison with the geometric series. The sum is nonnegative
and symmetric, and vanishes exactly when all coordinates agree.
Truncation preserves the triangle inequality since
$\min\{1,s+t\}\le\min\{1,s\}+\min\{1,t\}$ for $s,t\ge 0$.
Summing the inequalities gives the triangle inequality for this metric.

It induces the product topology on $Y^X$. Indeed each coordinate projection is continuous, and the tail after the first $n$
indices is bounded uniformly by a geometric series tending to zero.
Restrict this metric to the continuous maps. $\blacksquare$
