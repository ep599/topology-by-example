---
name: A separable pointwise function space gives a compression
kind: transfer
operator: pointwise-function-space
clauses:
  - [~arg1.completely-regular, ~arg1.t1, ~arg2.metrizable, ~arg2.second-countable, ~result.separable, arg1.separable-compression, arg2.totally-path-disconnected]
status: lean
lean: TopologyByExample.PointwiseFunctionSpace.compression_or_totallyPathDisconnected
---
## Statement

Let $X$ be [completely regular](../properties/completely-regular.md)
and [$T_1$](../properties/t1.md), and $Y$ a
[second countable](../properties/second-countable.md)
[metrizable](../properties/metrizable.md) space with a
[nonconstant path](../properties/totally-path-disconnected.md).
If $C_p(X,Y)$ is [separable](../properties/separable.md), then $X$
has a [separable metrizable compression](../properties/separable-compression.md).

## Proof

Take a countable dense family $D$ in $C_p(X,Y)$. Given distinct $x,y$,
some continuous function separates them. Indeed, compose a continuous
map taking $x$ to zero and $y$ to one with a path between distinct points.
The condition $f(x) \ne f(y)$ is open, so some member of $D$ separates them.

The evaluations $x \mapsto (f(x))_{f \in D}$ thus give a continuous
injection into the second countable metrizable space $Y^D$.
The induced topology is coarser than the original topology and makes
$X$ homeomorphic to a subspace of this product. It is therefore
separable and metrizable. $\blacksquare$
