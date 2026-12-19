---
name: Separability from a coarser topology on the domain
kind: transfer
operator: pointwise-function-space
clauses:
  - [~arg1.separable-compression, ~arg2.second-countable, ~arg2.path-connected, result.separable]
status: lean
lean: TopologyByExample.PointwiseFunctionSpace.separable
---
## Statement

If $X$ has a [separable metrizable compression](../properties/separable-compression.md)
and $Y$ is [second countable](../properties/second-countable.md) and
[path connected](../properties/path-connected.md), then $C_p(X,Y)$ is
[separable](../properties/separable.md).

## Proof

For $Y$ empty there is at most one function. Otherwise give the set $X$
a coarser separable metrizable topology and call the resulting
[second countable space](separable-metrizable-implies-second-countable.md) $Z$.
The space $C_p(Z,Y)$ has a
[countable network](pointwise-function-space-countable-network.md),
so it is [hereditarily separable](countable-network-implies-hereditarily-separable.md).

Every function continuous on $Z$ is continuous on $X$. This identifies
$C_p(Z,Y)$ with a subspace of $C_p(X,Y)$, since both topologies use
the same evaluations. By [finite interpolation](pointwise-function-space-interpolation.md)
on $Z$ this subspace meets every nonempty basic open set. A countable
dense subset of it is therefore dense in $C_p(X,Y)$. $\blacksquare$
