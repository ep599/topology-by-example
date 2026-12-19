---
name: Pointwise group operations
kind: transfer
operator: pointwise-function-space
clauses:
  - [~arg2.admits-topological-group-structure, result.admits-topological-group-structure]
status: lean
lean: TopologyByExample.PointwiseFunctionSpace.admitsGroup
---
## Statement

If $Y$ [admits a topological group structure](../properties/admits-topological-group-structure.md),
then so does the [pointwise function space](../operators/pointwise-function-space.md)
$C_p(X,Y)$ for every space $X$.

## Proof

Choose a compatible group operation on $Y$. The continuous maps form a
subgroup of the product group $Y^X$, since pointwise products and inverses
of continuous maps are continuous. The subspace topology is precisely that
of pointwise convergence. $\blacksquare$
