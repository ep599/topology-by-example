---
name: Pointwise contraction
kind: transfer
operator: pointwise-function-space
clauses:
  - [~arg2.contractible, result.contractible]
status: lean
lean: TopologyByExample.PointwiseFunctionSpace.contractible
---
## Statement

If $Y$ is [contractible](../properties/contractible.md), so is the
[pointwise function space](../operators/pointwise-function-space.md)
$C_p(X,Y)$ for every space $X$.

## Proof

Choose a contraction $H$ of $Y$ to $b$. Send $(t,f)$ to the continuous
function $x \mapsto H(t,f(x))$. This assignment is continuous because
at each fixed $x$ it is continuous in $(t,f)$. It contracts the function
space to the constant map at $b$. $\blacksquare$
