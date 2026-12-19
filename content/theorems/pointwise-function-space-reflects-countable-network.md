---
name: Recovering a countable network by evaluating twice
kind: transfer
operator: pointwise-function-space
clauses:
  - [~arg1.completely-regular, ~arg2.t1, ~arg2.second-countable, ~result.countable-network, arg1.countable-network, arg2.totally-path-disconnected]
status: lean
lean: TopologyByExample.PointwiseFunctionSpace.reflectCountableNetwork
---
## Statement

Let $X$ be [completely regular](../properties/completely-regular.md) and
let $Y$ be a [second countable](../properties/second-countable.md)
[$T_1$ space](../properties/t1.md) containing a
[nonconstant path](../properties/totally-path-disconnected.md).
If $E = C_p(X,Y)$ has a [countable network](../properties/countable-network.md),
then $X$ has one too.

## Proof

By the [network construction](pointwise-function-space-countable-network.md),
$C_p(E,Y)$ has a countable network. Each $x \in X$ gives a continuous
evaluation $e_x \colon E \to Y$. The map $x \mapsto e_x$ is continuous
since its coordinate at each $f \in E$ is $f$.

Take a path from $a$ to $b$ with $a \ne b$. Given an open neighbourhood
$U$ of $x$, compose the path with a continuous function to $[0,1]$
which is zero at $x$ and one outside $U$. The resulting $f$ takes
the value $a$ at $x$ and $b$ outside $U$. Hence the open condition
$e_z(f) \ne b$ picks out a neighbourhood of $x$ contained in $U$.
The inverse images of the network members therefore form a network
on $X$. $\blacksquare$
