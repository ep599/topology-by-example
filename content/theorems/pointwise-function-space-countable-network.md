---
name: Countable networks for the topology of pointwise convergence
kind: transfer
operator: pointwise-function-space
clauses:
  - [~arg1.countable-network, ~arg2.second-countable, result.countable-network]
status: lean
lean: TopologyByExample.PointwiseFunctionSpace.countableNetwork
---
## Statement

If $X$ has a [countable network](../properties/countable-network.md) and
$Y$ is [second countable](../properties/second-countable.md), then the
[pointwise function space](../operators/pointwise-function-space.md)
$C_p(X,Y)$ has a countable network.

## Proof

Take a countable network $\mathcal N$ on $X$ and a countable base
$\mathcal B$ on $Y$. Form all finite intersections of sets
$$
[N,B] = \{g \in C_p(X,Y) : g(N) \subseteq B\},
\qquad N \in \mathcal N,\ B \in \mathcal B.
$$
There are only countably many such intersections. Given an open restriction
$g(x) \in V$ satisfied by $f$, choose $B$ with $f(x) \in B \subseteq V$
and $N$ with $x \in N \subseteq f^{-1}(B)$. Then $[N,B]$ contains $f$
and enforces the restriction. Doing this for finitely many coordinates
gives the network property. $\blacksquare$
