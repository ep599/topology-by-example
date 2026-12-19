---
name: An infinite compact subset of the domain forces meagreness
kind: transfer
operator: pointwise-function-space
clauses:
  - [~arg1.completely-regular, ~arg1.t1, ~arg2.path-connected, ~result.second-category, arg1.anticompact, arg2.pseudocompact]
status: lean
lean: TopologyByExample.PointwiseFunctionSpace.anticompact_or_pseudocompact
---
## Statement

Suppose $X$ is [completely regular](../properties/completely-regular.md)
and [$T_1$](../properties/t1.md) and contains an
[infinite compact subset](../properties/anticompact.md).
If $Y$ is [path connected](../properties/path-connected.md) and fails to be
[pseudocompact](../properties/pseudocompact.md), then $C_p(X,Y)$ is
[meagre](../properties/second-category.md).

## Proof

Take an infinite compact $K \subseteq X$ and an unbounded continuous map
$u \colon Y \to \mathbb R$. For each natural number $n$ put
$$
A_n = \{f \in C_p(X,Y) : |u(f(x))| \le n \text{ for every } x \in K\}.
$$
Each $A_n$ is closed by continuity of evaluation. The sets cover the
function space since $u \circ f$ is bounded on $K$.

Given a nonempty basic open set, choose $x \in K$ outside its finitely
many controlled coordinates. By [finite interpolation](pointwise-function-space-interpolation.md)
we may preserve the controlled values of a member while prescribing
at $x$ a value $y$ with $|u(y)|>n$. Thus each $A_n$ has empty interior.
$\blacksquare$
