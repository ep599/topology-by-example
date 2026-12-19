---
name: First countability forces a countable domain
kind: transfer
operator: pointwise-function-space
clauses:
  - [~arg1.completely-regular, ~arg1.t1, ~arg2.t1, ~result.first-countable, arg1.countable, arg2.totally-path-disconnected]
status: lean
lean: TopologyByExample.PointwiseFunctionSpace.countable_or_totallyPathDisconnected
---
## Statement

Suppose $X$ is [completely regular](../properties/completely-regular.md)
and [$T_1$](../properties/t1.md), and $Y$ is a $T_1$ space containing
a [nonconstant path](../properties/totally-path-disconnected.md).
If $C_p(X,Y)$ is [first countable](../properties/first-countable.md),
then $X$ is [countable](../properties/countable.md).

## Proof

Take a path from $a$ to $b$ with $a \ne b$. At the constant map with
value $a$, refine a countable local base to one of basic neighbourhoods.
Together these mention only countably many coordinates.

If they miss $x$, the condition $g(x) \ne b$ defines a neighbourhood
containing none of the chosen basic neighbourhoods. Indeed, for any finite
set of controlled coordinates, complete regularity separates $x$ from
this closed set by a map to $[0,1]$. Composing with the path gives a map
equal to $a$ at the controlled coordinates and $b$ at $x$.
This contradiction shows that the coordinates exhaust $X$. $\blacksquare$
