---
name: Finite interpolation with a path connected target
kind: general
concerns:
  properties: [completely-regular, t1, path-connected]
  operators: [pointwise-function-space]
status: lean
lean: TopologyByExample.PointwiseFunctionSpace.exists_interpolant_on
---
## Statement

Let $X$ be [completely regular](../properties/completely-regular.md)
and [$T_1$](../properties/t1.md), and $Y$ [path connected](../properties/path-connected.md).
Given a finite set $F \subseteq X$, an open set $U \supseteq F$ and a point
$b \in Y$, every map $F \to Y$ extends to a continuous map $X \to Y$
equal to $b$ outside $U$.

## Proof

Assign $b$ off $F$ to regard the prescribed values as a function on $X$.
Induct on $|F|$, starting with the constant map at $b$. For $x \in F$,
choose a closed neighbourhood $A$ of $x$ inside $U$ missing $F \setminus \{x\}$.
Interpolate on the remaining points inside $U \setminus A$ by induction.
The resulting map is constant at $b$ throughout $A$.

Choose a continuous function to $[0,1]$ equal to zero at $x$ and one off
the interior of $A$. Compose it with a path from the prescribed value
at $x$ to $b$. Use this map on $A$ and the previous map off its interior.
They agree on the boundary, so the pasted map is continuous. $\blacksquare$
