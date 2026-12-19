---
name: Nontrivial components after deleting finitely many points
kind: general
concerns:
  properties: [separable, countable-dense-homogeneous, t1, has-isolated-point, connected]
status: lean
lean: TopologyByExample.CdhStabilizer.isOpen_connectedComponentIn_of_nontrivial
---
## Statement

In a [separable](../properties/separable.md)
[countable dense homogeneous](../properties/countable-dense-homogeneous.md)
[$T_1$](../properties/t1.md) space $X$ without
[isolated points](../properties/has-isolated-point.md), if $F \subseteq X$
is finite then every connected component of $X \setminus F$ containing
at least two points is open in $X$.

## Proof

Let $C$ be such a component and $x \in C$. Choose $y \in C$ distinct from
$x$. Every homeomorphism fixing $F \cup \{y\}$ pointwise preserves
$X \setminus F$ and its component containing $y$. Thus
[$C \setminus \{y\}$ is open in $X$](cdh-finite-stabiliser-invariant-sets.md).
This gives an open neighbourhood of $x$ in $C$ for every $x \in C$.
$\blacksquare$
