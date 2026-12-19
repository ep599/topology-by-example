---
name: Moving points of a connected set while fixing finitely many other points
kind: general
concerns:
  properties: [separable, countable-dense-homogeneous, t1, has-isolated-point, connected]
status: lean
lean: TopologyByExample.CdhStabilizer.exists_homeomorph_fixing_of_mem_preconnected
---
## Statement

In a [separable](../properties/separable.md)
[countable dense homogeneous](../properties/countable-dense-homogeneous.md)
[$T_1$](../properties/t1.md) space $X$ without
[isolated points](../properties/has-isolated-point.md), given a finite set
$F \subseteq X$ and points $x,y$ in a common connected subset of $X \setminus F$,
there is a homeomorphism of $X$ fixing $F$ pointwise and carrying $x$ to $y$.

## Proof

The orbit of $x$ under all homeomorphisms fixing $F$ pointwise is
[open in $X \setminus F$](cdh-finite-stabiliser-invariant-sets.md),
as is its complement there. A connected subset of $X \setminus F$
containing $x$ therefore lies entirely in this orbit. $\blacksquare$
