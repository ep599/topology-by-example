---
name: Moving ordered pairs in connected countable dense homogeneous spaces without cut points
kind: implication
hypotheses: [connected, separable, countable-dense-homogeneous, ~cut-point-space]
conclusion: strongly-2-homogeneous
status: lean
lean: TopologyByExample.PolishSpaces.connected_separable_cdh_stronglyTwoHomogeneous
references:
  - {source: van-mill-2013-n-homogeneity, locator: 'Theorem 3.4, p. 862', note: 'the case of ordered pairs in an infinite Tychonoff space with no cut point'}
---
## Statement

Every [connected](../properties/connected.md)
[separable](../properties/separable.md)
[countable dense homogeneous](../properties/countable-dense-homogeneous.md)
space that is not a [cut-point space](../properties/cut-point-space.md)
is [strongly 2-homogeneous](../properties/strongly-2-homogeneous.md).

## Proof

Take two ordered pairs $(a,b)$ and $(p,q)$ in $X$ with $a \ne b$ and $p \ne q$.
The space is [$T_1$](separable-cdh-implies-t1.md), so by connectedness it
[has no isolated points](connected-t1-has-isolated-point-implies-subsingleton.md).
Its [homeomorphism orbits are open](separable-cdh-implies-open-orbits.md),
so it is [homogeneous](open-orbits-connected-implies-homogeneous.md).
If $p$ were a cut point, then
[every point would be one](homogeneous-has-cut-point-implies-cut-point-space.md),
contrary to hypothesis.

Choose a homeomorphism $g$ of $X$ with $g(a) = p$. Both $g(b)$ and $q$
lie in the connected set $X \setminus \{p\}$. Hence a
[homeomorphism $h$ fixing $p$](cdh-finite-stabiliser-connected-sets.md)
carries $g(b)$ to $q$. The composite $h \circ g$ carries $(a,b)$ to
$(p,q)$. $\blacksquare$
