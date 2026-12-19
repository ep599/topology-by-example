---
name: Infinite-dimensional first-countable compact Hausdorff groups contain the Hilbert cube
kind: general
status: lean
lean: TopologyByExample.CompactGroup.exists_hilbertCube
concerns:
  properties: [compact, t2, first-countable, admits-topological-group-structure, finite-dimensional]
  spaces: [hilbert-cube]
references:
  - {source: hofmann-morris-2000-dimension, locator: 'Theorem 3.9', note: 'the more general cube theorem for homogeneous spaces of compact groups'}
---
## Statement

Every [first-countable](../properties/first-countable.md)
[compact](../properties/compact.md) [Hausdorff](../properties/t2.md)
topological group $G$ which is [not finite-dimensional](../properties/finite-dimensional.md)
contains a closed copy of the [Hilbert cube](../spaces/hilbert-cube/index.md).

## Proof

We build descending closed subgroups $H_n$ with trivial intersection,
each containing an arc whose points lie in distinct left cosets of
$H_{n+1}$. The key is to ensure that at each stage the left cosets of
$H_n$ are the fibres of a continuous map from $G$ to a finite cube.
This condition makes $H_n$ closed, since it is a fibre. It is preserved
by intersecting two subgroups with this property, by taking the two maps
together.

Choose a countable neighbourhood base $(U_n)$ at the identity. Start with
$H_0=G$, using a constant map. Given $H_n$, it cannot be totally
disconnected, since [the dimension bound for cosets](compact-group-coset-dimension.md)
would make $G$ finite-dimensional. The
[arc theorem for closed subgroups](compact-group-arc-in-subgroup.md)
gives an arc $\gamma_n:[0,1]\to H_n$ and a continuous unitary
representation $\rho_n$ of $G$ with $\rho_n\circ\gamma_n$ injective.
The real and imaginary parts of the matrix entries, rescaled to $[0,1]$,
distinguish exactly the left cosets of $\ker\rho_n$.

Choose a [subgroup $B_n$ inside $U_n$](compact-group-small-cosets.md)
whose left cosets are likewise fibres of a continuous map to a finite
cube, and put
$$
H_{n+1}=H_n\cap B_n\cap\ker\rho_n.
$$
This preserves the condition on the cosets. Since $H_{n+1}$ lies in
$\ker\rho_n$, distinct points on $\gamma_n$ lie in distinct left cosets
of $H_{n+1}$. Since $H_{n+1}\subseteq U_n$ for every $n$, only the
identity belongs to all the subgroups. The
[ordered products of these arcs](compact-group-cube-from-arcs.md)
therefore give the required embedding. $\blacksquare$
