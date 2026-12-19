---
name: Bihomogeneity from open components
kind: general
concerns:
  properties: [homogeneous, open-components, bihomogeneous]
status: lean
lean: TopologyByExample.PolishSpaces.bihomogeneous_of_open_components
---
## Statement

A [homogeneous](../properties/homogeneous.md) space with
[open components](../properties/open-components.md) is
[bihomogeneous](../properties/bihomogeneous.md) if each component is
bihomogeneous.

## Proof

Take points $x,y$ of the space. The components are closed as well as
open. If the points lie in one component, extend a homeomorphism of that
component interchanging $x$ and $y$ by the identity elsewhere.

If the points lie in distinct components $C,D$, choose a homeomorphism $g$
of the space with $g(x)=y$. Then $g(C)=D$. Using $g$ on $C$, $g^{-1}$ on $D$
and the identity elsewhere gives a homeomorphism interchanging $x$ and $y$.
$\blacksquare$
