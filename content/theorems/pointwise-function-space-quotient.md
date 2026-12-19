---
name: Pullback along a quotient map of the domain
kind: general
concerns: {properties: [t2]}
status: lean
lean: TopologyByExample.PointwiseFunctionSpace.isClosedEmbedding_precomp
---
## Statement

For a quotient map $q\colon X\to Z$ and a [Hausdorff](../properties/t2.md)
space $Y$, the map between [pointwise function spaces](../operators/pointwise-function-space.md)
$$
C_p(Z,Y)\to C_p(X,Y),\qquad f\mapsto f\circ q,
$$
is a closed embedding.

## Proof

Evaluating the pullback at $x$ just evaluates $f$ at $q(x)$, so the
map is continuous. Since $q$ is onto, every evaluation on $Z$ can be
recovered this way. This gives injectivity and continuity of the inverse
on the image.

The image consists precisely of the continuous functions $g$ constant
on each fibre of $q$. Indeed, such a $g$ factors through $q$ as a map
of sets and the quotient topology makes the resulting function on $Z$
continuous. Each condition $g(x)=g(x')$ for $q(x)=q(x')$ is closed by
Hausdorffness of $Y$, so their intersection is closed. $\blacksquare$
