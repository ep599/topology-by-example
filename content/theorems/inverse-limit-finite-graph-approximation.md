---
name: Approximating maps from inverse limits to finite graphs
kind: general
status: lean
lean: TopologyByExample.SequentialInverseLimit.approximate_finGraph
concerns: {properties: [compact, t2, cw-complex, dim-at-most-one]}
---
## Statement

Let $X$ be the inverse limit of a sequence of nonempty compact Hausdorff
spaces $X_n$ with continuous surjective bonding maps, and let
$p_n\colon X\to X_n$ be the projections. Let $G$ be a finite graph
with any compatible metric on its geometric realisation. Loops,
parallel edges and isolated vertices are allowed. For every continuous
$f\colon X\to G$ and every $\varepsilon>0$, each sufficiently large $n$
admits a continuous $g\colon X_n\to G$ such that
$$
d(f(x),g(p_n(x)))<\varepsilon\qquad (x\in X).
$$

## Proof

The graph is compact and locally path connected, since each point has
a neighbourhood basis of intervals, finite stars or singletons. Its
covering dimension is at most one. Indeed, for a finite open cover
choose a member at each vertex and remove the vertex from all the
other members. Shrink the pulled-back cover on each edge interval
to an open cover of multiplicity at most two. These covers agree on
the vertices since the choices there were forced. They descend to the
graph, keeping the chosen cover member at every isolated vertex.
The [approximation theorem for targets of dimension at most one](inverse-limit-curve-approximation.md)
now applies. $\blacksquare$
