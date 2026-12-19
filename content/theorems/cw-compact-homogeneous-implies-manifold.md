---
name: Compact homogeneous CW-complexes are topological manifolds
kind: implication
hypotheses: [cw-complex, compact, homogeneous]
conclusion: topological-manifold
status: lean
lean: TopologyByExample.CWComplexes.cw_compact_homogeneous_manifold
---
## Statement

Every [compact](../properties/compact.md) [homogeneous](../properties/homogeneous.md)
[CW-complex](../properties/cw-complex.md) is a
[topological manifold](../properties/topological-manifold.md) without boundary.

## Proof

If $X$ is empty, dimension zero suffices. Otherwise choose one point in each
open cell. Every subset of the chosen points meets each closed cell in a
finite set, by closure-finiteness. The weak topology makes each such subset
closed in $X$. Thus the chosen points form a compact discrete space, so
there are only finitely many cells.

Choose an open cell $U$ of maximal dimension $n$. Its complement is the
union of the other closed cells, since their boundaries lie in lower
dimensions. Hence $U$ is open in $X$ and homeomorphic to an open ball
in $\mathbb R^n$. By homogeneity the images of $U$ under homeomorphisms
of $X$ cover $X$. A finite subcover gives a countable base by combining
the countable bases of its members. The space is Hausdorff by the
definition of a CW-complex. $\blacksquare$
