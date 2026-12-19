---
name: A compact manifold with at least two points is not acyclic
kind: implication
hypotheses: [topological-manifold, compact, ~subsingleton]
conclusion: ~acyclic
status: lean
lean: TopologyByExample.LocalModels.Manifold.not_acyclic
---
## Statement

A [compact](../properties/compact.md) [topological manifold](../properties/topological-manifold.md)
without boundary with at least two points is not [acyclic](../properties/acyclic.md).

## Proof

Suppose $X$ is acyclic. Then $X$ is path-connected, so its dimension
$d$ is positive, since a zero-dimensional manifold is discrete.
If $d=1$, the [classification of compact connected one-manifolds](compact-connected-one-manifold-characterisation.md)
gives a circle,
whose first integral homology is $\mathbb Z$.

For $d\ge 2$, take a [nonzero top class modulo two](compact-manifold-mod-two-top-homology.md)
and lift a representing cycle to an integral chain $c$. Then
$\partial c=2z$ for an integral cycle $z$, since the chain groups
are torsion-free. As $H_{d-1}(X;\mathbb Z)=0$, write $z=\partial b$.
Now $c-2b$ is an integral cycle, so it bounds by $H_d(X;\mathbb Z)=0$.
Reducing the filling modulo two contradicts the choice of class.
$\blacksquare$
