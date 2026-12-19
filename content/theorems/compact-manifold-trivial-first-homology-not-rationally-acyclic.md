---
name: A nontrivial compact manifold with vanishing first homology is not rationally acyclic
kind: implication
hypotheses: [topological-manifold, compact, ~subsingleton, trivial-first-homology]
conclusion: ~rationally-acyclic
status: lean
lean: TopologyByExample.LocalModels.Manifold.not_rationallyAcyclic_of_trivialFirstHomology
---
## Statement

A compact [topological manifold](../properties/topological-manifold.md)
without boundary with at least two points and
[trivial first integral homology](../properties/trivial-first-homology.md)
is not [rationally acyclic](../properties/rationally-acyclic.md).

## Proof

Rational acyclicity would imply path connectedness. Then the dimension
is positive, since a zero-dimensional manifold is discrete. In dimension
one the [classification of compact connected one-manifolds](compact-connected-one-manifold-characterisation.md)
gives a circle, whose first rational homology is $\mathbb Q$.
In every higher dimension vanishing of first integral homology implies
[nonzero top rational homology](compact-manifold-trivial-first-homology-top-homology.md).
Either case contradicts rational acyclicity. $\blacksquare$
