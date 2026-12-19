---
name: Injective paths in strongly Choquet pseudoradial subparacompact spaces
kind: implication
hypotheses: [strongly-choquet, subparacompact, coherent, pseudoradial, connected, locally-injectively-path-connected]
conclusion: injectively-path-connected
status: lean
lean: TopologyByExample.SubparacompactSpace.paths_of_choquet
---
## Statement

Let $X$ be [strongly Choquet](../properties/strongly-choquet.md),
[subparacompact](../properties/subparacompact.md),
[coherent](../properties/coherent.md) and
[pseudoradial](../properties/pseudoradial.md). If $X$ is
[connected](../properties/connected.md) and
[locally injectively path connected](../properties/locally-injectively-path-connected.md),
then $X$ is [injectively path connected](../properties/injectively-path-connected.md).

## Proof

For continuous maps from a compact Hausdorff parameter space to $X$,
a [compact test](choquet-subparacompact-compact-contact.md) gives a
common specialisation at each limit of parameters where the two
values have a common generalisation.

Relate points having a common specialisation. For fixed $x$, there is
a point $p$ in $\overline{\{x\}}$ to which every point related to $x$
specialises, as in the [countable exit lemma](subparacompact-countable-exit.md).
If this section were not closed, pseudoradiality and that lemma would
give an ordinary sequence in it converging to a point $z$ outside it.
On the one-point compactification of $\mathbb N$ take this convergent
sequence, with value $z$ at infinity, and the constant map at $p$.
At each finite index the sequence term generalises both values.
The compact test gives a common specialisation of $z$ and $p$, hence
of $z$ and $x$, a contradiction.

The [splicing proof](choquet-subparacompact-coherent-k2-injective-paths.md)
now applies. It uses closed sections to arrange the endpoints, then
the compact test on the parameter square to obtain a common
specialisation at the join. These two facts give transitivity of
joinability by injective paths, allowing equal endpoints. The local
hypothesis makes the classes open, so connectedness gives the result. $\blacksquare$
