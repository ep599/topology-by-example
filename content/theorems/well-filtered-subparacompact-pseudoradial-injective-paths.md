---
name: Injective paths in well-filtered pseudoradial subparacompact spaces
kind: implication
hypotheses: [well-filtered, subparacompact, coherent, pseudoradial, connected, locally-injectively-path-connected]
conclusion: injectively-path-connected
status: lean
lean: TopologyByExample.SubparacompactSpace.paths_of_wellFiltered
---
## Statement

Let $X$ be [well-filtered](../properties/well-filtered.md),
[subparacompact](../properties/subparacompact.md),
[coherent](../properties/coherent.md) and
[pseudoradial](../properties/pseudoradial.md). If $X$ is
[connected](../properties/connected.md) and
[locally injectively path connected](../properties/locally-injectively-path-connected.md),
then $X$ is [injectively path connected](../properties/injectively-path-connected.md).

## Proof

On a compact Hausdorff parameter space, the set where two continuous
maps to $X$ have a [common generalisation](common-generalisations-compact-tests.md)
is closed. Such values also have a
[common specialisation](subparacompact-common-specialisation.md).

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
