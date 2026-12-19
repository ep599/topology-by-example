---
name: Compact neighbourhoods from $k$-covers in pseudoradial spaces of second category and size $\aleph_1$
kind: implication
hypotheses: [pseudoradial, second-category, cardinality-aleph-one, semiregular, strategically-k-menger, k-rothberger]
conclusion: ~nowhere-locally-compact
status: lean
lean: TopologyByExample.CoverGames.not_nowhere_of_secondCategory_alephOne_pseudoradial
---
## Statement

Suppose $X$ is a [semiregular](../properties/semiregular.md)
[pseudoradial space](../properties/pseudoradial.md) of
[second category](../properties/second-category.md) and [cardinality $\aleph_1$](../properties/cardinality-aleph-one.md).
If $X$ is [strategically $k$-Menger](../properties/strategically-k-menger.md)
and [$k$-Rothberger](../properties/k-rothberger.md), then
[some point has a compact neighbourhood](../properties/nowhere-locally-compact.md).

## Proof

The space is [strategically Menger](strategically-k-menger-implies-strategically-menger.md),
so [some point](second-category-semiregular-local-pi-base.md) $p$
has a countable local $\pi$-base. The
[argument for countable $\pi$-character](pseudoradial-k-games-pi-compact-neighbourhood.md)
only needs this one point. If every compact set has empty interior,
the [compact bound](compact-bounds-pseudoradial.md) gives, for each nonempty
open set, an open cover with no finite subfamily covering that set.
Thus the [selection lemma](strategic-k-menger-escaping-selection.md)
applied to the members of this local $\pi$-base, each repeated
infinitely often, gives a sequence clustering at $p$ and eventually
outside each compact set. By pseudoradiality a subsequence
[converges](pseudoradial-cluster-subsequence.md), so its terms
and limit give a compact set contradicting this choice. $\blacksquare$
