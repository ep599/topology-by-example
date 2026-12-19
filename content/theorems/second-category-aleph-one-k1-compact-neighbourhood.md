---
name: Compact neighbourhoods from $k$-covers in $k_1$ spaces of second category and size $\aleph_1$
kind: implication
hypotheses: [k1-space, second-category, cardinality-aleph-one, semiregular, strategically-k-menger, k-rothberger]
conclusion: ~nowhere-locally-compact
status: lean
lean: TopologyByExample.CoverGames.not_nowhere_of_secondCategory_alephOne_kOne
---
## Statement

Suppose $X$ is a [semiregular](../properties/semiregular.md)
[$k_1$-space](../properties/k1-space.md) of
[second category](../properties/second-category.md) and [cardinality $\aleph_1$](../properties/cardinality-aleph-one.md).
If $X$ is [strategically $k$-Menger](../properties/strategically-k-menger.md)
and [$k$-Rothberger](../properties/k-rothberger.md), then
[some point has a compact neighbourhood](../properties/nowhere-locally-compact.md).

## Proof

The space is [strategically Menger](strategically-k-menger-implies-strategically-menger.md),
so [some point](second-category-semiregular-local-pi-base.md) $p$
has a countable local $\pi$-base. The
[argument for countable $\pi$-character](k1-k-games-pi-compact-neighbourhood.md)
only needs this one point. If every compact set has empty interior,
the [compact bound](compact-bounds-k1.md) gives, for each nonempty
open set, an open cover with no finite subfamily covering that set.
Thus the [selection lemma](strategic-k-menger-escaping-selection.md)
applied to the members of this local $\pi$-base, each repeated
infinitely often, gives a sequence clustering at $p$ and eventually
outside each compact set. Discard an initial segment so the sequence
avoids the compact saturation of $\{p\}$. The union of the closures
of the remaining singletons misses $p$. It meets each compact set
in a relatively closed subset, since only the finitely many terms in
its saturation can contribute. Thus the union is closed by the $k_1$
property, contradicting clustering at $p$. $\blacksquare$
