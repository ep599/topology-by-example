---
name: A point of countable $\pi$-character from a Menger strategy
kind: general
concerns:
  properties: [semiregular, second-category, strategically-menger, hereditarily-lindelof, cardinality-aleph-one, countable-pi-character]
status: lean
lean: TopologyByExample.CoverGames.exists_localPiBase_of_secondCategory_menger
---
## Statement

Let $X$ be [semiregular](../properties/semiregular.md),
[strategically Menger](../properties/strategically-menger.md) and of
[second category](../properties/second-category.md). If $X$ is
[hereditarily Lindelöf](../properties/hereditarily-lindelof.md) or
[has cardinality $\aleph_1$](../properties/cardinality-aleph-one.md),
then some point has a [countable local $\pi$-base](../properties/countable-pi-character.md).

## Proof

There is a [nonempty open set](second-category-strategic-menger-region.md)
$W$ on which each open cover of $X$ has a finite subfamily with dense
union. Suppose no point has a countable local $\pi$-base. We shall
choose regular open sets $A_\alpha$ for $\alpha<\omega_1$ so that no
finite union of them is dense on $W$.

At stage $\alpha$, for each finite $F\subseteq\alpha$ form the
nonempty open set
$$B_F=W\setminus\bigcup_{\beta\in F}\overline{A_\beta}.$$
For any prescribed $x_\alpha$ there is a neighbourhood containing none
of these countably many sets as a subset. Shrink it to a regular open
neighbourhood $A_\alpha$. Each $B_F$ meets the complement of
$\overline{A_\alpha}$, since an open subset of $\overline{A_\alpha}$
would lie in $A_\alpha$. This preserves the condition.

No family constructed this way can cover $X$, by the choice of $W$.
When $|X|=\aleph_1$, take the points $x_\alpha$ to enumerate $X$,
giving a contradiction. In the hereditarily Lindelöf case, always take
$x_\alpha$ outside the earlier sets. Then no countable subfamily covers
the union of the $A_\alpha$, since a countable set of indices is
bounded in $\omega_1$. This too is impossible. $\blacksquare$
