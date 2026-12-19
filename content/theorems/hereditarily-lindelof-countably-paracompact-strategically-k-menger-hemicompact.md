---
name: Hemicompactness in hereditarily Lindelöf spaces from the $k$-Menger game
kind: implication
hypotheses: [hereditarily-lindelof, countably-paracompact, strategically-k-menger]
conclusion: hemicompact
status: lean
lean: TopologyByExample.CoverGames.hemi_of_hL_strategicallyKMenger
---
## Statement

Every [hereditarily Lindelöf](../properties/hereditarily-lindelof.md)
[countably paracompact](../properties/countably-paracompact.md)
space that is [strategically $k$-Menger](../properties/strategically-k-menger.md)
is [hemicompact](../properties/hemicompact.md).

## Proof

Fix a winning strategy for the second player. After each finite
history $h$, let $K_h$ be the intersection, over all possible next
$k$-covers, of the closures of the unions of the strategy's responses.

Each $K_h$ is compact. Indeed the space is
[paracompact](lindelof-countably-paracompact-implies-paracompact.md),
so an open cover of the closed set $K_h$ admits a locally finite open
refinement covering $K_h$, by adjoining its complement and discarding
the sets assigned to the complement. Suppose infinitely many refinement
members are nonempty. The open sets meeting only finitely many members
form a $k$-cover, since finitely many neighbourhoods witnessing local
finiteness suffice for any compact set. The union of the finite response
meets only finitely many refinement members. Its closure contains $K_h$,
so these members cover $K_h$ by openness. This gives a finite subcover
of the original cover.

At each history the complements of the closures used in defining $K_h$
cover $X\setminus K_h$. Retain countably many next moves giving the
same intersection, using hereditary Lindelöfness. Starting at the empty
history, this gives a countable tree. If a compact set lay in none of
its $K_h$, at every stage a retained move would force a response whose
union missed a point of that compact set. This contradicts the winning
strategy. The sets $K_h$ on the tree are therefore cofinal among compact
subsets of $X$. $\blacksquare$
