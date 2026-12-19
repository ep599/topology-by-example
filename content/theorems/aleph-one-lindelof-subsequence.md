---
name: Convergent subsequences in Lindelöf spaces of size $\aleph_1$
kind: general
concerns:
  properties: [lindelof, cardinality-aleph-one, sequentially-compact]
status: lean
lean: TopologyByExample.SequenceLimits.subsequence_of_alephOne
---
## Statement

Suppose $X$ is [Lindelöf](../properties/lindelof.md) and has
[cardinality $\aleph_1$](../properties/cardinality-aleph-one.md).
If every open cover of $X$ has a finite subfamily covering $B\subseteq X$,
then every sequence in $B$ has a subsequence converging in $X$.

## Proof

Enumerate $X$ as $(x_\alpha)_{\alpha<\omega_1}$. Given a sequence in
$B$, choose infinite sets $S_\alpha$ of indices by recursion. At stage
$\alpha$ start with an infinite set almost contained in each earlier
one, where almost containment allows finitely many exceptions.
This is possible by diagonal selection, since there are only countably
many earlier sets and each finite intersection is infinite.

If the sequence on these indices converges to $x_\alpha$, keep the set
as $S_\alpha$. Otherwise thin it to an infinite subset missing a
neighbourhood of $x_\alpha$. Thus if $x_\alpha$ is a cluster point
on $S_\alpha$, it is a limit there.

The cluster sets $C_\alpha$ on $S_\alpha$ are closed and decreasing.
Each is nonempty, since otherwise neighbourhoods meeting only finitely
many terms would cover $X$, and finitely many of them would cover $B$.
If their intersection were empty, their complements would have a
countable subcover. Its indices would be bounded in $\omega_1$, forcing
some $C_\alpha$ to be empty. Thus a point $x_\alpha$ belongs to all
of them and the sequence on $S_\alpha$ converges to it. $\blacksquare$
