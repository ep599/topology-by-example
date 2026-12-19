---
name: The strong Choquet game on coherent core-compact $d$-spaces of size $\aleph_1$
kind: implication
hypotheses: [cardinality-aleph-one, core-compact, coherent, d-space, semiregular]
conclusion: strongly-choquet
status: lean
lean: TopologyByExample.StronglyChoquetSpace.of_coherent_alephOne
---
## Statement

A [semiregular](../properties/semiregular.md)
[core-compact](../properties/core-compact.md)
[coherent](../properties/coherent.md) [$d$-space](../properties/d-space.md)
of [cardinality $\aleph_1$](../properties/cardinality-aleph-one.md)
is [strongly Choquet](../properties/strongly-choquet.md).

## Proof

At a marked point of an open set $U$ reply with a regular open
neighbourhood $V\ll U$. Core compactness gives a neighbourhood way
below $U$, and semiregularity allows it to be shrunk to a regular open
set. This yields decreasing nonempty regular open sets $V_n$ with
$V_{n+1}\ll V_n$.

Suppose their intersection is empty. For each $n$ take $m$ such that
$V_n$ is not contained in $V_m$. Since $V_m$ is regular open,
choose $u_n\in V_n\setminus\overline{V_m}$. No term is a cluster
point of the sequence, since the tail from $m$ lies in $V_m$.

Apply the [thinning construction](aleph-one-lindelof-subsequence.md)
to $(u_n)$, obtaining index sets $S_\alpha$ with decreasing closed
cluster sets $C_\alpha$. The construction itself needs only the
enumeration of $X$. Each $C_\alpha$ meets every $V_n$, since the
terms are eventually in $V_{n+1}\ll V_n$. Indeed, otherwise the open
sets meeting only finitely many terms of the subsequence would cover
$V_n$, and finitely many would cover $V_{n+1}$. The intersection
$D=\bigcap_\alpha C_\alpha$ still meets each $V_n$. Otherwise the
complements of the $C_\alpha$ would cover $V_n$ and one of them would
cover $V_{n+1}$, since they are increasing.

For $p,q\in D$, the subsequences from all sufficiently late stages
converge to both points, by almost containment of the index sets.
At such a stage let $A$ be the range of the subsequence. The
saturations of $A\cup\{p\}$ and $A\cup\{q\}$ are compact, so their
intersection is compact by coherence. It contains the sequence at
that stage and hence a cluster point. This point cannot be above any
term in the specialisation order, since that would make the term a
cluster point of the original sequence. It is therefore above both
$p$ and $q$. The common upper bounds form a compact set by coherence
applied to the saturations of the two singletons. This compact set
meets all sufficiently late $C_\alpha$, hence meets $D$.

Thus $D$ is directed. Its supremum belongs to every $V_n$, since these
open sets are upper sets meeting $D$. This contradiction proves that
the replies have nonempty intersection, as required. $\blacksquare$
