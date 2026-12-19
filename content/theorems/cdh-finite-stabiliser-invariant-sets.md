---
name: Open sets from finite pointwise stabilisers
kind: general
concerns:
  properties: [separable, countable-dense-homogeneous, t1, has-isolated-point]
status: lean
lean: TopologyByExample.CdhStabilizer.isOpen_of_invariant
references:
  - {source: van-mill-2013-n-homogeneity, locator: 'Corollary 3.3, p. 862', note: 'in the setting of weak countable dense homogeneity for Tychonoff spaces'}
---
## Statement

Let $X$ be a [separable](../properties/separable.md)
[countable dense homogeneous](../properties/countable-dense-homogeneous.md)
[$T_1$](../properties/t1.md) space without
[isolated points](../properties/has-isolated-point.md), and $F$ a finite subset
of $X$. If $B \subseteq X$ is invariant under all homeomorphisms of $X$
fixing $F$ pointwise, then $B \setminus F$ is open in $X$.

## Proof

Take a countable dense set $D$ disjoint from $F$. Indeed, removing $F$
from any countable dense set leaves it dense, since each nonempty open set
is infinite and remains open on removing finitely many points.

Put $E = D \cap B$. We first show that $\overline E \setminus F \subseteq B$.
The countable set
$$
A = E \cup (D \setminus \overline E)
$$
is dense. Any open set meeting $\overline E$ meets $E$, and any nonempty
open set missing $\overline E$ meets $D \setminus \overline E$.

For $p \in \overline E \setminus F$, choose a
[homeomorphism fixing $F$ pointwise](cdh-finite-stabiliser-countable-sets.md)
that carries $D \cup \{p\}$ into $A$. It sends $E$ into $A \cap B = E$,
so it sends $p$ into $A \cap \overline E = E$. Invariance now gives $p \in B$.

Applying the same argument to $X \setminus B$ shows that
$\overline{D \setminus B} \setminus F$ misses $B$. Since $\overline E$
and $\overline{D \setminus B}$ together cover $X$, we have
$$
B \setminus F = X \setminus (F \cup \overline{D \setminus B}),
$$
an open set. $\blacksquare$
