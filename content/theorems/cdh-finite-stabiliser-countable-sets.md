---
name: Moving a countable set while fixing finitely many points
kind: general
concerns:
  properties: [countable-dense-homogeneous]
status: lean
lean: TopologyByExample.CdhStabilizer.exists_homeomorph_fixing_finset_subset
references:
  - {source: van-mill-2013-n-homogeneity, locator: 'Proposition 4.1, p. 863', note: 'the case of two countable dense sets disjoint from the fixed set in a Tychonoff space'}
---
## Statement

In a [countable dense homogeneous](../properties/countable-dense-homogeneous.md)
space $X$, given a finite set $F \subseteq X$, a countable set
$D \subseteq X \setminus F$ and a countable dense set $E \subseteq X$, there is
a homeomorphism $h$ of $X$ fixing $F$ pointwise with $h(D) \subseteq E$.

## Proof

For each map $u \colon F \to X$ that extends to a homeomorphism of $X$,
choose one such extension $f_u$. We shall enlarge $E$ to a countable set
$M$ so that whenever $u(F) \subseteq M$ we also have $f_u(D) \subseteq M$.

Start with $M_0 = E$. Given $M_n$, adjoin all the sets $f_u(D)$ for which
$u(F) \subseteq M_n$ to form $M_{n+1}$. If $M_n$ is countable, then so
is $M_{n+1}$, since there are only countably many maps from $F$ into
$M_n$. Thus $M = \bigcup_n M_n$ is countable. It has the desired property
because every finite subset of $M$ lies in a single $M_n$.

Now $F \cup E$ and $M$ are countable dense sets, so a homeomorphism $g$
of $X$ carries $F \cup E$ onto $M$. Take $u = g|_F$. Then
$h = g^{-1} \circ f_u$ fixes $F$ pointwise and carries $D$ into
$F \cup E$. Since $D$ misses $F$ and $h$ is injective, $h(D)$ misses
$F$ too. $\blacksquare$
