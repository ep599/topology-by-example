---
name: Bounding homeomorphism orbits by a global π-base
kind: implication
hypotheses: [semiregular, countable-pi-character, torsion-homeomorphism-group, finitely-many-orbits, density-at-most-c]
conclusion: cardinality-at-most-2-to-c
status: lean
lean: TopologyByExample.OrbitRestrictions.torsion_pi
---
## Statement

Let $X$ be [semiregular](../properties/semiregular.md) with
[countable π-character](../properties/countable-pi-character.md) and
[density at most the continuum](../properties/density-at-most-c.md).
If its [homeomorphism group is torsion](../properties/torsion-homeomorphism-group.md)
and has [finitely many orbits](../properties/finitely-many-orbits.md), then
$X$ has [cardinality at most $2^{\mathfrak c}$](../properties/cardinality-at-most-2-to-c.md).

## Proof

Take a dense set $D$ of size at most $\mathfrak c$. For each $d\in D$
choose a countable local π-base at $d$. Their union $\mathcal B$ has size
at most $\mathfrak c$, and every nonempty open set contains a member of
$\mathcal B$.

For each homeomorphism $f$ of $X$, choose a point of $D\cap f[B]$ for
every $B\in\mathcal B$. There are at most
$\mathfrak c^{\mathfrak c}=2^{\mathfrak c}$ possible functions
$\mathcal B\to D$. If $f$ and $g$ receive the same function, then
$f[U]$ meets $g[U]$ for every nonempty open $U$.

For any regular open set $V$, it follows that $g[f^{-1}[V]]\subseteq\overline V$.
Indeed, the open set $f^{-1}[V]\cap g^{-1}[X\setminus\overline V]$ has
disjoint images and so must be empty. Since $g[f^{-1}[V]]$ is open, it
lies in $\operatorname{int}\overline V=V$. Interchanging $f$ and $g$
shows that $f(x)$ and $g(x)$ belong to the same regular open sets for
each $x$. By semiregularity these points are topologically indistinguishable.

Every class of indistinguishable points is finite. Otherwise a shift on
a doubly infinite sequence of distinct points of the class, fixing the
rest of $X$, would preserve every open set and have infinite order.
Thus for each $x$ and each function $\mathcal B\to D$ there are only
finitely many possible images of $x$. Each orbit has size at most
$2^{\mathfrak c}$, and finitely many orbits cover $X$. $\blacksquare$
