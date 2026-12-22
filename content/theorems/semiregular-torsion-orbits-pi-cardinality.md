---
name: Bounding orbits by the rectangles meeting the graph of a homeomorphism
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
If its homeomorphism group is [torsion](../properties/torsion-homeomorphism-group.md)
with [finitely many orbits](../properties/finitely-many-orbits.md), then
$X$ has [cardinality at most $2^{\mathfrak c}$](../properties/cardinality-at-most-2-to-c.md).

## Proof

Take the union $\mathcal B$ of countable local π-bases at the points of
a dense set of size at most $\mathfrak c$. Each nonempty open set meets
that dense set and so contains a member of $\mathcal B$.

For each homeomorphism $f$ record the relation
$$
R_f=\{(B,C)\in\mathcal B^2:f[B]\cap C\ne\varnothing\}.
$$
It gives exactly the basic rectangles meeting the graph of $f$.
The relation determines whether *any* open rectangle $U\times V$
meets the graph. Indeed, if $U\cap f^{-1}[V]$ is nonempty, take
$B\in\mathcal B$ inside it. The nonempty open set $f[B]$ contains
some $C\in\mathcal B$, so $(B,C)\in R_f$ and $B\times C\subseteq U\times V$.
The converse is immediate.

For each open $V$ we can now recover $\overline{f^{-1}[V]}$, since
we know exactly which open $U$ meet $f^{-1}[V]$. If $V$ is regular
open then $f^{-1}[V]$ is the interior of this closure. Regular open
sets form a base, so $R_f$ determines $f(x)$ up to topological
indistinguishability for every $x$.

Every indistinguishability class is finite. Otherwise a shift on a
doubly infinite sequence of distinct points of the class, fixing all
remaining points, preserves every open set and has infinite order.
Number the points of each class by distinct natural numbers.

Choose a representative in each orbit. For any point, record its orbit,
the relation of a homeomorphism taking the representative to it, and
its number in its indistinguishability class. This determines the point.
As $|\mathcal B^2|\le\mathfrak c$, there are at most $2^{\mathfrak c}$
relations. The finitely many orbits and the countable choice of numbers
leave this bound unchanged. $\blacksquare$

## Notes

David R. MacIver’s [bound for abelian actions](semiregular-abelian-finite-orbits-countable-pi-character-density-bound.md)
uses local π-bases at orbit representatives and gives the sharper bound
$\mathfrak c$ under its hypotheses. The graph relation here applies to
arbitrary continuous open maps for the step recovering inverse images
of regular open sets.
