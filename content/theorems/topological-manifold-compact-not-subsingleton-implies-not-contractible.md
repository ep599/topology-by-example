---
name: 'A compact manifold with at least two points is not contractible'
kind: implication
hypotheses: [topological-manifold, compact, ~subsingleton]
conclusion: ~contractible
status: lean
lean: TopologyByExample.LocalModels.Manifold.not_contractible
cross_ids:
  pi-base: [T000685]
---
## Statement

A compact topological manifold without boundary with at least two points is not contractible.

## Proof

Every [contractible space is acyclic](contractible-implies-acyclic.md).
A [compact manifold without boundary with at least two points cannot be acyclic](topological-manifold-compact-not-subsingleton-implies-not-acyclic.md).
$\blacksquare$

## Direct proof

Suppose $X$ is such a manifold and is contractible. Dimension zero
is impossible since $X$ would be discrete and connected. In dimension
one we may replace $X$ by $X\times X$, a compact contractible surface.
Write the dimension as $n+1$ with $n\ge 1$.

For compact $K\subseteq X$ put
$$
G_j(K)=H_j(X\setminus K;\mathbb F_2).
$$
If $L\subseteq K$, inclusion of complements gives a restriction from
$G_j(K)$ to $G_j(L)$. The Mayer–Vietoris sequence for the complements
of two compact sets $A,B$ gives two rules.

* Classes in $G_j(A)$ and $G_j(B)$ agreeing on $A\cap B$ come from
  a class in $G_j(A\cup B)$.
* This class is unique if $G_{j+1}(A\cap B)=0$.

Take an open chart $U$ homeomorphic to all of $\mathbb R^{n+1}$,
as we may do by restricting a chart to a ball. For compact $K\subset U$
and $j>0$, inclusion gives an isomorphism
$$
H_j(U\setminus K;\mathbb F_2)\cong G_j(K).
$$
Indeed, apply Mayer–Vietoris to the cover of $X$ by $U$ and
$X\setminus K$, using contractibility of $U$ and $X$.

Suppose first that $K$ is nonempty and convex in these coordinates.
For any $p\in K$, radial projection about $p$ to a large sphere
enclosing $K$ is a homotopy equivalence on $U\setminus K$. The
straight segment from each exterior point to its projection misses
$K$ by convexity. The same projection works for $U\setminus\{p\}$,
so restriction to $\{p\}$ is an isomorphism. In particular $G_n(K)$
has exactly one nonzero element and $G_j(K)=0$ for $j>n$.
The higher vanishing also holds for the empty set by contractibility.
It extends to finite unions of compact convex sets in the chart by
the uniqueness rule, inducting on the number of sets. The intersection
of the last set with the preceding union is a union of fewer compact
convex sets.

Now let $K\subset U$ be any compact set. Each class in $G_n(K)$
is determined by its restrictions to the points of $K$. To see this,
suppose these restrictions vanish. A representing cycle has compact
support disjoint from $K$, being a finite sum of singular simplices.
Cover $K$ by finitely many closed balls in the chart centred on $K$
and missing this support. The same cycle gives a class on the
complement of their union. It restricts to zero on each ball, since
it does so at its centre. The uniqueness rule and the higher vanishing
on overlaps show that the class is zero, as required.

Finally cover $X$ by finitely many such closed balls in possibly
different charts. On each ball take the nonzero class in degree $n$.
Glue them one at a time, maintaining a nonzero restriction at each
point. Indeed, the overlap with the next ball is compact and lies in
its chart, so agreement there follows from agreement at each point,
where there is just one nonzero class. We obtain a class nonzero at
every point in $G_n(X)=H_n(\varnothing;\mathbb F_2)=0$, a contradiction.
$\blacksquare$
