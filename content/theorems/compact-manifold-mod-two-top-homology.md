---
name: Nonzero top homology of closed manifolds modulo two
kind: general
concerns: {properties: [topological-manifold, compact, acyclic]}
status: lean
lean: TopologyByExample.LocalModels.Fundamental.modTwo_top
references:
  - {source: hatcher-algebraic-topology, locator: 'Theorem 3.26, connected case'}
---
## Statement

Let $X$ be a nonempty compact Hausdorff space locally homeomorphic to
$\mathbb R^d$, where $d\ge 2$. Then $H_d(X;\mathbb F_2)\ne 0$.

## Proof

Write $n=d-1$. We first work over any field $F$, assuming that
$H_d(X;F)=0$. For compact $A\subseteq X$ put
$$
K(A)=\ker\big(H_n(X\setminus A;F)\longrightarrow H_n(X;F)\big).
$$
Inclusion of complements gives restriction maps $K(A)\to K(B)$ for
$B\subseteq A$. Classes in $K(A)$ and $K(B)$ agreeing on $A\cap B$
glue to a class in $K(A\cup B)$. Indeed, Mayer–Vietoris for the two
open complements gives a class on their intersection with the required
restrictions. Its image in $H_n(X;F)$ vanishes since it factors through
the first restriction.

Take a chart $U$ homeomorphic to $\mathbb R^d$, shrinking the chart
to a ball if necessary. For compact $A\subset U$, inclusion induces
an isomorphism
$$
H_n(U\setminus A;F)\longrightarrow K(A)
$$
by Mayer–Vietoris for $U$ and $X\setminus A$, since $H_d(X;F)=0$ and
$H_n(U;F)=0$. When $A$ is nonempty and convex in the chart, radial
projection from any $p\in A$ onto a large sphere about $p$ enclosing
$A$ gives a deformation retraction of $U\setminus A$. The segments
stay outside $A$ by convexity. The same projection works with $A$
replaced by $\{p\}$. Thus $K(A)$ is a line over $F$, and restriction
to $K(\{p\})$ is an isomorphism.

For *any* compact $A$ in the chart, a class in $K(A)$ vanishes if its
restriction to every point does. To see this, work in the chart.
The complement of a finite union of compact convex sets has zero
homology in degrees above $n$. This follows by induction using
Mayer–Vietoris. For the induction step, the intersection of the
last convex set with the preceding union is itself a union of fewer
compact convex sets. The same exact sequence shows that a degree $n$
class on the complement of the union vanishes if it vanishes on each
individual complement.

Now represent the class on $U\setminus A$ by a cycle. Its support is
compact since it is a finite sum of singular simplices. Cover $A$ by
finitely many closed balls centred in $A$ and missing the support.
The cycle on the complement of their union vanishes in homology on
the complement of each ball, since its restriction at the centre
vanishes. It therefore bounds on the complement of the union, hence
also on $U\setminus A$.

Finally take $F=\mathbb F_2$. At each point there is just one nonzero
class. Choose finitely many closed balls in charts whose interiors
cover $X$, and take the nonzero class on each ball. Glue them one
ball at a time. The overlap with the next ball is compact in its chart,
so agreement at points gives agreement on the overlap. This produces
a class in $K(X)$ nonzero at every point, impossible since the empty
space has zero homology. $\blacksquare$
