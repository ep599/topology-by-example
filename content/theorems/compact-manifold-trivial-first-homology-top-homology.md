---
name: Top homology of closed manifolds with vanishing first integral homology
kind: general
concerns: {properties: [topological-manifold, compact, trivial-first-homology, rationally-acyclic]}
status: lean
lean: TopologyByExample.LocalModels.Fundamental.top_of_trivialFirstHomology
references:
  - {source: hatcher-algebraic-topology, locator: '§3.3, orientation coverings and Theorem 3.26'}
---
## Statement

Let $X$ be a nonempty path-connected compact Hausdorff space locally
homeomorphic to $\mathbb R^d$, where $d\ge 2$. If $H_1(X;\mathbb Z)=0$,
then $H_d(X;F)\ne 0$ for every field $F$.

## Proof

Suppose $H_d(X;F)=0$. For compact $A\subseteq X$ put
$$
K(A)=\ker\big(H_{d-1}(X\setminus A;F)\longrightarrow H_{d-1}(X;F)\big).
$$
As in the [mod-two argument](compact-manifold-mod-two-top-homology.md),
a closed ball $A$ inside a chart has $K(A)$ a line, and restriction to
$K(\{x\})$ is an isomorphism for each $x\in A$. Over an arbitrary field
we need to choose a nonzero class at every point so that nearby choices
come from the same class on a ball.

Take the disjoint union $E$ of the punctured lines $K(\{x\})\setminus\{0\}$
and project each to $x$. For each such ball $A$ and nonzero $z\in K(A)$,
form a sheet consisting of the restrictions of $z$ at the points of
$\operatorname{int} A$. These sheets form a base for a topology on $E$.
Indeed, if two sheets meet over $x$, choose a smaller closed ball about
$x$ inside both interiors. The two classes agree on this ball since they
agree at $x$, so the corresponding sheet lies in their intersection.

Each sheet projects homeomorphically onto the interior of its ball.
The projection is open by the definition of the base, and continuous
because the balls can be taken arbitrarily small. Multiplication by
$F^\times$ acts transitively on each fibre, carrying a sheet to a
disjoint sheet for every scalar other than $1$. As $X$ is locally path
connected, the [section theorem for abelian coverings](trivial-first-homology-abelian-covering-section.md)
gives a continuous section. Near every point the section takes values
in a single sheet, as required.

Choose finitely many closed balls whose interiors cover $X$, each small
enough that the section on the whole ball comes from a class there.
Glue these classes one by one. They agree on the overlaps by pointwise
detection for compact subsets of a chart. We get an element of $K(X)$
nonzero at every point, contradicting $K(X)=0$. $\blacksquare$
