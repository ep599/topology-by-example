---
name: Vanishing first homology gives sections of abelian coverings
kind: general
concerns: {properties: [trivial-first-homology, path-connected, locally-path-connected]}
status: lean
lean: TopologyByExample.section_of_trivialFirstHomology
---
## Statement

Let $X$ be nonempty, [path connected](../properties/path-connected.md)
and [locally path connected](../properties/locally-path-connected.md),
with $H_1(X;\mathbb Z)=0$. Let an abelian group $G$ act by homeomorphisms
on $E$, and let $p\colon E\to X$ be a quotient map whose fibres are the
orbits of $G$. Suppose each point of $E$ has a neighbourhood $U$ such
that $gU\cap U=\varnothing$ for every $g\ne 1$ in $G$. Then $p$ has
a continuous section.

## Proof

Shrinking $U$ to an open neighbourhood, we find that $p^{-1}(p(U))$
is a disjoint union of its translates. The projection is open, since
the saturation of every open set is open. Thus $p$ is a covering map.

Choose $x\in X$ and $e\in p^{-1}(x)$. Each loop at $x$ lifts from
$e$ to a path ending at $g e$ for a unique $g\in G$. Homotopic loops
give the same endpoint. Translating a lifted path by $g$ gives the lift
from $g e$, so concatenating loops multiplies their corresponding
elements of $G$. Since $G$ is abelian this homomorphism factors through
the abelianisation of $\pi_1(X,x)$, which is $H_1(X;\mathbb Z)=0$.
Consequently every loop lifts to a loop. The lifting criterion applied
to the identity of $X$ gives a section taking $x$ to $e$. $\blacksquare$
