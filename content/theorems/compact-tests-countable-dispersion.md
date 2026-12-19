---
name: A closedness criterion using a countable dispersion set
kind: general
concerns:
  properties: [k2-space, has-countable-dispersion-set]
status: lean
lean: TopologyByExample.CompactRadialLayers.closed_of_dispersion
---
## Statement

Let $X$ be [compactly generated](../properties/k2-space.md) and have
[a countable dispersion set](../properties/has-countable-dispersion-set.md).
A sequentially closed subset $A$ of $X$ is closed provided that
$A\cap C$ is compact for every compact $C\subseteq X$ and every
sequence in $A$ has a subsequence all of whose cluster points in $X$
belong to $A$.

## Proof

Choose a countable $E$ with $X\setminus E$ totally disconnected.
Let $f:K\to X$ be continuous with $K$ compact Hausdorff and
$t\in\overline{f^{-1}[A]}$. Suppose $f(t)\notin A$.

As in the [compact test for countable dimension](compact-tests-countable-dimension.md),
take a minimal closed $D$ for which $t\in\overline{f^{-1}[A\cap D]}$.
The same compactness and subsequence arguments apply. We have $f(t)\in D$,
and for each open set meeting $D$ some closed neighbourhood $N$ of $t$
satisfies $A\cap D\cap f[N]$ contained in that open set. Any countable
family of these intersections has a common point.

For each $x\in A$ there is a neighbourhood of $f(t)$ missing $x$,
since otherwise the constant sequence at $x$ converges to $f(t)$.
Thus we can avoid any countable set of points in $A$ while meeting
any two given open sets which meet $D$. In particular
$B=(A\cap D)\setminus E$ is nonempty and any two nonempty open
subsets of $B$ intersect. So $B$ is connected, hence a singleton
by total disconnectedness of $X\setminus E$. But we can avoid that
singleton along with $E$, a contradiction. Therefore $f^{-1}[A]$
is closed for every such $f$, and compact generation gives the claim. $\blacksquare$
