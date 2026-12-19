---
name: Leaving a common-specialisation class in a subparacompact space
kind: general
concerns:
  properties: [subparacompact]
status: lean
lean: TopologyByExample.SubparacompactSpace.countable_cofinal_of_exit
---
## Statement

Let $X$ be [subparacompact](../properties/subparacompact.md), let
$x\in X$, and let a net $(y_i)$ indexed by a nonempty linear order
converge to $z$. Suppose each $y_i$ has a common specialisation with
$x$, but $z$ has none. Then there are indices $b_m$ eventually above
each fixed index as $m\to\infty$.

## Proof

First, $\overline{\{x\}}$ has a point $p$ to which all its points
specialise. Indeed, every open cover has a member containing this
closure. Take a stage in the subparacompact refinement sequence where
$x$ belongs to just one member. Each member meeting the closure must
contain $x$, so that one member covers the closure. If no $p$ existed,
the complements of the singleton closures of all the points in
$\overline{\{x\}}$ would be a cover contradicting this fact.

Now every $y_i$ specialises to $p$. Refine the cover by the complements
of $\overline{\{x\}}$ and $\overline{\{z\}}$ using subparacompactness.
At each stage a member containing $z$ misses $p$, while a member
containing $p$ contains every $y_i$. Eventually $y_i$ belongs to both.
Choose $b_m$ so this holds at all stages up to $m$ whenever $i\ge b_m$.
For each fixed $i$ there is some stage $n$ at which $y_i$ belongs to
just one member. Thus $b_m>i$ for every $m\ge n$. $\blacksquare$
