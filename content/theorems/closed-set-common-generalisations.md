---
name: Common generalisations in a prescribed closed set
kind: general
concerns:
  properties: [well-filtered, coherent, compact, regular]
status: lean
lean: TopologyByExample.CompactRadialOrbits.closed_contact
---
## Statement

Suppose $X$ is [coherent](../properties/coherent.md) and
[well-filtered](../properties/well-filtered.md), and $W$ is a closed
subset of $X$. If $f,g:K\to X$ are continuous with $K$
[compact](../properties/compact.md) and [regular](../properties/regular.md),
then the set of $t\in K$ at which $f(t)$ and $g(t)$ have a common
generalisation in $W$ is closed.

## Proof

Let $t$ be in the closure of this set. For each closed neighbourhood
$N$ of $t$, let $B_N$ be the intersection of the saturations of
$f[N]$ and $g[N]$. The two saturations are compact, so coherence
makes $B_N$ compact. Each $B_N$ meets $W$. The family is filtered,
since $B_{N\cap M}\subseteq B_N\cap B_M$. By well-filteredness,
some $z\in W$ lies in every $B_N$.

Every open neighbourhood of $f(t)$ contains $f[N]$ for some such $N$
by continuity and regularity. Being open, it contains the saturation
of $f[N]$ and hence $z$. Thus $z$ generalises $f(t)$ and similarly
$g(t)$. $\blacksquare$
