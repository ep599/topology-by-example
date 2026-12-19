---
name: Limit point compactness from compact closed neighbourhoods at closed points
kind: general
concerns:
  properties: [t0, pseudonormal, pseudocompact, compact, limit-point-compact]
status: lean
lean: TopologyByExample.PseudonormalSpace.limitPointCompact_of_closed_nhds
---
## Statement

Let $X$ be [$T_0$](../properties/t0.md),
[pseudonormal](../properties/pseudonormal.md) and
[pseudocompact](../properties/pseudocompact.md).
If each closed point has a compact closed neighbourhood, then
$X$ is [limit point compact](../properties/limit-point-compact.md).

## Proof

An infinite set without a limit point contains a countably infinite
closed discrete set $D=\{x_n:n\in\mathbb N\}$ of distinct points.
Every subset of $D$ is closed in $X$. By pseudonormality each $x_n$
has an open neighbourhood whose closure misses $D\setminus\{x_n\}$.
Subtract the closures of all earlier neighbourhoods from each in turn,
obtaining pairwise disjoint open neighbourhoods $U_n$.

Use pseudonormality again to separate $D$ from the complement of
$\bigcup_n U_n$. This gives an open $V$ containing $D$ with
$\overline V\subseteq\bigcup_n U_n$. The family $(V\cap U_n)_n$ is
locally finite. Each $U_n$ meets at most one member and the complement
of $\overline V$ meets none.

Take a [bump function](closed-point-bumps-pseudonormal.md) $f_n$ at
$x_n$ vanishing outside $V\cap U_n$. The locally finite sum
$\sum_n n f_n$ is continuous and takes value $n$ at $x_n$,
contradicting pseudocompactness. $\blacksquare$
