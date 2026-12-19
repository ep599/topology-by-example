---
name: Compactly generated spaces with a $\sigma$-locally finite $k$-network are sequential
kind: implication
hypotheses: [k2-space, sigma-locally-finite-k-network]
conclusion: sequential
status: lean
lean: TopologyByExample.SigmaLocallyFiniteKNetwork.sequential
---
## Statement

Every [compactly generated](../properties/k2-space.md) space with a
[$\sigma$-locally finite $k$-network](../properties/sigma-locally-finite-k-network.md)
is [sequential](../properties/sequential.md).

## Proof

Let $A\subseteq X$ be sequentially closed, $f:K\to X$ continuous with
$K$ compact Hausdorff and $t\in\overline{f^{-1}[A]}$. The compact set
$f[K]$ meets only finitely many members of each locally finite layer
of the network. Thus only countably many network members meet $f[K]$.

Consider the finite unions of these members whose inverse images
are neighbourhoods of $t$. Each neighbourhood of $f(t)$ contains
such a union. Indeed, take an open neighbourhood inside it and a
closed neighbourhood $N$ of $t$ mapping into that open set. Apply
the $k$-network property to $f[N]$ and discard members missing $f[K]$.

Enumerate these unions, repeating if necessary. Choose $t_n\in f^{-1}[A]$
mapping into the first $n$ unions. Then $f(t_n)\to f(t)$, so $f(t)\in A$.
Thus $f^{-1}[A]$ is closed, and compact generation gives closedness of $A$. $\blacksquare$
