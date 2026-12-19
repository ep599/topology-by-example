---
name: Compact sets of words of bounded length
kind: general
concerns:
  properties: [compact, t2, admits-topological-group-structure, sigma-compact]
status: lean
lean: TopologyByExample.MarkovFree.compact_wordStages
---
## Statement

Let $G$ be a [Hausdorff](../properties/t2.md) topological group generated
algebraically by the image of a continuous map $\iota \colon X \to G$
from a [compact](../properties/compact.md) space. The sets
$$
W_n = (\{1\} \cup \iota(X) \cup \iota(X)^{-1})^n
\qquad(n \in \mathbb N)
$$
of products of at most $n$ generators or their inverses form an increasing
sequence of compact closed sets whose union is $G$.

## Proof

The identity allows padding a word to any greater length, and every
element is a finite word. The set $W_0$ is the singleton $\{1\}$, and
$W_1$ is compact by continuity of $\iota$ and inversion. Inductively
$W_{n+1}$ is compact as the continuous image of the
[compact product](tychonoff.md) $W_n \times W_1$ under multiplication.
Hausdorffness makes each $W_n$ closed. $\blacksquare$

In particular, this applies to the [free topological group](markov-free-topological-group.md)
and the [free abelian topological group](markov-free-abelian-topological-group.md)
on a compact Hausdorff space. Indeed, the space is
[normal](compact-t2-implies-normal.md) and hence
[completely regular](normal-r0-implies-completely-regular.md).
Both groups are therefore [$\sigma$-compact](../properties/sigma-compact.md).
