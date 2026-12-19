---
name: Compact neighbourhoods in $k$-Menger $W$-spaces
kind: implication
hypotheses: [w-space, k-menger]
conclusion: weakly-locally-compact
status: lean
lean: TopologyByExample.CoverGames.weaklyLocallyCompact_of_wSpace_kMenger
---
## Statement

Every [$k$-Menger](../properties/k-menger.md)
[$W$-space](../properties/w-space.md) is
[weakly locally compact](../properties/weakly-locally-compact.md).

## Proof

Call a set bounded if it lies in a compact set. For any unbounded
set $U$ the family
$$\{X\setminus\overline{\{u\}}:u\in U\}$$
is a $k$-cover. Indeed the saturation of any compact set $K$ is
compact and thus misses some $u\in U$. Then $K$ misses
$\overline{\{u\}}$. By [$k$-Lindelöfness](k-menger-implies-k-lindelof.md)
a countable subfamily suffices, giving a countable unbounded subset
$E(U)$ of $U$.

Suppose $x$ has no compact neighbourhood and fix a winning $W$-strategy
at $x$. Construct a countable set $D$ by starting with the empty set
and repeatedly adjoining $E(U)$ for each move $U$ prescribed after
a finite history of responses from the current set. Take the union
after countably many stages. Every neighbourhood $V$ of $x$ has
unbounded trace on $D$. Otherwise one could always respond with a point
of $E(U)$ outside $V$, contradicting convergence to $x$.

As in the [countable trace argument](w-space-implies-alpha-1.md),
the traces of the strategy's moves after histories in $D$ form a
countable base for the neighbourhood traces at $x$. Take successive
finite intersections to get a decreasing base $B_n$.

Apply the $k$-Menger property to the covers above for the sets $B_n$.
For each selected member at stage $n$ take a point of $B_n$ that it
misses. These points together with $x$ form a compact set, since every
neighbourhood of $x$ contains all but finitely many of them. No selected
member contains that compact set, a contradiction. $\blacksquare$
