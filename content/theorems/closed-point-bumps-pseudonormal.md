---
name: Bump functions at closed points of pseudonormal spaces
kind: general
concerns:
  properties: [t0, pseudonormal, compact]
status: lean
lean: TopologyByExample.PseudonormalSpace.bump_of_compact_closed_nhds
---
## Statement

Let $X$ be [pseudonormal](../properties/pseudonormal.md) and
[$T_0$](../properties/t0.md). Let $x$ be a closed point with a
compact closed neighbourhood $K$. For every open neighbourhood $U$
of $x$ there is a continuous nonnegative real function on $X$ taking
the value $1$ at $x$ and vanishing outside $U$.

## Proof

The closed subspace $K$ is pseudonormal. In fact it is normal.
For disjoint closed subsets $A,B$ of $K$, each $a\in A$ has a
closed specialisation in $A$. Indeed, compactness gives a minimal
nonempty closed subset of $\overline{\{a\}}$ by the chain condition
for closed sets, and $T_0$ makes it a singleton. Separate that point
from $B$ by disjoint open sets in $K$. The first also contains $a$.
By compactness finitely many of these first sets cover $A$. Their
union and the intersection of the corresponding second sets separate
$A$ and $B$.

Apply Urysohn's lemma on $K$ to $\{x\}$ and
$K\setminus(U\cap\operatorname{int}K)$, giving a function into
$[0,1]$ equal to $1$ on the former and $0$ on the latter. It agrees
with the zero function on $X\setminus\operatorname{int}K$ wherever
both are defined, so the two functions glue along this closed cover. $\blacksquare$
