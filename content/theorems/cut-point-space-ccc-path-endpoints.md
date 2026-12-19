---
name: Separation of the endpoints of an injective path in a cut-point space
kind: general
concerns:
  properties: [cut-point-space, t1, countable-chain-condition, injectively-path-connected]
status: lean
lean: TopologyByExample.CutPointSpace.separate_of_injective
---
## Statement

Suppose $X$ is a [$T_1$](../properties/t1.md)
[cut-point space](../properties/cut-point-space.md) satisfying the
[countable chain condition](../properties/countable-chain-condition.md).
The endpoints of any injective path in $X$ have disjoint open
neighbourhoods.

## Proof

Let $f:[0,1]\to X$ be an injective path. For each $0<t<1$, choose
a separation $A_t,B_t$ of $X\setminus\{f(t)\}$. Both sets are open
in $X$ since $f(t)$ is closed. Suppose none of these separations
separates the endpoints. After exchanging the two sides if needed,
both endpoints belong to $B_t$. The two pieces of the path on either
side of $t$ are connected and meet $B_t$, so $A_t$ misses the whole path.

The set $A_s\cup\{f(s)\}$ is connected. Indeed, in a separation of
this set the part missing $f(s)$ would be closed in $X$, since
$A_s\cup\{f(s)\}$ is closed, and open in $X$ since it lies in the
open set $A_s$. This contradicts connectedness of $X$.

For $s\ne t$ this connected set misses $f(t)$ and contains $f(s)\in B_t$.
Thus it is contained in $B_t$. The $A_t$ are therefore pairwise
disjoint nonempty open sets indexed by the uncountable interval
$(0,1)$, a contradiction. $\blacksquare$
