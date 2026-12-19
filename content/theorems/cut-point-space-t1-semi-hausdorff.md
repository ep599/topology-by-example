---
name: Every $T_1$ cut-point space is semi-Hausdorff
kind: implication
hypotheses: [cut-point-space, t1]
conclusion: semi-hausdorff
status: lean
lean: TopologyByExample.CutPointSpace.semiHausdorff
---
## Statement

Every [$T_1$](../properties/t1.md)
[cut-point space](../properties/cut-point-space.md) is
[semi-Hausdorff](../properties/semi-hausdorff.md).

## Proof

For distinct $x,y$, separate $X\setminus\{y\}$ into disjoint nonempty
open sets $A,B$ with $x\in A$. Both are open in $X$ since $y$ is closed.
The regular open set $U=\operatorname{int}\overline A$ contains $A$
and misses $B$. If $y\in U$, then $U$ and $B$ disconnect $X$.
Hence $U$ contains $x$ and omits $y$. $\blacksquare$
