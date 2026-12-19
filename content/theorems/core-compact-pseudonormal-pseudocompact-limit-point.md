---
name: Limit point compactness in core-compact pseudonormal pseudocompact spaces
kind: implication
hypotheses: [core-compact, t0, pseudonormal, pseudocompact]
conclusion: limit-point-compact
status: lean
lean: TopologyByExample.PseudonormalSpace.limitPointCompact_of_coreCompact
---
## Statement

Every [core-compact](../properties/core-compact.md)
[$T_0$](../properties/t0.md) space that is
[pseudonormal](../properties/pseudonormal.md) and
[pseudocompact](../properties/pseudocompact.md) is
[limit point compact](../properties/limit-point-compact.md).

## Proof

For each closed point $x$, take an open neighbourhood $V\ll X$.
By pseudonormality separate $\{x\}$ and $X\setminus V$ by disjoint
open sets. The closure $K$ of the first lies in $V$. Adjoin
$X\setminus K$ to any cover of $K$ by ambient open sets. Finitely many
members of this enlarged cover cover $V$, so finitely many of the
original sets cover $K$.

Thus every closed point has a compact closed neighbourhood. Apply
the [closed point criterion](pseudocompact-bumps-limit-point.md). $\blacksquare$
