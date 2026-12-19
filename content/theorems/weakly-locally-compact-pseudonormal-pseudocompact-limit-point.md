---
name: Limit point compactness in weakly locally compact pseudonormal pseudocompact spaces
kind: implication
hypotheses: [weakly-locally-compact, t0, pseudonormal, pseudocompact]
conclusion: limit-point-compact
status: lean
lean: TopologyByExample.PseudonormalSpace.limitPointCompact_of_weaklyLocallyCompact
---
## Statement

Every [weakly locally compact](../properties/weakly-locally-compact.md)
[$T_0$](../properties/t0.md) space that is
[pseudonormal](../properties/pseudonormal.md) and
[pseudocompact](../properties/pseudocompact.md) is
[limit point compact](../properties/limit-point-compact.md).

## Proof

Let $x$ be a closed point and $K$ a compact neighbourhood of $x$.
By pseudonormality separate $\{x\}$ and $X\setminus\operatorname{int}K$
by disjoint open sets. The closure of the first lies in $K$ and is
therefore compact.

Thus every closed point has a compact closed neighbourhood. Apply
the [closed point criterion](pseudocompact-bumps-limit-point.md). $\blacksquare$
