---
name: Compact spaces of size $\aleph_1$ are sequentially compact
kind: implication
hypotheses: [cardinality-aleph-one, compact]
conclusion: sequentially-compact
status: lean
lean: TopologyByExample.SequenceLimits.seqCompact_of_alephOne
---
## Statement

Every [compact](../properties/compact.md) space of
[cardinality $\aleph_1$](../properties/cardinality-aleph-one.md)
is [sequentially compact](../properties/sequentially-compact.md).

## Proof

A compact space is Lindelöf and each open cover has a finite
subcover. Apply the [subsequence theorem](aleph-one-lindelof-subsequence.md)
with $B=X$. $\blacksquare$
