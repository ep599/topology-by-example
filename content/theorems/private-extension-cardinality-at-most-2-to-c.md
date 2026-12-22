---
name: A power set bound for private extensions
kind: transfer
operator: private-extension
rule: iff-all
property: cardinality-at-most-2-to-c
status: lean
lean: TopologyByExample.PrivateExtension.cardinality_two_pow_iff
---
## Statement

The [private extension](../operators/private-extension.md) of $X$ has
[cardinality at most $2^{\mathfrak c}$](../properties/cardinality-at-most-2-to-c.md)
if and only if $X$ does.

## Proof

The original space embeds in the extension, which has three points for
each original point. The bound follows in both directions since
$3\cdot 2^{\mathfrak c}=2^{\mathfrak c}$. $\blacksquare$
