---
name: Weak Lindelöfness of a private extension
kind: transfer
operator: private-extension
clauses:
  - [~result.weakly-lindelof, arg1.lindelof]
  - [~arg1.lindelof, result.weakly-lindelof]
status: lean
lean: TopologyByExample.PrivateExtension.weaklyLindelof_iff
lean_proof: >-
  ⟨TopologyByExample.PrivateExtension.weaklyLindelof_iff.mp,
  TopologyByExample.PrivateExtension.weaklyLindelof_iff.mpr⟩
---
## Statement

The [private extension](../operators/private-extension.md) $P(X)$ is
[weakly Lindelöf](../properties/weakly-lindelof.md) if and only if $X$
is [Lindelöf](../properties/lindelof.md).

## Proof

Suppose $P(X)$ is weakly Lindelöf. Pull an open cover of $X$ back along
the projection $\pi\colon P(X)\to X$. Choose countably many members of the
cover whose inverse images have dense union. For each $x\in X$, this
union contains the isolated leaf $x_0$ over $x$. Thus one of the chosen
sets contains $\pi(x_0)=x$, so the chosen sets cover $X$.

Conversely, if $X$ is Lindelöf then
[so is $P(X)$](private-extension-lindelof.md). Every countable subcover
has dense union. $\blacksquare$
