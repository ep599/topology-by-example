---
name: Singleton local π-bases in private extensions
kind: transfer
operator: private-extension
clauses:
  - [result.countable-pi-character]
status: lean
lean: TopologyByExample.PrivateExtension.countablePiCharacter
---
## Statement

The [private extension](../operators/private-extension.md) of every
space has [countable $\pi$-character](../properties/countable-pi-character.md).

## Proof

At a leaf the open singleton suffices. At a point of the original space
every neighbourhood contains both its leaves. The singleton consisting
of either one is a nonempty open set contained in every such neighbourhood.
$\blacksquare$
