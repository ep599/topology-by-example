---
name: 'Pointwise function space $C_p(\mathbb Q)$'
aliases: [Pointwise function space on the rationals]
construction:
  operator: pointwise-function-space
  args: [rationals, real-line]
lean:
  type: TopologyByExample.PointwiseFunctionSpace ℚ ℝ
  module: TopologyByExample.Theorems.CpSeparable
forms:
  subject: 'the pointwise function space $C_p(\mathbb Q)$'
---
## Definition

The points of $C_p(\mathbb Q)$ are continuous functions from the
[rationals](../rationals/index.md) to the real line. A basic neighbourhood
of $f$ restricts $g(q)$ to an open interval about $f(q)$ at each of
finitely many rational numbers $q$.

## Description

Countability of the domain gives
[metrizability](../../theorems/pointwise-function-space-metrizable.md).
The compact set consisting of zero and the terms of the sequence
$1,1/2,1/3,\ldots$ makes the space
[meagre](../../theorems/pointwise-function-space-meagre.md).
For comparison, using the discrete natural numbers as domain gives
[the full space of real sequences](../real-power/results/pointwise-functions.md).
