---
name: 'Pointwise function space $C_p([0,1])$'
aliases: [Pointwise function space on the unit interval]
construction:
  operator: pointwise-function-space
  args: [unit-interval, real-line]
lean:
  type: TopologyByExample.PointwiseFunctionSpace unitInterval ℝ
  module: TopologyByExample.Theorems.CpSeparable
forms:
  subject: 'the pointwise function space $C_p([0,1])$'
---
## Definition

The points of $C_p([0,1])$ are the continuous real functions on the
[unit interval](../unit-interval/index.md). A basic neighbourhood of $f$
requires $g(x)$ to lie in a specified open interval about $f(x)$ at each
of finitely many points $x$.

## Description

The interval is second countable, so the function space has a
[countable network](../../theorems/pointwise-function-space-countable-network.md).
Every finite power of the interval is compact, giving
[countable tightness](../../theorems/cp-countable-tightness-finite-powers.md).
Yet [first countability would force the interval to be countable](../../theorems/pointwise-function-space-first-countable-domain.md).
