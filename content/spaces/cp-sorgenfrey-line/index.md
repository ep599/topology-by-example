---
name: 'Pointwise function space $C_p(\mathbb{S})$'
aliases: [Pointwise function space on the Sorgenfrey line]
construction:
  operator: pointwise-function-space
  args: [sorgenfrey-line, real-line]
lean:
  type: TopologyByExample.PointwiseFunctionSpace TopologyByExample.SorgenfreyLine ℝ
  module: TopologyByExample.Theorems.CpTightness
forms:
  subject: 'the pointwise function space $C_p(\mathbb{S})$'
---
## Definition

The space $C_p(\mathbb{S})$ consists of the continuous functions from
the [Sorgenfrey line](../sorgenfrey-line/index.md) to the usual real line.
It has the [topology of pointwise convergence](../../operators/pointwise-function-space.md).

## Description

The domain is [Lindelöf](../sorgenfrey-line/lindelof.md), yet
$C_p(\mathbb{S})$ has uncountable tightness. The obstruction already
appears in the square of the domain. The Sorgenfrey plane fails to be
Lindelöf, so the line [fails to be $\omega$-Lindelöf](../sorgenfrey-line/omega-lindelof.md),
a [necessary condition for countable tightness](../../theorems/pointwise-function-space-reflects-omega-lindelof.md)
of its real pointwise function space.

Nevertheless $C_p(\mathbb S)$ is separable. The usual real topology
is a [coarser separable metrizable topology](../sorgenfrey-line/separable-compression.md)
on the Sorgenfrey line. This gives a
[separable dense family](../../theorems/pointwise-function-space-separable.md)
of functions, namely those continuous for the usual topology.
