---
name: 'Pointwise function space $C_p(\omega_1)$'
aliases: ['$C_p([0,\omega_1))$']
construction:
  operator: pointwise-function-space
  args: [omega-one, real-line]
lean:
  type: TopologyByExample.PointwiseFunctionSpace TopologyByExample.OmegaOne ℝ
  module: TopologyByExample.Theorems.CpOrdinalRestriction
forms:
  subject: 'the pointwise function space $C_p(\omega_1)$'
---
## Definition

The points of $C_p(\omega_1)$ are the continuous real functions on the
[space of countable ordinals](../omega-one/index.md). A basic neighbourhood
of $f$ requires $g(\alpha)$ to lie in a prescribed open interval about
$f(\alpha)$ at each of finitely many ordinals $\alpha$.

## Description

Every function in this space has a unique continuous extension to
$[0,\omega_1]$. Adding the evaluation at $\omega_1$ changes the topology.
[Restriction is a continuous linear bijection with discontinuous inverse](results/restriction.md).
The space on the closed interval has countable tightness, whereas
$C_p(\omega_1)$ [has uncountable tightness](results/restriction.md).
