---
name: Restriction from the closed ordinal interval
status: lean
lean: TopologyByExample.CpOrdinal.restriction_linear
---
## Statement

Restriction from [$C_p([0,\omega_1])$](../../cp-omega-one-plus-one/index.md)
to $C_p(\omega_1)$ is a continuous linear bijection with discontinuous inverse.
The two spaces are not homeomorphic.

## Proof

Restriction respects pointwise addition and scalar multiplication.
It is continuous since each evaluation on the smaller domain
is also an evaluation on the larger one. Each continuous real function on
$\omega_1$ is [eventually constant](../../omega-one/results/eventually-constant.md).
Taking that constant as its value at $\omega_1$ gives a continuous extension,
unique by density.

Every finite power of the closed ordinal interval is compact, hence
Lindelöf. The open initial segments $[0,\alpha)$ for $\alpha<\omega_1$
cover $\omega_1$ and have no countable subcover, since
[every countable set of countable ordinals is bounded in $\omega_1$](../../omega-one/results/countable-sets-bounded.md).
Both ordinal spaces are completely regular. By the
[Arhangel’skii–Pytkeev theorem](../../../theorems/cp-countable-tightness-finite-powers.md),
the function space on the closed ordinal interval has countable tightness
and the one on the open ordinal space does not. A homeomorphism would
preserve countable tightness, so the inverse cannot be continuous. $\blacksquare$
