# Torsion and the 34-cubes

## Thirty projections of one family

In the [orbit construction](orbit-h34.json), each change of sign comes
from adjoining a particular space to a disjoint sum. Sometimes the
same summand changes several properties while all other summands
leave those properties alone. We may choose which of them to observe.

The five diagonal choices and the two choices of quasi-sobriety or
well-filteredness in the [original construction](growth.md#the-h-space-extension-to-34)
combine independently with three choices for the extent coordinate.

Observe countable extent, limit point compactness or the existence
of a closed discrete subset of size continuum. In the
[paired fan with wings](../../content/spaces/paired-fan-wings/closed-discrete-continuum.md)
the endpoints in the base form such a set. A closed point of the
other factor gives a [closed copy in the product](../../content/theorems/product-closed-discrete-continuum.md).
The new coordinate uses disjunction under sums, reversing the neutral
sign compared with countable extent.

This gives $5\cdot2\cdot3=30$ distinct sets of 34 coordinates.
Each has $2^{34}$ assignments. The sets of witnesses can overlap.

## Why torsion cannot be the next coordinate

The [π-base argument](../../content/theorems/semiregular-torsion-orbits-pi-cardinality.md)
excludes an assignment on just six properties. Every choice above
observes semiregularity, countable π-character, finitely many orbits
and cardinality at most $2^{\mathfrak c}$. Each also observes density
at most $\mathfrak c$. Set these first three properties and the density bound
to true, and the cardinality bound to false. Every witness has a
homeomorphism of infinite order.

## Smaller faces

The [rigid cardinal tree](../../content/spaces/rigid-cardinal-tree/index.md)
fails to be Lindelöf. Adjoin a dense point by the closed extension,
then adjoin private leaves. The intermediate space is contractible
but still fails to be Lindelöf. The
[private extension](../../content/theorems/private-extension-weakly-lindelof.md)
therefore fails to be weakly Lindelöf. It is contractible and pseudocompact,
and has a torsion homeomorphism group.

The [reverse ordinal comb](../../content/spaces/reverse-ordinal-comb/index.md)
also fails to be weakly Lindelöf. Here every sequence converges to
some node, since the levels of its terms are bounded. The nodes
recover a well-order and each leaf has a first node whose neighbourhood reaches
it, so every homeomorphism is the identity.

Two more constructions give large closed discrete subsets. In the
[finite-subset order](../../content/spaces/finite-subset-order/closed-discrete-continuum.md)
take the left singletons on the bottom level. They are minimal and
have a common upper bound, so each subset of them is closed. In the
[rigid upper-set sum](../../content/spaces/rigid-continuum-upper-set-sum/index.md)
take the least point of each summand. The summands have distinct ordinal
types, so no homeomorphism can exchange two of them. Any open cover
has the disjoint refinement by summands, since an open neighbourhood
of a least point contains its summand.

For Euler characteristic use a point and the private extension of the
[five-point space](../../content/spaces/two-pole-three-point-discrete/index.md).
They have characteristics $1$ and $-1$, since the private extension
[preserves the integer](../../content/theorems/private-extension-euler-characteristic.md).
Both are finite and semiregular. Adding positive numbers of copies
of both lets us [prescribe the characteristic](../../content/theorems/sum-signed-euler-torsion.md).
For a coordinate governed by conjunction, every summand must be true
when we ask for true, and one false summand suffices for false. Reverse
the signs for disjunction. If either correction has an unknown sign,
we require another summand to force the requested change. Doubling
the entire sum rules out the homeomorphism fixed point property
without changing whether the Euler characteristic vanishes.

## Replay

The ordinary growth search prunes a proposed extension once it has an
obstruction. To study smaller faces independently, the following commands
check every sign pattern on each distinct face containing torsion.
The reports include the witnesses supplied by finite corrections and
the assignments still missing. An exclusion lists its forbidden signs
and any additional assumptions separately.
A missing witness alone gives no exclusion.

~~~sh
uv run pytest -n 0 tests/test_torsion_faces.py
uv run python tools/torsion_faces.py --original --size 4
uv run python tools/torsion_faces.py --size 3
uv run python tools/torsion_faces.py --size 4
~~~
