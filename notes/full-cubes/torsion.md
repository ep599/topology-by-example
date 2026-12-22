# Torsion and the 34-cubes

These calculations start with David R. MacIver’s 34-cubes, his private
extension and his work on [Euler corrections](growth.md#a-five-point-euler-correction).
We use his certificates as inputs. The aim is to test individual faces
even when one obstruction rules out the full extension.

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

The [graph of a homeomorphism on a π-base](../../content/theorems/semiregular-torsion-orbits-pi-cardinality.md)
excludes an assignment on just six properties. Every choice above
observes semiregularity, countable π-character, finitely many orbits
and cardinality at most $2^{\mathfrak c}$. Each also observes density
at most $\mathfrak c$. Set these first three properties and the density bound
to true, and the cardinality bound to false. Every witness has a
homeomorphism of infinite order. The key information about a homeomorphism
is which basic rectangles meet its graph. That relation determines the
preimages of regular open sets, even for noncommuting homeomorphisms.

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
it, so every homeomorphism is the identity. The crucial point for
sequences is that the neighbourhoods form a chain. Every countable
set of levels has an upper bound.

Two more constructions give large closed discrete subsets. We use the
existing four-level order and the existing family of upper-set sums. In the
[finite-subset order](../../content/spaces/finite-subset-order/closed-discrete-continuum.md)
take the left singletons on the bottom level. They are minimal and
have a common upper bound, so each subset of them is closed. In the
[rigid upper-set sum](../../content/spaces/rigid-continuum-upper-set-sum/index.md)
take the least point of each summand. The summands have distinct ordinal
types, so no homeomorphism can exchange two of them. Any open cover
has the disjoint refinement by summands, since an open neighbourhood
of a least point contains its summand.

### A finite correction with trivial first homology

David MacIver's [five-point space](../../content/spaces/two-pole-three-point-discrete/index.md)
has Euler characteristic $-1$ but contributes nonzero first homology to
every disjoint sum containing it. His [CW corrections](../../lean/TopologyByExample/Theorems/ProjectionNegative.lean)
also use iterated suspensions of finite sets. Here we need a finite space,
so that its group of homeomorphisms is finite.

Write $S$ for the [two-pole extension](../../content/operators/two-pole-extension.md)
and $F$ for the five-point space. The operation
[reflects the Euler characteristic about one](../../content/theorems/two-pole-euler-characteristic.md).
Thus $S(F)$ has characteristic $3$ and $S(S(F))$ has characteristic $-1$.
The latter has nine points and
[trivial first homology](../../content/theorems/two-pole-extension-trivial-first-homology.md),
since $S(F)$ is path connected. The same two steps work whenever
the input is nonempty and its rational Euler characteristic exists.

Take $P$ to be a point and $N$ the private extension of $S(S(F))$.
Adjoining the leaves gives semiregularity and preserves both
[the integer](../../content/theorems/private-extension-euler-characteristic.md)
and [first homology](../../content/theorems/private-extension-trivial-first-homology.md).
Both $P$ and $N$ are finite and have trivial first homology.
Adding positive numbers of copies of both lets us
[prescribe the characteristic](../../content/theorems/sum-signed-euler-torsion.md).
For a coordinate governed by conjunction, every summand must be true
when we ask for true, and one false summand suffices for false. Reverse
the signs for disjunction. If either correction has an unknown sign,
we require another summand to force the requested change.

There are two separate fixed-point arguments. Doubling a corrected sum
gives a fixed-point-free interchange of copies. For the opposite answer
we check the particular sum $N\sqcup P$ directly. Its two components
have different sizes, so [the point is fixed](../../content/theorems/sum-ctd-hfpp-right.md).
This sum already has Euler characteristic zero.

The search computes integer Euler characteristics on the given expressions.
The inputs are a certified value $-1$, vanishing Euler characteristic,
or [rational acyclicity](../../content/theorems/rationally-acyclic-euler-value.md).
Besides the two operations above it uses [additivity](../../content/theorems/sum-euler-value.md).
A failed vanishing test alone supplies no integer.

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

Written by OpenAI Codex (GPT-6) under the direction of Evgenii Pavlov (@ep599).
