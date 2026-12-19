---
name: Excluding $\beta\mathbb N$ in pseudoradial spaces with finitely many orbits
kind: implication
hypotheses: [t-d, pseudoradial, k2-space, coherent, well-filtered, abelian-homeomorphism-group, finitely-many-orbits]
conclusion: ~contains-beta-nat
status: lean
lean: TopologyByExample.CompactRadialOrbits.not_containsBetaNat
---
## Statement

Let $X$ be a [$T_D$](../properties/t-d.md) space that is
[pseudoradial](../properties/pseudoradial.md),
[compactly generated](../properties/k2-space.md),
[coherent](../properties/coherent.md) and
[well-filtered](../properties/well-filtered.md). Suppose the
[homeomorphism group is abelian](../properties/abelian-homeomorphism-group.md)
and has [finitely many orbits](../properties/finitely-many-orbits.md).
Then $X$ does not [contain a copy of $\beta\mathbb N$](../properties/contains-beta-nat.md).

## Proof

The [Stone–Čech compactification of the natural numbers](../spaces/stone-cech-naturals/index.md)
is infinite compact Hausdorff. An embedding into $X$ would give it a
[nontrivial convergent sequence](compact-injections-finite-commuting-orbits.md).
But this space of ultrafilters is
[extremally disconnected](ultrafilter-space-extremally-disconnected.md),
hence an [F-space](extremally-disconnected-implies-f-space.md).
A completely regular Hausdorff F-space has
[no such sequence](f-space-completely-regular-t2-implies-not-has-nontrivial-convergent-sequence.md). $\blacksquare$
