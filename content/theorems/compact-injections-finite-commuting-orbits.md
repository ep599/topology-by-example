---
name: Convergent sequences in compact spaces mapping injectively into spaces with finitely many commuting orbits
kind: general
concerns:
  properties: [t-d, pseudoradial, k2-space, coherent, well-filtered, abelian-homeomorphism-group, finitely-many-orbits, compact, t2, has-nontrivial-convergent-sequence]
status: lean
lean: TopologyByExample.CompactRadialOrbits.sequence
---
## Statement

Let $X$ be a [$T_D$](../properties/t-d.md) space that is
[pseudoradial](../properties/pseudoradial.md),
[compactly generated](../properties/k2-space.md),
[coherent](../properties/coherent.md) and
[well-filtered](../properties/well-filtered.md). Suppose the
[homeomorphism group is abelian](../properties/abelian-homeomorphism-group.md)
and has [finitely many orbits](../properties/finitely-many-orbits.md).
Every infinite [compact](../properties/compact.md)
[Hausdorff](../properties/t2.md) space admitting a continuous injection
into $X$ has a [nontrivial convergent sequence](../properties/has-nontrivial-convergent-sequence.md).

## Proof

Suppose $e:Y\to X$ is a continuous injection from an infinite compact
Hausdorff space without nontrivial convergent sequences. Then every
countable compact subset of $Y$ is finite by
[sequential compactness](compact-countable-implies-sequentially-compact.md).
Also, every infinite compact subset has an infinite compact subset
avoiding any prescribed finite set. It suffices to avoid one point at
a time. If this were impossible for a point, the complement of each
neighbourhood of it in the compact subset would be finite, so every
injective sequence there would converge to that point.

Label points of $X$ by their homeomorphism orbits. Choose a locally
closed set $A\subseteq X$ meeting as few labels as possible subject
to the following conditions.

* For some infinite compact $P\subseteq Y$ we have $e[P]\subseteq A$.
* Any two points of $A$ with the same label can be carried to one
  another by a homeomorphism preserving $A$.

We could start with $X$ itself. Put $W=\overline A$ and $E=W\setminus A$,
which is closed by local closedness. Each label represented in $A$
is dense there. Indeed, let $F$ be the closure of one label class in
$A$, taken in $X$. Every homeomorphism preserving $A$ preserves $F$.
If $P\cap e^{-1}[F]$ is finite, shrink $P$ to avoid it and replace $A$
by $A\setminus F$, losing a label. Otherwise restrict to that compact
intersection and replace $A$ by $A\cap F$. If $A$ meets the complement
of $F$, this too loses a whole label by the second condition. Both
replacements preserve the two conditions.

Write $x\le y$ when $y$ specialises to $x$. Write $xRy$ when $x$ and
$y$ have a common upper bound in $W$. For any continuous $f:X\to X$,
the set of $x$ with $xRf(x)$ is closed by
[testing on compact Hausdorff spaces](closed-set-common-generalisations.md)
and compact generation. This includes the sections of $R$, by taking
$f$ constant. If $h$ is a homeomorphism preserving $A$, the set where
$xRh(x)$ is invariant under all homeomorphisms preserving $A$, since
they commute with $h$. If it meets $A$, it contains a whole label
class in $A$, hence all of $W$. In that case $h$ fixes every maximal
element of $W$.

Every point of $W$ is below a maximal element of $W$ by Zorn's lemma.
Indeed $X$ is a [$d$-space](well-filtered-t0-implies-d-space.md),
so every nonempty chain in $W$ has a supremum in its closure. For
$a\in A$, all maximal elements above $a$ lie in $A$ since $E$ is
closed. There are only finitely many. If two of them $b,c$ have the
same label, take $h$ preserving $A$ with $h(b)=c$. Then $a,h(a)\le c$,
so $h$ fixes $b$ by the preceding paragraph.

For each maximal $b\in A$ of $W$, only finitely many $y\in P$ have
$e(y)\le b$. Otherwise replace $A$ by
$A\cap(\overline{\{b\}}\setminus\{b\})$ and restrict $P$ accordingly.
The set in parentheses is closed by $T_D$, and at most one point of
the infinite compact preimage of $\overline{\{b\}}$ is lost by
injectivity. Any homeomorphism preserving $A$ and carrying one point
of the smaller set to another fixes $b$, as the two points have upper
bound $b$. Thus the smaller set still satisfies the second condition.
It has lost the label of $b$, since carrying a point below $b$ to $b$
would also force $b$ to be fixed. This contradicts minimality.

It follows that for each $a\in A$ the set of $y\in P$ with $aRe(y)$
is finite. Indeed a common upper bound extends to one of the finitely
many maximal elements above $a$.

Take distinct $p_n\in P$ and put
$$D=E\cup\bigcup_n\{x:xRe(p_n)\}.$$
This is a countable union of closed subsets of $W$. It is sequentially
closed. Indeed, if a sequence in $D$ converged to $x\notin D$, then
$x\in A$ and a tail of the sequence lies in $A$. Write $f$ for this
tail extended to the one-point compactification of $\mathbb N$ by its
limit. The set of $y\in P$ such that $f(t)Re(y)$ for some $t$ is
compact by the [closed relation test](closed-set-common-generalisations.md)
on the product with $P$, followed by projection. It is countable by
the finiteness just proved, hence finite. Thus the tail lies in a
finite union of the closed sections defining $D$, which forces
$x\in D$.

In a pseudoradial space such a sequentially closed countable union
of closed sets is closed. A transfinite sequence leaving it in the
limit would eventually avoid each finite initial union. The countably
many thresholds for this are cofinal, giving an ordinary sequence
converging outside the set. Thus $D$ is closed. But
$P\cap e^{-1}[D]$ is countable by symmetry and finiteness of the
sections on $P$, and contains all the $p_n$. This contradicts
finiteness of countable compact subsets of $Y$. $\blacksquare$
