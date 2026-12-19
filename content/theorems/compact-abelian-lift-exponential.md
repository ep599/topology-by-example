---
name: Lifting the circle exponential along a character of infinite order
kind: general
status: lean
lean: TopologyByExample.CompactAbelian.exists_lift_exp
concerns:
  properties: [compact, t2, admits-topological-group-structure]
---
## Statement

Let $A$ be a [compact](../properties/compact.md)
[Hausdorff](../properties/t2.md) abelian topological group and let
$\chi:A\to\mathbb{T}$ be a continuous homomorphism to the unit circle
of infinite order in the character group $\widehat A$. There is a
continuous homomorphism $\gamma:(\mathbb{R},+)\to A$ with
$\chi(\gamma(t))=e^{it}$ for every $t\in\mathbb{R}$.

## Proof

Because $\chi$ has infinite order, $\chi^n\mapsto n$ defines a
homomorphism from the cyclic subgroup it generates into $\mathbb{R}$.
Extend it to a homomorphism $f:\widehat A\to\mathbb{R}$. To see why
this is possible, take a maximal extension by Zorn's lemma, using unions
on chains, and write $B$ for its domain. If $\varphi$ lies outside $B$,
the integers $k$ with $\varphi^k\in B$ form $m\mathbb{Z}$ for some
$m\ge 0$. Choose $r\in\mathbb{R}$ with $mr=f(\varphi^m)$, taking
$r=0$ if $m=0$. Then $b\varphi^k\mapsto f(b)+kr$ is well defined
since any two expressions differ by a relation with exponent divisible
by $m$. This contradicts maximality.

For each $t\in\mathbb{R}$ the map $\varphi\mapsto e^{itf(\varphi)}$ is
a character of the discrete group $\widehat A$. By
[Pontryagin duality](compact-abelian-bidual.md) it is evaluation at a
unique point $\gamma(t)$ of $A$. Multiplication of these characters
corresponds to addition of the parameters, so $\gamma$ is a homomorphism.
It is continuous because all the coordinates
$\varphi(\gamma(t))=e^{itf(\varphi)}$ are continuous and evaluation
embeds $A$ in the product of circles, being a continuous injection from
a compact space to a Hausdorff space. Taking $\varphi=\chi$ gives the
required formula. $\blacksquare$
