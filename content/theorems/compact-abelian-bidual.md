---
name: Pontryagin duality for compact Hausdorff abelian groups
kind: general
status: lean
lean: TopologyByExample.CompactAbelian.evaluation_bijective
concerns:
  properties: [compact, t2, admits-topological-group-structure]
---
## Statement

Write $\mathbb{T}$ for the multiplicative group of complex numbers of
modulus one and $\widehat A$ for the group of continuous homomorphisms
from $A$ to $\mathbb{T}$, with pointwise multiplication and the compact-open
topology. If $A$ is a [compact](../properties/compact.md)
[Hausdorff](../properties/t2.md) abelian topological group, the evaluation
map $e:A\to\widehat{\widehat A}$ given by $e(a)(\chi)=\chi(a)$ is bijective.

## Proof

We show that each point outside the evaluation image in a product of
circles violates a relation among the characters of $A$.

*The evaluation image.* Put $D=\widehat A$. The open semicircle
$U=\{z\in\mathbb{T}:\operatorname{Re}z>0\}$ contains no nontrivial
subgroup. Indeed, starting with a point of $U$ other than $1$, repeatedly
square it until the absolute value of its argument first reaches or
exceeds $\pi/2$. Since $A$ is compact, the characters mapping all of $A$
into $U$ form an open neighbourhood of the trivial character in $D$.
Thus $D$ is discrete and $\widehat D$ consists of all homomorphisms
$D\to\mathbb{T}$, with the topology of pointwise convergence.

Viewed as a map into $\mathbb{T}^D$, evaluation is a continuous
homomorphism since each coordinate is a continuous character. It is
injective since [characters separate points](compact-abelian-characters-separate.md).
Its image $S$ is compact, hence closed.

*The relations.* If $p\in\widehat D$ lies outside $S$, its coset is
nontrivial in the compact Hausdorff abelian group $\mathbb{T}^D/S$.
Here the product is compact by [Tychonoff's theorem](tychonoff.md),
and the quotient is Hausdorff since $S$ is closed. Again using separation
by characters and composing with the quotient map gives a continuous
character $\psi$ on $\mathbb{T}^D$ trivial on $S$ with $\psi(p)\ne 1$.

Some basic neighbourhood of $1$ maps into $U$ under $\psi$. If $F$ is the
finite set of coordinates it restricts, $\psi$ kills the subgroup of
points equal to $1$ on $F$, so depends only on those coordinates. A
continuous character of a single circle is an integer power. Indeed, its
composite with $t\mapsto e^{it}$ lifts through the same covering map to
a continuous function $\mathbb{R}\to\mathbb{R}$ taking $0$ to $0$. Its
failure of additivity is continuous on $\mathbb{R}^2$ with values in
$2\pi\mathbb{Z}$, hence zero. The lift is therefore linear, with integer
slope by periodicity of the composite.

Thus $\psi(z)=\prod_{\chi\in F}z(\chi)^{n_\chi}$ for integers $n_\chi$.
Evaluating at every $e(a)$ gives the relation
$\prod_{\chi\in F}\chi^{n_\chi}=1$ in $D$. Applying the homomorphism
$p$ gives $\psi(p)=1$, a contradiction. $\blacksquare$
