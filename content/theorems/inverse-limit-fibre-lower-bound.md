---
name: Passing lower bounds for fibre sizes to inverse limits
kind: general
status: lean
lean: TopologyByExample.SequentialInverseLimit.collision_of_stages
concerns: {properties: [compact, t2, locally-path-connected, dim-at-most-one]}
---
## Statement

Let $X$ be the inverse limit of a sequence of nonempty compact Hausdorff
spaces $X_n$ with continuous surjective bonding maps and projections
$p_n\colon X\to X_n$. Let $Y$ be a compact
[locally path connected](../properties/locally-path-connected.md)
metric space of [covering dimension at most one](../properties/dim-at-most-one.md).
Fix a continuous map $r\colon X\to Z$ into a pseudometric space and
a real number $\delta$.

Suppose that for arbitrarily large $n$, every continuous $g\colon X_n\to Y$
admits a pair $x,y\in X$ with
$$
g(p_n(x))=g(p_n(y)),\qquad d_Z(r(x),r(y))\ge\delta.
$$
Then every continuous $q\colon X\to Y$ admits a pair $x,y\in X$ with
$$
q(x)=q(y),\qquad d_Z(r(x),r(y))\ge\delta.
$$

## Proof

For each $\varepsilon>0$, use the
[approximation theorem](inverse-limit-curve-approximation.md) to choose
a stage satisfying the hypothesis and a map $g$ with
$d_Y(q(x),g(p_n(x)))<\varepsilon/2$ for all $x$. The pair supplied by
the hypothesis then satisfies $d_Y(q(x),q(y))<\varepsilon$.

On the nonempty compact set of pairs with $d_Z(r(x),r(y))\ge\delta$,
the continuous function $(x,y)\mapsto d_Y(q(x),q(y))$ attains its
minimum. This minimum is zero. $\blacksquare$
