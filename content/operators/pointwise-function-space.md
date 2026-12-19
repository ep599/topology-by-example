---
name: Pointwise function space
arity: 2
lean: "TopologyByExample.PointwiseFunctionSpace {arg1} {arg2}"
notation: 'C_p({arg1}, {arg2})'
phrase: "the pointwise function space from {arg1} to {arg2}"
---
## Definition

The **pointwise function space** $C_p(X, Y)$ of two topological spaces $X$ and $Y$ is the set of all continuous functions $f : X \to Y$, endowed with the **topology of pointwise convergence**: the subspace topology inherited from the product space $Y^X$. A subbasis consists of the sets $\{f \in C_p(X, Y) : f(x) \in U\}$ for $x \in X$ and $U \subseteq Y$ open.

## Notes

Because $C_p(X, Y)$ embeds into the product $Y^X$, separation properties of $Y$ that pass to products and subspaces—including [$T_0$](../theorems/pointwise-function-space-t0.md), [$T_1$](../theorems/pointwise-function-space-t1.md), [Hausdorff](../theorems/pointwise-function-space-t2.md), [regular](../theorems/pointwise-function-space-regular.md), and [completely regular](../theorems/pointwise-function-space-completely-regular.md)—pass from $Y$ to $C_p(X, Y)$.

For a Tychonoff domain $X$ and real target, the
[first countability test](../theorems/pointwise-function-space-first-countable-domain.md)
and the [metrization theorem](../theorems/pointwise-function-space-metrizable.md)
show that $C_p(X)$ is first countable exactly when it is metrizable,
and both are equivalent to countability of $X$.
[Countable tightness](../theorems/cp-countable-tightness-finite-powers.md)
instead depends on whether all finite powers of $X$ are Lindelöf.

For example, [the rationals](../spaces/cp-rationals/index.md) give a
metrizable meagre function space. The [unit interval](../spaces/cp-unit-interval/index.md)
gives countable tightness without first countability, and the
[Sorgenfrey line](../spaces/cp-sorgenfrey-line/index.md) gives separability
without countable tightness.
