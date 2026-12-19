---
name: Small subgroups distinguished by finitely many coordinates
kind: general
status: lean
lean: TopologyByExample.CompactGroup.exists_finiteCubeFibres
concerns:
  properties: [compact, t2, admits-topological-group-structure]
---
## Statement

Every neighbourhood $U$ of the identity in a [compact](../properties/compact.md)
[Hausdorff](../properties/t2.md) topological group $G$ contains a subgroup
$H$ for which there is a continuous map $f:G\to[0,1]^d$ for some
$d\in\mathbb{N}$ such that $f(x)=f(y)$ exactly when $x^{-1}y\in H$.

## Proof

By [separation by unitary representations](compact-group-unitary-representations-separate.md),
the complements of the kernels of continuous finite-dimensional unitary
representations cover $G\setminus\{1\}$. They are open, so finitely
many cover the compact set $G\setminus\operatorname{int} U$. The
intersection $H$ of the corresponding kernels lies in $U$.

Use as coordinates the real and imaginary parts of all the entries of
these matrices, rescaled from $[-1,1]$ to $[0,1]$. The resulting map
takes the same value at $x$ and $y$ precisely when all the representations
send $x^{-1}y$ to the identity. This also works for an empty family of
representations, with the one-point cube as target. $\blacksquare$
