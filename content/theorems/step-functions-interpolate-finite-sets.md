---
name: Interpolating finitely many group elements by step functions
kind: general
concerns:
  properties: [tychonoff-space, admits-topological-group-structure, metrizable]
status: lean
lean: TopologyByExample.MarkovFree.exists_step_interpolant
---
## Statement

Let $H$ be a group and $S(H)$ the group under pointwise multiplication
of functions $u \colon \mathbb R \to H$ equal to the identity outside
$[0,1)$ and constant on some interval $[t,t+\varepsilon)$ with
$\varepsilon>0$ for each $t \in \mathbb R$. Use the metric
$$
d(u,v)=m^*\{t\in[0,1) : u(t)\ne v(t)\},
$$
where $m^*$ is Lebesgue outer measure.
For a [Tychonoff](../properties/tychonoff-space.md) space $X$, a finite
set $A \subseteq X$ and any map $f \colon X \to H$, there is a continuous
$g \colon X \to S(H)$ such that $g(x)(0)=f(x)$ for all $x\in A$.

## Proof

The stated functions form a group, since for two functions one can take
the shorter of their intervals of constancy at $t$. Symmetry and the
triangle inequality follow from symmetry of disagreement and subadditivity
of outer measure. Two distinct functions disagree on an interval of positive
length, so $d$ is a metric. Inversion preserves disagreement sets, and two
products can disagree only where corresponding factors disagree. Thus
inversion is an isometry and
$$
d(uv,u'v')\le d(u,u')+d(v,v').
$$
In particular $S(H)$ is a Hausdorff topological group.

For $b \in H$ and $0 \le r \le 1$, let $P_b(r)$ equal $b$ on $[0,r)$
and the identity elsewhere. This belongs to $S(H)$ and varies continuously
with $r$, since $d(P_b(r),P_b(s)) \le |r-s|$.

Start with the constant identity map for the empty set. Suppose $g$
already works on a finite subset $B$ of $A$ and take $a \in A \setminus B$.
The set $B$ is closed. Choose a continuous $r\colon X\to[0,1]$ equal to
one at $a$ and zero on $B$ by complete regularity. With
$b=f(a)g(a)(0)^{-1}$, the continuous map
$$
x \longmapsto P_b(r(x))\,g(x)
$$
has the required values at time zero on $B \cup \{a\}$. Induction
finishes the proof. $\blacksquare$
