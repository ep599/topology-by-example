---
name: Approximating maps from inverse limits to locally path connected curves
kind: general
status: lean
lean: TopologyByExample.SequentialInverseLimit.approximate
concerns: {properties: [compact, t2, locally-path-connected, dim-at-most-one]}
---
## Statement

Let $X$ be the inverse limit of a sequence of nonempty compact Hausdorff
spaces $X_n$ with continuous surjective bonding maps, and let
$p_n\colon X\to X_n$ be the projections. Suppose $Z$ is a compact
[locally path connected](../properties/locally-path-connected.md)
metric space of [covering dimension at most one](../properties/dim-at-most-one.md).
For every continuous $f\colon X\to Z$ and every $\varepsilon>0$,
each sufficiently large $n$ admits a continuous $g\colon X_n\to Z$
such that
$$
d(f(x),g(p_n(x)))<\varepsilon\qquad (x\in X).
$$

## Proof

Cover $Z$ by finitely many path-connected open sets $U_i$ of diameter
less than $\varepsilon$, taking path components of sufficiently small
open balls. By the dimension hypothesis there is an open cover by sets
$V_i\subseteq U_i$ such that no point lies in more than two $V_i$.

For each $n$ put
$$
W_{ni}=X_n\setminus p_n(X\setminus f^{-1}(V_i)).
$$
These sets are open by compactness. For each $x\in X$, choose $i$
with $f(x)\in V_i$. The open sets $\{y:p_n(y)\ne p_n(x)\}$ increase
with $n$ and cover the compact complement of $f^{-1}(V_i)$, so one
of them contains that complement. Thus $x\in p_n^{-1}(W_{ni})$ for
all sufficiently large $n$. The increasing sequence of open sets
$\bigcup_i p_n^{-1}(W_{ni})$ covers $X$, so compactness gives a
single bound on $n$ valid for all $x$.

Fix any such $n$ and write $W_i=W_{ni}$. The projections are onto,
so these sets cover $X_n$, no point is in more than two of them, and
$W_i\cap W_j\ne\varnothing$ implies $U_i\cap U_j\ne\varnothing$.
Choose points $c_i\in U_i$. Let $D_{ij}$ be the closed set of points
lying in no $W_k$ with $k$ different from both $i$ and $j$. On $D_{ii}$
put $g=c_i$. For $i<j$ with $W_i\cap W_j\ne\varnothing$, choose a
path from $c_i$ to $c_j$ in $U_i\cup U_j$. On $D_{ij}$ follow this
path at the parameter given by a continuous function to $[0,1]$
equal to zero on $D_{ii}$ and one on $D_{jj}$, supplied by
[Urysohn's lemma](urysohns-lemma.md).

The chosen closed sets cover $X_n$. Two distinct pieces can meet only
at points belonging to a single $W_k$, where both prescriptions give
$c_k$. Thus the maps paste continuously. Each $y\in X_n$ belongs to
some $W_i$ with $g(y)\in U_i$. Taking $y=p_n(x)$ gives $f(x)\in V_i$
and hence the desired bound. $\blacksquare$
