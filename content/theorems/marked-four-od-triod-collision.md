---
name: Large fibres of maps from a marked four-od into a triod
kind: general
status: lean
lean: TopologyByExample.GraphApprox.Ingram.collision_triod
references:
  - {source: hoehn-maldonado-garcia-2025-graphs, locator: 'Definition 7.2 and Lemma 7.4', note: 'Related combinatorial formulation'}
---
## Statement

Let $G$ consist of four intervals with one common endpoint, each
subdivided into eight edges. Number the arms $0,1,2,3$ and the vertices
along each arm $0,\ldots,8$, starting at the common endpoint.
Define $H\colon G\to\mathbb R^4$ by linear interpolation along each
edge, with the following values on arm $i$, using coordinate vectors
$e_0,e_1,e_2,e_3$.

* The common endpoint and all four tips have value $2e_0$.
* The odd positions have value zero.
* Position $2j$ for $j=1,2,3$ has value $(2-i/3)e_j$.

Let $T$ be the union of the horizontal axis and the upward vertical
ray in the plane. Every continuous map $f\colon G\to T$ identifies
two points $x,y$ with
$$
\|H(x)-H(y)\|_\infty\ge1/3.
$$

## Proof

First consider an [open star cover](marked-graph-star-cover.md)
of $G$ indexed by the subdivided triod. If all pairs in each member
had $H$-distance below $1/3$, the marked walk theorem would give four
walks of length eight in the triod from a common vertex. Their colours
would be $0,*,1,*,2,*,3,*,0$ in order, with $*$ for the origin, and
every shared vertex would have a consistent colour. If walks $i<j$
coincide at position $2,4$ or $6$ away from the hub, walk $j$ must
turn there. Otherwise the radial condition would give $(j-i)/3<1/3$.

The following finite enumeration rules out these walks. It suffices
to consider starting depths $d=0,\ldots,9$. Beyond depth nine every
walk stays on one ray and all four may be translated inwards to start
at depth nine. For each fixed starting vertex, extend a walk one step
at a time to every neighbour, rejecting any revisit with a different
colour. Starting with the empty tuple, append each surviving walk in
turn whenever it agrees in colour with all earlier walks at every
shared vertex and turns at the required coincidences with each of
them. Counting the resulting ordered tuples gives

$$
\begin{array}{c|rrrrrrrrrr}
d&0&1&2&3&4&5&6&7&8&9\\ \hline
1\text{ walk}&3&5&3&5&3&5&3&3&2&2\\
2\text{ walks}&6&12&6&8&4&8&4&4&2&2\\
3\text{ walks}&6&12&6&0&0&0&0&0&0&0\\
4\text{ walks}&0&0&0&0&0&0&0&0&0&0
\end{array}
$$

Thus every such cover has a member containing a pair at $H$-distance
at least $1/3$. For each $r>0$, cover $T$ by its open $r$-ball at
the hub and the open intervals of radial distances $(kr,(k+2)r)$
on each ray for $k=0,1,\ldots$. Pulling this cover back by $f$ gives
an open star cover in which pairs in any one member have $f$-distance
below $2r$. On the nonempty compact set of pairs at $H$-distance at
least $1/3$, the minimum $f$-distance is therefore zero. $\blacksquare$
