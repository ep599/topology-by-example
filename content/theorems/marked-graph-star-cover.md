---
name: From open star covers to marked walks
kind: general
status: lean
lean: TopologyByExample.GraphApprox.Placement.combinatorial_cover
references:
  - {source: hoehn-maldonado-garcia-2025-graphs, locator: 'Proposition 4.2', note: 'Related combinatorial formulation'}
---
## Statement

The *subdivided $n$-star* $S_n$ is the graph of $n$ infinite rays
with a common initial vertex, the *hub*. An *open star cover* of a
space $Y$ is an open cover $(U_u)_{u\in S_n}$ indexed by its vertices
such that distinct indices with intersecting sets are adjacent.
Empty sets are allowed.

Let $G$ be a directed graph. Each vertex has a mark, either the origin
or a pair $(b,t)$ with $b\in\mathbb N$ and $0\le t\le 1$. The *colour*
of a vertex is its mark with the radial coordinate $t$ forgotten.
Each edge joins an origin to a branch mark.

Place the vertices at points of $Y$ and let $H\colon Y\to\mathbb R^{\mathbb N}$
have value $0$ at origins and $(1+t)e_b$ at vertices marked $(b,t)$,
where $e_b$ is the $b$th coordinate vector. For each edge suppose there
is a path $\gamma$ from its origin to its branch endpoint such that
$H(\gamma(s))=s(1+t)e_b$ for $0\le s\le1$.

Suppose $0<\delta\le 1/3$ and $Y$ has an open star cover such that
$|H_i(a)-H_i(a')|<\delta$ for every coordinate $i$ and every pair
$a,a'$ in a common member. Then there is an assignment $F$ of vertices
of $G$ to vertices of $S_n$ satisfying the following conditions.

* Vertices with equal images have equal colours.
* Endpoints of every edge have adjacent images.
* Let $x,y,z,v$ be distinct vertices with $x\to y\to z$,
  $F(x)\ne F(z)$ and $F(v)=F(y)$ away from the hub. If $y$ and $v$
  have marks $(b,s)$ and $(b,t)$ with $s<t$, then $t-s<\delta$.

## Proof

Choose a cover index $w(x)$ at each vertex $x$. Give every index whose
set contains a vertex its colour. The oscillation bound makes this
well defined. Colour the hub even when it has no vertex. Give it colour
$b$ if some point of its set has $H_b>2\delta$, choosing any such $b$,
and the origin colour otherwise. This agrees with every vertex there.

Subdivide each edge path into finitely many subintervals mapping into
individual cover members. Read off their indices in order, starting
and ending with the chosen endpoint indices. This is a walk in $S_n$
with repetitions allowed. The corresponding points on the edge have
nondecreasing height on its branch $b$.

Only the origin colour and $b$ can occur on this walk. Away from the
hub these colours force heights below $\delta$ and above $1-\delta$
respectively. At the hub they force heights at most $2\delta$ and
above $\delta$ respectively. Since $2\delta\le 1-\delta$, a change
among the coloured indices can only be from the origin colour to $b$.

Along each ray, propagate colours outwards across uncoloured indices.
Replace each depth by the number of colour changes from the hub to
that depth, identifying depth zero on all rays with the hub. Let $F(x)$
be the result for $w(x)$. Indices identified in this way have equal
colours. The simple path between the endpoints of each walk occurs
in order within the walk, since each intervening edge separates its
ends. Its coloured indices therefore change colour exactly once.
The replacement collapses stretches of constant colour and gives
adjacent endpoints, also when the path runs through the hub.

Finally suppose $x,y,z,v$ are as in the third condition. On the ray
of $F(y)$, one of $F(x),F(z)$ lies one step inward and the other one
step outward. Count depth on this ray as zero on every other ray.
Since replacement is monotone in this depth, $w(v)$ has positive
depth strictly between those of $w(x)$ and $w(z)$. Thus one of the
two edge walks visits $w(v)$. There the $b$-coordinate is at most
$1+s$, while at $v$ it is $1+t$. The oscillation bound gives
$t-s<\delta$. $\blacksquare$
