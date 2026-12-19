---
name: Recovering vertex marks after an eight-edge expansion
kind: general
status: lean
lean: TopologyByExample.GraphApprox.Placement.expansion
---
## Statement

Suppose a marked graph $G$ is placed in a space with an open star
cover as in [the marked walk theorem](marked-graph-star-cover.md),
with $n=3$ and $0<\delta\le1/3$.

Let $A$ be a graph connected by finite walks, with vertices marked
either as origins or by numbers $i\in\{0,1,2,3\}$. Each edge joins
an origin to a numbered vertex. Map the vertices of $A$ into $G$ by
a function $a$. For each edge ending in number $i$, suppose there
is a directed walk of length eight in $G$ from the image of its
origin to the image of its numbered endpoint. Its colours in order
are
$$
0,*,1,*,2,*,3,*,0,
$$
where $*$ is the origin colour. The three internal numbered vertices
have radial coordinate $1-i/3$.

Then the assignment $F$ in the marked walk theorem can be chosen
so that $F(a(x))=F(a(y))$ implies that $x,y$ have the same mark in $A$.

## Proof

Take the assignment from the marked walk theorem. Colour every vertex
visited by the image walks with its colour in the displayed sequence.
This is well defined since equal images have equal colours.

There is a $q\in\{1,3\}$ such that every image walk passes straight
through its vertex of colour $q$, away from the hub. Indeed, a turn
at that colour would mean that the two adjacent occurrences of $*$
give the same vertex. This vertex has neighbours of three distinct
colours, $q-1,q,q+1$ modulo four. Thus it is the hub. If the hub itself
has a numbered colour, choose $q$ different from it. Otherwise the two
possible turns together would require neighbours of all four colours
at the hub, which has degree three.

Consequently walks for edges ending in different numbers visit different
vertices of colour $q$. A collision would put the lower radial mark
on a straight passage away from the hub, while the two radial marks
differ by at least $1/3$.

Fix $i$. For every vertex of colour $q$ visited by a walk for an edge
ending in $i$, give its outward edge weight one. Give all remaining
edges weight zero. Write $P(v)$ for the sum modulo two along the unique
simple path from the hub to $v$. On each walk the only possible
contribution is at its unique vertex of colour $q$, where it uses the
outward edge exactly once. Hence the difference of $P$ between the
endpoints is one modulo two precisely for edges ending in $i$.

It follows that $P(F(a(x)))$ plus the indicator of mark $i$ at $x$ is
constant modulo two on $A$, by connectedness. Equal images therefore
have equal indicators for every $i$, determining the mark. $\blacksquare$
