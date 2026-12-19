---
name: Separating words by homomorphisms into a group of step functions
kind: general
concerns:
  properties: [tychonoff-space, admits-topological-group-structure, t2]
status: lean
lean: TopologyByExample.MarkovFree.t2Space_of_step_lifts
---
## Statement

Let $G$ be a topological group generated algebraically by the image of
a map $\iota\colon X\to G$ from a [Tychonoff](../properties/tychonoff-space.md)
space $X$. Let $H$ be a group with elements $j_n$, $n \in \mathbb N$, such
that for every sequence $(a_n)$ in $G$ there is a homomorphism
$\psi\colon H\to G$ with $\psi(j_n)=a_n$ for all $n$.
If each continuous map $g\colon X \to S(H)$ into the
[group of step functions](step-functions-interpolate-finite-sets.md)
has the form $\Phi \circ \iota$ for a continuous homomorphism
$\Phi \colon G \to S(H)$, then $G$ is [Hausdorff](../properties/t2.md).

## Proof

Let $w,v$ be distinct elements of $G$. Write them as words in the
generators and their inverses, and let $A$ be a finite subset of $X$
containing all the letters used. Assign distinct natural numbers $n(x)$
to the points $x \in A$. Define $f(x)=j_{n(x)}$ on $A$ and take $f(x)$
to be the identity elsewhere. By [finite interpolation](step-functions-interpolate-finite-sets.md)
there is a continuous $g \colon X\to S(H)$ with $g(x)(0)=f(x)$ on $A$.
Write $g=\Phi \circ \iota$.

Choose $\psi$ with $\psi(j_{n(x)})=\iota(x)$ on $A$, prescribing the
identity at all unused indices. Evaluation at zero is a homomorphism
$e \colon S(H)\to H$. Then $\psi \circ e \circ \Phi$ fixes every
$\iota(x)$ for $x\in A$, so it fixes both $w$ and $v$. Thus $\Phi(w)$ and
$\Phi(v)$ are distinct. Disjoint open neighbourhoods in $S(H)$ pull back
under $\Phi$ to disjoint open neighbourhoods of $w$ and $v$. $\blacksquare$
