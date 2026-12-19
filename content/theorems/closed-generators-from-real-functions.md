---
name: Recognising a closed embedding of generators by real functions
kind: general
concerns:
  properties: [completely-regular, admits-topological-group-structure, t2]
status: lean
lean: TopologyByExample.MarkovFree.isClosedEmbedding_of_real_lifts
---
## Statement

Let $\iota \colon X \to G$ be a continuous injection from a
[completely regular](../properties/completely-regular.md) space to a
[Hausdorff](../properties/t2.md) topological group generated algebraically
by $\iota(X)$. If every continuous $f \colon X \to \mathbb R$ extends
along $\iota$ to a continuous homomorphism into the additive real line,
then $\iota$ is a closed embedding.

## Proof

If $K$ is closed in $X$ and $x\notin K$, choose a continuous real function
that vanishes at $x$ and is one on $K$. Its extension separates $\iota(x)$
from $\overline{\iota(K)}$. Consequently $\iota(K)$ is relatively closed
in $\iota(X)$, proving that $\iota$ is an embedding.

Now take $w \in \overline{\iota(X)}$ and write it as a word in finitely
many generators and their inverses. If $w \notin \iota(X)$, then
[complete regularity of the group](admits-group-implies-completely-regular.md)
gives a continuous $u \colon G \to \mathbb R$ equal to one at $w$
and zero on the finite set of generators in the word. Extend
$u\circ\iota$ to a continuous homomorphism $h \colon G \to \mathbb R$.
Since $h$ vanishes on those generators, $h(w)=0$. But $h$ and $u$ agree
on $\iota(X)$, hence also at $w$, a contradiction. $\blacksquare$
