---
name: A rationally acyclic space has Euler characteristic one
kind: general
concerns: {properties: [rationally-acyclic, euler-characteristic-zero]}
status: lean
lean: TopologyByExample.CWComplexes.HasEulerOver.of_acyclic
---
## Statement

A [rationally acyclic](../properties/rationally-acyclic.md) space has
finite-dimensional total rational homology and Euler characteristic $1$.

## Proof

Path connectedness gives $H_0(X;\mathbb Q)\cong\mathbb Q$.
All higher rational homology groups vanish. Thus the alternating sum
of the Betti numbers has just one nonzero term, equal to $1$. $\blacksquare$
