---
name: Adding Euler characteristics of disjoint summands
kind: general
concerns: {properties: [euler-characteristic-zero], operators: [sum]}
status: lean
lean: TopologyByExample.IndependentProjection.HasEuler.sum
---
## Statement

Suppose $X$ and $Y$ have finite-dimensional total rational homology and
Euler characteristics $a$ and $b$ respectively. Their
[disjoint sum](../operators/sum.md) has finite-dimensional total rational
homology and Euler characteristic $a+b$.

## Proof

Each singular simplex lands in one summand, so rational homology splits
as a direct sum in each degree. Hence the Betti numbers add.
Use a common cutoff beyond which the homology of both spaces vanishes
and take alternating sums. $\blacksquare$
