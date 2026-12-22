---
name: Euler characteristic of a private extension
kind: general
concerns: {properties: [euler-characteristic-zero], operators: [private-extension]}
status: lean
lean: TopologyByExample.PrivateExtension.hasEuler
---
## Statement

If $X$ has finite-dimensional total rational homology and Euler
characteristic $z$, then so does its [private extension](../operators/private-extension.md).

## Proof

The projection onto $X$ and the inclusion of $X$ are mutually inverse
up to homotopy. Indeed, keep every point in place for $0\le t<1$ and
at $t=1$ move each leaf to its original point. This is continuous since
every open neighbourhood of an original point contains both its leaves.
Thus projection induces isomorphisms on rational homology in every degree,
preserving the alternating sum of the Betti numbers. $\blacksquare$
