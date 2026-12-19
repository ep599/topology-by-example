---
name: Swapping points in homogeneous locally connected Polish countable dense homogeneous spaces
kind: implication
hypotheses: [completely-metrizable, separable, homogeneous, locally-connected, countable-dense-homogeneous]
conclusion: bihomogeneous
status: lean
lean: TopologyByExample.PolishSpaces.homogeneous_locallyConnected_polish_cdh_bihomogeneous
---
## Statement

Every [homogeneous](../properties/homogeneous.md)
[locally connected](../properties/locally-connected.md)
[Polish](../properties/polish.md)
[countable dense homogeneous](../properties/countable-dense-homogeneous.md)
space is [bihomogeneous](../properties/bihomogeneous.md).

## Proof

Each connected component is closed and, by local connectedness,
[open](locally-connected-implies-open-components.md).
By [homogeneity and openness of the components](homogeneous-open-bihomogeneous-components.md)
it suffices to show that each component $C$ is bihomogeneous.
This is immediate for a singleton, so suppose $C$ contains two distinct points.

The space $X$ is [second countable](separable-metrizable-implies-second-countable.md),
so its [nontrivial component $C$ is countable dense homogeneous](cdh-nontrivial-components.md).
Being open, $C$ inherits local connectedness and separability. Being
closed, it inherits complete metrizability. Thus $C$ is
[strongly 2-homogeneous](connected-locally-connected-polish-cdh-implies-strongly-2-homogeneous.md)
and hence [bihomogeneous](strongly-2-homogeneous-implies-bihomogeneous.md).
$\blacksquare$
