---
name: Connected locally connected Polish countable dense homogeneous spaces are strongly 2-homogeneous
kind: implication
hypotheses: [completely-metrizable, separable, connected, locally-connected, countable-dense-homogeneous]
conclusion: strongly-2-homogeneous
status: lean
lean: TopologyByExample.PolishSpaces.connected_locallyConnected_polish_cdh_stronglyTwoHomogeneous
references:
  - {source: van-mill-2013-n-homogeneity, locator: 'Corollary 5.5, p. 867', note: 'more generally for nontrivial connected locally connected weakly countable dense homogeneous Tychonoff spaces'}
---
## Statement

Every [connected](../properties/connected.md)
[locally connected](../properties/locally-connected.md)
[Polish](../properties/polish.md)
[countable dense homogeneous](../properties/countable-dense-homogeneous.md)
space is [strongly 2-homogeneous](../properties/strongly-2-homogeneous.md).

## Proof

If the space is not a cut-point space, the
[ordered pair theorem](connected-separable-cdh-not-cut-point-space-implies-strongly-2-homogeneous.md)
applies, since a Polish space is separable.

Otherwise the space has a cut point. Its
[homeomorphism orbits are open](separable-cdh-implies-open-orbits.md), so
connectedness makes it [homogeneous](open-orbits-connected-implies-homogeneous.md).
A locally connected homogeneous Polish space with a cut point is
[homeomorphic to the real line](connected-lc-homogeneous-polish-cut-point-characterisation.md),
which is [strongly 2-homogeneous](../spaces/real-line/strongly-2-homogeneous.md).
$\blacksquare$
