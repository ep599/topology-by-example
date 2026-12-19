---
name: Polish spaces
ambient:
- completely-metrizable
- separable
properties:
- connected
- path-connected
- locally-connected
- biconnected
- has-dispersion-point
- totally-path-disconnected
- totally-disconnected
- totally-separated
- zero-dimensional
- scattered
- discrete
- punctiform
- has-countable-dispersion-set
- contractible
- fixed-point-property
- compact
- locally-compact
- sigma-compact
- nowhere-locally-compact
- has-isolated-point
- homogeneous
- bihomogeneous
- countable-dense-homogeneous
- admits-topological-group-structure
- rigid
- linearly-orderable
- embeddable-in-real-line
- dim-at-most-one
- finite-dimensional
- countable-dimensional
- weakly-infinite-dimensional
order: 10
sparse:
  witnesses: certificates/polish-spaces/witnesses.json
  allow_unresolved: true
---
This work-in-progress collection investigates thirty-one properties of
[completely metrizable](../properties/completely-metrizable.md)
[separable](../properties/separable.md) (Polish) spaces, organised into five groups:

- eleven connectedness and disconnectedness properties:
  [connected](../properties/connected.md), [path connected](../properties/path-connected.md),
  [locally connected](../properties/locally-connected.md),
  [biconnected](../properties/biconnected.md),
  [has a dispersion point](../properties/has-dispersion-point.md),
  [totally path disconnected](../properties/totally-path-disconnected.md),
  [totally disconnected](../properties/totally-disconnected.md),
  [totally separated](../properties/totally-separated.md),
  [zero-dimensional](../properties/zero-dimensional.md),
  [scattered](../properties/scattered.md) and [discrete](../properties/discrete.md);
- four Polish connectedness and homotopy properties:
  [punctiform](../properties/punctiform.md),
  [has a countable dispersion set](../properties/has-countable-dispersion-set.md),
  [contractible](../properties/contractible.md) and
  [fixed-point property](../properties/fixed-point-property.md);
- five compactness and local structure properties:
  [compact](../properties/compact.md), [locally compact](../properties/locally-compact.md),
  [$\sigma$-compact](../properties/sigma-compact.md),
  [nowhere locally compact](../properties/nowhere-locally-compact.md) and
  [has an isolated point](../properties/has-isolated-point.md);
- five homogeneity and group-structure properties:
  [homogeneous](../properties/homogeneous.md), [bihomogeneous](../properties/bihomogeneous.md),
  [countable dense homogeneous](../properties/countable-dense-homogeneous.md),
  [admits a topological group structure](../properties/admits-topological-group-structure.md) and
  [rigid](../properties/rigid.md);
- six order and dimension properties:
  [linearly orderable](../properties/linearly-orderable.md),
  [embeddable in the real line](../properties/embeddable-in-real-line.md),
  [covering dimension at most one](../properties/dim-at-most-one.md),
  [finite-dimensional](../properties/finite-dimensional.md),
  [countable-dimensional](../properties/countable-dimensional.md) and
  [weakly infinite-dimensional](../properties/weakly-infinite-dimensional.md).

Every Polish space is second countable, paracompact, perfectly normal, Baire and hereditarily
Lindelöf; restricting to this ambient class collapses the standard separation, countability and
covering hierarchies and concentrates attention on homotopy, local compactness, homogeneity,
groupability, orderability and infinite-dimensional theory.

For instance, a connected locally connected countable dense homogeneous Polish
space is [strongly $2$-homogeneous](../theorems/connected-locally-connected-polish-cdh-implies-strongly-2-homogeneous.md).
Even without connectedness, homogeneity together with the other hypotheses
[allows any two points to be swapped](../theorems/homogeneous-locally-connected-polish-cdh-implies-bihomogeneous.md).

Two embeddings constrain compact Polish groups. A nontrivial connected
component gives [an arc through the identity](../theorems/compact-group-arc.md).
Infinite covering dimension gives [a closed Hilbert cube](../theorems/compact-group-hilbert-cube.md),
so [weak infinite dimensionality forces finite dimension](../theorems/compact-group-weakly-infinite-dimensional-implies-finite-dimensional.md).

## Examples in ZFC

The examples include named Polish spaces and
operator constructions built from them, spanning manifolds and real-line subspaces
([circle](../spaces/circle/index.md), [torus](../spaces/torus/index.md),
[plane](../spaces/plane/index.md), [real line](../spaces/real-line/index.md),
[real line plus a point](../spaces/real-line-plus-point/index.md)), zero-dimensional Polish
models ([Cantor set](../spaces/cantor-set/index.md), [Baire space](../spaces/baire-space/index.md),
[metric fan](../spaces/metric-fan/index.md),
[discrete rational extension](../spaces/discrete-rational-extension/index.md)), continua and
pathological curves ([comb space](../spaces/comb-space/index.md),
[Hawaiian earring](../spaces/hawaiian-earring/index.md),
[topologist's sine curve](../spaces/topologists-sine-curve/index.md),
[closed topologist's sine curve](../spaces/closed-topologists-sine-curve/index.md)),
rigid dendrites ([rigid compact dendrite](../spaces/rigid-dendrite/index.md),
[open rigid dendrite](../spaces/open-rigid-dendrite/index.md)), and infinite-dimensional spaces
([disjoint union of finite cubes](../spaces/disjoint-cubes/index.md),
[one-point compactification of disjoint finite cubes](../spaces/compact-cubes/index.md),
[Hilbert cube with an attached interval](../spaces/hilbert-cube-with-tail/index.md),
[countable power of the real line](../spaces/real-power/index.md)).

## Status of the classification

The classification is partial. A combination left unresolved may still
have a known example or obstruction in the literature.
