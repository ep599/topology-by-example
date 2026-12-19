---
name: Lipham spaces
ambient:
- nondegenerate
- t1
- biconnected
- dispersion-free
properties:
- t2
- regular
- completely-regular
- normal
- perfectly-normal
- first-countable
- separable
- second-countable
- metrizable
- completely-metrizable
- lindelof
- paracompact
- baire
- has-countable-dispersion-set
- compact
- sigma-compact
- locally-connected
- homogeneous
- countable-dense-homogeneous
order: 16
sparse:
  witnesses: certificates/lipham-spaces/witnesses.json
  allow_unresolved: true
  conditional_recipes:
  - recipe: complete-metric-biconnected-space
    axioms:
    - ch
  - recipe: doubled-baire-miller-set
    axioms:
    - ch
  - recipe: asymmetric-baire-miller-set
    axioms:
    - ch
  - recipe: omega-one-point-miller-set
    axioms:
    - ch
  - recipe: metric-port-bouquet-ordinal
    axioms:
    - ch
---
This work-in-progress collection investigates nineteen properties of **Lipham spaces** —
[nondegenerate](../properties/nondegenerate.md), [T₁](../properties/t1.md),
[biconnected](../properties/biconnected.md),
[dispersion-free](../properties/dispersion-free.md) spaces — organised into five groups tracking
the incremental path toward a Polish example:

- five separation properties:
  [Hausdorff](../properties/t2.md), [regular](../properties/regular.md),
  [completely regular](../properties/completely-regular.md), [normal](../properties/normal.md) and
  [perfectly normal](../properties/perfectly-normal.md);
- five countability and metrizability properties:
  [first countable](../properties/first-countable.md), [separable](../properties/separable.md),
  [second countable](../properties/second-countable.md), [metrizable](../properties/metrizable.md)
  and [completely metrizable](../properties/completely-metrizable.md);
- four covering, category, and dispersion properties:
  [Lindelöf](../properties/lindelof.md), [paracompact](../properties/paracompact.md),
  [Baire](../properties/baire.md) and
  [has a countable dispersion set](../properties/has-countable-dispersion-set.md);
- three compactness and local-structure properties:
  [compact](../properties/compact.md), [$\sigma$-compact](../properties/sigma-compact.md) and
  [locally connected](../properties/locally-connected.md);
- two symmetry properties:
  [homogeneous](../properties/homogeneous.md) and
  [countable dense homogeneous](../properties/countable-dense-homogeneous.md).

Every Lipham space is already connected and totally path disconnected, and none can be path
connected, injectively path connected, contractible, scattered, discrete, finite, linearly orderable,
embeddable in the real line, zero-dimensional, totally disconnected, or ultraconnected. Every
Polish Lipham space would be simultaneously completely metrizable, separable, perfectly normal,
paracompact, Lindelöf, Baire, non-compact, non-$\sigma$-compact, not locally connected, and would
have a countable dispersion set; studying these properties over general Lipham spaces maps the
exact obstructions and constructions along the road toward (or ruling out) a Polish example.

Every [separable](../properties/separable.md) [countable dense homogeneous](../properties/countable-dense-homogeneous.md) space has [open homeomorphism orbits](../theorems/separable-cdh-implies-open-orbits.md), and a [connected space with open orbits is homogeneous](../theorems/open-orbits-connected-implies-homogeneous.md). So a separable countable dense homogeneous Lipham space is homogeneous. In fact, since [a biconnected space cannot be a cut-point space](../theorems/biconnected-implies-not-cut-point-space.md), it is [strongly $2$-homogeneous](../theorems/connected-separable-cdh-not-cut-point-space-implies-strongly-2-homogeneous.md).

## Examples in ZFC

The examples below realise 64 distinct combinations in ZFC. Each example is followed by exactly those of the nineteen properties that it has; it lacks all the others. Among these examples every property takes both truth values except second countability and complete metrizability, which all of them lack.

### Ultrafilter topologies

These spaces are built from free ultrafilters. None is Hausdorff.

- [Free ultrafilter topology](../spaces/free-ultrafilter-topology/index.md): separable, Lindelöf, countable dispersion set, σ-compact, locally connected, homogeneous.
- [Compactified free ultrafilter topology on $\mathbb N$](../spaces/compact-ultrafilter-topology/index.md): separable, Lindelöf, paracompact, countable dispersion set, compact, σ-compact, locally connected.
- [Half-compactified free ultrafilter topology on $\mathbb N$](../spaces/ultrafilter-half-compact-extension/index.md): separable, Lindelöf, countable dispersion set, σ-compact, locally connected.
- [Ultrafilter extension by Baire space](../spaces/ultrafilter-baire-extension/index.md): separable, Lindelöf, countable dispersion set, locally connected.
- [Ultrafilter discrete extension by $\omega_1$](../spaces/ultrafilter-discrete-extension/index.md): separable, countable dispersion set, locally connected, homogeneous, countable dense homogeneous.
- [Ultrafilter closed extension of Rudin's Dowker space](../spaces/ultrafilter-rudin-dowker/index.md): separable, countable dispersion set, locally connected.
- [Ultrafilter Cantor chain](../spaces/ultrafilter-cantor-chain/index.md): separable, Lindelöf, paracompact, countable dispersion set, σ-compact.
- [Compactified ultrafilter space with a doubled Cantor set](../spaces/compact-ultrafilter-doubled-cantor/index.md): separable, Lindelöf, paracompact, countable dispersion set, compact, σ-compact.
- [Ultrafilter-attached doubled rationals](../spaces/ultrafilter-doubled-rationals/index.md): separable, Lindelöf, countable dispersion set, σ-compact.
- [Ultrafilter-attached doubled product of Rudin's Dowker space and the rationals](../spaces/ultrafilter-doubled-rudin-rationals/index.md): countable dispersion set, countable dense homogeneous.
- [Idempotent ultrafilter integer copies](../spaces/idempotent-ultrafilter-integer-copies/index.md): separable, countable dispersion set, locally connected, homogeneous.
- [Uniform ultrafilter attachment to punctured fans](../spaces/uniform-fan-attachment/index.md): countable dense homogeneous.

### Uniform ultrafilter topologies on $\omega_1\times\mathbb N$

These use countably incomplete uniform ultrafilters. None is Hausdorff.

- [Uniform ultrafilter topology](../spaces/uniform-ultrafilter-omega1/index.md): locally connected, homogeneous, countable dense homogeneous.
- [Compactified uniform ultrafilter topology](../spaces/compact-uniform-ultrafilter-omega1/index.md): Lindelöf, paracompact, compact, σ-compact, locally connected, countable dense homogeneous.
- [Lindelöf uniform ultrafilter topology](../spaces/lindelof-uniform-ultrafilter-omega1/index.md): Lindelöf, locally connected, countable dense homogeneous.
- [σ-compact uniform ultrafilter topology](../spaces/sigma-compact-uniform-ultrafilter-omega1/index.md): Lindelöf, σ-compact, locally connected, countable dense homogeneous.
- [Non-homogeneous uniform ultrafilter topology](../spaces/non-homogeneous-uniform-ultrafilter-omega1/index.md): locally connected, countable dense homogeneous.

### Doubled and multiplied points

A point of a biconnected space is replaced by two or by countably many copies. None of the results is Hausdorff.

- [Ultrafilter bridge tree with a doubled point](../spaces/doubled-bridge-point/index.md): paracompact, countable dispersion set, countable dense homogeneous.
- [Doubled uniform bridge tree](../spaces/doubled-uniform-bridge-tree/index.md): paracompact, countable dense homogeneous.
- [Doubled countable metric bridge tree](../spaces/doubled-countable-metric-bridge-tree/index.md): first countable, paracompact, countable dispersion set, countable dense homogeneous.
- [Doubled uniform metric bridge tree](../spaces/doubled-uniform-metric-bridge-tree/index.md): first countable, paracompact, countable dense homogeneous.
- [Doubled Cantor tree metric amalgam](../spaces/doubled-cantor-tree-metric-amalgam/index.md): first countable, paracompact, Baire, countable dispersion set, countable dense homogeneous.
- [Doubled thin bridge product over $\sigma(2^{\mathbb R})$](../spaces/doubled-thin-bridge-product-sigma-reals/index.md): Lindelöf, paracompact, countable dispersion set, countable dense homogeneous.
- [Doubled amalgam port bouquet over $\omega_1$](../spaces/doubled-amalgam-port-bouquet-omega-one/index.md): Baire, countable dispersion set, countable dense homogeneous.
- [Doubled amalgam port bouquet over the discrete natural numbers](../spaces/doubled-amalgam-port-bouquet-discrete-naturals/index.md): paracompact, Baire, countable dispersion set, countable dense homogeneous.
- [Multiplied countable metric bridge tree](../spaces/multiplied-countable-metric-bridge-tree/index.md): first countable, countable dispersion set, countable dense homogeneous.
- [Multiplied uniform metric bridge tree](../spaces/multiplied-uniform-metric-bridge-tree/index.md): first countable, countable dense homogeneous.
- [Multiplied Cantor tree metric amalgam](../spaces/multiplied-cantor-tree-metric-amalgam/index.md): first countable, Baire, countable dispersion set, countable dense homogeneous.
- [Multiplied thin bridge product over $\sigma(2^{\mathbb R})$](../spaces/multiplied-thin-bridge-product-sigma-reals/index.md): Lindelöf, countable dispersion set, countable dense homogeneous.

### Trees and test bouquets

All of these are Hausdorff.

- [Ultrafilter corkscrew tree over the countable non-Urysohn space](../spaces/ultrafilter-corkscrew-tree-non-urysohn/index.md): Hausdorff, countable dispersion set, countable dense homogeneous.
- [Ultrafilter bridge tree over the Tychonoff corkscrew](../spaces/bridge-tree-corkscrew/index.md): Hausdorff, regular, countable dispersion set, countable dense homogeneous.
- [Ultrafilter bridge tree over the deleted Tychonoff plank](../spaces/bridge-tree-deleted-plank/index.md): Hausdorff, regular, completely regular, countable dispersion set, countable dense homogeneous.
- [Ultrafilter bridge tree over the countable ordinals](../spaces/bridge-tree-ordinal/index.md): Hausdorff, regular, completely regular, normal, countable dispersion set, countable dense homogeneous.
- [Ultrafilter bridge tree over the Tychonoff plank](../spaces/bridge-tree-plank/index.md): Hausdorff, regular, completely regular, normal, paracompact, countable dispersion set, countable dense homogeneous.
- [Ultrafilter bridge tree over Bing's Example H](../spaces/bridge-tree-bing-h/index.md): Hausdorff, regular, completely regular, normal, perfectly normal, countable dispersion set, countable dense homogeneous.
- [Ultrafilter bridge tree over a point](../spaces/bridge-tree-point/index.md): Hausdorff, regular, completely regular, normal, perfectly normal, paracompact, countable dispersion set, countable dense homogeneous.
- [Fan test bouquet](../operators/fan-test-bouquet.md) over the [single ultrafilter space](../spaces/single-ultrafilter/index.md): Hausdorff, regular, completely regular, normal, perfectly normal, paracompact, countable dense homogeneous.
- [Fan test bouquet](../operators/fan-test-bouquet.md) over the topological sum of the single ultrafilter space and the [Alexandroff duplicate of the Cantor set](../spaces/alexandroff-duplicate-cantor/index.md): Hausdorff, regular, completely regular, normal, paracompact, countable dense homogeneous.

### Bouquets of the complete metric amalgam

Copies of the [Cantor tree metric amalgam](../spaces/cantor-tree-metric-amalgam/index.md) are attached to the points of a second space; in the last example a single amalgam has one point replaced by the rationals. All are Hausdorff Baire spaces.

- [Amalgam port bouquet over the Arens square](../spaces/amalgam-port-bouquet-arens-square/index.md): Hausdorff, Baire, countable dispersion set, countable dense homogeneous.
- [Amalgam port bouquet over the Tychonoff corkscrew](../spaces/amalgam-port-bouquet-tychonoff-corkscrew/index.md): Hausdorff, regular, Baire, countable dispersion set, countable dense homogeneous.
- [Amalgam port bouquet over the deleted Tychonoff plank](../spaces/amalgam-port-bouquet-deleted-tychonoff-plank/index.md): Hausdorff, regular, completely regular, Baire, countable dispersion set, countable dense homogeneous.
- [Amalgam port bouquet over $\omega_1$](../spaces/amalgam-port-bouquet-omega-one/index.md): Hausdorff, regular, completely regular, normal, Baire, countable dispersion set, countable dense homogeneous.
- [Amalgam port bouquet over $\omega_1+1$](../spaces/amalgam-port-bouquet-omega-one-plus-one/index.md): Hausdorff, regular, completely regular, normal, paracompact, Baire, countable dispersion set, countable dense homogeneous.
- [Amalgam port bouquet over Bing's Example H](../spaces/amalgam-port-bouquet-bing-example-h/index.md): Hausdorff, regular, completely regular, normal, perfectly normal, Baire, countable dispersion set, countable dense homogeneous.
- [Amalgam port bouquet over the discrete natural numbers](../spaces/amalgam-port-bouquet-discrete-naturals/index.md): Hausdorff, regular, completely regular, normal, perfectly normal, paracompact, Baire, countable dispersion set, countable dense homogeneous.
- [Sharp amalgam bouquet over the Arens square](../spaces/sharp-amalgam-bouquet-arens-square/index.md): Hausdorff, first countable, Baire, countable dispersion set, countable dense homogeneous.
- [Sharp amalgam bouquet over the deleted rational Bernstein–Niemytzki corkscrew](../spaces/sharp-amalgam-bouquet-deleted-rational-bernstein-niemytzki-corkscrew/index.md): Hausdorff, regular, first countable, Baire, countable dispersion set, countable dense homogeneous.
- [Sharp amalgam bouquet over the Michael line](../spaces/sharp-amalgam-bouquet-michael-line/index.md): Hausdorff, regular, completely regular, normal, first countable, paracompact, Baire, countable dispersion set, countable dense homogeneous.
- [Sharp amalgam bouquet over the Sorgenfrey line](../spaces/sharp-amalgam-bouquet-sorgenfrey-line/index.md): Hausdorff, regular, completely regular, normal, perfectly normal, first countable, paracompact, Baire, countable dispersion set, countable dense homogeneous.
- [Cantor tree metric amalgam with a point replaced by the rationals](../spaces/cantor-tree-metric-amalgam-rationals-cone-blowup/index.md): Hausdorff, regular, completely regular, normal, perfectly normal, first countable, metrizable, paracompact, Baire, countable dispersion set, countable dense homogeneous.

### Bouquets of the metric bridge trees

Copies of a metric bridge tree are attached to the points of a second space. All are Hausdorff, and none is Baire.

- [Uniform port bouquet over the Arens square](../spaces/uniform-metric-bridge-port-bouquet-arens-square/index.md): Hausdorff, countable dense homogeneous.
- [Uniform port bouquet over the Tychonoff corkscrew](../spaces/uniform-metric-bridge-port-bouquet-tychonoff-corkscrew/index.md): Hausdorff, regular, countable dense homogeneous.
- [Uniform port bouquet over the deleted Tychonoff plank](../spaces/uniform-metric-bridge-port-bouquet-deleted-tychonoff-plank/index.md): Hausdorff, regular, completely regular, countable dense homogeneous.
- [Uniform port bouquet over $\omega_1$](../spaces/uniform-metric-bridge-port-bouquet-omega-one/index.md): Hausdorff, regular, completely regular, normal, countable dense homogeneous.
- [Uniform port bouquet over Bing's Example H](../spaces/uniform-metric-bridge-port-bouquet-bing-example-h/index.md): Hausdorff, regular, completely regular, normal, perfectly normal, countable dense homogeneous.
- [Sharp countable bouquet over the Arens square](../spaces/sharp-countable-metric-bridge-bouquet-arens-square/index.md): Hausdorff, first countable, countable dispersion set, countable dense homogeneous.
- [Sharp countable bouquet over the deleted rational Bernstein–Niemytzki corkscrew](../spaces/sharp-countable-metric-bridge-bouquet-deleted-rational-bernstein-niemytzki-corkscrew/index.md): Hausdorff, regular, first countable, countable dispersion set, countable dense homogeneous.
- [Sharp countable bouquet over the Michael line](../spaces/sharp-countable-metric-bridge-bouquet-michael-line/index.md): Hausdorff, regular, completely regular, normal, first countable, paracompact, countable dispersion set, countable dense homogeneous.
- [Sharp countable bouquet over the Sorgenfrey line](../spaces/sharp-countable-metric-bridge-bouquet-sorgenfrey-line/index.md): Hausdorff, regular, completely regular, normal, perfectly normal, first countable, paracompact, countable dispersion set, countable dense homogeneous.
- [Sharp uniform bouquet over the Arens square](../spaces/sharp-uniform-metric-bridge-bouquet-arens-square/index.md): Hausdorff, first countable, countable dense homogeneous.
- [Sharp uniform bouquet over the deleted rational Bernstein–Niemytzki corkscrew](../spaces/sharp-uniform-metric-bridge-bouquet-deleted-rational-bernstein-niemytzki-corkscrew/index.md): Hausdorff, regular, first countable, countable dense homogeneous.
- [Sharp uniform bouquet over the Michael line](../spaces/sharp-uniform-metric-bridge-bouquet-michael-line/index.md): Hausdorff, regular, completely regular, normal, first countable, paracompact, countable dense homogeneous.
- [Sharp uniform bouquet over the Sorgenfrey line](../spaces/sharp-uniform-metric-bridge-bouquet-sorgenfrey-line/index.md): Hausdorff, regular, completely regular, normal, perfectly normal, first countable, paracompact, countable dense homogeneous.

### A refined product

This one is Hausdorff and not regular.

- [Sequential refinement of the thin bridge product](../spaces/thin-bridge-product-sigma-reals-sequential-refinement/index.md): Hausdorff, Lindelöf, countable dispersion set, countable dense homogeneous.

## Examples beyond ZFC

Under the [continuum hypothesis](../axioms/ch.md), four further candidate combinations are realised, again followed by exactly the properties each example has:

- [Complete metric dispersion-free biconnected space](../spaces/complete-metric-biconnected-space/index.md): Hausdorff, regular, completely regular, normal, perfectly normal, first countable, metrizable, completely metrizable, paracompact, Baire, countable dispersion set, countable dense homogeneous.
- [Doubled-point Baire Miller biconnected set](../spaces/doubled-baire-miller-set/index.md): first countable, separable, second countable, Lindelöf, paracompact, Baire, countable dispersion set.
- [Asymmetric Baire Miller biconnected set](../spaces/asymmetric-baire-miller-set/index.md): Hausdorff, regular, completely regular, normal, perfectly normal, first countable, separable, second countable, metrizable, Lindelöf, paracompact, Baire, countable dispersion set.
- [$\omega_1$-multiplied-point Baire Miller biconnected set](../spaces/omega-one-point-miller-set/index.md): first countable, separable, Baire, countable dispersion set.

With these, all nineteen properties take both truth values. The [metric port bouquet over $\omega_1$](../spaces/metric-port-bouquet-ordinal/index.md), constructed under the continuum hypothesis, has the same combination as the amalgam port bouquet over $\omega_1$ above.

Under [Vidnyánszky's coanalytic induction principle](../axioms/vidnyanszky-coanalytic-induction.md), which holds in $V = L$, the [Polish biconnected space without a dispersion point](../spaces/polish-biconnected-vl/index.md) is a Polish Lipham space: it is completely metrizable, separable and Baire, with a countable dispersion set. Whether it is homogeneous or countable dense homogeneous is not settled here.

## Status of the classification

The classification is partial. A combination left unresolved may still
have a known example or obstruction in the literature.
