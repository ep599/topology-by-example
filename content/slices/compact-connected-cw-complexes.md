---
name: Compact connected CW-complexes
ambient:
- cw-complex
- connected
- compact
properties:
- contractible
- simply-connected
- abelian-fundamental-group
- finite-fundamental-group
- torsion-free-fundamental-group
- aspherical
- h-space
- acyclic
- rationally-acyclic
- trivial-first-homology
- torsion-free-homology
- euler-characteristic-zero
- fixed-point-property
- subsingleton
- dim-at-most-one
- homogeneous
- admits-topological-group-structure
- finitely-many-orbits
- homeomorphism-fixed-point-property
order: 13
sparse:
  witnesses: certificates/compact-connected-cw-complexes/witnesses.json
  allow_unresolved: true
---
Consider nineteen properties of [compact](../properties/compact.md) [connected](../properties/connected.md)
[CW-complexes](../properties/cw-complex.md).
The properties fall into three groups.

- The seven homotopy and fundamental group properties are
  [contractible](../properties/contractible.md),
  [simply connected](../properties/simply-connected.md),
  [abelian fundamental group](../properties/abelian-fundamental-group.md),
  [finite fundamental group](../properties/finite-fundamental-group.md),
  [torsion-free fundamental group](../properties/torsion-free-fundamental-group.md),
  [aspherical](../properties/aspherical.md), and
  [admits an H-space structure](../properties/h-space.md).
- The six properties concerning homology, Euler characteristic and fixed points are
  [acyclic](../properties/acyclic.md),
  [rationally acyclic](../properties/rationally-acyclic.md),
  [trivial first homology](../properties/trivial-first-homology.md),
  [torsion-free homology](../properties/torsion-free-homology.md),
  [Euler characteristic zero](../properties/euler-characteristic-zero.md), and
  [fixed-point property](../properties/fixed-point-property.md).
- The six properties concerning dimension and symmetry are
  [subsingleton](../properties/subsingleton.md),
  [covering dimension at most one](../properties/dim-at-most-one.md),
  [homogeneous](../properties/homogeneous.md),
  [admits a topological group structure](../properties/admits-topological-group-structure.md),
  [finitely many orbits](../properties/finitely-many-orbits.md), and
  [homeomorphism fixed-point property](../properties/homeomorphism-fixed-point-property.md).

## Homogeneity and homology

A [homogeneous compact CW-complex is a manifold without boundary](../theorems/cw-compact-homogeneous-implies-manifold.md).
In the nonempty case a cell of maximal dimension supplies one Euclidean chart, and homogeneity
transports that chart to every point. If there are at least two points,
[acyclicity is impossible](../theorems/topological-manifold-compact-not-subsingleton-implies-not-acyclic.md).
Moreover, a [rationally acyclic example with at least two points must have nonzero first integral homology](../theorems/compact-manifold-trivial-first-homology-not-rationally-acyclic.md).
The [real projective plane](../spaces/real-projective-plane/index.md)
illustrates this distinction.

## Covering dimension at most one

All eight candidate combinations in covering dimension at most one occur. Such complexes have [finitely many homeomorphism orbits](../theorems/cw-compact-dim1-implies-finitely-many-orbits.md). They include the
[empty space](../spaces/empty-space/index.md), the
[one-point space](../spaces/one-point-space/index.md), the
[closed interval](../spaces/unit-interval/index.md) and the
[circle](../spaces/circle/index.md). The other four illustrate how the
placement of branch points affects fixed points. The
[tadpole](../spaces/tadpole/index.md) and the
[figure-eight](../spaces/figure-eight/index.md) each have a unique branch
point. Locally three arcs meet there in the tadpole and four in the
figure-eight. Every homeomorphism therefore fixes that point.
The [twin-tailed circle](../spaces/twin-tailed-circle/index.md) and
the [theta graph](../spaces/theta-graph/index.md) each admit a homeomorphism
that moves every point.

## Higher dimensions

A [rationally acyclic compact CW-complex has the fixed-point property](../theorems/cw-compact-rationally-acyclic-implies-fixed-point-property.md).
The [real projective plane](../spaces/real-projective-plane/index.md)
is [rationally acyclic](../spaces/real-projective-plane/rationally-acyclic.md) even though its
[first integral homology group has order two](../spaces/real-projective-plane/trivial-first-homology.md).
Both it and the [two-sphere](../spaces/sphere/index.md) have nonzero Euler
characteristic and fail to be contractible. Neither can be an H-space, since
[a noncontractible compact connected CW H-space has Euler characteristic zero](../theorems/cw-compact-connected-h-space-not-contractible-implies-euler-zero.md).

The [oscillating mapping cylinder](../spaces/oscillating-cylinder/index.md)
has a finite cell structure and infinitely many homeomorphism orbits.
Attaching it to a [torus](../spaces/torus/index.md) at a single point gives
[a space homotopy equivalent to the torus](../spaces/torus-oscillating-wedge/index.md)
in which every homeomorphism [fixes the attachment point](../spaces/torus-oscillating-wedge/homeomorphism-fixed-point-property.md),
but [some continuous self-maps have no fixed point](../spaces/torus-oscillating-wedge/fixed-point-property.md).

## Orbits and fixed points

For $Y=\Sigma\mathbb{RP}^2\times S^2$, the product of the
[suspension of the real projective plane](../spaces/suspended-projective-plane/index.md)
and the [two-sphere](../spaces/sphere/index.md), four spaces retract by
deformation onto $Y$. They agree on the first seventeen properties.
Only simple connectivity, the three fundamental group conditions and
trivial first homology hold among those seventeen. All four combinations
of the last two properties occur.

| Space | Finitely many homeomorphism orbits | Every homeomorphism has a fixed point |
| --- | --- | --- |
| [Cylinder on $Y$](../spaces/suspended-projective-plane-cross-sphere-cylinder/index.md) | Yes | No |
| [$Y$ with an arc attached](../spaces/suspended-projective-plane-cross-sphere-stick/index.md) | Yes | Yes |
| [$Y$ with one oscillating cylinder attached](../spaces/suspended-projective-plane-cross-sphere-oscillating-wedge/index.md) | No | Yes |
| [Cylinder on $Y$ with two oscillating cylinders attached](../spaces/suspended-projective-plane-cross-sphere-paired-cylinders/index.md) | No | No |
