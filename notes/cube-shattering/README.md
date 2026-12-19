# Cube shattering

A strong cube fixes some properties so that **every** choice of the others
satisfies the full SAT theory. We look for cubes with as many free properties
as possible. Any theorem excluding even one completion destroys the strong
cube. We favour theorems that affect many cubes or exclude a large fraction
of their assignments. The early experiments also tracked how often at least
half of a cube was excluded.

All experiments use all 305 properties. Every count is an external
computation on the Lean-verified implications and clauses induced by
characterisations. A surviving assignment still needs a topological witness.

## Retiring a cube from the search

When searches for exclusions stall, draw five distinct completions of
one maximum cube uniformly without replacement before looking for
examples. If there are fewer than five completions, take all of them.
The following creates one pending record in a fresh file.

```sh
uv run python notes/cube-shattering/search.py --draw work/attempt.jsonl
```

The top-level `true`, `false` and `free` lists partition the property
set. Each sample lists just the free properties set to true. The rest
of the free properties are false. Record each `outcome` and its
`evidence` in the same file. Keep unsuccessful attempts, distinguishing
an `unresolved` search from an `obstructed` assignment with a proof.

* Leave the record `pending` while any sample lacks a witness.
* Set `status` to `provisional` if every preselected sample is
  `realised` with a description of its witness. This is evidence
  for directing further searches. It gives no universal conclusion.
* Use `certified` with a top-level `evidence` reference for a checked
  general construction covering every completion.

Pass records as JSON lines, one cube per line. The search ignores
pending records and checks active ones against the current theory.
A change to the property list or an exclusion cutting a retired cube
requires reviewing that record. The search checks the record format
and SAT conditions. Witnesses need separate mathematical review.

```sh
uv run python notes/cube-shattering/search.py --retirements work/attempt.jsonl --census
```

If $R$ is the set of signed literals fixed in a retired cube, a cube
with fixed literals $F$ is contained in it exactly when $R\subseteq F$.
Add $\bigvee_{r\in R}\neg s_r$ to the optimisation, where $s_r$
selects the literal $r$ as fixed. Other cubes may still overlap this
one. For example, retiring $a$ from $a\lor(b\land\neg c)$ leaves
the cube $b\land\neg c$ with $a$ free. The underlying profile
clauses, replay comparisons and global counts are unchanged.

## The first 45 implications together

Adding the 45 implications to the same baseline, `6e90a6575`, reduces
the maximum dimension from **44 to 43**. The exact ZFC counts before
operator reductions are as follows.

| Quantity | Before | After |
| --- | ---: | ---: |
| Clauses | 19,812 | 19,857 |
| Full profiles | 43,448,424,228,365,754,661 | 34,288,459,336,299,655,162 |
| Profiles in the union of the original maxima | 9,643,575,969,054,720 | 3,374,623,752,192,000 |
| Number of cubes of maximum dimension | 15,040 | 14,400 |

This removes **21.08%** of all profiles and **65.01%** of the union of
the old maxima, counting overlaps once. All 15,040 cubes lose assignments,
and 12,640 lose at least half. The largest subcube surviving inside any
of them has dimension 42. No old maximum contains a new maximum.

Each implication rules out a profile admitted by the original theory.
Of the 45 implications, 42 still do so when the other 44 are assumed.
Two overlaps are explained [below](#elementary-exclusions). The third
is the countable network conclusion for a connected core-compact
meta-Lindelöf space with a σ-locally finite network. The network gives
[para-Lindelöfness](../../content/theorems/core-compact-network-meta-lindelof-implies-para-lindelof.md),
then [Lindelöfness](../../content/theorems/connected-core-compact-para-lindelof-implies-lindelof.md),
so each locally finite layer of nonempty sets is countable.

The experiments below used successive versions of the library. Their
percentages describe different baselines and cannot be added.

## The first cube

In [the saved assignment](cube.json), 30 properties are true, 46 are free
and the other 229 are false. Every one of the 3,568 unconditional clauses
already has a true literal among those fixed. This is stronger than a
free projection, as investigated in [PR #1017](https://github.com/DRMacIver/topology-by-example/pull/1017).
Here the same 259 choices work for every completion.

Two independent calculations give the surviving fraction.

* The space is weakly locally compact and meta-Lindelöf, but fails to be
  para-Lindelöf. A [σ-locally finite network would make it para-Lindelöf](../../content/theorems/weakly-locally-compact-network-meta-lindelof-implies-para-lindelof.md).
  Indeed, a compact neighbourhood has a countable dense subset that meets
  every open set meeting the neighbourhood. Thus a point-countable open
  refinement is locally countable. The network property must be false,
  leaving **one half**.
* The space is connected and has more than one point. An isolated point
  rules out both [injective path connectedness](../../content/theorems/injectively-path-connected-isolated-implies-subsingleton.md)
  and [its local form](../../content/theorems/connected-locally-injectively-path-connected-isolated-implies-subsingleton.md).
  Its inverse image under an injective path starting there would be the
  non-open singleton $\{0\}$. In the local case every other point has a
  neighbourhood missing the isolated point, making that singleton clopen.
  Of the eight triples, four survive without an isolated point and one
  with an isolated point. This leaves **five eighths**.

Consequently $5/16$ of the cube survives, or **21,990,232,555,520** out
of **70,368,744,177,664**. Fixing both the network and the isolated point
properties false gives a surviving 44-dimensional subcube.

The fourth implication matters on other maxima. A
[$k_1$-space with a σ-locally finite network has countable tightness](../../content/theorems/k1-space-network-implies-countable-tightness.md).
Each compact subspace has a countable network and hence countable tightness.
Testing closedness on compact subspaces transfers the result to the whole
space. On the first cube this gives no further reduction once the network
property is false.

The Lean proofs are in [CompactNetworkTests](../../lean/TopologyByExample/Theorems/CompactNetworkTests.lean)
and [IsolatedInjectivePaths](../../lean/TopologyByExample/Theorems/IsolatedInjectivePaths.lean).
The global path argument uses an existing lemma about nonempty open sets
in a nontrivial injectively path connected space.

## All original maxima

The 7,680 cubes have distinct sets of free coordinates. Exactly 32
coordinates are free throughout. The four implications involve eleven
coordinates whose possible states across the maxima have a short description.

| State | Properties |
| --- | --- |
| True | Connected, $k_1$ |
| False | Para-Lindelöf, at most one point |
| Free | Countable tightness, injectively path connected, locally injectively path connected |
| True or free | Has an isolated point, has a σ-locally finite network, weakly locally compact, meta-Lindelöf |

All 16 patterns in the last line occur. The least restrictive case
leaves all four choices free. The path fraction is then $5/8$. Without
the network the other implications impose no restriction. With the network,
countable tightness is compulsory and at most one of weak local compactness
and the meta-Lindelöf property can hold. The fraction left on these four
coordinates is $1/2 + (1/2)(1/2)(3/4) = 11/16$. Fixing any of the four
optional properties true can only decrease the fraction, since changing
one of them from true to false preserves these restrictions. Thus **every
maximum cube loses at least $73/128$**. In 960 cubes the three hypotheses
of the para-Lindelöf implication are fixed true, eliminating the entire cube.

The union falls from **22,543,424,343,244,800** to **5,635,856,085,811,200**
different assignments. The count takes overlaps into account.

## Repeat after more theorems landed

The theory on `c10162590` already has maximum dimension **44**. The first
optimum found in this run loses 37.5%. Choosing a tied optimum
[with an isolated point](cube-c10162590.json) leaves both path properties
free and forces both false after the proofs. This removes **75%** of the
assignments, leaving $2^{42}$.

All 15,040 maxima here have the network property fixed false. The path
properties remain free in all of them. Of these cubes, 6,560 have an
isolated point fixed true, 6,560 leave it free and 1,920 fix it false.
The last group survives intact, so the maximum is still 44. Counting
overlaps once, the union falls from 9,643,575,969,054,720 to
5,604,545,774,223,360 assignments, a reduction of **41.88%**.
This comparison measures the same four implications against a different
baseline. The reductions cannot be added.

## Effect across all profiles

The following are exact model counts for the full CNFs, before any
reductions by operators. The second row adds all 37 conditional clauses
to the original theory. It tests whether a complete profile survives
each axiom context separately, without asserting joint consistency of
the axioms. There are no hidden property coordinates in this comparison.

| Baseline | Maximum before → after | Profiles before | Profiles after | Removed |
| --- | ---: | ---: | ---: | ---: |
| `915699505`, ZFC | 46 → 44 | 95,721,372,733,945,895,732 | 80,372,940,522,081,924,544 | 16.03% |
| `915699505`, all contexts | 45 → 44 | 39,104,803,159,504,339,589 | 32,760,054,875,645,157,115 | 16.22% |
| `c10162590`, ZFC | 44 → 44 | 43,946,855,888,203,412,361 | 37,757,624,989,422,883,037 | 14.08% |

On the first baseline the union of maximum cubes accounts for only
0.024% of the theory. Nearly all the excluded assignments therefore
lie outside that union. The value of a maximum cube in this experiment
was to expose missing implications that apply much more widely.

## Elementary exclusions

Starting from `0fdca3478`, which already includes the four implications
above, we tested twenty more implications. For each one the original SAT
theory admitted a profile satisfying the hypotheses and denying the
conclusion. Eighteen still pass this test when the other nineteen are
added. The two overlaps have short explanations.

* In a T₀ space a focal point is closed, and the space is ultraconnected.
  Thus the [fixed-point result for closed points](../../content/theorems/ultraconnected-closed-point-implies-homeomorphism-fixed-point.md)
  also covers focal points.
* In the [countable $\pi$-weight result](../../content/theorems/locally-countable-baire-td-ccc-implies-countable-pi-weight.md),
  the countable chain condition gives weak Lindelöfness. Local countability
  then gives [separability](../../content/theorems/weakly-lindelof-locally-countable-implies-separable.md).
  Together with [countable $\pi$-character](../../content/theorems/locally-countable-baire-td-implies-countable-pi-character.md)
  this suffices. Take the union of local $\pi$-bases at a countable dense set.

The first nine concern the two local injective path implications, a
generic point in a $T_D$ space, a one-element $\pi$-base, four fixed-point
criteria and the [$d$-space criterion](../../content/theorems/t0-torsion-finitely-many-orbits-implies-d-space.md).
The other eleven use the same arguments for closed points, isolated
points in Baire spaces, separable neighbourhoods and countable networks.
The table counts all ZFC profiles before operator reductions.

| Theory | Clauses | Profiles | Removed from baseline |
| --- | ---: | ---: | ---: |
| Baseline | 18,868 | 37,757,624,989,422,883,037 | — |
| First nine | 18,877 | 36,932,724,067,973,671,357 | 2.18% |
| All twenty | 18,888 | 35,559,684,155,558,156,614 | 5.82% |

Only the $d$-space criterion cuts any of the 1,920 maximum cubes.
All fix T₀ true. In 960 cubes the torsion, finitely many orbits and
$d$-space properties are free. The combination of the first two with
the negation of the third is impossible, removing one eighth of each
cube. The other 960 fix finitely many orbits false and survive intact,
so the maximum dimension remains 44.

Counting overlaps once, the union drops from 2,504,824,927,027,200 to
2,296,089,516,441,600 profiles, a loss of exactly one twelfth.
The eleven follow-up implications leave that union unchanged but exclude
another 1,373,039,912,415,514,743 profiles elsewhere.

## Shattering the remaining 44-dimensional cubes

On `26f2d88f3`, after eleven further implications, the 18,899 ZFC clauses
admit 960 maximum cubes. We chose [one with para-Lindelöfness free](cube-26f2d88f3.json).
Its 24 positive and 237 negative literals already satisfy every clause.
The space is connected, T₀ and submetacompact. It is neither Lindelöf
nor locally relatively compact.

Ten implications reduce to just four constraints on this cube.

* [Connected core-compact para-Lindelöf spaces are Lindelöf](../../content/theorems/connected-core-compact-para-lindelof-implies-lindelof.md).
  Take a locally countable refinement by nonempty open sets way below
  members of the original cover. Each meets only countably many others.
  Since the intersection graph is connected, the refinement is countable.
  Thus core-compactness rules out para-Lindelöfness here.
* [Pseudonormality and core-compactness give local relative compactness](../../content/theorems/core-compact-pseudonormal-t0-submetacompact-implies-locally-relatively-compact.md)
  under the fixed hypotheses. Each point specialises to a closed point,
  where one can shrink an open neighbourhood to one with compact closure.
  Thus core-compactness also rules out pseudonormality.
* [Pseudonormality makes local injective path connectedness imply its global form](../../content/theorems/pseudonormal-t0-submetacompact-connected-locally-injectively-path-connected-implies-injectively-path-connected.md)
  here. The key to splicing paths is that the pairs of points with
  intersecting closures form a closed subset of the square. To see this,
  separate a closed specialisation of the first point from the closure
  of the second, then a closed specialisation of the second from the
  closure of the first neighbourhood.
* [Semiregularity and density at most the continuum force cardinality below every measurable cardinal](../../content/theorems/t0-semiregular-density-at-most-c-implies-below-measurable.md).
  The regular opens distinguish points and are determined by their traces
  on a dense set. The bound follows by taking power sets twice.

On the first five coordinates, core-compactness leaves four choices
for the two path properties and forces both other properties false.
Without core-compactness there are eight choices when pseudonormality
fails and six when it holds. The last constraint independently allows
seven of eight triples. Thus the surviving fraction is
$(4+8+6)/32\cdot 7/8=63/128$. This excludes **8,933,531,975,680**
of $2^{44}$ assignments, or **50.78125%**.

The first, third and fourth constraints use disjoint coordinates, so a
surviving subcube must fix at least three more properties. Fixing
core-compactness, pseudonormality and semiregularity false suffices.
The fixed assignment therefore still has SAT extensions. Whether any
of them is realised by a space remains open in this experiment.

The other implications use the same arguments with alternative sources
of closed points or regular open sets. All ten are individually necessary
in the full theory, as witnessed by SAT assignments violating each one
while satisfying the other nine and all the old clauses.

| Former maxima | Fraction left in each | Largest subcube left |
| ---: | ---: | ---: |
| 240 | $63/128$ | 41 |
| 480 | $77/128$ | 42 |
| 240 | $637/1024$ | 42 |

The maximum dimension is now **43**, so no current maximum is contained
in any of the old maxima. Counting overlaps once, their union falls from
1,669,883,284,684,800 to 945,180,031,057,920 profiles, a loss of **43.40%**.
Across all 305 properties the full ZFC count before operator reductions
falls from 35,381,245,975,625,434,334 to 34,751,598,602,649,724,520,
a loss of **629,647,372,975,709,814** profiles (**1.78%**).

## Scott topology and finite orbits

Starting from `b3c84db49`, [nineteen implications](scott-and-orbits.txt)
reduce the maximum dimension from **43 to 42**. Every one of the 14,400
former maxima is cut. In 8,640 of them, including the
[saved cube](cube-b3c84db49.json), the Scott topology is free. The other
5,760 fix it false.

Each of the 14,400 cubes describes a connected submetacompact space which
is neither compact nor sequential. It is not ultraconnected and its
topology is neither Alexandrov nor a partition topology. Of the 26
properties free in all these cubes, only seven are needed, together
with the Scott coordinate, to account for the entire effect of the batch.

* [An abelian homeomorphism group, finitely many orbits and limit point compactness would imply compactness](../../content/theorems/abelian-finite-orbits-submetacompact-limit-point-compact-implies-compact.md).
  Swapping two indistinguishable points commutes with every homeomorphism,
  so such a pair is an entire orbit. This leaves only finitely many
  points with an indistinguishable partner. Submetacompactness makes
  singleton closures compact, so every point specialises to one of these
  exceptions or to a closed point. A countable cover with no finite
  subcover would then give an infinite set of closed points without a
  limit point.
* With the Scott topology, [$R_0$ would give a partition topology](../../content/theorems/r0-scott-implies-partition-topology.md),
  [countable tightness would give sequentiality](../../content/theorems/countable-tightness-scott-implies-sequential.md)
  and [subparacompactness would give ultraconnectedness](../../content/theorems/scott-connected-subparacompact-implies-ultraconnected.md).
  Also, [torsion of the homeomorphism group together with finitely many orbits would give an Alexandrov topology](../../content/theorems/scott-torsion-finitely-many-orbits-implies-alexandrov.md).

With Scott false, the first restriction leaves 112 of 128 choices.
With Scott true, $R_0$, countable tightness and subparacompactness are
forced false. Infinitely many orbits then allow eight choices on the
other three coordinates. Finitely many orbits force torsion false and
allow three choices for the abelian and limit point compact properties.
Thus **123 of 256** choices survive when Scott is free. This rules out
4,569,845,202,944 of the $2^{43}$ assignments in each such cube.

| Former maxima | Fraction left in each | Largest subcube left |
| ---: | ---: | ---: |
| 8,640 | $123/256$ | 41 |
| 5,760 | $7/8$ | 42 |

Fixing Scott and finitely many orbits false suffices in both cases.
When Scott is free, losing two dimensions is unavoidable since the
first restriction and the one involving Scott and $R_0$ have disjoint
coordinates. No fixed background has been ruled out in its entirety.

Counting overlaps once, the union falls from 9,935,805,543,874,560
to 6,453,837,976,043,520 assignments (**35.04%** removed). Across
all 305 properties the ZFC count before operator reductions falls from
34,288,459,336,299,655,162 to 31,932,806,390,334,081,940 (**6.87%**
removed). Each implication excludes a profile admitted by the baseline.
Fifteen still do so in the presence of the other eighteen.

## Coherence, cut points and local compactness

At `8f80bafb4` there are 371,096 maximum cubes of dimension 42.
[Five implications](coherence-and-cuts.txt) exclude at least half the
assignments in **129,984** of them. A further 87,432 lose some assignments.
The other **153,680** survive intact, hence these are precisely the
maximum cubes of the enlarged theory. The dimension remains 42.

On [one of the 4,800 hardest-hit cubes](cube-8f80bafb4.json), three
restrictions involve disjoint coordinates.

* The space is $T_1$ and well-filtered but fails to be $k_2$-Hausdorff,
  so [coherence is impossible](../../content/theorems/t1-coherent-well-filtered-implies-k2-hausdorff.md).
  Given two maps from a compact Hausdorff space and a point in the
  closure of their coincidence set, intersect the images of each closed
  neighbourhood under the maps. Coherence gives compactness of these
  intersections, and well-filteredness gives a common point. By $T_1$
  it is the value of both maps. This leaves **one half**.
* [In a cut-point space with torsion homeomorphism group there must be infinitely many orbits](../../content/theorems/cut-point-space-torsion-implies-not-finitely-many-orbits.md).
  Any finite colouring has a point separating two others of its colour.
  If every homeomorphism has finite order, no point separates two others
  in its own orbit. All three properties are free, leaving **seven eighths**.
* The space is paracompact, σ-relatively compact and of second category.
  [If it is locally Hausdorff then some point has a compact neighbourhood](../../content/theorems/locally-hausdorff-paracompact-sigma-relatively-compact-second-category-implies-not-nowhere-locally-compact.md).
  Local Hausdorffness and nowhere local compactness are both free,
  leaving **three quarters**.

Thus $21/64$ survive, leaving **1,443,109,011,456** of the $2^{42}$
assignments. The largest surviving subcube has dimension 39. Each
restriction costs at least one coordinate, and fixing coherence,
the cut-point space property and local Hausdorffness false suffices.

The [σ-compact variant](../../content/theorems/locally-hausdorff-sigma-compact-second-category-implies-not-nowhere-locally-compact.md)
dispenses with paracompactness. The [compactly generated variant of the coherence argument](../../content/theorems/t1-coherent-well-filtered-k2-space-implies-kc.md)
shows directly that compact sets are closed. This last implication also
follows by combining the first one with the existing implications
[to CGWH](../../content/theorems/k2-space-k2-hausdorff-implies-cgwh.md)
and [from CGWH to KC](../../content/theorems/cgwh-implies-kc-space.md).
Each of the five implications separately excludes a profile permitted
by the original theory.

| ZFC count over all 305 properties | Before | After | Removed |
| --- | ---: | ---: | ---: |
| Union of the original maxima | 66,801,245,557,358,592 | 50,734,359,166,058,496 | 24.05% |
| Full profiles before operator reductions | 31,932,806,390,334,081,940 | 26,357,376,833,463,445,696 | 17.46% |

## Relative compactness, strategies and paths

At `0bd37990c`, [the saved cube](cube-0bd37990c.json) has **no realisable
completion**. Its fixed properties include paracompactness, hereditary
Lindelöfness and a winning strategy for the second player in the Menger
game. Together these [imply σ-compactness](../../content/theorems/strategically-menger-paracompact-hereditarily-lindelof-implies-sigma-compact.md),
which the cube fixes false. This happens on 540 of the 153,680 maxima.

After a finite history, intersect the closures of the unions of the
strategy's possible next responses. This intersection is compact.
Given an open cover of it, add its complement and take a locally finite
open refinement. Present the strategy with all open sets meeting only
finitely many members of the refinement. Every refinement member
meeting the intersection meets the response, so only finitely many
do. Hereditary Lindelöfness lets us keep countably many moves at
each history without changing the intersection. The resulting countable
tree gives a compact cover, since a point missed by all these compact
sets could be avoided throughout a play.

The [30 implications](relative-compactness.txt) also use locally finite
refinements to obtain compact closures, distinguish closed points
using collectionwise Hausdorffness, and give sufficient conditions for
regularity, quasi-sobriety and H-space structures. For injective paths
it suffices to have a symmetric relation with closed sections that is
closed along pairs of paths, relates comparable points and supplies a
common specialisation. The two applications use the
[closure of the diagonal](../../content/theorems/t0-submetacompact-collectionwise-hausdorff-connected-locally-injectively-path-connected-implies-injectively-path-connected.md)
and [topological indistinguishability](../../content/theorems/r0-coherent-well-filtered-connected-locally-injectively-path-connected-implies-injectively-path-connected.md).

Every old maximum loses assignments, and **64,520** lose at least half.
The new maximum dimension is **41**, with **378,972** distinct cubes.
The table below groups the old cubes by the largest subcube they retain.

| Largest surviving dimension | None | 38 | 39 | 40 | 41 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Old cubes | 540 | 640 | 44,240 | 70,880 | 37,380 |

Each implication excludes a profile of the old theory. Of the 30,
28 are still needed in the presence of all the others. The two
overlaps are the paracompact weakly locally compact case of the
compact closure argument and the $G_\delta$ variant of the strategy
argument.

| ZFC count over all 305 properties | Before | After | Removed |
| --- | ---: | ---: | ---: |
| Union of the original maxima | 29,951,096,172,576,768 | 16,020,549,666,865,152 | 46.51% |
| Full profiles before operator reductions | 26,357,376,833,463,445,696 | 19,556,704,724,427,527,952 | 25.80% |

## Retractions onto the closed points and countable dispersion sets

At `a258a6c85` the maximum dimension is 41. The [19 implications](closed-points.txt)
shatter **10,752** of the 378,972 maxima and remove some assignments from
another 73,104. All fixed backgrounds survive. Exactly **295,116** cubes
remain intact, so this is the full list of maxima after adding the
implications. Each implication still excludes a profile if the other
18 are assumed.

The [saved cube](cube-a258a6c85.json) is one of 1,560 that retain just
**25/64** of their assignments. Its fixed properties include connectedness,
pseudonormality, $T_0$, local relative compactness and the meta-Lindelöf
property. The space fails to be Lindelöf, compact or countably compact.
Every point specialises to a closed point. Pseudonormality lets us
shrink neighbourhoods of closed points, so choosing such a specialisation
defines a continuous retraction onto a locally compact Hausdorff space.

* If the space is pseudocompact it can be neither
  [metacompact](../../content/theorems/t0-pseudonormal-locally-relatively-compact-pseudocompact-metacompact-implies-compact.md)
  nor [countably paracompact](../../content/theorems/t0-pseudonormal-locally-relatively-compact-pseudocompact-countably-paracompact-implies-countably-compact.md).
  The first would give compactness and the second countable compactness,
  by testing covers on the closed points. Thus five of eight triples
  remain.
* If the space is locally connected, the retraction gives
  [σ-connectedness](../../content/theorems/t0-pseudonormal-locally-relatively-compact-connected-locally-connected-implies-sigma-connected.md).
  Moreover a countable dispersion set would
  [give Lindelöfness](../../content/theorems/locally-connected-has-countable-dispersion-set-connected-meta-lindelof-implies-lindelof.md).
  Again five of eight triples remain.

These restrictions exhaust the additional clauses on this cube and
involve disjoint triples. They leave **858,993,459,200** assignments.
Fixing pseudocompactness and local connectedness false leaves a
39-dimensional subcube, the largest possible here.

| ZFC count over all 305 properties | Before | After | Removed |
| --- | ---: | ---: | ---: |
| Union of the original maxima | 25,721,691,552,350,208 | 23,795,917,136,068,608 | 7.49% |
| Full profiles before operator reductions | 19,556,704,724,427,527,952 | 18,173,060,635,509,546,824 | 7.08% |

## Path components and countable dispersion sets

At `c0d24a887` the theory also incorporates 60 intervening ZFC clauses
from main. These cut 14,816 of the preceding 295,116 maxima. The
remaining **280,300** are the starting point for this comparison.

In the [saved cube](cube-c0d24a887.json) the space is path-connected
and meta-Lindelöf but fails to be Lindelöf. A countable dispersion set
[would force Lindelöfness](../../content/theorems/path-connected-has-countable-dispersion-set-meta-lindelof-implies-lindelof.md).
Indeed, add a representative of each path component to the dispersion
set. Every point outside the closure of the enlarged set specialises
to one of its members. Otherwise the point would be closed and every
path starting there would be constant. Taking the stars of the enlarged
set in a point-countable open refinement now yields a countable cover.

The same proof works for countably many path components. Either finite
generation of integral homology or vanishing Euler characteristic as
defined here gives finitely many, by looking at degree zero. The
[twelve implications](path-dispersion.txt) also bound the extent in
collectionwise Hausdorff spaces, give separability under $R_0$, and
give weak Lindelöfness without extra hypotheses.

On the saved cube the only change is to force the absence of a
countable dispersion set. Exactly **1,099,511,627,776** assignments
remain. In all, **9,840** maxima lose half their assignments and
59,040 more lose a smaller fraction. None loses its entire background.
Each affected cube retains a 40-dimensional face. The **211,420**
untouched cubes are exactly the new maxima.

| ZFC count over all 305 properties | Before | After | Removed |
| --- | ---: | ---: | ---: |
| Union of the original maxima | 20,455,635,371,950,080 | 18,132,945,680,203,776 | 11.35% |
| Full profiles before operator reductions | 15,610,909,048,862,943,232 | 15,176,397,443,344,811,418 | 2.78% |

## Quasi-sobriety and dimension one

At `db944c480`, the [saved maximum cube](cube-db944c480.json) fixes
finite covering dimension and failure of quasi-sobriety. The $R_0$
coordinate appears free. But if it held, the Kolmogorov quotient would
be a finite-dimensional $T_1$ space, hence sober. Generic points lift
back to the original space, giving
[quasi-sobriety](../../content/theorems/r0-finite-dimensional-implies-quasi-sober.md).
This forces $R_0$ false and halves the cube.

Two different homotopy equivalences give further restrictions in
[the same batch](quotient-curves.txt).

* For an $R_0$ space of dimension at most one that is coherent and
  compactly generated, the [Kolmogorov quotient](../../content/theorems/r0-coherent-k2-dimension-one-aspherical.md)
  is weak Hausdorff. Sobriety supplies well-filteredness, so coherence
  and compact generation force compact sets to be closed.
* In a pseudonormal space where every point specialises to a closed point,
  the [closed-point retraction](../../content/theorems/t0-submetacompact-pseudonormal-dimension-one-aspherical.md)
  is a homotopy equivalence. Keep each point fixed until the last instant,
  then move it to its closed specialisation. The closed points are Hausdorff
  and inherit the dimension bound.

In both cases the dimension-one theorems force asphericity and
torsion-free homology and fundamental groups. They also give tests for
finiteness of fundamental groups and semilocal simple connectivity.

Of the **211,420** maxima, **780** lose half their assignments, leaving
1,099,511,627,776 each, and **90,100** lose a smaller fraction. Every
affected cube retains a 40-dimensional face. No background is ruled out.
The maximum dimension stays at 41 with **120,540** cubes. Each of the
30 new clauses excludes some profiles even in the presence of the other 29.

| ZFC count over all 305 properties | Before | After | Removed |
| --- | ---: | ---: | ---: |
| Union of the original maxima | 16,938,704,622,845,952 | 15,020,454,001,508,352 | 11.32% |
| Full profiles before operator reductions | 15,176,397,443,344,811,418 | 14,315,074,325,471,658,682 | 5.68% |

## The Menger game, local Hausdorffness and open refinements

The [saved cube](cube-7f05ba90d.json) at `7f05ba90d` fixes paracompactness,
second category and a winning Menger strategy. After each finite history
the intersection of all possible next response closures is compact.
If all these sets had empty interior, one could build successive dense
unions of disjoint open sets, each missed by a response extending the
previous history. A point in all levels would trace a losing play. Thus
[some compact set has interior](../../content/theorems/paracompact-strategically-menger-second-category-implies-not-nowhere-locally-compact.md).

This halves the cube. It also satisfies the countable chain condition
and fails compactness. In the locally Hausdorff half, continuous bump
functions force [cozero complementation](../../content/theorems/paracompact-locally-hausdorff-ccc-implies-cozero-complemented.md)
and [rule out pseudocompactness](../../content/theorems/paracompact-locally-hausdorff-pseudocompact-implies-compact.md).
Hence the surviving fraction is $(1/2)(1/2+1/8)=5/16$, or
**687,194,767,360** assignments. The largest remaining face has dimension 39.

The [six implications](perfect-covers.txt) also include two consequences
of a $G_\delta$ diagonal for networks and tightness and a refinement
argument giving subparacompactness. Each clause excludes profiles allowed
by the other five. Of **120,540** maximum cubes, **1,890** lose at least
half their assignments and **5,050** lose a smaller fraction. No fixed
background is excluded. The largest surviving faces have dimension 39
in 540 cubes and 40 in 6,400. The other **113,600** remain 41-dimensional.

| ZFC count over all 305 properties | Before | After | Removed |
| --- | ---: | ---: | ---: |
| Union of the original maxima | 12,464,635,043,119,104 | 12,063,708,435,972,096 | 3.22% |
| Full profiles before operator reductions | 14,315,074,325,471,658,682 | 13,387,211,057,995,159,917 | 6.48% |

## Finite path images and closed specialisations

In the [saved cube](cube-2e4a95a57.json) at `2e4a95a57` the existence of
an injective convergent sequence is free. In its absence every path
has finite image. Countable metacompactness makes point closures
countably compact, so a strictly descending sequence of specialisations
would converge to a common specialisation. Thus each point has
[a closed specialisation](../../content/theorems/t0-countably-metacompact-no-converging-injection-closed-point.md).

Either pseudonormality or collectionwise Hausdorffness makes that
specialisation unique. It is constant on every finite path image and
hence on every path component. Jumping to it at the final instant
[contracts each path component](../../content/theorems/t0-countably-metacompact-pseudonormal-no-converging-injection-finite-pi.md).
This contradicts the prescribed failure of finiteness of fundamental
groups. Independently, [pseudoradiality](../../content/theorems/pseudoradial-no-converging-injection-implies-p-space.md)
would make the space a P-space, also forbidden.

Thus the half with an injective convergent sequence survives intact,
while the other half requires all three properties to be false. The
surviving fraction is $1/2+1/16=9/16$, or **1,236,950,581,248** assignments.
This falls short of a shattering. The [19 implications](finite-paths.txt)
also cover D-spaces, a countable-dimensional criterion for closed
specialisations, and a common fixed point for homeomorphisms.

Of **113,600** maxima, **2,080** retain $9/16$, **160** retain $39/64$
and **4,640** retain $29/32$. Every fixed background survives. In 160
cubes the largest remaining face has dimension 39 and in 6,720 it has
dimension 40. The remaining **106,720** cubes still have dimension 41.

| ZFC count over all 305 properties | Before | After | Removed |
| --- | ---: | ---: | ---: |
| Union of the original maxima | 11,178,824,913,911,808 | 10,914,571,682,316,288 | 2.36% |
| Full profiles before operator reductions | 13,387,211,057,995,159,917 | 13,099,481,522,187,679,036 | 2.15% |

## Compact closures and collectionwise Hausdorffness

The [saved cube](cube-efd557876.json) at `efd557876` fixes $T_0$,
submetacompactness and compact coherence. Suppose it also satisfies
collectionwise Hausdorffness. Given a closed discrete set $D$, add
a closed specialisation of $x$ to $D$ and expand the resulting set
by disjoint open neighbourhoods. The neighbourhood at the added point
contains $x$ and its closure meets $D$ at most once. Thus every
relatively compact set has [compact closure](../../content/theorems/t0-submetacompact-cwh-weak-implies-locally-relatively-compact.md).

This rules out weak local compactness and core-compactness in that
half of the cube. The [retraction onto the closed points](../../content/theorems/t0-submetacompact-cwh-k1-dimension-one-aspherical.md)
is continuous by testing on compact sets, so the dimension-one
restrictions on homotopy and homology apply. In particular, when
the dimension is at most one, the space is aspherical with torsion-free
fundamental groups and homology. Its first homology must be nontrivial
since finiteness of fundamental groups is fixed false. In this case
either finite generation of homology or vanishing Euler characteristic
forces semilocal simple connectivity.

Consequently the surviving fraction is
$1/2+(1/2)(1/4)(1/2+(1/2)(1/16)(5/8))=1157/2048$, or
**1,242,319,290,368** assignments. The [30 implications](compact-closures.txt)
include an [orbit bound](../../content/theorems/semiregular-abelian-finite-orbits-countable-pi-character-density-bound.md)
and a [pseudocompactness test](../../content/theorems/connected-limit-point-compact-countable-dispersion-implies-pseudocompact.md)
using a countable dispersion set.

Of **106,720** maxima, **26,240** lose some assignments and retain
a 40-dimensional face. None loses half or has an impossible background.
The other **80,480** are the full list of remaining 41-dimensional cubes.

| ZFC count over all 305 properties | Before | After | Removed |
| --- | ---: | ---: | ---: |
| Union of the original maxima | 10,325,908,833,435,648 | 9,952,376,408,506,368 | 3.62% |
| Full profiles before operator reductions | 13,099,481,522,187,679,036 | 12,426,981,623,326,740,267 | 5.13% |

## Fixed points and closed partitions

In the [saved cube](cube-0ff82a1dc.json) the space is Menger and fails
to be a D-space in the sense of van Douwen. The fixed-point property
would give [a closed specialisation of each point](../../content/theorems/fixed-point-property-closed-specialization.md).
An open family covering the closed points then covers the whole space.
The [Menger theorem on closed points](../../content/theorems/fixed-point-property-menger-implies-van-douwen-d-space.md)
would make this a D-space, ruling out **half** the assignments.

The cube also excludes weak local compactness. In the surviving half
we cannot have hereditary Lindelöfness, coherence, core-compactness and
the $d$-space property together, since
[they imply local compactness](../../content/theorems/hereditarily-lindelof-coherent-core-compact-d-space-implies-locally-compact.md).
These four free bits leave **15/32** of the original cube, or
**1,030,792,151,040** assignments. Its largest surviving face has
dimension 39.

The [13 implications](fixed-points-partitions.txt) also constrain
countable closed partitions in connected spaces. Finite generation of
homology and vanishing Euler characteristic each give finitely many
path components, so such a partition is finite and therefore trivial.
[Local connectedness and the strong Choquet game](../../content/theorems/connected-locally-connected-strongly-choquet-implies-sigma-connected.md)
give a separate proof of σ-connectedness without a bound on the number
of path components.

| Surviving fraction | Original 41-dimensional cubes | Largest surviving dimension |
| ---: | ---: | ---: |
| 15/32 | 1,800 | 39 |
| 1/2 | 4,680 | 40 |
| 19/32 | 5,120 | 40 |
| 5/8 | 7,680 | 40 |
| 15/16 | 1,800 | 40 |
| 1 | 59,400 | 41 |

Of 80,480 maximum cubes, **6,480** lose at least half their assignments.
None loses its entire fixed background. The **59,400** unchanged cubes
are exactly the remaining maxima. Realisability remains open.

| ZFC count over all 305 properties | Before | After | Removed |
| --- | ---: | ---: | ---: |
| Union of the original maxima | 7,890,198,520,135,680 | 6,916,969,668,280,320 | 12.33% |
| Full profiles before operator reductions | 12,426,981,623,326,740,267 | 11,461,930,201,107,493,465 | 7.77% |

## Countable spread and the Kolmogorov quotient

The [saved cube](cube-539142315.json) fixes connectedness,
submetacompactness, failure of $T_0$ and failure of finiteness of the
fundamental groups. Countability, commutativity or torsion of the
homeomorphism group would each force the classes of indistinguishable
points to be countable. Together with pseudonormality this gives
[a Hausdorff retract of the Kolmogorov quotient](../../content/theorems/pseudonormal-countable-classes-retraction.md)
homotopy equivalent to the space. There is also an
[injective path criterion](../../content/theorems/pseudonormal-countable-classes-injective-paths.md)
in the original space.

The probability of pseudonormality and at least one of the three group
conditions under a uniform assignment is $7/16$. In that case only three
out of four choices for local and global injective path connectedness
remain. In dimension at most one we must also have asphericity,
torsion-free fundamental groups, torsion-free homology and nontrivial
first homology. The fraction left is therefore
$9/16+(7/16)(3/4)(1/2+1/32)=1509/2048$, or **1,620,276,412,416**
assignments.

These restrictions affect all 960 non-$T_0$ maxima. The
[countable spread bounds](../../content/theorems/countable-dimensional-countable-spread-implies-density-at-most-c.md)
affect 720 other cubes. A countable-dimensional space of countable
spread has density at most $\mathfrak c$, and under $T_0$ its cardinality
is at most $2^{\mathfrak c}$. The [62 implications](spread-and-quotients.txt)
leave a 40-dimensional face in each of the 1,680 affected cubes. None loses
half its assignments. All **57,720** surviving 41-dimensional cubes
fix $T_0$ to true.

| ZFC count over all 305 properties | Before | After | Removed |
| --- | ---: | ---: | ---: |
| Union of the original maxima | 5,921,127,813,611,520 | 5,839,570,159,534,080 | 1.38% |
| Full profiles before operator reductions | 11,461,930,201,107,493,465 | 10,984,391,959,704,053,879 | 4.17% |

## Locally countable refinements

The [saved cube](cube-801254e91.json) fixes $T_0$ and
submetacompactness. Pseudonormality, the para-Lindelöf property and
subparacompactness are free. The
[covering theorem](../../content/theorems/pseudonormal-para-lindelof-submetacompact-t0-subparacompact.md)
forbids exactly one choice of these three bits. The first two cannot
both hold if the third fails. The same calculation applies to every
affected cube, leaving $7/8$ or **1,924,145,348,608** assignments.

The [nine implications](closed-refinements.txt) affect 13,440 of the
57,720 original maxima. Each affected cube retains a 40-dimensional
face and none loses half its assignments. Exactly **44,280** cubes
remain of dimension 41. All of them fix the para-Lindelöf property.

| ZFC count over all 305 properties | Before | After | Removed |
| --- | ---: | ---: | ---: |
| Union of the original maxima | 5,628,898,238,791,680 | 5,375,284,714,930,176 | 4.51% |
| Full profiles before operator reductions | 10,984,391,959,704,053,879 | 10,964,656,747,828,838,647 | 0.18% |

## Cut points and the size of closed discrete sets

The [saved cube](cube-8e14a5a37.json) fixes a closed discrete set
of size continuum. The
[countably paracompact version of the counting argument](../../content/theorems/weakly-lindelof-small-weight-countably-paracompact-extent.md)
rules out the conjunction of weak Lindelöfness, countable paracompactness
and weight at most $\mathfrak c$. This leaves $7/8$ of the assignments.

Independently, consider having a cut point, having finitely many
orbits, commutativity of the homeomorphism group and failure of the
homeomorphism fixed-point property. This event has probability $1/16$.
It excludes [torsion](../../content/theorems/abelian-torsion-finite-orbits-cut-point-fixed.md).
It also excludes nowhere local compactness in the presence of either
[pseudonormality](../../content/theorems/pseudonormal-finite-orbits-abelian-moving-cut.md)
or [collectionwise Hausdorffness](../../content/theorems/collectionwise-hausdorff-finite-orbits-abelian-moving-cut.md).
The fraction left by these three implications is therefore
$1-(1/16)(1/2+(1/2)(1/2)(3/4))=245/256$.

Together the [four implications](orbits-and-extent.txt) leave
$1715/2048$, or **1,841,467,228,160** assignments, in this cube.
Of the original 44,280 maxima, 1,080 drop to dimension 39 inside
the original cube and 16,200 to dimension 40. None loses half its
assignments. There are **27,000** remaining maxima of dimension 41.

| ZFC count over all 305 properties | Before | After | Removed |
| --- | ---: | ---: | ---: |
| Union of the original maxima | 4,614,444,143,345,664 | 4,446,186,249,388,032 | 3.65% |
| Full profiles before operator reductions | 10,964,656,747,828,838,647 | 10,864,985,237,907,423,839 | 0.91% |

## Finite dimension and torsion

Suppose a locally path connected, semilocally simply connected
aspherical space has finite covering dimension. If every singular
simplex has image with compact closure, the
[fundamental group is torsion-free](../../content/theorems/aspherical-compact-simplex-closures-torsion.md).
The [covering argument](../../content/theorems/acyclic-covering-dimension-torsion.md)
only needs an acyclic total space. A finite cyclic subgroup would
give chains in all degrees with alternating boundary equations.
After subdivision a cover of bounded multiplicity forces the images
of these chains in the periodic resolution to terminate, contradicting
the augmentation of the initial vertex.

The fifteen specialisations use three direct compactness criteria
and six sources of closed specialisations paired with two separation
properties. They affect 19,800 of the 27,000 maximum cubes. In the
remaining 7,200, local path connectedness is fixed false in 3,240
and the compactness criteria are unavailable in the other 3,960.

The [saved cube](cube-3c25c8c1e.json) is in this second group. It fixes
the Baire property and denies density at most the continuum. The
[density bound](../../content/theorems/baire-countable-dimension-pi-character-density.md)
therefore rules out the conjunction of countable dimension, countable
π-character and the countable chain condition. This leaves $7/8$, or
**1,924,145,348,608** assignments, the strongest cut in this batch.

Together the [sixteen implications](dimension-and-torsion.txt) lower the
dimension inside 20,760 of the original cubes from 41 to 40. They leave
**6,240** maximum cubes of dimension 41 intact. No fixed background is
eliminated and no individual cube loses half its assignments.

| ZFC count over all 305 properties | Before | After | Removed |
| --- | ---: | ---: | ---: |
| Union of the original maxima | 3,064,235,827,396,608 | 2,868,923,489,845,248 | 6.37% |
| Full profiles before operator reductions | 10,864,985,237,907,423,839 | 10,683,493,849,722,381,817 | 1.67% |

## Compact bounds from k-cover games

Take a strategically $k$-Menger, $k$-Rothberger space. For a sequence,
the sets of indices whose images lie in compact sets form an ideal.
The strategy covers this ideal by countably many hereditary families
of finite character. The selection principle lets us choose one index
from each of countably many positive sets with positive range. The
[ideal argument](../../content/theorems/tall-ideal-positive-selections.md)
then gives a [compact bound on the entire sequence](../../content/theorems/compact-bounds-sequences-k-games.md)
if every infinite subsequence has an infinite part with a compact bound.

In both [$k_1$-spaces](../../content/theorems/compact-bounds-k1.md) and
[pseudoradial spaces](../../content/theorems/compact-bounds-pseudoradial.md)
this puts each relatively compact set inside a compact set. The
[saved cube](cube-01f4fac51.json) fixes the two game properties,
compact coherence and σ-relative compactness. It denies weak local
compactness and hemicompactness. This forces three choices.

* A countable relatively compact cover gives a **σ-compact** space.
* Core compactness would give compact neighbourhoods, so it fails.
* A Markov strategy would give a countable family of relatively compact
  sets cofinal among compact sets, so no such strategy exists.

Exactly **274,877,906,944** assignments remain, one eighth of the
original cube. The [eight implications](compact-games.txt) also include
a weight bound for semiregular core compact spaces and sequential
compactness for countably compact pseudoradial spaces.

Of the 6,240 original maxima, **1,060** lose at least half their
assignments, including **500** that lose seven eighths. No fixed
background is ruled out. The largest surviving subcube has dimension
38 in 620 cases, 39 in 860 and 40 in 1,520. The other **3,240** remain
maximum cubes of dimension 41.

| ZFC count over all 305 properties | Before | After | Removed |
| --- | ---: | ---: | ---: |
| Union of the original maxima | 921,218,945,384,448 | 755,825,123,524,608 | 17.95% |
| Full profiles before operator reductions | 10,683,493,849,722,381,817 | 9,679,277,954,984,467,629 | 9.40% |

## Refined path components

All 3,240 surviving 41-dimensional cubes deny local path connectedness.
The [refined path argument](../../content/theorems/aspherical-refined-path-torsion.md)
extends the finite-dimensional torsion obstruction to this case. The
universal path cover is taken over a finer topology on a path component.
By choosing a return path for each local path component, we obtain labels
over opens of the original space. This lets us use the original covering
dimension and compactness hypotheses.

The [thirty implications](refined-paths.txt) pair the fifteen compactness
criteria with either semilocal contractibility or weak local simple
connectivity. They cut **every** maximum cube. Each now contains a
40-dimensional cube and no larger one. The new maximum dimension is
therefore **40**, with **148,810** maximum cubes.

In the [saved cube](cube-e0ab73627.json), $T_0$ and submetacompactness
are fixed. A forbidden assignment has finite dimension, asphericity and
torsion in the fundamental group, together with at least one of the
two neighbourhood hypotheses and at least one of pseudonormality and
collectionwise Hausdorffness. This removes
$(1/8)(3/4)(3/4)=9/128$ and leaves **2,044,404,432,896** assignments.
This is the strongest cut, attained in 2,160 cubes. No cube loses
half its assignments or has an impossible background from these rules.

| ZFC count over all 305 properties | Before | After | Removed |
| --- | ---: | ---: | ---: |
| Union of the original maxima | 489,832,430,174,208 | 456,067,846,766,592 | 6.89% |
| Full profiles before operator reductions | 9,679,277,954,984,467,629 | 9,649,821,010,678,109,725 | 0.30% |

## Compact closures and finite exceptions

The [forty implications](compact-closures-40.txt) include three ways
to extend the torsion obstruction. Countable paracompactness gives
[countably compact closures](../../content/theorems/countably-paracompact-compact-closure-countably-compact.md)
of compact sets, enough in the presence of any of three covering
conditions. A [retraction in the Kolmogorov quotient](../../content/theorems/pseudonormal-countable-classes-compact-closures.md)
gives compact closures in the pseudonormal case. Finally,
[finitely many exceptions](../../content/theorems/aspherical-torsion-finite-exceptions.md)
to the closed specialisation hypothesis cost only a fixed number of
extra neighbourhoods in the chain comparison.

Three independent groups of restrictions apply in the
[saved 40-dimensional cube](cube-b643b7654.json).

* Asphericity forces a torsion-free fundamental group, leaving $3/4$.
* Hereditary paracompactness and well-filteredness would give
  [quasi-sobriety](../../content/theorems/hereditarily-paracompact-well-filtered-quasi-sober.md),
  fixed false. This leaves $3/4$.
* Collectionwise Hausdorffness together with a countable homeomorphism
  group would force strong paracompactness and rule out pseudocompactness.
  On the quarter where both hypotheses hold, only one of four choices
  remains. This leaves $13/16$ overall on these four coordinates.

Thus **502,511,173,632** assignments survive, a fraction $117/256$.
This happens in **520** cubes, exactly those losing at least half.
The largest surviving dimension is 37 in 1,040 cubes, 38 in 5,400,
39 in 27,200 and 40 in **115,170**. No fixed background is eliminated.

| ZFC count over all 305 properties | Before | After | Removed |
| --- | ---: | ---: | ---: |
| Union of the original maxima | 6,704,861,634,625,536 | 6,370,087,724,384,256 | 4.99% |
| Full profiles before operator reductions | 9,649,821,010,678,109,725 | 9,253,318,243,978,400,121 | 4.11% |

## Compact Hausdorff tests and isolated points

Four of the [nine implications](compact-tests.txt) apply to the
[saved 40-dimensional cube](cube-5d75a8a24.json). In a compactly
generated space, either countable dimension or the conjunction of
well-filteredness and locally closed singletons gives a closedness
criterion. Under these hypotheses countable spread forces countable
tightness, and hereditary Lindelöfness forces sequentiality.
The two arguments use [compact intersections](../../content/theorems/countable-closures-compact-intersections.md)
and [subsequences](../../content/theorems/sequentially-closed-compact-intersections.md).

Compact generation is free, and the further hypotheses hold on $5/8$
of the choices of their three coordinates. Since sequentiality is
fixed false, these cases force countable tightness and exclude
hereditary Lindelöfness. Thus $1-(1/2)(5/8)(3/4)=49/64$ survive,
or **841,813,590,016** assignments. This is the greatest proportional
loss in the batch, attained by **840** cubes.

The other implications concern [cozero sets missing an isolated point](../../content/theorems/cozero-closure-isolated-point.md),
[periodic homeomorphisms](../../content/theorems/periodic-homeomorphisms-compact-open-basis.md)
and [pseudocompact submetacompact spaces](../../content/theorems/pseudocompact-submetacompact-weakly-lindelof.md).
All 115,170 fixed backgrounds survive. The largest remaining subcube
has dimension 38 in 480 cases, 39 in 4,770 and 40 in **109,920**.
The union of the old maxima falls from 5,106,615,183,212,544 to
5,024,572,986,359,808 assignments. The full ZFC count falls from
9,253,318,243,978,400,121 to **8,707,657,430,125,556,783**.

## Frequent itemsets and compact neighbourhoods

Treat each maximum cube as a transaction listing its free coordinates.
The **support** of a set of coordinates is the family of cubes in
which they are all free. Two sets with identical support retain
identical support when extended by the same coordinate. This lets
[the search](itemsets.py) keep only one shortest representative for
each support. It reports the full intersection of the free sets
in that family, together with all shared positive and negative literals.
The intersection is a closed frequent itemset, even when the size
limit on the generating set is small.

On the **109,920** maximum cubes at `d59f08f0c`, 14 properties are
always free. The 20 most frequently free properties are jointly free
in 79,200 cubes. Starting with up to three properties and requiring
support of at least 30,000 gives 1,854 distinct families including
the whole census.

At lower support one useful pair is core-compactness and nowhere
local compactness. Both are free in 17,080 cubes. Among these, 4,160
already require both submetacompactness and second category.
In fact [every nonmeagre open set has a nonempty open subset with compact closure](../../content/theorems/submetacompact-core-compact-nonmeagre-open.md)
in a core-compact submetacompact space. In the [saved cube](cube-d59f08f0c.json)
this leaves three choices for the two free coordinates, hence
**824,633,720,832** assignments.

Score a proposed implication by summing $2^{-k}$ over all cubes
admitting a violation, where $k$ counts distinct free properties
in the implication on that cube. An impossible fixed background
therefore contributes one. The compact neighbourhood implication
scores $4160/4+4800/8+1360/16=1725$. The other
[implication](compact-regions.txt), about splicing injective paths,
scores zero on the maxima but excludes further profiles globally.
These scores count overlapping cubes separately and measure no
joint effect of distinct implications.

Counting the union exactly, the two proofs reduce it from
4,812,800,765,460,480 to **4,717,402,159,841,280**. No cube loses half.
The largest remaining subcube has dimension 39 in 10,320 cases
and 40 in **99,600**. The full ZFC count falls from
8,707,657,430,125,556,783 to **8,630,806,282,177,740,635**.

Run the following with a census and property list from the same
revision. The default search uses the support and size limits above.
Use `--min-support` and `--max-seed` to change them. Repeat `--score`
to rank several proposals. A tilde negates a property.

```sh
uv run python notes/cube-shattering/itemsets.py work/maxima.jsonl > work/families.jsonl
uv run python notes/cube-shattering/itemsets.py work/maxima.jsonl --family core-compact nowhere-locally-compact
uv run python notes/cube-shattering/itemsets.py work/maxima.jsonl \
  --score 'core-compact second-category submetacompact => ~nowhere-locally-compact'
```

## Closed discrete kernels

At `9899fa165`, **9,290** of the **99,600** maximum cubes leave
meta-Lindelöfness, core-compactness and the D-space property of
van Douwen jointly free. Under $T_0$ and countable metacompactness,
the first two imply the third. Refine the cover by opens way below
the whole space to a point-countable one and build a
[sticky kernel](../../content/theorems/point-countable-way-below-kernel.md).
Including cubes where some of these properties are fixed, this
implication scores $2180/4+4130/8+5390/16=1398.125$.

A different [refinement argument](../../content/theorems/submetacompact-closed-subspaces-kernel.md)
applies to submetacompact $T_0$ spaces with compact neighbourhoods.
It scores $460/2+3900/4+1720/8=1420$. In the
[saved cube](cube-9899fa165.json) all three hypotheses already hold,
so the D-space property is forced.

Together the [nine implications](discrete-kernels.txt) halve **460**
cubes, leaving **549,755,813,888** assignments in each. No fixed
background is ruled out. The other affected cubes retain $5/8$,
$23/32$, $3/4$, $55/64$, $29/32$ or $15/16$ of their assignments.
In all **11,700** affected cubes the largest surviving subcube has
dimension 39. The remaining **87,900** are still strong in dimension
40. The union of the original 99,600 cubes shrinks from
4,511,439,016,427,520 to **4,262,833,692,868,608** assignments,
counting overlaps once. The full ZFC count falls from
8,630,806,282,177,740,635 to **8,431,439,545,730,613,118**.

## Countable local π-bases and covering games

At `d74915338` there are **87,900** maximum cubes. In **3,040** of
them countable π-character, strategic $k$-Mengerness, $k$-Rothberger
and nowhere local compactness are jointly free, as is pseudoradiality.
Under the first three hypotheses a nonempty pseudoradial or
compactly coherent space has a compact neighbourhood somewhere.
The key [selection lemma](../../content/theorems/strategic-k-menger-escaping-selection.md)
uses a winning strategy on every subsequence of a sequence of covers.

The two implications score $3040/32=95$ and
$1040/16+2000/32=127.5$. On the [saved cube](cube-d74915338.json)
compact coherence is fixed true. Both implications together leave
$15/16$ of this cube, or **1,030,792,151,040** assignments. This
happens in 1,040 cases. Where both compact coherence and pseudoradiality
are free, three of their four settings exclude the same choice of the
other four properties, leaving $61/64$ in each of 2,000 cubes.

The other two [implications](choquet-games.txt) use a least point
in each irreducible closed subset of a strongly Choquet subparacompact
space. Neither affects the maximum cubes. Among the 87,900 cubes
no background is excluded and no cube is halved. In all 3,040
affected cubes the largest surviving subcube has dimension 39,
leaving **84,860** intact cubes of dimension 40.
The union of the original cubes falls from 3,595,931,303,804,928 to
**3,583,619,176,071,168** assignments. The full ZFC count falls from
8,431,439,545,730,613,118 to **8,097,958,556,166,533,990**.

### Following the original 40-dimensional cubes

A cube drops out of the maximum census as soon as it loses even
one assignment. To track the halfway threshold separately, take the
**148,810** cubes at `b643b7654`. Restrict each successive batch of
clauses to each original cube and count the assignments satisfying
all the restrictions so far. Here “halved” includes any larger loss.

| Last batch included | Intact | Halved so far | Newly halved |
| --- | ---: | ---: | ---: |
| [Compact closures](compact-closures-40.txt) | 115,170 | 520 | 520 |
| [Compact tests](compact-tests.txt) | 109,920 | 520 | 0 |
| [Compact regions](compact-regions.txt) | 99,600 | 520 | 0 |
| [Discrete kernels](discrete-kernels.txt) | 87,900 | 1,850 | 1,330 |
| [Choquet and covering games](choquet-games.txt) | 84,860 | 1,870 | 20 |

Of the 1,330 cubes newly halved by discrete kernels, 870 had already
left the maximum census. The final 20 had also left it. Ten retained
$8463/16384$ and ten retained $8645/16384$ before the games batch.
Multiplication by $15/16$ takes both fractions below half.

Across the five batches, 64 clauses reduce the union of the original
cubes from **6,704,861,634,625,536** to **5,814,810,905,149,440**
assignments, counting overlaps once. No fixed background of an
original cube becomes inconsistent.

## Small based loops

At `f2d3c5232` the **84,860** maximum cubes still have dimension 40.
In **10,560**, semilocal simple connectivity, finite dimension,
asphericity and torsion-freeness of the fundamental group are jointly
free while local path connectedness is fixed false. This suggests
revisiting the use of local path connectedness in the torsion proof.

The [based loop argument](../../content/theorems/aspherical-based-loops-closed-specialisations.md)
uses the path component with the topology generated by path components
of open sets. The dimension bound need only control refinements over
finitely many simplex images. Closed specialisations let us transfer
covering charts on these compact supports back to the original space.

In the [saved cube](cube-f2d3c5232.json), $T_0$ and submetacompactness
give closed specialisations. The forbidden combination has semilocal
simple connectivity, finite dimension, asphericity and nontrivial
torsion, together with either pseudonormality or collectionwise
Hausdorffness. This removes $(1/16)(3/4)=3/64$, leaving
**1,047,972,020,224** assignments.

Together the [twelve implications](based-loops.txt) cut all 10,560 of
these cubes, with the maximum loss of $3/64$ attained in 7,040.
Each affected cube retains a 39-dimensional face. No fixed background
is excluded. **74,300** maximum cubes remain intact in dimension 40.
The union of the original cubes falls from 3,439,379,745,865,728 to
**3,403,822,701,477,888** assignments. The full ZFC count falls from
8,097,958,556,166,533,990 to **8,088,562,874,167,297,928**.

## Closed points, compact neighbourhoods and paths

At `bd1b86ca5`, **74,300** maximum cubes have dimension 40.
The [eight implications](closed-point-bumps.txt) affect two disjoint
families.

* In the [saved cube](cube-bd1b86ca5.json), $T_0$ holds and limit point
  compactness fails. [Bump functions at closed points](../../content/theorems/pseudocompact-bumps-limit-point.md)
  exclude pseudonormality and pseudocompactness together with either
  core compactness or weak local compactness. The four properties are
  free, so the loss is $(1/4)(3/4)=3/16$, leaving **893,353,197,568**
  assignments. This happens in 780 cubes. In another 60 the loss is
  $3/32$.
* A [Menger strategy in a space of second category](../../content/theorems/second-category-strategic-menger-region.md)
  yields a nonempty open region on which each cover admits a finite
  selection with dense union. In a semiregular space, hereditary
  Lindelöfness or cardinality $\aleph_1$ then gives a countable local
  $\pi$-base somewhere. Applying the compact neighbourhood arguments
  for $k$-covers cuts 960 cubes, with losses from $3/256$ to $9/256$.

Two further implications in this batch give injective paths in
pseudoradial spaces and affect only assignments outside these maximum
cubes. All 1,800 affected cubes retain a 39-dimensional face. No fixed
background is excluded. **72,500** maximum cubes remain intact.
The union of the original cubes falls from 2,770,498,719,055,872 to
**2,739,473,787,912,192** assignments. The full ZFC count falls from
8,088,562,874,167,297,928 to **8,028,957,634,554,967,864**.

## Compact injections and finite orbits

At `9a77e8b92` the maximum dimension is 40 with **72,500** cubes.
In 2,160 of them all eight properties in the
[exclusion](radial-orbits.txt) are free. The [saved cube](cube-9a77e8b92.json)
is one of these. Each loses exactly $1/256$ of its assignments,
leaving **1,095,216,660,480** and a 39-dimensional face. None of
the fixed backgrounds is excluded.

The [underlying theorem](../../content/theorems/compact-injections-finite-commuting-orbits.md)
applies to a continuous injection into a pseudoradial compactly
generated coherent well-filtered $T_D$ space whose homeomorphisms
commute and have finitely many orbits. If the domain is infinite
compact Hausdorff, it has a nontrivial convergent sequence. This rules
out a copy of $\beta\mathbb N$.

There are **70,340** intact maximum cubes. The union of the original
cubes falls from 2,513,058,379,333,632 to **2,512,288,909,099,008**
assignments. Full ZFC counts fall from 8,028,957,634,554,967,864 to
**8,028,648,075,616,962,928**.

## Cut points, compact tests and sequences at cardinality $\aleph_1$

Starting at `a3ea2d512`, the [fourteen implications](aleph-one-and-compact-tests.txt)
reduce the full ZFC count from 8,028,648,075,616,962,928 to
**7,678,593,155,418,047,243**. This is **0.06432 effective bits**,
the base-two logarithm of the ratio. We used sampled global reach to
prioritise candidates, then counted exactly with all clauses together.

* An [isolated point in a cut-point space](../../content/theorems/isolated-cut-two-closed-specialisations.md)
  has two distinct closed specialisations. This forces $T_1$ under
  several different separation or covering hypotheses.
* Compact tests give sequentiality from a $\sigma$-locally finite
  $k$-network. A [countable dispersion set](../../content/theorems/compact-tests-countable-dispersion.md)
  also gives a criterion for sequentiality and countable tightness.
* At cardinality $\aleph_1$, thinning through the countable ordinals
  gives a [strong Choquet strategy](../../content/theorems/aleph-one-coherent-core-compact-choquet.md)
  in semiregular coherent core-compact $d$-spaces, and gives compact
  bounds under two $k$-cover hypotheses.

Only the strong Choquet implication cuts any of the 70,340 maximum
cubes. In the [saved cube](cube-a3ea2d512.json) strong Choquet is
fixed false and the five hypotheses are free. This excludes $1/32$
of its assignments, leaving **1,065,151,889,408**. In total 1,120
cubes lose $1/32$ and 560 lose $1/64$. All retain a 39-dimensional
face. No fixed background is excluded. **68,660** cubes of dimension
40 remain intact. The union of the original cubes falls from
2,488,435,331,825,664 to **2,483,977,961,078,784** assignments.

## Cut-point spaces and compact exhaustions

The [five implications](cut-points-and-games.txt) leave all **68,660**
maximum cubes at `175eed5e4` intact. Their dimension stays 40.
Nevertheless the full ZFC count falls from 7,678,593,155,418,047,243
to **7,033,220,728,931,399,271**, a reduction of **8.405%** or
**0.12666 effective bits**. This illustrates why we also look for
exclusions outside the maximum cubes.

* Every $T_1$ cut-point space is semi-Hausdorff. Under the countable
  chain condition, the [endpoints of an injective path](../../content/theorems/cut-point-space-ccc-path-endpoints.md)
  have disjoint open neighbourhoods. This gives Hausdorff and locally
  Hausdorff criteria.
* In a hereditarily Lindelöf countably paracompact space, a winning
  $k$-Menger strategy gives a countable family cofinal in the compact
  subsets.
* In a $W$-space the $k$-Menger selection property alone gives compact
  neighbourhoods.

## How to repeat the experiment

Run from the repository root.

```sh
uv run python notes/cube-shattering/search.py
uv run python notes/cube-shattering/search.py --combined --census
uv run python notes/cube-shattering/search.py --replay
uv run python notes/cube-shattering/search.py --census
uv run python notes/cube-shattering/search.py --census --all-contexts
uv run python notes/cube-shattering/search.py --elementary --census
uv run python notes/cube-shattering/search.py --shatter-44 --census
uv run python notes/cube-shattering/search.py --batch notes/cube-shattering/scott-and-orbits.txt --census
uv run python notes/cube-shattering/search.py --batch notes/cube-shattering/coherence-and-cuts.txt --census
uv run python notes/cube-shattering/search.py --batch notes/cube-shattering/relative-compactness.txt --census
uv run python notes/cube-shattering/search.py --batch notes/cube-shattering/closed-points.txt --census
uv run python notes/cube-shattering/search.py --batch notes/cube-shattering/path-dispersion.txt --census
uv run python notes/cube-shattering/search.py --batch notes/cube-shattering/quotient-curves.txt --census
uv run python notes/cube-shattering/search.py --batch notes/cube-shattering/perfect-covers.txt --census
uv run python notes/cube-shattering/search.py --batch notes/cube-shattering/finite-paths.txt --census
uv run python notes/cube-shattering/search.py --batch notes/cube-shattering/compact-closures.txt --census
uv run python notes/cube-shattering/search.py --batch notes/cube-shattering/fixed-points-partitions.txt --census
uv run python notes/cube-shattering/search.py --batch notes/cube-shattering/spread-and-quotients.txt --census
uv run python notes/cube-shattering/search.py --batch notes/cube-shattering/closed-refinements.txt --census
uv run python notes/cube-shattering/search.py --batch notes/cube-shattering/orbits-and-extent.txt --census
uv run python notes/cube-shattering/search.py --batch notes/cube-shattering/dimension-and-torsion.txt --census
uv run python notes/cube-shattering/search.py --batch notes/cube-shattering/compact-games.txt --census
uv run python notes/cube-shattering/search.py --batch notes/cube-shattering/refined-paths.txt --census
uv run python notes/cube-shattering/search.py --batch notes/cube-shattering/compact-closures-40.txt --census
uv run python notes/cube-shattering/search.py --batch notes/cube-shattering/compact-tests.txt --census
uv run python notes/cube-shattering/search.py --batch notes/cube-shattering/compact-regions.txt --census
uv run python notes/cube-shattering/search.py --batch notes/cube-shattering/discrete-kernels.txt --census
uv run python notes/cube-shattering/search.py --batch notes/cube-shattering/choquet-games.txt --census
uv run python notes/cube-shattering/search.py --batch notes/cube-shattering/based-loops.txt --census
uv run python notes/cube-shattering/search.py --batch notes/cube-shattering/closed-point-bumps.txt --census
uv run python notes/cube-shattering/search.py --batch notes/cube-shattering/radial-orbits.txt --census
uv run python notes/cube-shattering/search.py --batch notes/cube-shattering/aleph-one-and-compact-tests.txt --census
uv run python notes/cube-shattering/search.py --batch notes/cube-shattering/cut-points-and-games.txt --census
```

The default prints one maximum cube for the current checkout. Add
`--save-maxima work/maxima.jsonl` with a fresh file name to record every
current maximum, one JSON object per line. Unlisted properties are false.
`--batch` takes a list of implication IDs to remove and restore. The
Scott and orbits comparison uses the 19,876-clause theory and a baseline
with fingerprint
`b6b978742583a1cd140edfff62163ca19f73383632e848185fcec190aa24d0fa`.

Use `--combined --census` with the content at `77d1e3dbf` for the combined
result. It removes all 45 records in memory and restores them together.
The baseline fingerprint is
`b705da9ea212c050516780b58af04f130f548d55a96eb344b3715e99d3f8e643`.
Add `--patterns` to see each pattern of affected coordinates.

The original `--replay` mode
removes the four records in memory, recomputes the induced clauses, and
measures the effect of restoring the records. It prints the baseline
fingerprint and checks the corresponding saved cube when it recognises
the input. Use the content at `3fa5d5fbd` for the first comparison and the
content at `c10162590` with the four records added for the second. The
script uses the checkout's own loader. Use `--elementary` with the content
at `6f2288a14` to remove and restore the twenty follow-up implications
instead. Its baseline fingerprint is
`fc28cd9424aee05d5a15a71f8fbd3d3c4f48a44ef8537e16bda45f6c37b0cd3f`.
Use `--shatter-44` with the content at `fe03a41cf`. The baseline
fingerprint is
`c5ba9569c35a4c805832d87acd302defafc664df8da66c686dc3ccd022d3bdb0`.

The coherence and cut points comparison uses the 19,881-clause theory
and baseline fingerprint
`82b86b2c9d703489fe6d30b67a7b33c9d7751983c5cc05a1d95b6886ba5b631a`.

The relative compactness comparison uses the 19,911-clause theory
and baseline fingerprint
`863dd415ad2cd8f6b9ac39f377cc200b76ffa94b9c8315a619ed8d92366ebe3e`.

The closed points comparison uses the 19,930-clause theory and baseline
fingerprint
`4ca157e7c282bb47d967742c0a30569af761a7ba2a4699334e346fc364e4dc83`.

The path components comparison uses the 20,002-clause theory and
baseline fingerprint
`5f03f9681b5d9c0ecf6b828c0f60c6c0b43d192e678e497e49118409af68e92d`.

The quasi-sobriety and dimension one comparison uses the 20,032-clause
theory and baseline fingerprint
`b105eb73786fd6d00d6450e7ad23d2120e12d062b81b53029083d456de16c020`.

The Menger game and refinements comparison uses the 20,038-clause theory
and baseline fingerprint
`42756bf21429cdba466ec30f58965b6a5464294094589cf56276d454bdb8c917`.

The finite path images comparison uses the 20,057-clause theory
and baseline fingerprint
`e39746cee34d9f89e7aab5f8e3dadd2b0c060484834dc3b91f63f3e5e184175b`.

The compact closures comparison uses the 20,087-clause theory
and baseline fingerprint
`aff2f39851ebef01f59445ec16fe8d3b2c90f577d242c77beae233e59b94e495`.

The fixed points and partitions comparison uses the 20,100-clause theory
and baseline fingerprint
`578afbec2a55171cda60add637c5c5c3a7e02a235a856fc1b63cfea04c3ba196`.

The spread and quotient comparison uses the 20,162-clause theory
and baseline fingerprint
`553cf315b0e16c13026f36dbf8e34b1e379edbb064368fc3a9a50b674b1ceddb`.

The locally countable refinement comparison uses the 20,171-clause
theory and baseline fingerprint
`673eef86c98cfdadfb1578ada1a3a089c6db7ebd807bcf2b9c6bbcf0bbd6fac7`.

The orbits and extent comparison uses the 20,175-clause theory and
baseline fingerprint
`888f107825f28d330f499af9945f3b9c53f981bba36e682ccf9d05f53d4a8ecf`.

The compact tests comparison uses the 20,269-clause theory and baseline
fingerprint
`31dfa8cfe4e56c6cf695b05cb73c1e76562bdfdc3e2df4ea6a69605cf6301b9e`.

The compact regions comparison uses the 20,278-clause theory and baseline
fingerprint
`4a7bf59827dcbff0fd21bf432d2da13662a4f58ab4ac46106c9e103c3fbe55d7`.

The solver introduces two selectors per property, fixing it true or
fixing it false. At most one may be selected. Each non-tautological
clause must have a selected literal, since otherwise its free literals
can all be falsified at once. Conversely this condition suffices.
RC2 minimises the number of selected literals. Each reported cube is
checked directly against every input clause.

Replay blocks successive patterns of fixed and free choices on the
properties in the selected clauses until the optimum worsens or the search is
exhausted. It counts the remaining assignments by enumerating only the
affected free bits. The census blocks whole cubes instead. It also
minimises the number of additional fixed literals needed to satisfy the
new clauses inside each surviving pattern. When some optima survive
intact, filtering the original list gives the complete new census.
Otherwise the solver finds the lower optimum and enumerates its cubes.

To count a union without double counting, first group cubes by the values
of the coordinates fixed in every cube. Distinct groups are disjoint.
Inside each group remove common literals, then split on one remaining
coordinate at a time. The two branches count disjoint assignments, even
when a cube with that coordinate free appears in both. Each extra clause
forbids one partial assignment which can be restricted in the same way.
Cache the counts of repeated subproblems within a group.

For the global counts use the optional exact counter, as in the bounds
workflow. Add `--combined` for all 45 implications together,
`--all-contexts` for the conditional comparison or
`--elementary` for the three counts in the elementary exclusions table.

```sh
PYTHONPATH=src uv run --no-project --python 3.13 --with pyganak --with python-sat \
  --with pyyaml --with jinja2 --with markdown --with latex2mathml \
  python notes/cube-shattering/search.py --global-count
```

This note was written by Codex (OpenAI's AI model) working under the
direction of David R. MacIver.
