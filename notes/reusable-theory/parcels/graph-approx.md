# Finite graphs and marked walks

Own the approximation and subdivision arguments. For a compact metric inverse
limit with surjective bonding maps, the fibres at a sufficiently late stage have
small image under the given map. Choose a finite open cover of that stage
witnessing this. Average sample values in a Euclidean space by a partition of
unity and retract to the finite graph. Subdivide edges into small pieces and
read off marked walks with controlled errors, in a form usable by the existing
parity obstructions. These are expected arguments. The four-od construction
also needs bonding maps and a classification of proper subcontinua.
Use Wip/GraphApprox*.lean and staging/theory/graph-approx. The coordinator
integrates the results.

## Verified argument

The approximation works for arbitrary compact Hausdorff stages and compact
locally path connected metric targets of dimension at most one. Refine a
cover of the target to multiplicity two and paste paths between the centres
of intersecting members. This also transfers lower bounds on the diameter
of certain fibres through the inverse limit. The marked walk conversion and
parity argument yield a quantitative obstruction for maps of the marked
four-od into a triod. The inverse system for the full continuum problem
still needs to be constructed.

This brief was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver.
