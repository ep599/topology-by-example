# TopologyByExample (Lean)

Lean 4 formalisation of the project's space studies and theorems, built on Mathlib.

This project is primarily AI-authored. The initial work was written by Claude (Anthropic),
with subsequent contributions by Codex (OpenAI) and Gemini (Google). All work under the direction
of David R. MacIver, who reviews the work and is responsible for it. External community
contributions are credited to their respective authors.

## Setup

Needs [`elan`](https://github.com/leanprover/elan). The `lean-toolchain` file selects the
toolchain, so no global default is needed. From this directory:

```sh
lake exe cache get   # download prebuilt Mathlib oleans (~7.5 GB in .lake/)
lake build
```

**Never build Mathlib from source.** If `lake build` starts compiling `Mathlib.*` files, stop
it and run `lake exe cache get` (again). The first `lake update` or `cache get` downloads about
9,000 files and takes a couple of minutes on a good connection.

## Pinned Mathlib

`lakefile.toml` pins Mathlib to commit `d747d5237e0ed5c590edf2e8a9bf17702373c0a4`
(master, 2026-11-29). The toolchain is `leanprover/lean4:v4.37.0-rc1`, the one in Mathlib's
`lean-toolchain` at that commit.

To bump:

1. Change `rev` in `lakefile.toml` to the new Mathlib commit or release tag.
2. Copy Mathlib's `lean-toolchain` at that revision into ours. They must match exactly.
3. Run `lake update mathlib`. This rewrites `lake-manifest.json` and fetches the cache.
4. Update `data/crosswalks/steen-seebach--mathlib/snapshot.yaml` to match, run
   `lake build --wfail` and then, from the repository root,
   `uv run python -m topology_by_example.catalogue crosswalk`.

Commit `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` and the crosswalk together.

## Standard

The code should be fit for inclusion in Mathlib, even if it is never upstreamed:

- Mathlib's definition is canonical wherever one exists. New definitions follow Mathlib's style
  and its naming, documentation and file-header conventions.
- Every file has the copyright header, a `module` line with `public import`s, and a module
  docstring (see `TopologyByExample/Sanity.lean`). The library root `TopologyByExample.lean`
  is an import list only and, like `Mathlib.lean`, has no header.
- Authorship follows Mathlib's practice: the header's `Authors:` line names the responsible
  human (David R. MacIver) only, and the module docstring states which AI system wrote the file
  under his direction. Existing disclosures are retained; files substantially rewritten by
  another system name both systems. See "AI authorship"
  in `../AGENTS.md`.
- `lakefile.toml` sets Mathlib's recommended options (`autoImplicit false` etc.) and turns on
  Mathlib's standard linter set (`weak.linter.mathlibStandardSet`). Treat its warnings as errors.
  These syntax linters (line length, file headers, style) run under `lake build`, on every
  module of the library, but not under `lake env lean File.lean`, which ignores the lakefile's
  options. The environment linters (`docBlame` for missing docstrings, `simpNF`, ...) are not run
  by `lake build`; run them with `lake lint` (Batteries' `runLinter`, set as the lint driver).
  Check with `lake build --wfail` (an incremental build replays stored warnings, so it fails on
  old warnings too) and `lake lint`. Rebuild from scratch (`rm -rf .lake/build`, which leaves
  Mathlib's cache in `.lake/packages/` alone) after changing the toolchain, manifest or lakefile;
  see `docs/agents/lean.md`.

## Library architecture and major results

The Lean codebase spans over **2.07 million lines** across two Lake packages — the canonical
`TopologyByExample` library (`lean/TopologyByExample/`, 2,291 files, ~1.82M lines) and the
isolated Tier-2 textbook package (`lean/Textbooks/`, 154 files, ~255k lines) — all verified
with zero `sorry` and only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **`Spaces/` (482 files, ~237k lines) & `Theorems/` (776 files, ~237k lines) & `Operators/` (11 files, ~10k lines):**
  Formalisations of 598 topological spaces (including 12 parameterised families), 133 properties,
  11 topological constructions, and 2,005 canonical theorems spanning separation, covering,
  compactness, connectedness, compact Hausdorff / Banach-space compacta, Polish spaces,
  non-Hausdorff / domain theory, and homeomorphism groups.
- **`Slices/` (164 files, ~762k lines):** Machine-checked sparse classification certificates and
  complete decision procedures backing the *Topology by Example* monographs — Volume 1
  (*Separation, Connectedness, and Covering*: 30 properties, complete at 1,448 ZFC + 19
  conditional), Volume 2 (*Compact Hausdorff Spaces*: 28 properties under `CompactSpace` + `T2Space`,
  438/598 resolved + 154/160 conditionally refuted), and the WIP monographs (*Non-Hausdorff
  Topology and Domain Theory*, *Polish Spaces*, *Homeomorphism Groups*, *Other Properties*),
  alongside the six foundational studies `S1`–`S6`.
- **`Forcing/` (49 files, ~171k lines) & `Axioms/` (15 files, ~6.5k lines):** The countable
  transitive model (CTM) forcing and combinatorial set-theory library backing the companion
  monograph *Set Theory by Example* (`v0.5.0`). Constructs 15 flagship models of ZFC (including
  Gödel's $L \models \diamondsuit_{\mathrm{stat}}$, the Souslin-preserving $\sigma$-centred NSV
  model, the Laver model, and Baumgartner's full $\mathsf{PFA}$ model from a supercompact
  cardinal), verifies 257/330 simultaneous-satisfiability matrix cells, proves syntactic ZFC
  independence for 19 core axioms, and certifies all 15/15 joint-consistency regimes in
  `content/consistency.yaml`.
- **`Cardinals/` (8 files, ~12.6k lines):** Fifteen classical topological cardinal functions under
  the $\aleph_0$-floor convention, their ZFC Hasse web, the exponential inequalities of Pospíšil,
  Arhangel'skiĭ, and Hajnal–Juhász, tropical operator laws, and the Classic Six classification
  (174 ZFC witnesses, 677 gap witnesses under $\aleph_\omega \le \mathfrak{c}$, and 677 strict
  ZFC-independence pairs).
- **`OpenProblems/` (669 files, ~183k lines):** Formalised Lean 4 statements for 4,830 open
  problems in pure topology across 10 domains, plus `OpenProblems/Resolved/` holding the
  kernel-verified resolutions (reusable results live in `Theorems/Consolidated/`) (discovered automatically via `lakefile.toml` globs).
- **Catalogue verification** uses [fixed readers of the compiled library](../docs/verification.md).
- **`lean/Textbooks/` (separate Lake package, `docs/textbook-imports.md`):** Consolidated
  zero-`sorry` formalisations of Engelking's *General Topology* (Chapters 1–8, 87 files, 8,636
  declarations) and Halbeisen's *Combinatorial Set Theory* (Chapters 1–29, 67 files, 3,318
  declarations).

### Earlier foundational studies (`S1`–`S6`)

The slice S1 (first countable, second countable, separable, Lindelöf, metrizable, Hausdorff) is
settled in Lean with no hypotheses, in `TopologyByExample/Slices/S1/Complete.lean`:

```lean
-- correctness of the decision algorithm on every row
theorem TopologyByExample.Slices.S1.solve_correct_library (r : Row 6) :
    (data.solve r).Correct data prop library.space r
-- completeness, in every universe
theorem TopologyByExample.Slices.S1.exists_topCat_realises_iff_consistent (r : Row 6) :
    (∃ X : TopCat.{u}, Realises X r) ↔ data.Consistent r
-- exactly 20 of the 64 rows are realised by a space
theorem TopologyByExample.Slices.S1.ncard_setOf_realisable :
    {r : Row 6 | ∃ X : TopCat.{u}, Realises X r}.ncard = 20
```

All three depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`
(`#print axioms`; the catalogue checks this for the first two).

The second study (compact, σ-compact, Lindelöf, countably compact, sequentially compact, weakly
locally compact, Hausdorff; `content/slices/compactness.md`, Lean name `S2`) is settled in the
same way in `TopologyByExample/Slices/S2/Complete.lean`:

```lean
-- correctness of the decision algorithm on every row
theorem TopologyByExample.Slices.S2.solve_correct_library (r : Row 7) :
    (data.solve r).Correct data prop library.space r
-- completeness, in every universe
theorem TopologyByExample.Slices.S2.exists_topCat_realises_iff_consistent (r : Row 7) :
    (∃ X : TopCat.{u}, Realises X r) ↔ data.Consistent r
-- exactly 22 of the 128 rows are realised by a space
theorem TopologyByExample.Slices.S2.ncard_setOf_realisable :
    {r : Row 7 | ∃ X : TopCat.{u}, Realises X r}.ncard = 22
```

Again all three depend only on `propext`, `Classical.choice` and `Quot.sound`.

The merged study of all eleven properties (`content/slices/countability-and-compactness.md`, Lean
name `S3`) has two *open* rows, Nyikos's question (a first countable, separable, countably compact
Hausdorff space that is not compact). It is settled outside them in ZFC, and on every row under
`𝔱 = ℵ₁`, in `TopologyByExample/Slices/S3/Complete.lean` and `Slices/S3/Conditional.lean`:

```lean
-- correctness on every row: a violated clause, a realising sum of base spaces, or `open`
theorem TopologyByExample.Slices.S3.solve_correct_library (r : Row 11) :
    (data.solveExcept openRows r).Correct data openRows prop library.space r
-- completeness outside the two open rows, in every universe
theorem TopologyByExample.Slices.S3.exists_topCat_realises_iff_consistent {r : Row 11}
    (hr : r ∉ openRows) : (∃ X : TopCat.{u}, Realises X r) ↔ data.Consistent r
-- between 86 and 88 of the 2048 rows are realised
theorem TopologyByExample.Slices.S3.ncard_setOf_realisable_mem_library :
    {r : Row 11 | ∃ X : TopCat.{u}, Realises X r}.ncard ∈ Set.Icc 86 88
-- under 𝔱 = ℵ₁ (and so under CH, `..._of_ch`), complete on every row, and exactly 88
theorem TopologyByExample.Slices.S3.exists_topCat_realises_iff_consistent_of_towerNumber
    (h : 𝔱 = Cardinal.aleph 1) (r : Row 11) :
    (∃ X : TopCat.{u}, Realises X r) ↔ data.Consistent r
theorem TopologyByExample.Slices.S3.ncard_setOf_realisable_of_towerNumber
    (h : 𝔱 = Cardinal.aleph 1) : {r : Row 11 | ∃ X : TopCat.{u}, Realises X r}.ncard = 88
```

All of them depend only on `propext`, `Classical.choice` and `Quot.sound`; the set-theoretic
hypotheses are explicit arguments.

The study of the separation axioms (T₀, T₁, T₂, T₂½, regular, completely regular, normal,
completely normal, perfectly normal, all unbundled as in Mathlib; Lean name `S4`; content record
`content/slices/separation.md`, published) is settled in ZFC in `TopologyByExample/Slices/S4/Complete.lean`, from ten
clauses and ten base spaces:

```lean
theorem TopologyByExample.Slices.S4.solve_correct_library (r : Row 9) :
    (data.solve r).Correct data prop library.space r
theorem TopologyByExample.Slices.S4.exists_topCat_realises_iff_consistent (r : Row 9) :
    (∃ X : TopCat.{u}, Realises X r) ↔ data.Consistent r
-- exactly 19 of the 512 rows are realised by a space
theorem TopologyByExample.Slices.S4.ncard_setOf_realisable :
    {r : Row 9 | ∃ X : TopCat.{u}, Realises X r}.ncard = 19
```

On the way it proves, among others, that `ω₁^ℕ` is normal but not completely normal
(`OmegaOnePower.instNormalSpace`, `OmegaOnePower.not_completelyNormalSpace`), that the
Franklin–Rajagopalan space is normal and not perfectly normal, and not completely normal when
`𝔠 < 2 ^ 𝔱` (`FranklinRajagopalan.instNormalSpace`, `not_perfectlyNormalSpace`,
`not_completelyNormalSpace_of_continuum_lt`), and that Mysior's space is regular but not completely
regular (`Mysior.instRegularSpace`, `Mysior.not_completelyRegularSpace`). Again everything depends
only on `propext`, `Classical.choice` and `Quot.sound`.

The study of metrizability, normality and compactness (Hausdorff, regular, normal, first and
second countable, separable, Lindelöf, compact, countably compact, metrizable, sequentially
compact; Lean name `S5`) has four open rows: the first countable, separable, countably compact
regular spaces that are not compact (Nyikos's question), split by normality and the Hausdorff
property. It is settled outside them in ZFC from twenty clauses and nineteen base spaces, among
them Vaughan's space, in `TopologyByExample/Slices/S5/Complete.lean`, and outside the two
non-normal open rows under `𝔱 = ℵ₁`, in `Slices/S5/Conditional.lean`:

```lean
theorem TopologyByExample.Slices.S5.solve_correct_library (r : Row 11) :
    (data.solveExcept openRows r).Correct data openRows prop library.space r
theorem TopologyByExample.Slices.S5.exists_topCat_realises_iff_consistent {r : Row 11}
    (hr : r ∉ openRows) : (∃ X : TopCat.{u}, Realises X r) ↔ data.Consistent r
-- between 118 and 122 of the 2048 rows are realised
theorem TopologyByExample.Slices.S5.ncard_setOf_realisable_mem_library :
    {r : Row 11 | ∃ X : TopCat.{u}, Realises X r}.ncard ∈ Set.Icc 118 122
-- under 𝔱 = ℵ₁ (and so under CH, `..._of_ch`): complete outside the two non-normal open rows
theorem TopologyByExample.Slices.S5.exists_topCat_realises_iff_consistent_of_towerNumber
    (h : 𝔱 = Cardinal.aleph 1) {r : Row 11} (hr : r ∉ nonNormalOpenRows) :
    (∃ X : TopCat.{u}, Realises X r) ↔ data.Consistent r
theorem TopologyByExample.Slices.S5.ncard_setOf_realisable_mem_of_towerNumber
    (h : 𝔱 = Cardinal.aleph 1) :
    {r : Row 11 | ∃ X : TopCat.{u}, Realises X r}.ncard ∈ Set.Icc 120 122
```

The study of connectedness (connected, path connected, locally connected, locally path connected,
totally disconnected, totally separated, zero-dimensional, T₀, T₁, Hausdorff; Lean name `S6`) is
settled in ZFC from thirteen clauses and thirteen base spaces, in
`TopologyByExample/Slices/S6/Complete.lean`. No disjoint sum of two nonempty spaces is connected,
so its witnesses are *products* of base spaces: the same algorithm and witness trees, with the
node of a tree read as the binary product (`Expr.evalBy .prod`):

```lean
theorem TopologyByExample.Slices.S6.solve_correct_library (r : Row 10) :
    (data.solve r).CorrectBy .prod data prop library.space r
theorem TopologyByExample.Slices.S6.exists_topCat_realises_iff_consistent (r : Row 10) :
    (∃ X : TopCat.{u}, Realises X r) ↔ data.Consistent r
-- exactly 41 of the 1024 rows are realised by a space
theorem TopologyByExample.Slices.S6.ncard_setOf_realisable :
    {r : Row 10 | ∃ X : TopCat.{u}, Realises X r}.ncard = 41
```

On the way the library proves, among others: **Sierpiński's theorem** (a compact connected
Hausdorff space is not a countable union of two or more pairwise disjoint nonempty closed sets,
`IsPreconnected.subsingleton_setOf_inter_nonempty`), so that a countable T₁ space has only
constant paths and the cofinite topology on `ℕ` is connected but not path connected
(`CofiniteNat.not_forall_joined`); **Vaughan's space**, a ZFC first countable, countably compact
Hausdorff space that is not normal (`VaughanSpace.not_normalSpace`, `not_separableSpace`); the
**plank argument** for non-normality of products (`not_normalSpace_prod_of_forall_exists_tendsto`;
`ω₁ × (ω₁ + 1)` and `FR × FR⁺` are not normal); that **first countable, countably compact
Hausdorff spaces are regular** (`regularSpace_of_firstCountableTopology_of_countablyCompactSpace`);
Katětov's theorem on completely normal products (`not_completelyNormalSpace_prod`); and the
**product framework** of `Slices/Basic.lean` and `Slices/Horn.lean`, which proves the algorithm
correct and complete for witnesses combined by any `Combinator` (`solve_correct_by`,
`exists_realises_iff_consistent_by`), and in particular by products of nonempty spaces
(`solve_correct_prod`, `exists_realises_iff_consistent_prod`, `ncard_setOf_realises_prod`). All of
it depends only on `propext`, `Classical.choice` and `Quot.sound`.

## Forbidden triples

`TopologyByExample.ForbiddenTriples.Generated.Sharpness` assembles a
[connected collection of signed triples](../notes/forbidden-triples/README.md).
For each identifier `Tnnn`, the namespace `TopologyByExample.ForbiddenTriples`
contains the exclusion `Tnnn`, the three pair witnesses `Tnnn_pairs`, and,
where the exclusion uses failure of CH, the bundle `TnnnSplit` relating both
directions to the checked CH models. Check their types with
`uv run notes/forbidden-triples/audit.py --lean` from the repository root.

`Spaces/OpenLongRayUpper.lean` treats the upper set topology on the open long ray.
`Spaces/SpecialLuzinMenger.lean` and `Theorems/SpecialLuzinProduct.lean` show
under CH that a metrizable Menger space can fail the ω-Menger property
and have a non-Menger square.

## Files

- `TopologyByExample/Sanity.lean`: trivial instance-search facts that check the toolchain.
- `TopologyByExample/Crosswalk/AssertDecl.lean`: the `assert_decl` command, which checks a
  declaration's kind and defining module.
- `../tools/check_catalogue.lean` checks the original terms and declarations in the compiled library.
- `../tools/study_inputs.lean` reads the decision procedures for comparison in Python.
- `../tools/check_awards.lean` checks solution declarations against catalogue statements.
- `TopologyByExample/Slices/FiniteT0/Profile.lean` defines the 32-coordinate profile
  for finite $T_0$ spaces. `Theorems/FiniteT0.lean` relates the specialization order
  to the topological properties. `Theorems/FinitePosetDimension.lean` gives the
  minimal-element formula for covering dimension, and `Slices/FiniteT0/Maps.lean`
  gives decidable order tests for fixed points and symmetry.
  `Theorems/FiniteKrullDimension.lean` relates Krull dimension to the specialization
  order and characterizes dimensions at most zero and at most one by singleton tests.
  `Theorems/FiniteProducts.lean`: every product of finite spaces is Baire and coherent.
- Homotopy groups in general and of finite spaces:
  - `Theorems/HomotopyGroupProduct.lean`: maps induced on `HomotopyGroup`, `π_n` of a product
    is the product, local images in products of Alexandrov-discrete spaces.
  - `Theorems/HomotopyGroupBasePoint.lean`: change of base point along a path.
  - `Theorems/HomotopyGroupInseparable.lean`: maps that are the identity up to inseparability,
    products with indiscrete spaces and the Kolmogorov quotient induce isomorphisms.
  - `Theorems/FundamentalGroupTransfer.lean`: homeomorphisms and binary products on `π₁`;
    regrouping countable products of groups.
  - `Slices/FiniteT0/PosetFundamentalGroupoid.lean`: the fundamental groupoid of a preorder with
    the upper set topology is its free groupoid; `PosetGroupPresented.lean`: its vertex groups
    are finitely presented for finite preorders; `PresentationModel.lean`: every finitely
    presented group is such a vertex group; `FundamentalGroup.lean`: so the fundamental groups
    of finite spaces are exactly the finitely presented groups; `HomotopyGroups.lean`: the
    homotopy groups of finite spaces are those of finite order complexes.
- `TopologyByExample/Slices/FiniteT0/` also holds the finite T₀ witness and bound programme
  over the 23 projected coordinates (those not about the fundamental group or homology):
  - `Constructions*.lean`: the non-Hausdorff suspension, disjoint unions and
    semiregularisation of finite posets and their effect on the study coordinates.
  - `BeatDefs.lean`, `Beat.lean`, `Stong.lean`: beat points, dismantling onto a core, and Stong's
    theorem (a self-map of a core homotopic to the identity is the identity), with the
    characterisations of contractible finite spaces and finite H-spaces.
  - `Euler.lean`, `EulerCode.lean`: the Euler characteristic of a finite T₀ space as the
    alternating count of nonempty chains of its specialization order.
  - `Code.lean`, `Decide*.lean`: kernel-checkable poset codes (`Code`, with `Code.Space`) and
    deciders for seventeen of the coordinates, proved correct against the topological properties.
  - `MapSearch*.lean`: search-tree certificates, replayed by `decide +kernel`, that every
    monotone self-map (or every order automorphism) of a poset code is one of a listed set of
    maps; they prove the fixed-point property, rigidity and commuting automorphisms for codes.
    The certificates come from `tools/finite_t0_certificates.py`.
  - `DismantleCode.lean`, `WitnessCode.lean`, `Witnesses.lean` and `Witnesses/` (generated by
    `tools/gen_finite_t0_witnesses.py`): a poset code for each of the 230 allowed projected rows
    with all 23 values proved, so at least 230 rows are realised.
  - `UpperBound*.lean` (`UpperBound.lean`, `UpperBoundClauses.lean` and `UpperBoundFinal.lean` generated by
    `tools/gen_finite_t0_upper_bound.py`): 52 clauses proved valid for all finite T₀ spaces and a
    decision-tree certificate that only 230 rows satisfy them;
    `FinitePoset.UpperBound.ncard_realisedProjections` proves that exactly 230 projected rows are
    realised.
  - `LefschetzHopf.lean`, `Lefschetz.lean`, `LefschetzSpace.lean`: the Hopf trace formula for
    exact complexes and the Lefschetz fixed-point theorem for finite partial orders (a monotone
    self-map of a finite poset with rationally acyclic order complex has a fixed point).
  - `HomologyChains.lean`, `HomologyCone.lean`, `HomologyGluing.lean`, `HomologyBridge.lean`: the
    comparison chain map from the order complex of a finite poset to its singular chains is a
    rational quasi-isomorphism, so a finite T₀ space is rationally acyclic exactly when the order
    complex of its specialization order is
    (`FiniteT0.rationallyAcyclicSpace_iff_specializationOrderComplexAcyclic`), and rationally
    acyclic finite T₀ spaces have the fixed-point property
    (`FiniteT0.fixedPointProperty_of_rationallyAcyclicSpace`).
  - `Audit.lean` exports the proved exclusion rules over all 32 coordinates (the seventeen rules
    of `provedRules`, including the Lefschetz rule, and the 52 projected clauses) for
    `tools/export_finite_t0_exclusions.lean`.
- `TopologyByExample/Slices/Sparse.lean`: checked decision-tree certificates covering projected
  candidate rows under arbitrary signed clauses, without enumerating every full assignment.
  `Certificate.checkMask` (sound by `Certificate.coversMask`) keeps the partial assignment as two
  bit masks, which the kernel checks far faster than the list-based `Certificate.check`; the
  generated study cover uses it.
- `TopologyByExample/Slices/Basic.lean`, `Slices/Horn.lean`: the slice framework, independent of
  any particular slice. A slice is a family of properties `P : Fin n → SpaceProperty` and
  combinatorial data `SliceData n m` (Horn clauses in priority order, `m` base rows, a top base
  space). Rows are `Fin n → Bool` with pointwise `⊓`; witnesses are terms of `Expr (Fin m)`,
  binary trees over the base spaces (`Expr.base`, `Expr.node`), interpreted in `TopCat` with
  each node read as the disjoint sum (`Expr.eval`) or as any `Combinator`, the sum or the
  product (`Expr.evalBy`). `SliceData.solve` is the algorithm: the first violated clause, or the
  left-nested tree of the non-top base spaces above the row (the top space for the all-true
  row). Given that the clauses are theorems (`SliceData.Valid`), the properties are
  sum-conjunctive, a `Library` of base spaces realising the base rows, and the decidable fact
  `SliceData.Covers` (every consistent row is the meet of the base rows above it, by `decide`),
  it proves `not_realises_of_solve_eq_refuted`, `realises_of_solve_eq_witness`, `solve_correct`
  and `exists_realises_iff_consistent`; the same for witnesses read through a combinator
  (`Outcome.CorrectBy`, `solve_correct_by`, `exists_realises_iff_consistent_by`, given
  properties conjunctive for it and admissible base spaces), in particular for products of
  nonempty spaces and product-conjunctive properties (`SpaceProperty.ProdConjunctive`,
  `solve_correct_prod`, `exists_realises_iff_consistent_prod`). `realises_of_determines`
  completes a space's row from a few of its values; its side condition `SliceData.Determines`
  is decided by `decide +kernel` through `determinesB`. The boolean checks behind `Covers`,
  `Determines` and (in `Slices/Open.lean`) `CoversExcept` and `ConsistentExtensions` read the
  row `Row.ofNat n s` off the binary digits of `s` and hold a set of rows as a number of `2 ^ n`
  bits (`Row.bitsTrue`, `Clause.bits`, `SliceData.consistentBits`: every consistent row at
  once, in a few bitwise operations); witness expressions are checked on the numbers of the base
  rows (`SliceData.witnessCoversNat`). Counts of consistent rows are rewritten to
  `countBelowNat` over the same numbers (`SliceData.length_filter_consistent`), and the per-row
  table checks of `SliceCheck.lean` to numbers through `Row.all_eq_map_ofNat`. The kernel
  evaluates all of these in well under a second each.
- `TopologyByExample/Slices/S1.lean`: the slice S1. `S1.valid`, `S1.sumConjunctive`,
  `S1.covers` (by `decide`); `S1.not_realises_of_solve_eq_refuted` (unconditional, every
  universe); `S1.solve_correct` and `S1.exists_realises_iff_consistent` for any
  `S1.BaseSpaces`, whose one-point, Sierpiński and discrete-ℝ fields are filled in and whose
  other five fields come from the space files (via `S1.realises_kTopology` etc.).
- `TopologyByExample/Slices/S1/Complete.lean`: the base library `S1.baseSpaces` (noncomputable)
  built from the space files, and the unconditional results above: `S1.solve_correct_library`,
  `S1.exists_topCat_realises_iff_consistent`, `S1.ncard_setOf_realisable`, and a worked refuted
  row and witnessed row. `content/slices/s1.md` names all three in its `lean` field.
- `TopologyByExample/Slices/S2.lean`: the second study (compactness). `S2.valid`,
  `S2.sumConjunctive`, `S2.covers`; `S2.solve_correct` and `S2.exists_realises_iff_consistent`
  for any `S2.BaseSpaces`, whose one-point, Sierpiński, rationals, discrete-ℕ and Stone–Čech
  fields are filled in, and whose Sorgenfrey line, `ω₁` and `ω₁^ℕ` fields come from the space
  files (via `S2.realises_sorgenfreyLine`, `S2.realises_omegaOne`, `S2.realises_omegaOnePower`).
- `TopologyByExample/Slices/S2/Complete.lean`: the base library `S2.baseSpaces` and the
  unconditional results above: `S2.solve_correct_library`,
  `S2.exists_topCat_realises_iff_consistent`, `S2.ncard_setOf_realisable`, and a worked refuted
  row and witnessed row. `content/slices/compactness.md` names all three in its `lean` field.
- `TopologyByExample/Slices/Open.lean`: the framework for a study with *open* rows (rows an open
  problem asks about, set aside): `SliceData.solveExcept` (the algorithm, answering `open` on the
  set-aside rows), `OpenOutcome.Correct`, the decidable `SliceData.CoversExcept`,
  `solveExcept_correct`, completeness outside the open rows
  (`exists_realises_iff_consistent_of_not_mem`) and given spaces for them
  (`exists_realises_iff_consistent_of_open`), bounds on the number of realised rows, and the
  compact outcome codes (`OutcomeCode`, `OpenOutcome.code`) that the generated check compares with
  Python; and, for a study with no open rows, the number of realised rows read through a
  combinator (`ncard_setOf_realises_by`, `ncard_setOf_realises_prod`).
- `TopologyByExample/Slices/S3.lean`: the merged study of the eleven properties (Lean name `S3`),
  for any base library `S3.BaseSpaces` (18 base spaces): `S3.data` (17 clauses, two of them chains
  through secondary properties), `S3.valid`, `S3.sumConjunctive`, the two open rows `S3.openRows`
  (Nyikos's question, `S3.mem_openRows_iff`, `S3.exists_realises_open_iff_nyikos`),
  `S3.coversExcept`, `S3.solve_correct`, `S3.exists_realises_iff_consistent` (outside the open
  rows) and `S3.ncard_setOf_realisable_mem` (between 86 and 88 rows).
- `TopologyByExample/Slices/S3/Complete.lean`: the base library `S3.baseSpaces` (18 spaces from
  the space and operator files; the row lemmas `S3.realises_*` say which few values of each
  determine its row) and the unconditional results: `S3.solve_correct_library`,
  `S3.exists_topCat_realises_iff_consistent` (every row outside the two open ones, every
  universe), `S3.ncard_setOf_realisable_mem_library` (between 86 and 88 rows), and
  `S3.realises_pi_nat_rowA` / `S3.exists_realises_rowA_of_rowB` (the countable power of a space
  with the open row `rowB` has the open row `rowA`), with a worked refuted row and witnessed row.
  `content/slices/countability-and-compactness.md` names the first three in its `lean` field.
- `TopologyByExample/Slices/S3/Conditional.lean`: the merged study under `𝔱 = ℵ₁`
  (`towerNumber = Cardinal.aleph 1`) and under the continuum hypothesis
  (`Cardinal.continuum.{0} = Cardinal.aleph 1`), each an explicit hypothesis: the
  Franklin–Rajagopalan space and its countable power realise the two open rows
  (`S3.exists_realises_open_of_towerNumber`, `S3.exists_realises_open_of_ch`), the study is
  complete on every row (`S3.exists_topCat_realises_iff_consistent_of_towerNumber`, `..._of_ch`)
  and exactly 88 rows are realised (`S3.ncard_setOf_realisable_of_towerNumber`, `..._of_ch`).
  The study record's `conditional` field names the completeness and count theorems; the
  Nyikos problem record's `lean` list names the realisation lemmas.
- `TopologyByExample/Slices/S4.lean`: the study of the separation axioms (Lean name `S4`), for any
  base library `S4.BaseSpaces` (ten base spaces): `S4.data` (ten clauses), `S4.valid`,
  `S4.sumConjunctive`, `S4.covers`, `S4.card_consistent` (19 consistent rows of 512),
  `S4.solve_correct`, `S4.exists_realises_iff_consistent` and the row lemmas `S4.realises_*`.
- `TopologyByExample/Slices/S4/Complete.lean`: the base library `S4.baseSpaces` and the
  unconditional results `S4.solve_correct_library`, `S4.exists_topCat_realises_iff_consistent` and
  `S4.ncard_setOf_realisable` (19), with a worked refuted row and two witnessed rows.
- `TopologyByExample/Slices/S5.lean`: the study of metrizability, normality and compactness
  (Lean name `S5`), for any base library `S5.BaseSpaces` (19 base spaces): `S5.data` (20 clauses,
  four of them chains), `S5.valid`, `S5.sumConjunctive`, the four open rows `S5.openRows`
  (`S5.mem_openRows_iff`, `S5.exists_realises_open_iff_nyikos`), `S5.coversExcept`,
  `S5.card_consistent` (122), `S5.solve_correct`, `S5.exists_realises_iff_consistent` (outside
  the open rows) and `S5.ncard_setOf_realisable_mem` (between 118 and 122 rows).
- `TopologyByExample/Slices/S5/Complete.lean`: the row lemmas `S5.realises_*`, the base library
  `S5.baseSpaces` (19 spaces, Vaughan's space last) and the unconditional results
  `S5.solve_correct_library`, `S5.exists_topCat_realises_iff_consistent` and
  `S5.ncard_setOf_realisable_mem_library`; the open rows' reduction to the Hausdorff form of
  Nyikos's question (`S5.exists_realises_open_iff_nyikos_t2`).
- `TopologyByExample/Slices/S5/Conditional.lean`: under `𝔱 = ℵ₁` (and under CH) the
  Franklin–Rajagopalan space and its sum with the indiscrete pair realise the two normal open
  rows, so the study is complete outside the two non-normal open rows
  (`S5.exists_topCat_realises_iff_consistent_of_towerNumber`, `..._of_ch`) and between 120 and 122
  rows are realised (`S5.ncard_setOf_realisable_mem_of_towerNumber`). The two non-normal open rows
  reduce to the Hausdorff form of Vaughan's question (`S5.vaughan_separationQuotient`,
  `S5.exists_vaughan_iff_exists_vaughan_t2`, `S5.exists_realises_nonNormalOpenRows_iff_t2`).
- `TopologyByExample/Slices/S6.lean`: the connectedness study (Lean name `S6`), for any base
  library `S6.BaseSpaces` (13 nonempty base spaces): `S6.data` (13 clauses, three of them chains
  through discreteness and indiscreteness), `S6.valid`, `S6.prodConjunctive`, `S6.covers`,
  `S6.card_consistent` (41), `S6.solve_correct` (witnesses read as products) and
  `S6.exists_realises_iff_consistent`.
- `TopologyByExample/Slices/S6/Complete.lean`: the base library `S6.baseSpaces` and the
  unconditional results `S6.solve_correct_library`, `S6.exists_topCat_realises_iff_consistent`
  and `S6.ncard_setOf_realisable` (41), with worked refuted and witnessed rows.
- `TopologyByExample/Operators/CountablePower.lean`: countable powers `ℕ → X`: a weakly locally
  compact (or σ-compact) product of nonempty spaces has only finitely many non-compact factors,
  so `ℕ → X` is weakly locally compact (or σ-compact) iff `X` is compact; `ℕ → X` is first
  countable, second countable, metrizable or Hausdorff iff `X` is, separable or sequentially
  compact iff `X` is (for nonempty `X`), and `X` is Lindelöf or countably compact if `ℕ → X` is.
  Separation: `ℕ → X` is T₀, R₀, T₁, T₂½, regular or completely regular iff `X` is; normality,
  complete and perfect normality pass from `ℕ → X` to `X`. Connectedness: `ℕ → X` is connected,
  path connected, totally disconnected, totally separated or zero-dimensional iff `X` is, and
  locally (path) connected iff `X` is locally (path) connected and (path) connected. The further
  properties: `ℕ → X` is functionally Hausdorff, completely metrizable, hyperconnected,
  ultraconnected or strongly connected iff `X` is; scattered, discrete or totally path disconnected
  iff `X` has at most one point; semiregular if `X` is; and `X` is pseudocompact, of second category
  or satisfies the countable chain condition if `ℕ → X` does.
- `TopologyByExample/Operators/Product.lean`: separation axioms of binary products: T₀, R₀, T₁,
  T₂, T₂½, regularity, complete regularity and metrizability of `X × Y` (nonempty factors) iff of
  both factors
  (with the T₂½ instances for `X × Y` and `∀ i, Z i`, which Mathlib lacks); normality, complete
  and perfect normality pass from the product to the factors. Connectedness: for nonempty factors,
  `X × Y` is connected, path connected, locally (path) connected, totally disconnected, totally
  separated, zero-dimensional or discrete iff both factors are (with the instances Mathlib lacks
  for path connectedness, total separatedness and zero-dimensionality of `X × Y` and `∀ i, Z i`).
  The further properties, for nonempty factors: functionally Hausdorff, semiregular, locally
  relatively compact, completely metrizable, hyperconnected, ultraconnected, strongly connected,
  scattered or totally path disconnected iff both factors are (with instances for `X × Y` and,
  where they hold, `∀ i, Z i`); pseudocompactness, second category and the countable chain
  condition pass from the product to the factors.
- `TopologyByExample/Operators/ClosedExtension.lean`: the closed extension `ClosedExtension X` (`X` with
  one new point, contained in every nonempty open set): it is first or second countable,
  Lindelöf, compact, σ-compact, countably, sequentially or weakly locally compact exactly when `X`
  is, always separable, and not Hausdorff when `X` is nonempty. Separation: T₀ iff `X` is; not R₀
  (so not T₁, regular or perfectly normal) when `X` is nonempty; normal iff `X` has no two disjoint
  nonempty closed sets, so not normal when `X` is a T₁ space with two points. Connectedness: path
  connected and locally path connected; for nonempty `X`, not totally disconnected, totally
  separated or zero-dimensional. The further properties: always hyperconnected, with an isolated
  point and of second category; ultraconnected or scattered iff `X` is; hereditarily connected iff `X` is.
- `TopologyByExample/Operators/OnePoint.lean`: the one-point compactification `OnePoint X` is
  Hausdorff iff `X` is Hausdorff and weakly locally compact, separable iff `X` is, and first or
  second countable only if `X` is. Separation: T₀ and T₁ iff `X` is; T₂½ iff `X` is Hausdorff
  and weakly locally compact (and, for T₁ `X`, the same for regularity, complete regularity and
  normality); not completely normal when `X` is not normal. Sequentially compact if `X` is; `X`
  σ-compact if `X` is T₁ and `∞` has a countable neighbourhood base. Connectedness: local (path)
  connectedness, total disconnectedness, total separatedness and zero-dimensionality pass to `X`;
  zero-dimensional if `X` is zero-dimensional and weakly locally compact; locally connected if
  `X` is and `∞` has a base of preconnected neighbourhoods. Scattered, and satisfies the
  countable chain condition, iff `X` does. Countable iff `X` is; extremal disconnectedness and
  total path disconnectedness pass to `X`; if `X` is connected, `X` is compact or `OnePoint X` is
  connected.
- `TopologyByExample/Operators/OpenExtension.lean`: the open extension `OpenExtension X`
  (`X` with a new point whose only neighbourhood is the whole space; the book's *open
  extension*): its open and closed sets, closures, specialisation order and convergence; it is
  compact and ultraconnected, T₀ or Alexandrov exactly when `X` is, and not T₁ when `X` is
  nonempty. Transfers: always sequentially and limit point compact, paracompact and normal; first
  or second countable, separable, ccc, locally (path) connected, hyperconnected, scattered,
  completely normal or hereditarily connected iff `X` is; extremally disconnected iff `X` is
  hyperconnected; for nonempty `X` not R₀, totally disconnected or indiscrete, of second category
  iff `X` is; when it is semiregular.
- `TopologyByExample/Operators/ProductTransfers.lean`: products with an indiscrete factor (their
  open sets are the `U ×ˢ univ`; limit point compact when the factor has two points; Lindelöf,
  extremally disconnected, countably paracompact or of second category iff the other factor is,
  through invariance along surjective inducing maps; normal, completely or perfectly normal iff
  the other factor is), products with a discrete factor (normal, completely or perfectly normal,
  semiregular, extremally disconnected, paracompact or countably paracompact iff the other factor
  is, through `(Σ _ : D, X) ≃ₜ D × X`), the factors of a separable, first countable, second
  countable or discrete product, homeomorphisms from induced topologies onto products with an
  indiscrete factor, and products of upper set topologies.
- `TopologyByExample/Operators/Sum.lean`: sums `Σ i, X i` of families (normal, completely or
  perfectly normal, semiregular, paracompact or countably paracompact when every summand is);
  first countability and metrizability of `X ⊕ Y`, and
  "`X ⊕ Y` has P iff `X` and `Y` do" for the six S1 properties and for T₀, R₀, T₁, T₂½,
  regularity, complete regularity, normality, complete and perfect normality. Connectedness: a sum
  of two nonempty spaces is not connected or path connected; local (path) connectedness, total
  disconnectedness, total separatedness and zero-dimensionality hold of `X ⊕ Y` iff of both. The
  further properties: functionally Hausdorff, semiregular, limit point compact, pseudocompact,
  locally relatively compact, completely metrizable, scattered, discrete, extremally
  disconnected, totally path disconnected, paracompact, countably paracompact and the countable
  chain condition hold of `X ⊕ Y` iff of both; it is of second category iff a summand is; a sum of
  two nonempty spaces is not hyperconnected, ultraconnected or strongly connected.
- `TopologyByExample/Spaces/FinitePresentation22851dff.lean` gives the exact 93-point finite
  poset, its integral acyclicity, and a checked identification of its fundamental group with
  a two-generator, two-relator perfect group.
- `TopologyByExample/Spaces/FiniteSupportSequences.lean`: eventually-zero real sequences in the
  product topology: metrizability, local and global arcs, σ-compactness and meagreness.
- `TopologyByExample/Spaces/Sierpinski.lean`: the Sierpiński space `Prop` is T₀, not T₁, not
  Hausdorff, path connected and locally path connected.
- `TopologyByExample/Spaces/DiscreteNat.lean`: the discrete space `ℕ` is not connected and not
  countably compact.
- `TopologyByExample/Spaces/IndiscretePair.lean`: the two-point indiscrete space
  `WithTopology Bool ⊤`: not T₀, perfectly normal, connected.
- `TopologyByExample/Spaces/CofiniteNat.lean`: the cofinite topology on `ℕ`
  (`CofiniteTopology ℕ`): countable, second countable, compact, T₁, not Hausdorff, connected and
  locally connected but not path connected (its path components are points, by Sierpiński's
  theorem).
- `TopologyByExample/Spaces/CofiniteReal.lean`: the cofinite topology on `ℝ`: compact, T₁, not
  Hausdorff, not first countable, separable, sequentially compact, path connected and locally
  path connected.
- `TopologyByExample/Spaces/TwoLimitSequence.lean`: a convergent sequence with two limits
  `TopologyByExample.TwoLimitSequence`: compact, second countable, T₁, totally disconnected, not
  Hausdorff.
- `TopologyByExample/Spaces/UnitInterval.lean`: the unit interval: compact, metrizable, path
  connected, locally path connected, not totally disconnected; its open intervals are
  uncountable.
- `TopologyByExample/Spaces/CombSpace.lean`: the comb space `TopologyByExample.CombSpace`:
  compact, metrizable, path connected (indeed contractible), not locally connected; and the
  deleted comb, connected but not path connected.
- `TopologyByExample/Spaces/ConeLexicographicSquare.lean`: the cone over the lexicographic square
  (the one-point compactification of `L × [0, 1)`): compact, first countable, Hausdorff, path
  connected, locally connected, not locally path connected, not separable, not completely
  normal.
- `TopologyByExample/Spaces/ConeDihedral/`: the cone-dihedral space `ℤ × D∞`, whose closed subbase
  is built from cone-compact sets of integers and a gadget in the infinite dihedral group:
  `Group.lean` (the group and the gadget), `Space.lean` (compact, T₁, not Hausdorff, not
  discrete), `Rigid.lean` (every autohomeomorphism is a left translation) and `CompactOpen.lean`
  (inversion in the homeomorphism group is discontinuous in the compact-open topology).
- `TopologyByExample/Spaces/LeftRay.lean`: the left ray topology on `ω₁`
  (`TopologyByExample.LeftRay`): T₀, not T₁, completely normal, first countable, separable,
  sequentially compact, weakly locally compact, not Lindelöf, path and locally path connected.
- `TopologyByExample/Spaces/NonUrysohn.lean`: a countable Hausdorff space
  `TopologyByExample.NonUrysohn` that is not Urysohn (T₂½) and not countably compact; totally
  disconnected.
- `TopologyByExample/Spaces/NonUrysohnMinimal.lean`: every Hausdorff topology coarser than
  the topology of `NonUrysohn` equals it, by separation from the poles and compactness of
  finite unions of columns.
- `TopologyByExample/Spaces/MinimalHausdorffIdentification.lean`: the independent presentation
  by ordered columns of type `ω + 1 + ω*`, with two added poles, and its explicit homeomorphism
  to `NonUrysohn`.
- `TopologyByExample/Spaces/Mysior.lean`: Mysior's space `TopologyByExample.Mysior`: regular, not
  completely regular (every continuous real function is constant on co-countably many points of
  the base line and the point at infinity), totally separated; not first countable, separable,
  Lindelöf, countably compact or weakly locally compact.
- `TopologyByExample/Spaces/DiscreteReals.lean`: `WithDiscreteTopology ℝ` is not Lindelöf and
  not connected.
- `TopologyByExample/Spaces/KTopology.lean`: the K-topology `TopologyByExample.KTopology` (ℝₖ):
  second countable, σ-compact, Hausdorff, Urysohn (T₂½), not regular, not metrizable, not normal;
  connected, but not path connected and not locally connected.
- `TopologyByExample/Spaces/SorgenfreyLine.lean`: the Sorgenfrey line
  `TopologyByExample.SorgenfreyLine` (ℝₗ): first countable, separable, Lindelöf, completely
  normal, Hausdorff, not second countable, not metrizable, not σ-compact (its compact subsets are
  countable, `SorgenfreyLine.countable_of_isCompact`); hereditarily Lindelöf and perfectly
  normal. Adapted from Mathlib's
  `Counterexamples/SorgenfreyLine.lean` (see `../LICENSING.md`).
- `TopologyByExample/Spaces/SouslinBranchSpace.lean`: the branch space `BinarySouslinTree.Branch` of a
  binary Souslin tree (maximal chains, with the cones `{b | t ∈ b}` as base): regular, `T₁`,
  hereditarily Lindelöf, not separable, with a point-countable base.
- `TopologyByExample/Spaces/SorgenfreyPlane.lean`: the Sorgenfrey plane, the product type
  `SorgenfreyLine × SorgenfreyLine`: its antidiagonals are closed, discrete and of cardinality
  continuum, so it is neither Lindelöf (`SorgenfreyLine.not_lindelofSpace_prod`) nor normal. Also
  adapted from Mathlib's Counterexamples.
- `TopologyByExample/Spaces/LexicographicHilbertCube.lean`: natural-number sequences
  in the unit interval with lexicographic order topology; compactness, connectedness,
  local connectedness, first countability, constant paths and continuum cardinality.
- `TopologyByExample/Spaces/LexicographicSquare.lean`: the lexicographically ordered unit square
  `TopologyByExample.LexicographicSquare` (`unitInterval ×ₗ unitInterval` with the order
  topology): first countable, compact (so Lindelöf), connected, Hausdorff, not separable, not
  second countable, not metrizable, not perfectly normal; locally connected, connected but not
  path connected (two points are joined by a path iff they lie in the same vertical fibre), not
  locally path connected; the general facts come from `Theorems/ProdLex.lean`.
- `TopologyByExample/Spaces/ArensFort.lean`: the Arens–Fort space `TopologyByExample.ArensFort`:
  countable (so separable and Lindelöf), Hausdorff, regular, normal, not weakly locally compact
  (so not compact), not sequential, not first countable; perfectly normal; its compact sets are
  finite.
- `TopologyByExample/Spaces/Rationals.lean`: the rationals `ℚ` are not weakly locally compact.
- `TopologyByExample/Spaces/StoneCechNaturals.lean`: the Stone–Čech compactification of `ℕ`,
  `Ultrafilter ℕ`: separable, not sequentially compact (the principal ultrafilters have no
  convergent subsequence); a discrete subspace of cardinality `𝔠`, so not completely normal.
- `TopologyByExample/Spaces/OmegaOne.lean`: the first uncountable ordinal
  `TopologyByExample.OmegaOne`, the type `(ω₁ : Ordinal.{0}).ToType` with its order topology:
  linearly orderable, first countable, ω-bounded (so countably and sequentially compact), weakly
  locally compact, Hausdorff, not compact, not Lindelöf, not separable, not perfectly normal;
  totally separated and zero-dimensional; `ω₁ × (ω₁ + 1)` is not normal. Also a coherent sequence
  of finite-to-one functions on `ω₁` (`OmegaOne.coherentSeq`), used for Vaughan's space.
- [OmegaOneFiniteAvoidance](TopologyByExample/Theorems/OmegaOneFiniteAvoidance.lean)
  gives a uniform tail bound for avoiding finite sets along an unbounded subset
  of the countable ordinals, including the case of marked finite-to-one rows.
- [SmallDiagonal](TopologyByExample/Theorems/SmallDiagonal.lean) defines Hušek's
  small diagonal. [SmallDiagonalReflection](TopologyByExample/Theorems/SmallDiagonalReflection.lean)
  proves metrizability criteria using closed families and continuous maps,
  the reduction to separable closures, and uniform splitting of nonmetrizable
  compact subspaces. The reduction uses
  [ConvergentFreeSequence](TopologyByExample/Theorems/ConvergentFreeSequence.lean).
- `TopologyByExample/Spaces/DoubleArrow.lean`: Alexandroff's double arrow space
  `TopologyByExample.DoubleArrow` (a closed interval of `unitInterval ×ₗ Bool` with the order
  topology): a complete linear order, so compact and Hausdorff; first countable, separable,
  hereditarily Lindelöf and totally separated, perfectly normal; not second countable, not
  metrizable.
- `TopologyByExample/Spaces/RationalSequence.lean`: the rational sequence topology
  `TopologyByExample.RationalSequence` on `ℝ`: Hausdorff, first countable, separable, locally
  compact, with an uncountable closed discrete set of irrationals (so neither Lindelöf, compact,
  countably compact nor normal); compact subsets lie in finitely many basic neighbourhoods.
- `TopologyByExample/Spaces/RationalSequenceCompactification.lean`: its one-point
  compactification `OnePoint RationalSequence`: sequentially compact, not first countable.
- `TopologyByExample/Spaces/OmegaOnePower.lean`: its countable power `ℕ → OmegaOne`: ω-bounded,
  countably and sequentially compact, first countable, Hausdorff, not compact, not weakly
  locally compact, not Lindelöf, not separable; normal but not completely normal.
- `TopologyByExample/Spaces/BabelCube.lean`: the Babel cube, the product of one copy of every
  nonempty finite space, and the connected Babel cube, the product of the connected ones.
  Companion files: `BabelCubeSelfSimilar.lean` (normal forms; `B ≃ₜ B^ℕ`, absorption of countable
  products of finite spaces, open and compact open copies), `BabelCubeCantor.lean`
  (`B ≃ₜ (ℕ → Bool) × C`, components), `BabelCubePeano.lean` (a continuous surjection from the
  interval onto `C`), `BabelCubeUniversal.lean` (every second-countable space of size at most
  `𝔠` embeds in `C`), `BabelCubeHomotopy.lean` (the fundamental group of a product; images of
  local fundamental groups), `BabelCubeHomotopyGroups.lean` (`π_n` of `C` as the product of
  those of its factors; the factor groups: every finitely presented group as `π₁`, every
  connected finite order complex for `π_{n+1}`, each infinitely often) and
  `BabelCubeProperties.lean` (coherent, Baire, not semiregular, not
  extremally disconnected, no countable dispersion set; `C` arc connected and locally arc
  connected).
- `TopologyByExample/Spaces/BaireSpace.lean`: the Baire space `ℕ → ℕ`: second countable and
  metrizable (instances), not σ-compact, not weakly locally compact.
- `TopologyByExample/Spaces/BellLadderBoundedSpace.lean`: the bounded part of Bell's ladder space
  `TopologyByExample.BellLadder.BoundedSpace` (adapted from Left to Solve; see `LICENSING.md`):
  normal, Hausdorff, zero-dimensional, first countable, countably compact, ccc, not compact and
  not separable, in ZFC (MathOverflow question 124458).
- `TopologyByExample/Spaces/FranklinRajagopalan.lean`: the Franklin–Rajagopalan space
  `TopologyByExample.FranklinRajagopalan` (`ℕ ⊕ towerLength.ToType`, from a tower of length 𝔱):
  Hausdorff, separable, locally compact, totally separated, sequentially (so countably) compact,
  not compact; first countable if `𝔱 = ℵ₁` and not first countable otherwise
  (`firstCountableTopology_of_towerNumber_eq`, `not_firstCountableTopology_of_towerNumber_ne`);
  normal, not perfectly normal, not completely normal when `𝔠 < 2 ^ 𝔱` (whether it is completely
  normal in ZFC is open here).
- `TopologyByExample/Spaces/FranklinRajagopalanPower.lean`: its countable power
  `ℕ → FranklinRajagopalan`: Hausdorff, separable, sequentially compact (instances), not compact,
  not weakly locally compact; first countable exactly when `𝔱 = ℵ₁` (both directions); completely
  regular, not completely normal, not perfectly normal.
- `TopologyByExample/Spaces/FranklinRajagopalanSums.lean`: the sums of the Franklin–Rajagopalan
  space and of its countable power with `OnePoint RationalSequence`: the first is normal, neither
  is completely or perfectly normal, and the second is normal iff the power is; and the sum
  `FR₁ ⊕ ℕ` of the first `ω₁` levels with the discrete naturals: normal, first countable,
  separable, not Lindelöf and not countably compact in ZFC. It also shows that the
  Franklin–Rajagopalan space is neither paracompact nor Lindelöf and that the initial space is
  not paracompact.
- `TopologyByExample/Spaces/FranklinRajagopalanPowerNormal.lean`: the countable power
  `ℕ → FranklinRajagopalan` is normal in ZFC (`FranklinRajagopalanPower.instNormalSpace`), and so
  is its sum with `OnePoint RationalSequence`: disjoint closed sets have disjoint closures in the
  power of the one-point compactification, by pressing down on stationary sets of indices and a
  compactness lemma from the tower.
- `TopologyByExample/Spaces/FranklinRajagopalanInitial.lean`: the first `ω₁` levels `FR₁` of the
  Franklin–Rajagopalan space, in ZFC a separable, first countable, normal, zero-dimensional space
  that is not Lindelöf; countably (and sequentially) compact iff `𝔱 = ℵ₁`; not completely normal
  when `𝔠 < 2 ^ ℵ₁`. Its sum with `ℕ` is in `FranklinRajagopalanSums.lean`.
- `TopologyByExample/Spaces/FranklinRajagopalanPoint.lean`: the Franklin–Rajagopalan space with a
  point at infinity on the integers: separable, sequentially compact, totally separated (so
  Urysohn), not regular, not compact, not first countable.
- `TopologyByExample/Spaces/FranklinRajagopalanPlank.lean`: `FR × FR⁺`, with `FR⁺` the one-point
  compactification: separable, sequentially compact, completely regular, Hausdorff, not normal (by
  the plank argument), not first countable (in ZFC).
- `TopologyByExample/Spaces/VaughanSpace.lean`: Vaughan's space `TopologyByExample.VaughanSpace`
  (Proc. AMS 1979), built in ZFC with an explicit coherent sequence: zero-dimensional, first
  countable, locally compact, ω-bounded (so countably compact and not separable), Hausdorff and
  not normal.
- `TopologyByExample/Spaces/RealLine.lean`: the real line `ℝ`: connected subsets are intervals,
  not a countable union of nowhere dense sets, contractible, and the other facts its page states.
- `TopologyByExample/Spaces/HalfOpenInterval.lean`: the interval `[0, 1)`
  (`Set.Ico (0 : ℝ) 1`): σ-compact, weakly locally compact, not compact, path connected and
  locally path connected; homeomorphic to `[0, ∞)`, with one-point compactification `[0, 1]`.
- `TopologyByExample/Spaces/Plane.lean`, `TopologyByExample/Spaces/ClosedHalfPlane.lean`: the
  plane `ℝ × ℝ` (minus a point it is path connected, so it is not homeomorphic to `ℝ`) and the
  closed half-plane `ℝ × [0, 1)`.
- `TopologyByExample/Spaces/Circle.lean`, `TopologyByExample/Spaces/Sphere.lean`,
  `TopologyByExample/Spaces/Torus.lean`: the circle `Circle` (locally path connected, the
  one-point compactification of `ℝ`, fundamental group `ℤ`), the sphere `S²` (path connected,
  locally path connected, the one-point compactification of the plane) and the torus
  `Circle × Circle`.
- `TopologyByExample/Spaces/CantorSet.lean`, `TopologyByExample/Spaces/HilbertCube.lean`,
  `TopologyByExample/Spaces/RealPower.lean`, `TopologyByExample/Spaces/RationalsPower.lean`,
  `TopologyByExample/Spaces/BaireMetricC.lean`: the countable powers `ℕ → Bool`,
  `ℕ → unitInterval`, `ℕ → ℝ`, `ℕ → ℚ` and `ℕ → WithDiscreteTopology ℝ`, with their own results
  (the Cantor set's universal properties, embeddings, the Baire metric).
- `TopologyByExample/Spaces/CocountableReals.lean`: the cocountable topology on `ℝ`.
- `TopologyByExample/Spaces/OddEven.lean`: the odd–even topology on `ℕ` is the product of the
  discrete `ℕ` with the two-point indiscrete space; the deleted integer topology on `ℝ \ ℤ` is the
  product of the discrete `ℤ` with the indiscrete `(0, 1)`.
- `TopologyByExample/Spaces/OpcRationals.lean`: the one-point compactification `OnePoint ℚ`:
  every neighbourhood of `∞` is dense, so it is strongly connected and not semiregular, and `∞`
  is a dispersion point.
- `TopologyByExample/Spaces/OmegaOnePlusOne.lean`: `[0, ω₁] = OnePoint OmegaOne`: the ordinal space
  `ω₁ + 1`, linearly orderable, not first countable; continuous maps on `ω₁` are eventually
  constant and extend to it, and it is the Stone–Čech compactification of `ω₁`.
- `TopologyByExample/Spaces/TychonoffPlank.lean`: the Tychonoff plank
  `OnePoint OmegaOne × Set.Iio (ω + 1)`: the deleted plank is an open subspace that is not
  normal, so the plank is not completely normal.
- `TopologyByExample/Spaces/OmegaOneTimesSuccessor.lean`: `ω₁ × [0, ω₁]` is not normal.
- `TopologyByExample/Spaces/AppertSpace.lean`: Appert space, `ℕ` with `0` the only non-isolated
  point, whose neighbourhoods are the sets of density one containing it.
- `TopologyByExample/Spaces/ArensSpace.lean`: Arens's space `S₂`.
- `TopologyByExample/Spaces/Brooms.lean`: the infinite broom and the closed infinite broom.
- `TopologyByExample/Spaces/CircleTwoOrigins.lean`: the circle with two origins, the one-point
  compactification of the line with two origins.
- `TopologyByExample/Spaces/CompactComplement.lean`: the compact complement topology on `ℝ`.
- `TopologyByExample/Spaces/DeletedTychonoffPlank.lean`: the deleted Tychonoff plank,
  pseudocompact and not countably compact.
- `TopologyByExample/Spaces/DivisorTopology.lean`: the divisor topology on `{2, 3, 4, …}`.
- `TopologyByExample/Spaces/Earring.lean`: the Hawaiian earring.
- `TopologyByExample/Spaces/EitherOr.lean`: the either–or topology on `[-1, 1]`, homeomorphic to
  the sum of the excluded point topology on `ℝ` and the two-point discrete space.
- `TopologyByExample/Spaces/FreeUltrafilterTopology.lean`: the ultrafilter topology on `ℕ` of a
  (free) ultrafilter.
- `TopologyByExample/Spaces/IndiscreteSums.lean`: the sums of a point and of two copies of the
  two-point indiscrete space.
- `TopologyByExample/Spaces/InterlockingInterval.lean`: the interlocking interval topology.
- `TopologyByExample/Spaces/BinaryPrefix.lean` gives the upper set topology on finite binary words.
- `TopologyByExample/CountableSpaces.lean` collects the constructions and criteria for the countable T₀ study in one import.
- `TopologyByExample/Spaces/RootedFork.lean` and `SharedUltrafilter.lean` give countable semiregular examples with shared isolated points.
- `TopologyByExample/Theorems/FiniteLocalCover.lean` gives a paracompactness criterion for Lindelöf spaces using finite covers of neighbourhood closures.
- `TopologyByExample/Spaces/SelectorLadder.lean` constructs a countable scattered Fréchet–Urysohn space with connected neighbourhoods but no path to its tip.
- `TopologyByExample/Spaces/CofiniteSpokes.lean` constructs a coherent T₁ space with compact open neighbourhoods and a point with no compact closed neighbourhood.
- `TopologyByExample/Spaces/KirchPrivateTree.lean` gives a coherent product using the Kirch space.
- `TopologyByExample/Spaces/UltrafilterBlockTree.lean` uses a free ultrafilter in place of the cofinite filter on each block.
- `TopologyByExample/Spaces/CompactChainFan.lean` with `CompactChainFanConnected`, `CompactChainFanCover` and `CompactChainFanLimits` studies fans of chains. `CompactChainFanCofinite` and `CompactChainFanRational` give two choices of block.
- `TopologyByExample/Spaces/DyadicBouquet.lean` joins countably many dyadic trees with a common neighbourhood condition.
- `TopologyByExample/Spaces/CompactLeafLimit.lean` adds a limit at infinity to the rational duplicate.
- `TopologyByExample/Theorems/DispersionCompact.lean` proves focal point criteria for countable biconnected spaces.
- `TopologyByExample/Theorems/DoubleLayer.lean`, `DoubleLayerCompact` and `DoubleLayerRegular` provide the two-sheet construction used in `DoubleLower`.
- `TopologyByExample/Spaces/ShrinkingTreeWedge.lean` adds a convergent sequence to a union of trees of ultrafilter blocks.
- `TopologyByExample/Spaces/ParityTree.lean` defines the parity tree. `ParityTreeBasis`, `ParityTreeLocal`, `ParityTreeLimits`, `ParityPath` and `ParityTreePoints` prove the neighbourhood, compactness, connectedness, coherence and path results.
- `TopologyByExample/Spaces/RayTip.lean` adjoins a limit to the isolated vertices of a Khalimsky ray.
- `TopologyByExample/Spaces/GolombFanCells.lean` and `GolombFan.lean` build a fan over the Golomb plane.
- `TopologyByExample/Theorems/LeafLimit.lean` gives a topology with a limit of private leaves.
- `TopologyByExample/Theorems/FiniteLowerCovers.lean` treats point-finite refinements, countable bases and the closed singleton embedding.
- `TopologyByExample/Theorems/SequentialLower.lean` proves sequentiality of products with a countable locally compact sequential factor and of finite lower hyperspaces.
- `TopologyByExample/Spaces/MarkedRationals.lean` studies compact sets and convergence at a dispersion point.
- `TopologyByExample/Theorems/OnePointIsolated.lean` characterises isolated points in a one-point compactification.
- `TopologyByExample/Spaces/PuncturedRows.lean` constructs two spaces with dispersion points and compact neighbourhoods.
- `TopologyByExample/Theorems/UpperVietorisFiniteBasis.lean`, `UpperVietorisFiniteCompact.lean` and `UpperVietorisFiniteLocal.lean` treat the upper topology on nonempty finite sets.
- `TopologyByExample/Theorems/FiniteLower.lean` and `PrivateLimits.lean` give the lower construction and a criterion used in `Spaces/PrivateFiniteLower.lean`.
- `TopologyByExample/Theorems/KCAlexandrovProduct.lean` proves coherence for products of KC spaces with coherent Alexandrov spaces.
- `TopologyByExample/Spaces/DispersionWedges.lean` studies dispersion points and regular open neighbourhoods in two wedges.
- `TopologyByExample/Spaces/BranchTip.lean` studies the tree with a generic tip. Its private extension and convergence properties are treated in `BranchTipCoherence` and `BranchTipMore`.
- `TopologyByExample/Spaces/SplitSpokes.lean` studies row and colour limits of isolated points.
- `TopologyByExample/Theorems/PrivateKC.lean` treats compact sets in private extensions over KC spaces.
- `TopologyByExample/Theorems/CoherentAlexandrovProduct.lean` studies products via ultrafilter limits.
- `TopologyByExample/Theorems/CompactLeaves.lean` and `SequentialOnePoint.lean` give semiregularity and sequentiality criteria for one-point compactifications.
- `TopologyByExample/Theorems/SemiregularBaire.lean` proves density of isolated points for countable weakly locally compact semiregular T₁ spaces.
- `TopologyByExample/Spaces/UpperFaces.lean` studies the upper topology on nonempty finite subsets of the natural numbers.
- `TopologyByExample/Theorems/ExtremalCover.lean` gives a local path criterion for scattered extremally disconnected spaces.
- `TopologyByExample/Theorems/FiniteSupportLocal.lean` studies neighbourhoods of vertices in the finite support extension.
- `TopologyByExample/Spaces/CofiniteTree.lean` defines the tree of cofinite blocks. Its topology, compact sets, sequences and covering properties are treated in `CofiniteTreeBasis`, `CofiniteTreeCompact`, `CofiniteTreeSequences` and `CofiniteTreeCovers`. The module `ConeTree` studies the coarser topology based on full cones.
- `TopologyByExample/Spaces/DyadicTree.lean` defines the dyadic trees of integer lines. The modules `DyadicDispersion`, `DyadicRefinement`, `DyadicCover` and `DyadicRegular` treat their dispersion point, paracompactness and semiregularity. The modules `DyadicCompact`, `DyadicSequences`, `DyadicCofinite` and `DyadicDiagonal` study compact sets and sequences for the ultrafilter and cofinite cases.
- `TopologyByExample/Theorems/CompactComponents.lean` proves compactness of components in countable normal metacompact spaces.
- `TopologyByExample/Spaces/DescendingComb.lean` gives a semiregular completely normal descending chain with private leaves.
- `TopologyByExample/Spaces/ThickFan.lean`, `ThickLimits.lean` and `ThickSpines.lean` study pseudocompact fans with a filter on the row limits.
- `TopologyByExample/Spaces/BranchPair.lean`, `BranchCover.lean` and `BranchFacts.lean` give a non-Hausdorff Fréchet–Urysohn space with KC square.
- `TopologyByExample/Spaces/FanCover.lean` studies compact sets, covers and sequences in the Khalimsky fan.
- `TopologyByExample/Spaces/SharedUnbounded.lean` constructs an unbounded continuous function on the shared ultrafilter space.
- `TopologyByExample/Theorems/CofiniteRow.lean` adds a common convergent sequence to a space.
- `TopologyByExample/Theorems/RightAttachment.lean` adds rational shadows and a tip, with transfers in `RightCompact`, `RightDispersion`, `RightRegular`, `RightSequence` and `RightSize`.
- `TopologyByExample/Theorems/FiniteLeafExtension.lean` attaches a sequence to each point, with transfers in `FiniteLeafCovers` and `FiniteLeafSequences`.
- `TopologyByExample/Theorems/PrivateExtension.lean` adjoins two isolated leaves over each point. The modules `PrivateConvergence`, `PrivatePaths`, `PrivateCovers`, `PrivateSeparation` and `PrivateCoherence` treat its transfer properties.
- `TopologyByExample/Theorems/PrivateStar.lean` adds a root to the private extension, with properties in `StarBasic`, `StarCovers`, `StarCoherent` and `StarTransfers`.
- `TopologyByExample/Theorems/OpenExtensionRegular.lean` characterises semiregularity of an open extension. `MoreCoherentProducts.lean` treats coherence in products, and `AlexandrovSequences.lean` treats sequentiality and the Fréchet–Urysohn property of products with an Alexandrov factor.
- `TopologyByExample/Theorems/CoherentSeparation.lean` proves Hausdorff separation for countable coherent semiregular locally compact T₁ spaces.
- `TopologyByExample/Theorems/ScatteredLocalPaths.lean` proves that local connectedness in a first-countable scattered space implies local path connectedness.
- `TopologyByExample/Theorems/WedgeRegular.lean` and `WedgeNonregular.lean` treat isolated points and regular open sets in closed-point wedges.
- `TopologyByExample/Theorems/SharedExtension.lean` defines the shared extension, with transfers in `SharedBase`, `SharedCompact`, `SharedNoncoherent`, `SharedLimits` and `SharedSequences`.
- `TopologyByExample/Theorems/SupportLocal.lean`, `SupportMore` and `SupportTrace` treat local properties, sequences and compact subsets of finite support extensions.
- `TopologyByExample/Spaces/BranchMAD.lean` constructs a countable sequential Noetherian T₁ space failing Fréchet–Urysohn, using the tree lemma in `TopologyByExample/Theorems/PrefixEscape.lean`.
- `TopologyByExample/Spaces/UltrafilterFaces.lean` separates local connectedness from local path connectedness on a countable semiregular scattered space.
- `TopologyByExample/Spaces/CountableSupports.lean` gives separation and size results for finite support extensions.
- `TopologyByExample/Theorems/CountableKernels.lean` constructs closed discrete kernels in countable submetacompact T₀ spaces.
- `TopologyByExample/Theorems/NormalLocalBase.lean` gives principal neighbourhoods and countable local bases under complete normality.
- `TopologyByExample/Theorems/CountableCompactScattered.lean` proves scatteredness for countable totally disconnected spaces with compact neighbourhoods.
- `TopologyByExample/Theorems/LocalExtremal.lean` and `PseudoExtremal.lean` give two criteria for local connectedness of extremally disconnected spaces.
- `TopologyByExample/Spaces/KhalimskyLine.lean`: the Khalimsky (digital) line.
- `TopologyByExample/Spaces/LongRay.lean`, `TopologyByExample/Spaces/LongLine.lean`: the long ray,
  the open long ray, the closed long ray (`OnePoint LongRay`) and the long line.
- `TopologyByExample/Spaces/MetricFan.lean`, `TopologyByExample/Spaces/SequentialFan.lean`,
  `TopologyByExample/Spaces/OpcSequentialFan.lean`: the metric fan, the sequential fan `S_ω`, and
  their common one-point compactification.
- `TopologyByExample/Spaces/MichaelLine.lean`,
  `TopologyByExample/Spaces/MichaelLineTimesIrrationals.lean`: the Michael line, and its product
  with the irrationals (`ℕ → ℕ`), which is not countably paracompact.
- `TopologyByExample/Spaces/ModifiedFort.lean`: the modified Fort space.
- `TopologyByExample/Spaces/NestedInterval.lean`: the nested interval topology on `(0, 1)`,
  homeomorphic to the product of the right order topology on `ℕᵒᵈ` with an indiscrete space.
- `TopologyByExample/Spaces/NiemytzkiPlane.lean`: the Niemytzki (Moore) plane.
- `TopologyByExample/Spaces/OpcArensFort.lean`: the one-point compactification of the Arens–Fort
  space is not semiregular.
- `TopologyByExample/Spaces/OpcRationalsSquare.lean`: the square of `OnePoint ℚ` is not
  semiregular.
- `TopologyByExample/Spaces/OverlappingInterval.lean`: the overlapping interval topology on
  `[-1, 1]`.
- `TopologyByExample/Spaces/PosetTwoZeros.lean`: a poset with two zeros, with its upper set
  topology.
- `TopologyByExample/Spaces/PrimeIdealTopology.lean`: the prime ideal topology `PrimeSpectrum ℤ`.
- `TopologyByExample/Spaces/Pseudocircle.lean`: the pseudocircle.
- `TopologyByExample/Spaces/SimpleProducts.lean`: products of simple spaces: the Sierpiński square,
  the discrete `ℕ` times Sierpiński space (the Hjalmar Ekdal topology), and the right order
  topology on `ℝ` times the discrete `ℝ`.
- `TopologyByExample/Spaces/SineCurves.lean`: the topologist's sine curve, its closed and extended
  forms, and the Warsaw circle.
- `TopologyByExample/Spaces/SingleUltrafilter.lean`: the single ultrafilter space, `ℕ` with one
  point added whose neighbourhoods are given by an ultrafilter.
- Batch 3 of grid completion, `TopologyByExample/Spaces/`:
  - `AlexandroffPlank.lean`, `ThomasPlank.lean`, `DeletedDieudonnePlank.lean`, `DieudonnePlank.lean`:
    the Alexandroff, Thomas, deleted Dieudonné and Dieudonné planks (through
    `Theorems/DeletedProduct.lean`).
  - `AlexandroffSquare.lean`: the Alexandroff square. `ConcentricCircles.lean`: concentric circles,
    with the general Alexandroff duplicate `AlexandroffDuplicate Y`. `StrongParallelLine.lean`: the
    strong parallel line topology, with lemmas on the double arrow space.
  - `AlteredLongRay.lean`, `LongCircle.lean`: the altered long ray and the long circle (the
    one-point compactification of the long line). `OmegaOnePlusOnePlusReverseOmega.lean`: the
    ordered space `ω₁ + 1 + ω*`. `CofiniteLeftRayOmegaOne.lean`: the join of the cofinite and left
    ray topologies on `ω₁`. `OmegaOnePlusOneDoubledEndpoint.lean`: `[0, ω₁]` with its endpoint
    doubled.
  - `ArensPlane.lean` (the generic Arens plane topology), `ArensSquare.lean`,
    `ScottArensSquare.lean`, `SimplifiedArensSquare.lean`: the Arens squares.
    `IrregularLattice.lean`: the irregular lattice topology. `ArithmeticProgression.lean` (the
    arithmetic progression topologies), `GolombSpace.lean`, `KirchSpace.lean`: the Golomb and Kirch
    spaces. `IrrationalSlope.lean`: the irrational slope topology.
  - `ButterflySpace.lean`, `RationalTangentDisc.lean`: the butterfly space and the rational tangent
    disc topology. `DeletedDiscs.lean` (discs with part of a horizontal diameter deleted),
    `DeletedDiameter.lean`, `DeletedRadius.lean`: the deleted diameter and deleted radius
    topologies. `HalfDisc.lean`: the half-disc topology. `RadialPlane.lean`: the radial plane.
  - `RealExtensions.lean`: extensions of the real line (indiscrete, pointed and discrete, by the
    rationals or the irrationals) and the rational extension of the plane.
    `CountableComplementExtension.lean`, `DeletedSequenceOfIntervals.lean`,
    `RealsCocountablePoint.lean`: the countable complement extension topology, the deleted sequence
    of intervals topology and the real line with a cocountable point.
  - `ConvergingSequenceNonHausdorff.lean`, `FortissimoSierpinski.lean`, `TwoLimitLattice.lean`:
    a convergent sequence of non-Hausdorff compact spaces, the fortissimo space glued to the
    Sierpiński space, and a lattice with two limit points.
  - `Telophase.lean`, `ModifiedTelophase.lean`, `EverywhereDoubledLine.lean`,
    `DoubleOriginPlane.lean`: the telophase and modified telophase spaces, the everywhere doubled
    line and the double origin plane (through `Theorems/TwinPoints.lean`).
  - `KnasterKuratowskiFan.lean`: the Knaster–Kuratowski fan and the punctured fan.
    `NestedRectangles.lean`, `NestedAngles.lean`, `InfiniteCage.lean`, `WheelDetachedSpokes.lean`,
    `IntegerBroom.lean`: nested rectangles, nested angles, the infinite cage, the wheel with
    detached spokes and the integer broom.
  - `PostOfficeMetric.lean`, `RadialMetric.lean`, `RadialInterval.lean`,
    `CountableBouquetOfCircles.lean`: the post office and radial metrics, the radial interval
    topology and the countable bouquet of circles. `RealProjectivePlane.lean`: the real projective
    plane.
  - `StrongUltrafilter.lean`, `KatetovSubspace.lean`: the strong ultrafilter topology and Katětov's
    subspace of `βℕ`.
- `TopologyByExample/Theorems/Compactness.lean`: compactness, σ-compactness, countable and
  sequential compactness and weak local compactness of `X ⊕ Y` (iff both summands); countable
  spaces are σ-compact; Lindelöf weakly locally compact spaces are σ-compact; countably compact
  spaces are limit point compact; separable ω-bounded spaces are compact; compactness,
  σ-compactness and weak local compactness of binary products of nonempty spaces, and
  compactness of `ℕ → X`; a union of two sequentially compact sets is sequentially compact; a
  countable compact space is sequentially compact.
- `TopologyByExample/Theorems/ConeIntegers.lean`: the cone topology on `ℤ` (basic open sets
  `j + 2 ^ m ℕ`): Hausdorff, with jointly continuous addition; its compact sets are bounded below
  and closed under finite unions, intersections and translation.
- `TopologyByExample/Theorems/Connectedness.lean`: path connectedness without nonemptiness
  (`PathPreconnectedSpace`) and the implications between the connectedness properties that
  Mathlib lacks: totally disconnected ⇒ T₁; preconnected (or locally connected) and totally
  disconnected ⇒ discrete; preconnected and zero-dimensional ⇒ indiscrete; locally connected and
  zero-dimensional ⇒ Alexandrov-discrete ⇒ locally path connected; preconnected and locally path
  connected ⇒ path connected; a point whose closure is everything gives path and local path
  connectedness; transfers along maps; preirreducible ⇒ locally connected; densely ordered
  conditionally complete orders are locally connected, well orders totally separated; connected
  (path connected) linearly orderable spaces are locally connected (locally path connected).
- The [crossing theorems](TopologyByExample/Theorems/Crossing/) include a compact lift lemma
  in ZFC. Under OCA, a locally connected perfectly normal compact Hausdorff space is locally
  path connected iff any two nonempty open subsets of a connected open set can be met by
  one connected second-countable subspace of that set. This criterion also holds in
  each open subspace. Under OCA and MA(ℵ₁), a continuous map to a metrizable space
  suffices for local path connectedness if no fibre contains an uncountable family of
  pairwise disjoint nondegenerate subcontinua.
- `TopologyByExample/Theorems/CofiniteTopology.lean`: the cofinite topology on any type: maps with
  closed fibres into it are continuous; with at least continuum many points it is path connected
  and locally path connected; it is sequentially compact; on an infinite type separable and not
  Hausdorff, connected and locally connected; on an uncountable type not first countable; on a
  countable type first and second countable, with only constant paths. These are the values and
  results of the family of cofinite topologies in `../content/families/cofinite-topology/`. On an
  infinite type it is hyperconnected with no isolated point; on an uncountable one it is of second
  category.
- `TopologyByExample/Theorems/HomeomorphInvariance.lean`: every property of the content is invariant
  under homeomorphism, each as `TopologyByExample.Homeomorph.<name>_iff (e : X ≃ₜ Y) : P X ↔ P Y`
  (the properties' `lean_invariant`; orderability transfers the order along the homeomorphism); and a
  space with at most one point is homeomorphic to `Empty` or `Unit`
  (`nonempty_homeomorph_empty_or_unit_of_subsingleton`), including the properties of
  `Theorems/GridProperties.lean`.
- `TopologyByExample/Theorems/ExtensionBiconnected.lean`: a connected space is biconnected
  whenever its open extension is biconnected.
- `TopologyByExample/Theorems/CountablyCompactRegular.lean`: a first countable, countably compact
  Hausdorff space is regular (`regularSpace_of_firstCountableTopology_of_countablyCompactSpace`).
- `TopologyByExample/Theorems/KatetovSequence.lean`: the nondiscrete Fréchet–Urysohn
  and first-countable specializations of Katětov’s obstruction, in both factor orientations.
- `TopologyByExample/Theorems/Katetov.lean`: Katětov's theorem: if `X × Y` is completely normal
  and `Y` has a nontrivial convergent sequence, every closed set of `X` is a Gδ; so `X × Y` is not
  completely normal when `X` is not perfectly normal.
- `TopologyByExample/Theorems/LowerSetTopology.lean`: Mathlib's lower set topology: convergence,
  Lindelöf and compact iff a countable (finite) cofinal set, sequential compactness, normality
  (upward directed), T₀ and complete normality (partial and linear orders), separability.
- `TopologyByExample/Theorems/PlankNotNormal.lean`: the plank argument: the product of `X` with a
  Hausdorff `Y` is not normal when the graph of a map `X → Y` and a horizontal line cannot be
  separated by convergent sequences; so `W × (W + 1)` is not normal for a well order `W` with no
  maximum whose countable sets are bounded.
- `TopologyByExample/Theorems/SierpinskiContinuum.lean`: boundary bumping and Sierpiński's
  theorem: a compact preconnected subset of a Hausdorff space covered by countably many pairwise
  disjoint closed sets meets at most one of them; so a countable T₁ space has only constant
  paths.
- `TopologyByExample/Theorems/CountableChainCondition.lean`: the countable chain condition;
  separable spaces satisfy it; continuous images and open subspaces inherit it.
- `TopologyByExample/Theorems/BanachCK/`: Miljutin's theorem that `C(K, ℝ) ≃L C(ℕ → Bool, ℝ)` for every
  uncountable compact metrizable `K` (`Miljutin.lean`), an elementary write-up of the classical
  argument: complemented embeddings and the Pełczyński decomposition method (`Complemented.lean`,
  `Decomposition.lean`), the `c₀` calculus (`C0Sum.lean`, `OnePointProduct.lean`), functoriality
  of `C(K)` (`ContinuousFunctions.lean`), a Dugundji-type extension operator
  (`ExtensionOperator.lean`) and Miljutin's averaging operator built from redundant binary
  expansions with digits `{0, 1, 2}` (`MilutinDigits.lean`, `MilutinStages.lean`,
  `MilutinAveraging.lean`). `Theorems/CountableMetrizableTotallyDisconnected.lean` shows countable
  metrizable spaces are totally disconnected.
- `TopologyByExample/Theorems/GridProperties.lean`: the definitions of the grid's later properties
  that Mathlib lacks (functionally Hausdorff, semiregular, pseudocompact, locally relatively
  compact, countably paracompact, ultraconnected, strongly connected, totally path disconnected,
  scattered; secondary: has an isolated point, sequentially discrete), regular open sets, the values
  on spaces with at most one point and on indiscrete spaces, and the tactic `subsingleton_space`.
- `TopologyByExample/Theorems/SeparationVariants.lean`: functional Hausdorffness and
  semiregularity among the separation axioms (completely regular T₀ ⇒ functionally Hausdorff ⇒ T₂½;
  regular ⇒ semiregular; hyperconnected semiregular spaces are indiscrete) and under the separation
  quotient.
- `TopologyByExample/Theorems/CompactnessVariants.lean`: limit point compactness,
  pseudocompactness, local relative compactness and σ-local compactness: countably compact ⇒
  pseudocompact; T₁ limit point compact ⇒ countably compact; normal pseudocompact ⇒ limit point
  compact; an infinite closed set of isolated points prevents pseudocompactness; local relative
  compactness against weak local compactness (equal under R₁).
- `TopologyByExample/Theorems/Paracompactness.lean`: paracompactness and countable
  paracompactness: compact and metrizable spaces are paracompact; regular Lindelöf ⇒ paracompact;
  Lindelöf countably paracompact ⇒ paracompact; paracompact countably compact ⇒ compact;
  paracompact ccc ⇒ Lindelöf; one direction of Ishikawa's characterisation; Jones's lemma for
  countable paracompactness; a countably compact closed set with isolated points elsewhere gives
  countable paracompactness; closed subspaces.
- `TopologyByExample/Theorems/Category.lean`: complete metrizability, Baire spaces and second
  category: weakly locally compact metrizable ⇒ completely metrizable; countably compact regular
  ⇒ Baire; Baire spaces from finer topologies, from dense open Baire subspaces and from a point
  whose closure is everything; an isolated point gives second category; a countable
  T₁ space of second category has an isolated point; the empty space is meagre in itself, the
  one-point space is not.
- `TopologyByExample/Theorems/ConnectednessExtremes.lean`: hyperconnected, ultraconnected and
  strongly connected spaces: hyperconnected or ultraconnected ⇒ strongly connected ⇒ connected and
  pseudocompact; hyperconnected ⇒ ccc and extremally disconnected; ultraconnected ⇒ path connected,
  normal and limit point compact; normal strongly connected ⇒ ultraconnected; the separation axioms
  collapse them to indiscreteness or at most one point.
- `TopologyByExample/Theorems/Disconnectedness.lean`: discrete, scattered, extremally disconnected
  and totally path disconnected spaces: scattered ⇒ T₀; scattered T₁ ⇒ totally disconnected;
  hereditarily Lindelöf scattered ⇒ countable; totally disconnected ⇒ totally path disconnected ⇒
  T₁; extremally disconnected Hausdorff spaces have no nontrivial convergent sequences.
- `TopologyByExample/Theorems/CountableExtent.lean`: countable extent (every uncountable set has
  an accumulation point; equivalently, closed discrete sets are countable); Lindelöf spaces have
  it; a discrete space with countable extent is countable.
- `TopologyByExample/Theorems/Indiscrete.lean`: indiscrete spaces are perfectly normal and
  preconnected, and not T₀ with two points; their open sets, and every map into one is continuous
  and every filter converges to every point.
- `TopologyByExample/Theorems/NyikosPower.lean`: the countable power of a first countable,
  separable, countably compact, noncompact Hausdorff space is again one, and is not weakly
  locally compact.
- `TopologyByExample/Theorems/OmegaBounded.lean`: ω-bounded spaces (stated as
  `∀ s : Set X, s.Countable → IsCompact (closure s)`) are countably compact; products of
  ω-bounded spaces are ω-bounded; a linear order with a least element, closed rays and compact
  closed intervals whose countable sets are bounded above is ω-bounded.
- `TopologyByExample/Theorems/OrdConnectedCofinal.lean`: first countability of order-connected
  subsets of linear orders with countable cofinal and coinitial sets.
- `TopologyByExample/Theorems/OrderEndpoints.lean`: in a separable densely ordered space only
  countably many points outside a set are one-sided endpoints of intervals inside it.
- `TopologyByExample/Theorems/OrderJumps.lean`: the two sides of a jump `c ⋖ d` are clopen in
  the order topology, so a linear order with jumps between any two points is totally separated.
- `TopologyByExample/Theorems/OrderTopology.lean`: linearly orderable and completely linearly
  orderable spaces; first countability criteria for order topologies (including
  `firstCountableTopology_of_countable_Iio`, for orders with successors and countable initial
  segments, such as `ω₁`); countable covers by half-open intervals.
- `TopologyByExample/Theorems/ProdLex.lean`: lexicographic products `α ×ₗ β` of linear orders:
  every subset of a product of complete linear orders has a least upper bound and a greatest
  lower bound (`ProdLex.exists_isLUB_and_exists_isGLB`), so the product is a complete linear
  order; first countability of the order topology; failure of the countable chain condition and
  of separability when `α` is uncountable.
- `TopologyByExample/Theorems/SecondCountable.lean`: the topology generated by two second
  countable topologies on the same type is second countable.
- `TopologyByExample/Theorems/SeparationQuotient.lean`: the separation (T₀) quotient inherits
  first countability, separability and countable compactness; a space is compact, or normal, if
  and only if its separation quotient is (`SeparationQuotient.compactSpace_iff`,
  `SeparationQuotient.normalSpace_iff`); a regular space that is not normal is not compact
  (`TopologyByExample.not_compactSpace_of_not_normalSpace`).
- `TopologyByExample/Theorems/Separation.lean`: implications between the separation axioms that
  Mathlib proves only anonymously or through chains (T₁, regular, perfectly normal ⇒ R₀; T₀ ∧
  regular ⇒ T₂½; totally separated ⇒ T₂½; Urysohn's lemma in unbundled forms); regular hereditarily Lindelöf ⇒ perfectly
  normal; Lindelöf perfectly normal ⇒ hereditarily Lindelöf ⇒ ccc; countable normal T₁ ⇒
  perfectly normal; regular weakly locally compact ⇒ completely regular; perfectly normal with a
  countably compact or weakly locally compact neighbourhood of each point ⇒ first countable;
  normality from a continuous map into a normal space (so retracts of normal spaces are normal);
  Jones's lemma for completely normal separable spaces.
- `TopologyByExample/Theorems/SeqCompactProduct.lean`: countable products of sequentially
  compact spaces are sequentially compact (the diagonal argument); binary products too.
- `TopologyByExample/Theorems/Towers.lean`: almost inclusion `s ⊆* t` and towers on `ℕ`
  (`IsTower`): the diagonal lemma (countable directed almost decreasing families have infinite
  pseudo-intersections), countable sets of indices of a tower are bounded, restriction along
  cofinal maps.
- `TopologyByExample/Theorems/WellOrder.lean`: in a well order every nonempty bounded-above set
  has a least upper bound and every nonempty set a greatest lower bound; successors are isolated;
  a well order without maximum whose countable sets are bounded is not perfectly normal.
- `TopologyByExample/Theorems/WithTopology.lean`: `Countable` and `Nontrivial` instances for
  Mathlib's `WithTopology X t`.
- `TopologyByExample/Theorems/SmallClasses.lean`: almost discrete, hereditarily connected and
  anticompact spaces (with Mathlib's Alexandrov spaces): their implications (among them: first
  countable almost discrete T₁ ⇒ completely metrizable; almost discrete and not semiregular ⇒
  extremally disconnected; completely normal hyperconnected ⇒ hereditarily connected), invariance
  under homeomorphism, and the tactics `nonempty_of_literal` and `nontrivial_of_literal` used by the
  side conditions.
- `TopologyByExample/Theorems/OnePointCompactification.lean`: points all of whose neighbourhoods
  are dense (continuous maps to Hausdorff spaces are constant; not semiregular); when the
  one-point compactification is connected; the one-point compactification of a first countable
  space is sequentially compact.
- `TopologyByExample/Theorems/OnePointWithTop.lean`: the one-point compactification of a well
  order `W`, or of a conditionally complete linear order with a least element, is `WithTop W`.
- `TopologyByExample/Theorems/AlexandrovSpaces.lean`: Alexandrov spaces and upper and lower set
  topologies: scatteredness, T₀, finiteness of compact sets; a topology generated by a point-finite
  family is Alexandrov; a second countable Alexandrov T₀ space is countable.
- `TopologyByExample/Theorems/OrderIntervals.lean`: a closed interval of a conditionally complete
  linear order with a countable order-dense subset is order-isomorphic and homeomorphic to
  `[0, 1]`; path connectedness and first countability from such sets; conditionally complete
  linear orders from least upper bounds; further facts about order topologies.
- `TopologyByExample/Theorems/LexicographicSum.lean`: least upper bounds and countable order-dense
  sets in lexicographic sums `α ⊕ₗ β`.
- `TopologyByExample/Theorems/LinesWithOrigins.lean`: `WithOrigins X p I`, `X` with the point `p`
  replaced by one origin for each `i : I`, and the family of lines with several origins
  (`LineWithOrigins I`).
- `TopologyByExample/Theorems/CocountableTopology.lean`: the cocountable topology
  `CocountableTopology X` on any type, and its theory on an uncountable set.
- `TopologyByExample/Theorems/ParticularPointTopologies.lean`,
  `TopologyByExample/Theorems/ExcludedPointTopologies.lean`,
  `TopologyByExample/Theorems/FortSpaces.lean`,
  `TopologyByExample/Theorems/FortissimoSpaces.lean`,
  `TopologyByExample/Theorems/CountableOrdinalSpaces.lean`,
  `TopologyByExample/Theorems/RightOrderTopologies.lean`: the theory of the families of particular
  point topologies (`ClosedExtension X` for discrete `X`), excluded point topologies
  (`OpenExtension X`), Fort spaces (`OnePoint X`, with the countable one homeomorphic to
  `ω + 1`), Fortissimo spaces, ordinal spaces `Set.Iio α` and right order topologies
  (`Topology.WithUpper X`).
- `TopologyByExample/Theorems/RightOrderLeftRay.lean`: the left ray topology on `ω₁` is the right
  order topology of `ω₁` reversed.
- `TopologyByExample/Axioms/TowerNumber.lean`: the tower number `𝔱` (`towerNumber`, with the
  ordinal `towerLength`): `ℵ₁ ≤ 𝔱 ≤ 𝔠`, `𝔱` is regular, and the continuum hypothesis implies
  `𝔱 = ℵ₁`. The axiom `𝔱 = ℵ₁` is stated as `towerNumber = Cardinal.aleph 1`.
- Batch 3 of grid completion, `TopologyByExample/Theorems/`: `Submetrizable.lean` (submetrizable
  spaces are functionally Hausdorff), `ClosedDiscreteContinuum.lean` (Jones's lemma for a closed
  discrete set of cardinality `𝔠`), `Dowker.lean` (Ishikawa's characterisation; perfectly normal
  spaces are countably paracompact), `OrderSeqCompact.lean` (countably compact linearly ordered
  spaces are sequentially compact), `CompletelyMetrizableUnion.lean` (completely metrizable
  subspaces and unions), `ClosuresMeet.lean` (closures of nonempty open sets meet),
  `DeletedProduct.lean` (the planks are neither normal nor countably paracompact),
  `CollapseQuotient.lean` (collapsing a closed set to a point), `SeparatedSets.lean` (uniformly
  separated sets in metric spaces), `TwinPoints.lean` (points no regular open set tells apart),
  `PlaneBaire.lean` (topologies on the plane between the Euclidean and the cross topology are
  Baire), `ExtremallyDisconnectedDense.lean` (dense subspaces of extremally disconnected spaces),
  `OnePointCompletelyNormal.lean` (complete normality of a one-point compactification),
  `ClosedRayTopologies.lean` (the family of closed-ray topologies). `Operators/OpenExtension.lean`
  gained `OpenExtension.not_isMeagre_univ`, `Operators/ProductTransfers.lean` Lindelöf times compact
  and the Lindelöf and extremally disconnected factors of a product, and `Theorems/Category.lean`
  `baireSpace_of_dense`.
- `TopologyByExample/Wip/`: a holding directory for files of a study
  still being written. They are not imported by the library root, so `lake build` does not build
  them, and the site does not present them among the library's pages. A file leaves `Wip/` (by
  `git mv`) when its study is integrated, and the directory is removed when empty. At present it
  holds ongoing proofs outside the published library.

- `TopologyByExample/Theorems/ChartCardinality.lean`: the three additional book-chart
  cardinality predicates, basic implications and homeomorphism invariance.

- `TopologyByExample/Theorems/ArcConnectedness.lean`: arc connectedness and local arc
  connectedness without separation assumptions, invariance and basic implications.

- `TopologyByExample/Theorems/ArcIndiscreteProduct.lean`: injective paths in products
  of path-connected spaces with indiscrete spaces of cardinality at least continuum.

- `TopologyByExample/Theorems/UltraconnectedArcProduct.lean`: arc connectedness of
  products with a nontrivial arc-connected and an ultraconnected factor.

- `TopologyByExample/Theorems/ClosedExtensionObstructions.lean`: arc and local arc
  obstructions for closed extensions, and biconnectedness reflection.

- `TopologyByExample/Theorems/OpenExtensionArcs.lean`: preservation of arc
  connectedness by open extensions and the local arc-connectedness criterion.

- `TopologyByExample/Theorems/DispersionPoint.lean`: biconnectedness, dispersion
  points, homeomorphism invariance and elementary implications.

- `TopologyByExample/Theorems/IndiscreteCardinality.lean`: countability and cardinality
  of the indiscrete source representatives.

- `TopologyByExample/Theorems/ArcConnectedExamples.lean`: convex sets are arc
  connected, normed spaces are locally arc connected, and countability obstructs arcs.

- `TopologyByExample/Theorems/SigmaLocallyFiniteBase.lean`: sigma-locally finite
  bases, subspace inheritance, invariance and countability implications.

- `TopologyByExample/Theorems/CardinalitySpaceCoverage.lean`: countability and
  uncountability proofs for further source-space witnesses.

- `TopologyByExample/Theorems/Metacompactness.lean`: point-finite covering properties,
  inheritance and compactness/Lindelöf criteria.
- `TopologyByExample/Theorems/FullNormality.lean`: open point-star refinements,
  normal paracompact sufficient condition and fully normal conjunction.

- `TopologyByExample/Theorems/RightOrderSourceRepresentatives.lean`: distinct
  real, rational and concatenated-order witnesses for the source right-order spaces.

- `TopologyByExample/Theorems/CardinalityBounds.lean`: cardinal bounds for
  second-countable T0 and separable Hausdorff spaces.

- `TopologyByExample/Spaces/NestedIntervalContinuum.lean`: the classical interval
  presentation, its product homeomorphism, and continuum cardinality.

- `TopologyByExample/Spaces/DeletedIntegerContinuum.lean`: the deleted-integer
  presentation, product homeomorphism and continuum cardinality.

- `TopologyByExample/Theorems/CardinalityTransfers.lean`: cardinal upper bounds
  for standard constructions and the first uncountable ordinal.
- `TopologyByExample/Theorems/DispersionExamples.lean`: dispersion points and
  biconnectedness obstructions for finite spaces, ordered spaces and the fan.

- `TopologyByExample/Theorems/MetricSigmaBasis.lean`: sigma-locally finite bases
  for metrizable spaces via locally finite refinements of small balls.
- `TopologyByExample/Spaces/DiscreteSourceCardinalities.lean`: discrete power sets
  and successors of countable limit ordinals, with their precise cardinalities.

- `TopologyByExample/Theorems/ArcTransfers.lean`: products and countable powers
  preserve arc connectedness; binary products preserve local arc connectedness.

- `TopologyByExample/Theorems/DensePointMetacompact.lean`: a common point in
  nonempty open sets forces a metacompact space to be compact; particular-point consequences.

## Licence

Apache-2.0; see [`../LICENSING.md`](../LICENSING.md) and [`../LICENSE`](../LICENSE).

- `TopologyByExample/Theorems/RealCardinalities.lean`: continuum cardinality of real
  lines and planes with different topologies, and finite point adjunctions.

- `TopologyByExample/Spaces/WheelWithoutHub.lean`: the punctured wheel topology,
  a closed complete-metric model, local path connectedness and its closed discrete circles.

- `TopologyByExample/Theorems/CccSigmaLocallyFiniteBase.lean`: a sigma-locally finite
  basis is countable under the countable chain condition or countable compactness.
- `TopologyByExample/Theorems/CountableT1Metacompact.lean`: countable T₁ spaces
  are metacompact, by finite deletion from a chosen open cover.

- `TopologyByExample/Theorems/UpperMetacompactness.lean`: point-finite covers
  in linear upper topologies have finite subcovers, obstructing countable metacompactness.
- `TopologyByExample/Theorems/ChainFullNormality.lean`: a hereditarily connected
  fully T₄ space is compact.
- `TopologyByExample/Spaces/LongSpaceCardinalities.lean`: continuum cardinalities
  of the long ray, open long ray, long line and their point adjunctions.

- `TopologyByExample/Spaces/FortissimoCardinalities.lean`: separate aleph-one
  and aleph-two fortissimo representatives and their cardinal comparisons.

- `TopologyByExample/Theorems/CountablyCompactFullNormality.lean`: countably
  compact fully T₄ spaces are compact, using point-star refinements and cluster points.
- `TopologyByExample/Spaces/PowerCardinalities.lean`: continuum cardinalities
  for countable powers of infinite sets of size at most continuum and the double arrow.

- `TopologyByExample/Theorems/ArcPathTools.lean`: circle arcs, injective path
  concatenation and arc-connected section/fibre constructions.
- `TopologyByExample/Spaces/WheelAdditionalProperties.lean`: arc and local arc
  connectedness of the wheel, and its failure of biconnectedness.
- `TopologyByExample/Theorems/LocalArcCardinality.lean`: locally arc-connected
  spaces smaller than continuum are discrete.

- `TopologyByExample/Spaces/MysiorPlane.lean`: the displaced-spoke topology of the
  Mysior plane, including zero dimensionality and its covering and local properties.
- `TopologyByExample/Spaces/MysiorPlaneCovering.lean`: closures of neighbourhoods
  of dense axis subsets, nonnormality and failure of countable paracompactness.

- `TopologyByExample/Theorems/FullNormalityTransfers.lean`: fully T₄ inheritance
  under closed embeddings and retracts, and obstructions on ordinal and divisor spaces.

- `TopologyByExample/Theorems/RegularSigmaBasis.lean`: regular spaces with a
  sigma-locally finite basis are countably paracompact.
- `TopologyByExample/Theorems/RetractMetacompactness.lean`: metacompactness and
  countable metacompactness pass to continuous retracts and nonempty product factors.

- `TopologyByExample/Spaces/DivisorMetacompactness.lean`: the divisor topology
  fails countable metacompactness by finite incidence at the point 2.

- `TopologyByExample/Theorems/ConvexLocalArcs.lean`: local arc connectedness of
  convex subspaces and products, with interval instances.
- `TopologyByExample/Theorems/ArcExampleCoverage.lean`: arcs in cofinite spaces
  of at least continuum cardinality, the circle, indiscrete reals and plane topologies.

- `TopologyByExample/Theorems/PerfectlyNormalSigmaBasis.lean`: regular normal
  spaces with sigma-locally finite bases are perfectly normal.
- `TopologyByExample/Theorems/SigmaBasisProduct.lean`: binary products preserve
  sigma-locally finite bases.
- `TopologyByExample/Spaces/OpenLongRaySigmaBasis.lean`: closed tails of the
  open long ray have no sigma-locally finite base.

- `TopologyByExample/Theorems/DispersionCriteria.lean`: a T₁ space with a
  dispersion point is totally path disconnected.
- `TopologyByExample/Theorems/ExtensionDispersion.lean`: open and closed
  extensions have dispersion points precisely when the ordinary space is totally disconnected.

- `TopologyByExample/Theorems/BiconnectedObstructions.lean`: disjoint connected
  subsets, injective paths and locally connected maps in biconnected spaces.

- `TopologyByExample/Theorems/HereditarilyConnectedDispersion.lean`: exact finite
  cardinality criteria for biconnectedness and dispersion points in hereditarily connected spaces.
- `TopologyByExample/Theorems/BiconnectedProducts.lean`: a biconnected product has a subsingleton factor.
- `TopologyByExample/Theorems/ComplementTopologyDispersion.lean`: connected partitions
  for cofinite, cocountable and free-ultrafilter topologies.
- `TopologyByExample/Theorems/OnePointDispersion.lean`: dispersion at infinity in a
  connected one-point compactification of a totally disconnected space.
- `TopologyByExample/Theorems/CardinalityBoundCoverage.lean`: cardinal bounds for
  retopologized real and ordinal carriers and exact cardinalities of two squares.
- `TopologyByExample/Theorems/DenseTraceBiconnected.lean`: connected open intervals
  in dense-trace refinements of the real line, obstructing biconnectedness.
- `TopologyByExample/Spaces/Ellentuck.lean`: infinite subsets of the natural numbers,
  with equivalent finite-stem and initial-segment bases, first countability, a clopen
  base, no isolated points and continuum cardinality.
- `TopologyByExample/Spaces/EllentuckAlmostDisjoint.lean`: binary branches give a
  disjoint uncountable family of open sets.
- `TopologyByExample/Spaces/EllentuckCompactness.lean`: compactness obstructions
  and the unbounded continuous minimum function.
- `TopologyByExample/Spaces/EllentuckNormality.lean`: a closed separable subspace
  with continuum closed discrete subset excludes normality and countable paracompactness.
- `TopologyByExample/Spaces/EllentuckBaire.lean`: increasing finite stems and
  decreasing infinite reservoirs prove the Baire property by fusion.
- `TopologyByExample/Spaces/LexicographicIntegerOmegaOne.lean`: integer functions
  on the countable ordinals with lexicographic order topology; clopen cylinders,
  paracompactness, Baire fusion, anticompactness and cardinality two to aleph-one.
- `TopologyByExample/Theorems/MultipleOriginArcs.lean` and `DoubledCircleArcs.lean`:
  local arcs under multiplying a point, the line obstruction and the doubled-circle arc.
- `TopologyByExample/Spaces/LeftRayOmegaPlusOne.lean`: the infinite ordinal witness
  distinct from the three-point right-order example.
- `TopologyByExample/Theorems/RealLineBiconnectedObstruction.lean` and
  `SpecializationPairs.lean`: obstructions from real-line injections and comparable pairs.
- `TopologyByExample/Theorems/OverlappingIntervalArcs.lean`: global and local arcs.
- `TopologyByExample/Theorems/CountableComplementExtensionBiconnected.lean`,
  `IrrationalSlopeBiconnected.lean`, `PrimeIdealBiconnected.lean` and
  `ArithmeticProgressionBiconnected.lean`: the remaining connected-partition obstructions.
- `TopologyByExample/Theorems/SigmaCompactMetacompact.lean` and
  `HyperconnectedMetacompact.lean`: countable closed compact covers and
  nonmeagre hyperconnected spaces supply covering criteria.
- `TopologyByExample/Theorems/PerfectMetacompact.lean`,
  `ClosedDiscreteMetacompactExamples.lean`, `LocallyCompactRemainderMetacompact.lean`
  and `UpperPlaneMetacompactExamples.lean`: countable metacompactness from closed
  G-delta sets and closed discrete remainders, with applications.
- `TopologyByExample/Theorems/OpenLongRayMetacompact.lean`: a closed tail obstructs
  metacompactness of the open long ray.

`Theorems/ArcScattered.lean` proves that arc-connected scattered spaces have at most one point,
and that locally arc-connected scattered spaces are discrete.

`Theorems/LocalArcBasics.lean` proves inheritance of local arc connectedness
along open embeddings, its equivalence on a sum with the two summands, and
arc connectedness of indiscrete locally arc-connected spaces.
- `TopologyByExample/Theorems/ConnectedCardinality.lean`: connected spaces smaller
  than continuum have only constant continuous real-valued functions.
- `TopologyByExample/Theorems/ExactCardinalityTransfers.lean`: exact-continuum and
  smaller-than-continuum cardinalities under finite sums, products and extensions.
- `TopologyByExample/Spaces/DieudonnePlankCardinality.lean`: the exact aleph-one
  source representative, its non-complete-normality and CH cardinality cases.
- `TopologyByExample/Theorems/OrdinalCardinalities.lean`: exact aleph-one sizes
  and CH comparisons for ordinal representatives and deleted planks.
- `TopologyByExample/Theorems/CardinalArithmeticCases.lean`: cardinal-comparison
  hypotheses for the ordinal integer power and aleph-two Fortissimo witness,
  including their relations to CH; no additional Lean axioms are declared.
- `TopologyByExample/Theorems/CountablyMetacompactDecreasing.lean`,
  `PointedIrrationalMetacompact.lean` and `EverywhereDoubledMetacompact.lean`:
  decreasing closed sets and Baire arguments obstruct countable metacompactness.
- `TopologyByExample/Theorems/OriginsMetacompact.lean` and
  `InterlockingMetacompact.lean`: countable metacompactness with arbitrary origins
  and a fixed point-finite refinement in the interlocking interval topology.
- `TopologyByExample/Theorems/ArcJoining.lean` and `CombBroomArcs.lean`: joining
  arcs in Hausdorff spaces, local-to-global arc connectedness, star-convex sets,
  the comb and closed broom.
- `TopologyByExample/Theorems/ArcSubspaceTools.lean`, `DoubleOriginPlaneArcs.lean`,
  `DeletedDiscArcs.lean`, `HalfDiscArcs.lean` and `ButterflyArcs.lean`: local arcs
  in open charts and the modified plane topologies.
- `TopologyByExample/Theorems/CoordinateCardinalities.lean`: continuum-sized
  carriers with real coordinates, quotients and multiple origins.
- `TopologyByExample/Theorems/OrdinalCardinalityRemainder.lean`: four further
  aleph-one computations and their CH comparisons.
- `TopologyByExample/Theorems/ResidualContinuumCardinalities.lean`: the bouquet,
  nested rectangles, the Franklin–Rajagopalan cardinality and its countable power.

`Theorems/RightRayArcs.lean` proves arc and local arc connectedness of the real-line representative with the right-ray topology.

`Theorems/BiconnectedT0.lean` proves that infinite biconnected spaces are T₀, using inseparable-point retractions and connected complements.

`Theorems/BiconnectedStrong.lean` proves that locally connected or path-connected biconnected spaces are strongly connected.
- `TopologyByExample/Theorems/LongOrderArcs.lean` and `ManifoldArcs.lean`: local
  arcs in long orders, the sphere and the real projective plane.
- `TopologyByExample/Theorems/ChartedParacompact.lean` proves hereditary paracompactness
  for σ-compact Hausdorff spaces with locally compact second-countable chart models.
- `TopologyByExample/Theorems/OrdinalRayArcs.lean` and `RealRayArcs.lean`: countable
  path images obstruct ordinal arcs; real intervals retain injective paths.
- `TopologyByExample/Theorems/TangentDiscArcs.lean`: local arcs in the Niemytzki
  and rational tangent-disc planes.
- `TopologyByExample/Theorems/FinalTopologyArcs.lean`, `EverywhereDoubledArcs.lean`
  and `IndiscreteFactorArcs.lean`: locally injective final topologies and the
  contrasting arc behaviour of two doubled real lines. The indiscrete-factor
  module also gives arc and local-arc product transfers in both factor orders,
  and shows that nonempty open sets in nontrivial arc-connected spaces have
  at least two points.
- `TopologyByExample/Theorems/SumLocalArcs.lean`, `RadialMetricArcs.lean` and
  `EarringArcs.lean`: local arcs in sums, the radial metric and Hawaiian earring.
- `TopologyByExample/Theorems/DeletedAlmostDiscreteMetacompact.lean`,
  `DeletedTychonoffMetacompact.lean`, `ThomasMetacompact.lean` and
  `AlexandroffMetacompact.lean`: point-finite refinements and closed ordinal
  obstructions in the plank examples.
- `TopologyByExample/Theorems/OpenPartMetacompact.lean` and
  `DeletedTychonoffCountablyMetacompact.lean`: countable metacompactness from an
  open part with countably compact complement, applied to the deleted plank.
- `TopologyByExample/Theorems/CountableComplementMetacompact.lean`: a Baire
  obstruction to countable metacompactness in the countable-complement extension.
- `TopologyByExample/Theorems/OpenPartCompactMetacompact.lean` and
  `CocountablePointMetacompact.lean`: metacompactness from an open part and compact
  complement, applied to the real line with a cocountable point.
- `TopologyByExample/Theorems/OpenFamilyMetacompact.lean` and
  `MetricOpenExtensionMetacompact.lean`: declaring one subset open preserves
  metacompactness of hereditarily metacompact spaces, with metric and double-arrow
  applications.

`Theorems/UltraconnectedDispersion.lean` proves compactness of ultraconnected spaces with a dispersion point.
- `TopologyByExample/Theorems/ArcObstructions.lean`: regular path-connected locally arc-connected spaces and ultraconnected locally arc-connected spaces are arc connected.
- `TopologyByExample/Theorems/UltraconnectedBiconnected.lean`: ultraconnected biconnected spaces without a dispersion point have at most three points and are therefore finite and completely normal.
- `TopologyByExample/Theorems/UniformConeTransfers.lean`: closed-base reflections, separation, unconditional arc connectedness, local path and arc connectedness, and non-biconnectedness for the uniform-height cone.
- `TopologyByExample/Theorems/PathlessConeTransfers.lean`: closed-base reflections, separation, local connectedness, and countable metacompactness for the uniform cone with lexicographic height.
- `TopologyByExample/Theorems/ProductTransfersExtra.lean`: symmetric compact-metric product normality and local arc connectedness of products of nontrivial connected T₁ locally arc-connected spaces with indiscrete spaces.
- `TopologyByExample/Theorems/SpecializingArcEndpoints.lean`: changing endpoints
  by specialization, applied to the interlocking and nested interval topologies.
- `TopologyByExample/Theorems/SimplifiedArensArcs.lean` and
  `CompactComplementLocalArcs.lean`: arc-connected neighbourhoods in the
  simplified Arens square and compact-complement real line.
- `TopologyByExample/Theorems/SquareConeArcs.lean` and `SineCurveArcs.lean`:
  global arcs in the two squares, extended sine curve and Warsaw circle.
- `TopologyByExample/Theorems/CwManifold.lean` supplies a fixed-dimensional
  manifold structure for compact homogeneous CW complexes. The companion
  modules ending in `Classes` and `Orientation` prove top homology nonvanishing
  modulo two and, when first integral homology vanishes, over every field.
  `CwManifoldMonodromy` supplies the section theorem for abelian coverings.
  `CwManifoldAcyclic` and `CwManifoldRational` give the acyclicity obstructions.
- `TopologyByExample/Theorems/CountableRemainderMetacompact.lean`,
  `DeletedRadiusMetacompact.lean` and `DeletedDiameterMetacompact.lean`: point-finite
  refinements with countable or closed discrete remainders in modified planes.
- `TopologyByExample/Theorems/AlexandroffCountablyMetacompact.lean`,
  `EllentuckMetacompact.lean` and `MysiorMetacompact.lean`: covering properties
  of the Alexandroff plank, Ellentuck topology and Mysior space.
- `TopologyByExample/Theorems/UltrafilterCardinalities.lean` and
  `FanCardinality.lean`: exact cardinalities of ultrafilter spaces and the
  punctured Knaster–Kuratowski fan.
- `TopologyByExample/Theorems/GraphApproxLimit.lean` and
  `GraphApproxTransfer.lean` give uniform approximation through late
  stages of inverse sequences and transfer fibre bounds to the limit.
  The companion modules culminating in `GraphApproxParity.lean` and
  `GraphApproxCollision.lean` pass from open star covers to marked walks,
  recover vertex marks and bound the fibres of maps from a four-od into a triod.
- `TopologyByExample/Theorems/TowerCardinalityCases.lean`: tower-sized spaces
  and conditional comparisons with the continuum.
- `TopologyByExample/Theorems/MarkovFree.lean` and its companions
  `MarkovFreeSeparation.lean` and `MarkovFreeGenerators.lean` prove the Markov
  universal properties on Tychonoff spaces, with closed generator embeddings
  and compact word stages for compact spaces.
- `TopologyByExample/Theorems/ManyOriginsCardinality.lean`: the line with
  a power set of real numbers indexing its origins.

`Theorems/PathDispersion.lean` proves the specialization dichotomy at a dispersion point in a path-connected space.
- `TopologyByExample/Theorems/OpenRefinementMetacompact.lean` and
  `MichaelProductMetacompact.lean`: refining an open metacompact part, with
  the Michael line times the Baire space as an application.
- `TopologyByExample/Theorems/KatetovMetacompact.lean`: countable
  metacompactness of the Katětov subspace for any free ultrafilter parameter.
- `TopologyByExample/Theorems/CountableExtentEmbeddings.lean` and
  `CountableExtentCover.lean`: closed subspaces and countable covers by countably
  compact sets, with negative cases for particular-point and Ellentuck spaces.
- `TopologyByExample/Theorems/DiscreteExtentExamples.lean`: uncountable closed
  discrete subsets of the Baire space of weight continuum and the product of
  the rationals with the discrete reals.

- `TopologyByExample/Theorems/SumCountablyMetacompact.lean`: countable metacompactness
  of a disjoint sum if and only if both summands are countably metacompact.

- `TopologyByExample/Theorems/NormalCountablyMetacompact.lean`: normal countably
  metacompact spaces are countably paracompact, by shrinking open supersets of
  decreasing closed sets.
- `TopologyByExample/Theorems/OrderCountablyMetacompact.lean`: a space in which
  increasing countable open covers shrink to closed covers is countably
  metacompact; linearly ordered spaces have such shrinkings, so they are
  countably metacompact and countably paracompact.
- `TopologyByExample/Theorems/CompletelyNormalCoherent.lean`: a space in which
  points without disjoint neighbourhoods are comparable in the specialisation
  preorder is coherent; in particular completely normal spaces (with no
  separation axiom) and R₁ spaces are coherent.
- `TopologyByExample/Theorems/SmallCardinalityLargeWeight.lean`: a space with fewer
  than continuum many points and no base of at most continuum many sets exists
  exactly when some cardinal `κ < 𝔠` has `𝔠 < 2 ^ κ`; the example is an independent
  family of `2 ^ κ` sets on `κ` points, taken as a subbase.
- `TopologyByExample/Theorems/CountableExtentRemainders.lean`,
  `CountableExtentSum.lean` and `PositiveExtentExamples.lean`: Lindelöf remainders,
  disjoint sums and positive extent results for long rays and planks.
- `TopologyByExample/Theorems/PlankDiscreteEdges.lean` and
  `MichaelProductDiscreteGraph.lean`: closed discrete edges and an injective
  binary Engel subgraph, completing the countable-extent obstructions.

- `TopologyByExample/Theorems/LocallyConnectedZeroDimensional.lean`: open sets
  are closed in locally connected zero-dimensional spaces, giving perfect normality.
- `TopologyByExample/Theorems/CWSubmetrizable.lean`: every CW-complex is
  submetrizable, by a continuous injection into a normed space built by recursion
  on the dimension of the cells.
- Compact connected CW-complexes: general results.
  - `TopologyByExample/Theorems/OrderRealizationCW.lean`: the geometric realization of a finite
    poset (`McCord.Realization`) is a finite CW-complex, one cell per chain.
  - `TopologyByExample/Theorems/OrderRealizationOrbits.lean`: such a realization has finitely
    many homeomorphism orbits, each point reached from one of finitely many representatives by
    an isotopy starting at the identity.
  - `TopologyByExample/Theorems/CWSphereGadgets.lean`: finite isotopy representatives,
    stabilizer orbits of products `B × M`, homology of products with spheres, and the profile
    of a space homotopy equivalent to a product.
  - `TopologyByExample/Theorems/CWAcyclicProducts.lean`: Mayer–Vietoris in degree one, the
    homology of `ℂP² × B` for acyclic `B`, the fixed-point property of `ℂP² × B` for rationally
    acyclic compact CW-complexes `B` (Lefschetz number `1 + d + d²`), and motions of `ℂP²`.
  - `TopologyByExample/Theorems/RationalProducts.lean`: rational acyclicity from Mayer–Vietoris
    covers; `ℝP² × Y` and `ΣX × Y` are rationally acyclic for rationally acyclic `Y`.
  - `TopologyByExample/Theorems/HSpaceTransfer.lean`: retractions onto a point, transfer of an
    H-space structure without homogeneity, and Euclidean charts at every point of `ΣℝP²`.
  - `TopologyByExample/Theorems/WedgeHomology.lean`: fundamental groups of retracts,
    Mayer–Vietoris for one-point unions (`WedgeAt`), arcs and stabilizer orbits at the joining
    point, torsion-free homology of a wedge, and the compact CW-complex `(K ∨ K) ∨ ΣℝP²`.
- Compact connected CW-complexes: spaces built from mapping cylinders, attached arcs and
  products with spheres over the bases above.
  - `TopologyByExample/Spaces/CWGadgetVariants.lean`: free motions of spheres and groups, and
    these constructions on ten products of graphs, surfaces, projective spaces and spheres.
  - `TopologyByExample/Spaces/CWComplexPlaneWitnesses.lean`: `ℂP²` with an attached arc and with
    an oscillating cylinder; the fixed-point property of the oscillating cylinder.
  - `TopologyByExample/Spaces/IcosahedralComplexCW.lean`: the acyclic binary icosahedral
    2-complex `K` and `K ∨ K` as compact CW-complexes, and the oscillating cylinder attached
    to the prisms `I × K` and `I × (K ∨ K)`.
  - `TopologyByExample/Spaces/IcosahedralSphereGadgets.lean`: `K × Sᵐ` and `(K ∨ K) × Sᵐ`.
  - `TopologyByExample/Spaces/SuspensionSphereGadgets.lean`: `ΣℝP² × S²`, `ΣℝP² × S³`,
    `S¹ × ΣℝP² × S²`, figure-eight `× ΣℝP² × S²` and `ℝP² × K × Sᵐ`.
  - `TopologyByExample/Spaces/AcyclicProductGadgets.lean`: `K × ℂP²`, `(K ∨ K) × ℂP²`,
    `ℝP² × ℂP²`, `ΣℝP² × ℂP²` and `K × ΣℝP² × Sᵐ`.
  - `TopologyByExample/Spaces/ProjectiveWedgeGadgets.lean` and `ProjectiveWedgeStick.lean`:
    `ℝP² ∨ ℝP²`.
  - `TopologyByExample/Spaces/RationalProductGadgets.lean`: `K × ℝP² × ℂP²` and
    `K × ΣℝP² × ℂP²`.
  - `TopologyByExample/Spaces/HSpaceTransferGadgets.lean`: `ΣℝP² × S³` and `S¹ × ΣℝP² × S²`.
  - `TopologyByExample/Spaces/SuspendedWedgeGadgets.lean`: `(K ∨ K) ∨ ΣℝP²`, alone and times
    `ℂP²`, `S²` and `S³`.
  - `TopologyByExample/Spaces/CircleWedgeGadgets.lean`: `S¹ ∨ K` and `(S¹ ∨ K) × S³`.

- `TopologyByExample/Theorems/DispersionT0.lean`: a space with a dispersion
  point that is not T₀ is indiscrete.
- `TopologyByExample/Theorems/BiconnectedWellFiltered.lean`: every biconnected
  space is well-filtered, with no separation axiom assumed. A minimal closed set
  witnessing a failure would carry an ultrafilter of sets with nonempty relative
  interior, generated by a well-ordered decreasing family of compact sets, and no
  such family generates an ultrafilter.
- `TopologyByExample/Theorems/PerfectSecondCountableProduct.lean` and
  `SorgenfreyPerfectPlane.lean`: every closed subset of the Sorgenfrey plane
  is G-delta, hence the plane is countably metacompact.

- `TopologyByExample/Theorems/BiconnectedSmallNormal.lean`: spaces with at most
  two indistinguishability classes are completely normal. Together with the
  three-point bound in `BiconnectedT0.lean`, this settles non-T₀ biconnected spaces.
- `TopologyByExample/Theorems/ContinuousMapSecondCountable.lean` and
  `Spaces/ContinuumCube.lean`: the compact-open countability theorem and the
  continuum cube, with separability and sequential-compactness obstructions.
- `TopologyByExample/Spaces/ContinuumCubeProducts.lean`: closed ordinal embeddings
  and the two nonnormal, countably compact products with the cube.
- `TopologyByExample/Spaces/CofiniteRightRayOmegaOnePlusOne.lean` and
  `Spaces/Gustin.lean`: two additional source spaces and their properties.
- `TopologyByExample/Theorems/PlaneClosedCover.lean`, `DenseGeneralPosition.lean`
  and `RadialCountablyMetacompact.lean`: the radial plane fails countable metacompactness.
- `TopologyByExample/Theorems/EllentuckVanDouwen.lean`: closed embeddings in both
  directions identify the countable-metacompactness question with the one about Ω.

- `TopologyByExample/Spaces/NaturalsContinuumPower.lean`: the continuum power
  of the discrete naturals, its dense subset, Baire property and closed discrete set.
- `TopologyByExample/Theorems/FiniteSupportKernel.lean` and
  `NaturalsPowerMetacompact.lean`: finite-support combinatorics and the obstruction
  to countable metacompactness of uncountable powers of the naturals.
- `TopologyByExample/Spaces/RoyLattice.lean`: Roy's lattice and punctured lattice,
  with the source's positive-level convention, connectedness and separation proofs.
- `TopologyByExample/Spaces/DuncanSpace.lean`, `DuncanFiniteChanges.lean`,
  `DuncanSparse.lean`, `DuncanInsertions.lean`, `DuncanSourceMetric.lean`,
  `DuncanCategory.lean` and `DuncanProperties.lean`: density sequences with the
  exact source-metric neighbourhoods, cardinality and category properties
  (`DuncanFiniteChanges.lean` also holds counting and asymptotic density for sets).
- `TopologyByExample/Theorems/GreedyAverage.lean` and `Spaces/DuncanClopen.lean`:
  running averages of greedy zero-one sequences converge to the targets' limit; points
  of Duncan's space described by their sets of values, and every nonempty clopen set
  contains a point of density one, so the space is not zero-dimensional.
- `TopologyByExample/Spaces/FiniteSupportOrdinalPower.lean`: compact stages,
  ordinal retracts, category and aleph-one cardinality of the finite-support power.

- `TopologyByExample/Theorems/DiscreteNaturalsPower.lean` and
  `Spaces/NaturalsSupercontinuumPower.lean`: Baire and countable-chain-condition
  proofs for arbitrary discrete natural powers, with the power indexed by
  the power set of the continuum.
- `TopologyByExample/Spaces/HartModifiedCocountable.lean`, `HartModifiedSubspaces.lean`
  and `HartModifiedProperties.lean`: the modified cocountable topology, its two
  embedded parts, compact subsets and covering properties.
- `TopologyByExample/Spaces/Gao.lean`: admissible binary words, point closures,
  compact subsets, path obstructions and noncontractibility.

## P-spaces

`Theorems/PSpaces.lean` defines the unbundled P-space property and proves its subspace and quotient permanence, countable-subset and compactness results, zero-dimensionality under regularity, and constancy results for continuous maps.

`Theorems/PSpacesPermanence.lean` proves the neighbourhood-filter characterization, sum and finite-product permanence, the infinite-product obstruction, local-compactness collapse, and the closed-subset, separation and product theorems for Lindelöf P-spaces.

## Realcompactness and products

`Theorems/Realcompact.lean` defines realcompactness by the closed evaluation embedding, proves equivalence with closed embedding into a real power, and establishes closed-subspace and arbitrary-product permanence, compact Hausdorff realcompactness, and compactness of pseudocompact realcompact spaces.

`Theorems/PseudocompactProduct.lean` proves pseudocompactness of a product with a compact factor, in either order and without separation assumptions.

`Theorems/NonRealcompactMeasurable.lean` proves that a class of paracompact Hausdorff spaces containing every discrete space has a member that is not realcompact exactly when some set carries a countably complete ultrafilter that is not principal (a measurable cardinal exists), and applies this to metrizable spaces, completely metrizable spaces, fully normal `T₁` spaces and CW-complexes.

## Maximal almost-disjoint families and Ψ-spaces

`Theorems/AlmostDisjointFamily.lean` proves the Zorn extension theorem and existence of an infinite maximal almost-disjoint family on the naturals. `Spaces/PsiSpace.lean` defines the associated topology and proves its basis, separation, local compactness, countability and scatteredness properties. `Spaces/PsiPseudocompact.lean` proves pseudocompactness from maximality. `Spaces/MADPsiSpace.lean` selects a maximal extension of the binary-branch family, proves continuum cardinality and the countable-compactness, normality, realcompactness and countable-paracompactness obstructions, and supplies the database's chosen Ψ-space.

## The Stone–Čech remainder

`Spaces/StoneCechRemainder.lean` defines the free-ultrafilter subspace of βℕ, proves its clopen classification and finite-difference inclusion criterion, compactness and separation properties, failure of ccc and extremal disconnectedness, absence of isolated points and nontrivial convergent sequences, exact cardinality, and a closed embedding of βℕ yielding failure of complete normality.

`Theorems/StoneCechClosedCopies.lean` proves that every infinite closed subset of βℕ contains a closed copy of βℕ, using disjoint supports and an ultrafilter-map left inverse. It also records the absence of convergent injective sequences and a closed subspace that is not extremally disconnected.

## Misra’s separation examples

`Spaces/MisraE0.lean` constructs the two-sheet Hausdorff semiregular P-space that is not Urysohn. `Spaces/MisraSubspace.lean` defines its closed deleted-sheet subspace, which is totally separated but not semiregular. `Spaces/MisraCardinality.lean` proves both carriers have cardinality aleph one. `Spaces/MisraCountableParacompactness.lean` proves their countable-paracompactness obstructions, and `Spaces/MisraProperties.lean` supplies scatteredness, metacompactness, isolated-point obstructions and the subspace’s failure of extremal disconnectedness.


## The all-pairs Misra limit

`Spaces/MisraAttachment.lean` defines the attachment quotient, proves the E₀ apex-identification lemma, and records an obstruction to the printed sparse attachment induction. `Spaces/MisraAttachmentTopology.lean` proves Hausdorffness, closed old-space embeddings and compatible open extensions. `Spaces/MisraAllPairs.lean` defines the explicitly different all-pairs iteration and its connected P-space limit. `Spaces/MisraLimitTopology.lean` proves Hausdorffness and finite-stage embeddings; `Spaces/MisraLimitCardinality.lean` gives cardinality aleph one; `Spaces/MisraLimitProperties.lean` supplies the Urysohn, countable compactness and ccc obstructions. `Spaces/MisraLimitClosedStages.lean` proves closed nowhere dense stages, meagreness and failure of countable paracompactness. `Spaces/MisraLimitColour.lean` constructs two nondegenerate connected colour classes. `Spaces/MisraLimitRegularOpen.lean` proves semiregularity, and `Spaces/MisraLimitLocalConnectedness.lean` refutes local connectedness. `Spaces/MisraPointFinite.lean` and `Spaces/MisraLimitMetacompactness.lean` construct point-finite refinements for arbitrary open covers.

`Spaces/MisraSparseLimit.lean` models the sparse successor/enumeration iteration separately. It extends a nonconstant continuous Boolean function through all finite stages and the quotient limit, proving failure of connectedness for the stated pattern. Its enumeration edges have the printed orientation; it does not identify this limit with the all-pairs alternative.

## The sparse Misra limit

`Spaces/MisraLimitEnumeration.lean` constructs the increasing enumeration of nonzero countable limit ordinals and checks the ordered enumeration pairs. `Spaces/MisraSparseTopology.lean` proves Hausdorffness and closed finite-stage embeddings; `Spaces/MisraSparseCardinality.lean` proves cardinality aleph one and the compactness and ccc obstructions. `Spaces/MisraSparseCategory.lean` proves nowhere dense stages and meagreness. `Spaces/MisraSparseMetacompactness.lean` constructs point-finite refinements.

`Spaces/MisraSparseMaps.lean` and `Spaces/MisraSparseStageMaps.lean` descend compatible continuous sections from the initial or any later stage. `Spaces/MisraSparseUnbounded.lean` constructs an unbounded continuous real function. `Spaces/MisraSparseLocalConnectedness.lean` refutes local connectedness. `Spaces/MisraSparseRegularOpen.lean` and `Spaces/MisraSparseRefinements.lean` prove semiregularity by clipped tail extensions. `Spaces/MisraSparseStageDisconnectedness.lean`, `Spaces/MisraInvariantNeighbourhoods.lean` and `Spaces/MisraSparseDisconnectedness.lean` prove total disconnectedness using invariant clopen patches and global Boolean separators. `Spaces/MisraEnumeratedLimit.lean` specializes the full profile to the concrete enumeration used by the database entry.

## Gillman–Jerison’s Λ

`Spaces/LambdaProfile.lean` collects the deleted-hull construction and complete profile. `Spaces/GillmanJerisonLambda.lean` defines Λ inside βℝ, its dense real subspace and closed discrete naturals. The `LambdaNaturalHull`, `LambdaCompactification`, `LambdaCompactHulls`, `LambdaPseudocompact` and `LambdaNaturalGDelta` modules prove the hull identification, compactification, pseudocompactness and extension/zero-set contrasts. `LambdaRemainder` and `LambdaRemainderDensity` prove local compactness and the remainder results. `LambdaLargeSubspace` embeds βℕ and proves the cardinality and first-countability obstructions. `LambdaConnectedness`, `LambdaConnectedIntervals`, `LambdaPaths` and `LambdaLocalConnectedness` prove the connectedness profile. `LambdaRemainderDiagonal` and `LambdaMetacompactness` give countable compactness of the retained remainder and countable metacompactness of Λ; `LambdaCovering` refutes countable paracompactness. General supporting results are in `Theorems/PseudocompactCovers.lean`, `Theorems/ClosedCountablyCompactCover.lean` and `Theorems/RealStoneCechSequences.lean`.

## Complete Erdős space

`Spaces/CompleteErdos.lean` constructs the reciprocal-coordinate closed subspace of real ℓ² and proves completeness, total disconnectedness and separability. `ErdosClosure` identifies it with the original positive-reciprocal closure and proves absence of isolated points. `ErdosSquare` supplies the square homeomorphism through norm-bounded coordinate splitting and joining. `ErdosMonotone`, `ErdosBoundaryStep` and `ErdosBoundary` prove the recursive boundary obstruction to zero-dimensionality. `ErdosNormTopology` recovers norm convergence from coordinates and norms; `ErdosDimension` uses zero-dimensional spheres and ball frontiers to prove small inductive dimension one. `ErdosNonSigmaCompact` proves compact subsets have empty interior and rules out σ-compactness. `ErdosProfile` collects these modules, proves total separation and cardinality continuum, and supplies the complete property profile.

### Further source spaces and equivalent metrics

`Spaces/WeakHilbert.lean` treats the weak topology on real square-summable sequences.
`Spaces/Helly.lean` treats pointwise-convergent monotone interval functions.
`Spaces/CohenModifiedPlank.lean` treats Cohen’s modified ordinal plank.
`Spaces/HyperbolicRegion{,Properties}.lean` and
`Spaces/IrrationalCoordinate{Plane,Arcs,Category,Properties}.lean` treat both
subspaces in book Example 33. `Theorems/BoundedMetrics.lean` constructs the
fractional and truncated metrics and proves equality of their topologies.

`Spaces/Erdos{Space,Clopen,SigmaCompact,Cardinality,Properties}.lean` treats the
rational-coordinate norm subspace of real Hilbert space.
`Theorems/DoubleJones{,Properties}.lean` constructs the two-ended glued space;
`Spaces/TychonoffCorkscrew.lean` specialises it to deleted planks.
`Theorems/FrechetProductMetric.lean` and `CompressedRealMetric.lean` identify
the remaining displayed metrics in book Example 134 with their topologies.

`Spaces/DeletedTychonoffCorkscrew.lean` removes the lower ideal end, using
`Theorems/CountableClosedMetacompactCover.lean` for countable closed covers.
`Theorems/CauchySequenceCompletion.lean` identifies the exact sequence quotient
with the metric completion. `Theorems/BoundedClosedHausdorff.lean` constructs
the Hausdorff metric on all nonempty bounded closed subsets.

`Theorems/PartitionTopology.lean` identifies arbitrary partition topologies with
disjoint sums of indiscrete fibres. `Spaces/DoubledDiscreteReals.lean` handles
the book's continuum-sized sum of indiscrete pairs.
`Theorems/DoubleJonesMetacompact.lean` supplies point-finite neighbourhood
assignments for closed images; `Spaces/ThomasCorkscrew.lean` treats Thomas's
two-ended corkscrew. `Spaces/Hewitt{CondensedCorkscrew,Neighbourhoods,Bands,
CompactSets,OpenSets,Biconnected}.lean` constructs Hewitt's condensed corkscrew
and proves its chart properties.

`Theorems/Luzin{Sets,CH,Special,IntegerPower}.lean` proves the CH paired
avoidance construction in integer sequence space; `Spaces/SpecialLuzinSpace.lean`
uses its actual carrier and proves the conditional chart properties.
`Spaces/SpecialWalkTree/{Walk,Classes,Ladder,Special}.lean` (Lucas Wiman's
construction, moved from the TBE-OP-1713 solution) build a C-sequence on `ω₁`
whose walk tree is special; `Tree.lean` makes the walk tree a special Aronszajn
tree with the tree topology. `Theorems/FleissnerAronszajnNormal.lean` proves
Fleissner's theorem that under `MA(ℵ₁)` special Aronszajn trees are normal,
hence perfectly normal and countably paracompact.
`Theorems/SeparatedRealSubsets.lean`, `ReciprocalSubsets.lean`,
`AlternatingReciprocals.lean` and `TwoOmegaSum.lean` identify the real subspaces
and ordinal presentation in book Example 32. `Spaces/PuncturedInterval.lean`
and `IntervalTwoPoints.lean` identify the other displayed finite sums.

`Slices/NatTable.lean` checks the length and ordering of a balanced natural-number
lookup table in one traversal and proves that its lookup function is strictly increasing.
The large generated witness tables use this certificate instead of repeatedly looking up
adjacent entries. `Slices/SparseBounds.lean` bounds a set of rows using distinct witnesses and a
finite candidate cover, and proves injectivity of bounded binary row encodings.
These bounds do not enumerate the full Boolean cube.

`Slices/SparseDecision.lean` classifies a row by searching certified witness and
candidate families. Its soundness theorem distinguishes a missing listed
witness from a mathematical nonexistence result.

[Sparse studies](../docs/agents/sparse-studies.md) use external SAT projection and
recipe replay. `StudyCertificates/` contains the compact Hausdorff construction
lemmas with explicit premises.

`Theorems/PointAttachment.lean` attaches an open point specializing to a specified
point, with a continuous retraction to the original space. It preserves
connectedness and, for a T₁ base, the specified dispersion point.
`Spaces/AttachedDispersionFan.lean` applies this to the Knaster–Kuratowski fan,
giving a non-T₁ space with dispersion that is neither path connected nor strongly
connected. The full property grid is proved; the space is also completely normal,
paracompact, second countable and semiregular.

- `Spaces/Tangora.lean`, `Spaces/TangoraConnected.lean`, and `Spaces/TangoraProperties.lean`: the dyadic/rational/irrational refinement defining Tangora’s connected space, its connected open intervals and closed totally disconnected cover, and its covering, category, and path properties.

- `Spaces/BingExampleG.lean` and the accompanying `BingSeparation`, `BingCylinders`, `BingCoverObstructions`, `BingPositiveCovers`, `BingCardinality`, `BingBasicProperties`, `BingFinalProperties`, and `BingExtremal` modules: Bing’s full binary cube and Michael’s finite-support subspace, finite-coordinate compatibility, separation and covering properties, cardinalities, and parity-colour obstructions.

- `Theorems/ClosureComplementWords.lean` and `Spaces/ClosureComplementSubsets.lean`, `FourteenRealSubsets.lean`, `FiniteRealIntervalSums.lean`, `RealRaySums.lean`: the fourteen closure–complement words, the exact real-line example attaining fourteen, and identifications of its finite interval sums and open-ray sums.

- `Spaces/ClosedRealRaySums.lean` and `ClosedRealRayProperties.lean`: three complementary subsets from the fourteen-set example, identified with sums of closed rays, closed intervals and an isolated point, with their chart properties.

- `Spaces/ClosureComplementClosure.lean`: the compact closure of the fourteen-set example, its clopen convergent-sequence component, and its chart properties.

- `Spaces/ComplementClosureIntervals.lean`: the explicit disjoint open intervals complementary to the closure of the fourteen-set example, and their homeomorphism with the countable sum of real lines.

- `Spaces/ClosureComplementChart.lean`, `ClosureComplementOriginal.lean` and `ClosureComplementComplement.lean`: the original fourteen-set subset and its complement, including their category, sigma-compactness and local-connectedness obstructions.

### Unified construction and source-completion results

- `Theorems/PlaneChains`, `PlaneChainCharts`, `CrookedWalks`,
  `CrookedWalkRealization`, `RectangleChains`, `MetricCrookedChains` and
  `CrookedPlaneRefinement`: actual finite traversals, plane charts, quantitative
  closure refinements and hereditary-indecomposability criterion.
- `Spaces/PseudoArc`, `PseudoArcArcLike`, `PseudoArcProperties` and
  `PseudoArcEndpoints`: the compact connected nondegenerate plane limit, nested
  subcontinua, arbitrarily small-fiber interval maps and prescribed endpoints.
- `Theorems/CompactLimits`, `SequentialInverseLimit` and `NestedSubcontinua`:
  reusable compact connected intersections, dependent-product inverse limits
  with precise projection hypotheses, and generic continuum obstructions.

`Spaces/RationalErdosDimension.lean` proves dimension one for the ordinary
rational-coordinate Erdős space. `Spaces/RefinedErdosInfinity.lean` uses
`Theorems/DenseOpenRefinement.lean` and `RefinementSequence.lean` for its
complete property profile. Both complete Erdős coordinate presentations remain
available; the reader pages use their checked source identification.

`Theorems/CompactCountablyCompact.lean` treats proper preimages and products
with a compact factor. `Spaces/NovakProducts.lean` and `NovakPair.lean` give
non-pseudocompactness of the square and the exact involution pair.
`Theorems/StoneCech{Construction,Universal,RemainderInterface}.lean` provide
the evaluation closure, its universal comparison, and the remainder interface.
`Spaces/DeletedOrdinal{Square,Functions,Compactification,Properties}.lean`
construct the deleted closed ordinal square, prove its complete profile,
and identify the whole square as its Stone–Čech compactification.

`Theorems/Dowker{Product,Interval,CompactProduct}.lean` prove both directions
of Dowker's characterization. The positive product theorem works with any
compact regular second-countable second factor.

`Theorems/Selective{Ultrafilters,Diagonal,Points}.lean` distinguish function
selectivity, finite Ramsey properties and topological P-points.
`Theorems/DistanceRamsey.lean` proves that on free ultrafilters on ℕ, two-colour
tests on distances alone characterize selectivity and hence imply the P-point property.
It also proves selectivity on ℤ by passage to a half-line.
`Vendor/TallIdeal/Main.lean` gives Mira's obstruction to tall analytic Ramsey ideals.
`Theorems/SelectiveAvoidance.lean` applies it to nowhere dense families of selective points.
`Theorems/SpecialPoints.lean` treats P-points, weak P-points and punctures.
`Theorems/Mathias{Cones,Decision,Sigma,Envelope,Analytic}.lean` prove the
analytic/coanalytic partition theorem for free selective ultrafilters on
the actual Cantor-product space of infinite subsets.

`Theorems/RealIntervalOperations.lean`, `RealSubspaceEmbeddings.lean`,
`ReciprocalMetricExamples.lean`, `HarmonicSequenceIllustrations.lean`,
`BoundedMetricExamples.lean` and `CompressedMetricExamples.lean` complete
the finite real-line and metric illustrations. `RealLineIllustrations.lean`
collects their published statements. `OrderTopologyIllustrations.lean`
supplies convex components, connected-order necessary conditions and
punctured-order disconnection, reusing the existing order theory.

### Hausdorff paths and arcs

`Theorems/HausdorffPathImage.lean` proves compactness and metrizability of path
images. `PathLoopErasure.lean` constructs minimal closed domains;
`GapExtension.lean` extends constantly across their gaps. `PathParameter.lean`
constructs a real parameter using continuous running maxima, and `PathToArc.lean`
extracts injective paths and proves the global and local path-to-arc implications.

`Theorems/ScatteredMetricGDelta.lean` assigns well-founded isolating neighbourhoods
using Cantor–Bendixson derivatives, proves scattered metric subspaces are Gδ sets,
and deduces complete metrizability. `Theorems/ScatteredZeroDimensional.lean` proves
a countable closed discrete cover exists, constructs clopen separators in normal
spaces with such covers, and deduces zero-dimensionality for scattered metrizable spaces.

`Spaces/CompleteErdosSpace.lean` defines the dyadic-coordinate closed subspace of
real ℓ², proves completeness, total separation, second countability and cardinality
continuum. `CompleteErdosClopen.lean` proves that no clopen neighbourhood of zero
lies in its unit ball. `CompleteErdosProperties.lean` deduces failure of sigma-compactness
using `Theorems/SigmaCompactZeroDimensional.lean`, which constructs clopen separators
in normal Hausdorff sigma-compact totally disconnected spaces.
- `Spaces/BoxRealProperties.lean` and the `BoxReal` modules it imports: the countable real box product, its separation and covering obstructions, its Baire property, the eventual-equality quotient, and paracompactness under CH. `Theorems/LocallyCompactCompression.lean` and `CountableShrinkingRefinement.lean` supply the general compression and refinement lemmas.

`Theorems/FilterAttachment.lean` attaches filters to an isolated lower layer,
proves scatteredness and the eventual-domination obstruction to countable
metacompactness. `Spaces/CocountableFibreSpace.lean` selects uncountable fibres
of all natural-valued functions and attaches their cocountable filters. It proves
T₁ separation, anticompactness and the separation and covering obstructions.
`Spaces/CocountableFibreProperties.lean` chooses two copies of the reals as the
lower set, proves failure of extremal disconnectedness and computes cardinality
as two to continuum.

`Spaces/CompleteErdosBoundedClopen.lean` rules out bounded clopen neighbourhoods
of zero; `CompleteErdosTruncation.lean` uses finite-prefix replacement to extend
this to every nonempty clopen subset. `Theorems/NormInfinityEmbedding.lean`
constructs a normalized graph embedding and proves that adjoining the origin
to the image of a closed set gives a closed set. `Spaces/CompleteErdosInfinity.lean`
uses it to construct a complete metric connected space with a dispersion point,
proving second countability and cardinality continuum. `CompleteErdosInfinityProperties.lean`
proves failure of sigma-compactness using the punctured space's recovery map.

`Theorems/ProductRealBaire.lean` proves that arbitrary products of real lines are
Baire by nested cylinders with compact coordinate restrictions.
`Spaces/RealsContinuumPower.lean` proves separability of the continuum real power
by finite interpolation, embeds the natural-number power as a closed subspace,
and derives the separation, covering and local compactness obstructions. It
also computes the cardinality and proves failure of pseudocompactness.
- `Spaces/BernsteinPlane.lean` and `BernsteinConnectedSet.lean`: a specified first-category representative of Bernstein's paired-choice plane construction, with all chart properties and the two-sided continuum intersection proofs.
- `Theorems/BernsteinRecursion.lean` and `BernsteinMeagreReservoir.lean`: continuum-length fresh pairs and a meagre plane set meeting every nondegenerate continuum in continuum many points.
- `Theorems/PlaneSeparation.lean`, `RectangleIVT.lean` and `PlaneRectangle.lean`: compact totally disconnected separation, the rectangle intermediate value argument and compact continua outside disjoint plane opens.
- `Theorems/CompactAvoidance.lean` and `DenseCompleteGDelta.lean`: the compact totally disconnected cover obstruction and the G-delta property of dense completely metrizable subspaces.

`Theorems/CompleteLocallyConnected.lean` proves that completely metrizable
locally connected spaces are locally path connected. `LocallyConnectedPaths.lean`
constructs finite chains of small connected neighbourhoods;
`MetricBanachEmbedding.lean` gives a closed Banach embedding of a complete
metric space. `ConnectedPolygon.lean`, `ConnectedPolygonRefinement.lean` and
`ConnectedPolygonLimit.lean` implement polygonal paths, uniform refinement
bounds and the continuous limit in the closure of the original neighbourhood.

`Theorems/ClosedDiscreteSubset.lean` extracts a countably infinite closed discrete
subset containing a prescribed point from a noncompact Lindelöf T₁ space.
`Theorems/CollapseDispersion.lean` proves that the complement of a closed collapsed
set embeds openly in the quotient and that collapsing a set containing a dispersion
point preserves dispersion. `Spaces/CollapsedErdosInfinity.lean` constructs a
perfectly normal, paracompact, separable Baire dispersion-point space that is not
first countable or σ-compact and has cardinality continuum.

`Theorems/HilbertNormGraph.lean` proves that coordinates and the norm determine
Hilbert-space convergence and give a topological graph embedding.
`Theorems/FiniteFibreDisconnected.lean` proves total disconnectedness for a T₁
space with a continuous finite-fibre map into a totally disconnected space.
`Spaces/ErdosNormExtension.lean` adjoins a point to the dyadic Erdős norm graph,
producing a second-countable, completely metrizable, totally disconnected space
that is not totally separated and has cardinality continuum.
- `Spaces/NovakSpace.lean` and its `Novak` companion modules: the involution-based
  Novak construction, countable compactness and its failure in the square,
  finite compact subsets, the main properties, and nonnormality under CH
  (`NovakNormalCH.lean`); `NovakNotNormal.lean` proves nonnormality in ZFC
  (`NovakSpace.not_normalSpace`): the traces on the space of the closure of countably many
  selected points and of the ultrafilters with a prescribed image under the first unpairing
  coordinate are disjoint closed sets that no continuous function separates.
- `Theorems/NovakRecursion.lean`, `NovakUltrafilterEmbedding.lean` and
  `NovakDisjointSupports.lean`: cardinal-safe fresh selection, ultrafilter
  extensions and the cardinality of infinite closed subsets of beta N.
- `Theorems/StoneCechRemainder.lean`, `StoneCechButterflyStep.lean`,
  `StoneCechButterflyRecursion.lean`, `StoneCechButterflyCH.lean` and
  `ButterflyNonextension.lean`: countable support and separation arguments,
  the omega-one butterfly construction under CH, and its extension obstruction.

- `Theorems/SquareSequence/`: `Walk.lean` defines `SquareOmegaOne`, a closure-free variant of
  `□_{ω₁}` on `ω₂` (not claimed equivalent to it), with the walk step `nxt` and the step count
  `rho2`; `Coherence.lean` proves that `ρ₂` differs boundedly along any two ordinals (`d`, its
  subadditivity); `Unbounded.lean` proves, using Fodor's lemma on the points of cofinality `ω₁`,
  that `ρ₂` and `d` are unbounded on every unbounded set; `FanTightness.lean` defines the sequential
  fan `fanTopology I` and proves that `SquareOmegaOne` implies that the square of the fan with `ℵ₂`
  spines has tightness above `ℵ₁`.

- `Forcing/Examples/SquareOmegaOne/` and `Axioms/Independence/SquareOmegaOne.lean`: the consistency of
  `SquareOmegaOne` with ZFC. `Sentence.lean` states the closure-free principle inside a transitive
  model and as a first-order sentence; `Poset.lean` defines the poset of initial segments of such a
  sequence on `ω₂`; `Closure.lean`, `Bound.lean` and `Chain.lean` prove its `σ`-closure through a
  canonical lower bound of a chain; `ChainStep.lean` and `Omega1Chain.lean` build `ω₁`-chains by
  recursion inside the model; `Preservation.lean` shows that it adds no new functions from `ω₁` and
  preserves `ω₁` and `ω₂`; `Density.lean` and `Generic.lean` show that the generic union is a
  closure-free square sequence. `Axioms/Independence/SquareOmegaOne.lean` proves that the sentence
  is faithful to `SquareOmegaOne` in the ambient universe and assembles the certificate
  `squareOmegaOneConsistentWithZFC`.

`Theorems/IndependentLinkedMatrix.lean`, `LinkedRowFilter.lean`,
`IndependentLinkedFilters.lean`, `LinkedOKRefinement.lean`,
`LinkedSequenceRequirements.lean`, `LinkedFilterRecursion.lean`,
`OKUltrafilters.lean`, `OKPoints.lean` and `WeakPPoints.lean` construct a weak
P-point which is not a P-point in ZFC. `StoneCechRemainderCopies.lean` embeds the
remainder as a clopen subset of every puncture. `Spaces/WeakPPointDeletion.lean`
proves the puncture's local compactness, omega boundedness, failure of strong
omega boundedness and the remaining proved profile; normality is an explicit
researched question.

`Spaces/RudinDowker.lean` and its `Rudin` companion modules define the original
finite-uniform-cofinality space, prove collectionwise normality, failure of
countable paracompactness and hereditary normality, and compute the exact
cardinality aleph_omega^aleph_0. `RudinStatements.lean` collects the complete
profile and the closed-tail obstruction. `Theorems/DiscreteFamilies.lean` is
the reusable indexed-family interface; `FullNormalCountableParacompact.lean`
proves countable paracompactness from point-star refinements.

`Theorems/IndecomposableInverseLimits.lean` provides compact projection and
indecomposability criteria. `IndecomposableContinua.lean` and `Composants.lean`
prove the general local-connectedness and path obstructions, while
`ContinuumArcs.lean` isolates the real-line injection criterion.
`Spaces/BucketHandle.lean` and `DyadicSolenoid.lean` use the actual tent and circle
squaring maps; their `Arcs` companion modules prove that every proper
nondegenerate subcontinuum is an arc. `IndecomposableExamples.lean` collects the
profiles and explicit arcs, with compact group structure and translation
homogeneity proved for the solenoid.

The realcompactification of Rudin's original space now has an explicit dense
inclusion, real-function extension and identification with the Hewitt
evaluation-closure model, together with disjoint open partition refinements.
The generic real-ultrafilter and ordinal-refinement arguments are separate from
the coordinate construction.

`Theorems/HereditaryUnicoherence.lean`, `HereditarilyUnicoherentSubcontinua.lean`,
`MonotoneMapsAndLimits.lean` and `MonotoneInverseLimits.lean` give connected
preimages, subcontinuum local connectedness and inverse-limit preservation,
including non-surjective bonds through their actual projection images.
`SimpleClosedCurves.lean`, `ArcCircleGluing.lean`, `UniqueArcs.lean` and
`Dendrites.lean` prove the standard no-circle characterization and the monotone
inverse-limit theorem for dendrites, including the one-point case.

`Theorems/UniformCone.lean` and its `Paths`, `LocalProperties`, `Product`, `Metacompact` and
`Category` companion modules construct the uniform-height cone and prove its
path, compact-factor, covering and category facts. The general countably
metacompact product theorem is in `CountablyMetacompactProducts.lean`.
`Spaces/UniformCorkscrewCone.lean` specializes the construction to the existing
Tychonoff corkscrew and proves its full profile.

`Theorems/PointedClopenExtension.lean`, `PointedClopenCorrespondence.lean`,
`PointedClopenBackAndForth.lean` and `PPointHomogeneity.lean` prove CH
homogeneity of P-points through a pointed version of the existing clopen
matching construction. `PContinuumPointHomogeneity.lean` shows that `P_κ`-points
(`κ > ℵ₀`) are P-points and transfers the CH theorem to the `P_𝔠`-points of the
free-ultrafilter remainder. Ordinary and pointed proofs share signature-preserving
homeomorphism reconstruction and relation insertion. `ClosedClopenSeparation.lean`
and `PPointClosedIntersection.lean` supply the closed-subspace separation and
one-point-intersection lemmas for the continuing puncture construction.
`FirstCountableLinearlyLindelofCh.lean` proves, by a closing-off argument of
length `ω₁`, that under CH every first-countable Hausdorff linearly Lindelöf
space is Lindelöf (the Arhangel'skii–Buzyakova cardinality bound in the form
needed under CH). `FirstCountableNormalCwh.lean` carries out Tall's induction on the
cardinality of closed discrete sets in first-countable normal `T₁` spaces: countable,
regular (Fleissner's diamond for stationary systems) and countable-cofinality steps, with the
singular step of uncountable cofinality as a hypothesis; point-separated sets are `G_δ`.
`FirstCountableNormalCwhSingular.lean` supplies that step under GCH (Tall's thin assignments,
with a greedy choice of distinct representatives), so under the diamond for stationary systems
and GCH such spaces are collectionwise Hausdorff.
`CountablyParacompactCwh.lean` runs the same diamond argument with countable paracompactness in
place of normality (Watson 1985): a locally finite expansion of countable discrete families of
closed sets (Watson's Lemma 3) replaces the normal separation. Under the diamond for stationary
systems, closed discrete sets of size `ℵ₁` in first-countable Hausdorff countably paracompact spaces
are separated, and a closed discrete set of regular size `κ` yields `κ` disjoint nonempty open sets
(so extent is at most cellularity).

`Theorems/MooreProductNotCountableUnionMetrizable.lean` proves that a countable product of developable
spaces is developable, and (van Douwen–Lutzer–Pelant–Reed, Example 2.1) that the countable power of a
separable first-countable space with an uncountable discrete subspace is not a countable union of
metrizable subspaces, by a Baire category argument in the power of the discrete copy; with the
Niemytzki plane this gives a Moore space that is not a union of fewer than `𝔠` metrizable subspaces
under the continuum hypothesis.

`Theorems/MartinAxiomCentredSubfamily.lean` shows that under `MA(ℵ₁)` every `ω₁`-indexed family in a
ccc poset has an uncountable centred subfamily, and `SzentmiklossyFirstCountableLSpace.lean` uses it
for Szentmiklóssy's theorem: under `MA(ℵ₁)` a regular hereditarily Lindelöf first-countable space
(in particular one with a point-countable base) is separable.

`Theorems/MrowkaBoundingNonEmbedding.lean` proves the Bardyla–Nyikos–Zdomskyy example: an almost disjoint
family on `ℕ` (the columns and the graphs of a prefix-coded unbounded family) whose Mrówka space has
weight at most `𝔟` and embeds in no Hausdorff first-countable countably compact space.

`Theorems/CollectionwiseNormal.lean`, `DiscreteOpenRefinements.lean` and
`Developments.lean` provide arbitrary-index expansions and discrete closed
refinements. `SigmaDiscreteBase.lean`, `SigmaLocallyFiniteNormal.lean`,
`LocallyFiniteMap.lean`, `NagataSmirnov.lean` and `BingMetrization.lean` construct
the metrics needed for both Bing criteria and Nagata–Smirnov sufficiency.
`Spaces/BingHBasic.lean`, `BingHSeparation.lean`, `BingHCovers.lean`,
`BingHProfile.lean`, `BingHObstructions.lean` and `BingExampleH.lean` give the
full natural-valued Example H with globally high parity neighbourhoods.
`RudinCollectionwiseExample.lean` reuses Rudin's space for the strict converse
to the full-T4 implication.

`Theorems/ArcLikeApproximation.lean`, `ArcLikeStages.lean`,
`InverseApproximationMaps.lean`, `InverseApproximationLimit.lean` and
`ArcLikeRepresentation.lean` construct interval inverse systems from fine
surjections. `InverseLimitConjugacy.lean`, `ArcLikeOntoRepresentation.lean` and
`ArcLikeCharacterization.lean` normalize the bonds to surjections and prove
the full characterization. `ArcLikePlaneCharts.lean`, `ArcLikePlaneStages.lean`
and `ArcLikePlanarity.lean` construct a closed planar embedding through a
uniform limit of ambient-chart approximations. These results use the
nondegenerate arc-like convention; the strict fibre-diameter condition is
proved equivalent to the pairwise-distance formulation.

`Theorems/NonPPointClopenSequence.lean`, `PPointClosedConstruction.lean`,
`PPointClosedUnion.lean`, `SeparatedSequenceClosure.lean`,
`SeparatedSequenceRemainder.lean`, `SeparatedFamilyRemainder.lean`,
`LocalParovicenko.lean`, `SeparatedFamilyLocal.lean`, `OrdinalFamilyInterior.lean`
and `ClosedPPointCopies.lean` construct a closed copy of the remainder making
any prescribed point a P-point under CH. Its actual carrier is the closure of
one point from each separated clopen piece, with the selected points removed.

`Theorems/ClopenAvoidance.lean`, `AvoidingFibreRecursion.lean` and
`ThinFibreSurjection.lean` construct a surjection to the closed ordinal square
with nowhere dense corner fibre. `WeightConstructions.lean`,
`OrdinalSquareCorner.lean` and `PSets.lean` establish its hypotheses.
`ClosedSetCollapse.lean`, `CollapseClopens.lean`, `CollapseParovicenko.lean`
and `CollapseOnePoint.lean` identify the actual one-point model with the
existing collapse and reconstruct the remainder. `ClosedImageNormality.lean`,
`PunctureTransfers.lean` and `CHPunctureNonnormal.lean` prove the full CH
nonnormality theorem for deletion of any point. The clopen avoidance step
shares its fibre-neighbourhood adjustment with `PointedClopenExtension.lean`.

`Theorems/StoneFiniteCode.lean`, `StoneCodeLimits.lean`, `StonePower.lean`,
`ClosedDiscreteNaturals.lean`, `StoneFactors.lean` and `StoneMetricProducts.lean`
prove arbitrary uncountable discrete-natural-power nonnormality, its normal
product factor obstruction and the exact metric-product criteria.
`PerfectCountableProducts.lean`, `SorgenfreyBoxes.lean`,
`SorgenfreyMixedInterior.lean`, `SorgenfreyResidual.lean` and
`SorgenfreyPerfectProducts.lean` prove G-delta closed sets for finite and
countable Sorgenfrey powers. The older plane and continuum-power endpoints
now specialize these general results without changing their public interfaces.

`Theorems/SineResolution.lean`, `SineResolutionAtomic.lean`,
`HereditarilyDecomposable.lean`, `ContinuumwiseDenseSets.lean` and
`SineResolutionCovers.lean` give actual radial insertion and its countable
selection and subcontinuum theory. `HereditarilyDecomposableInverseLimits.lean`
proves preservation under bonds monotone on every subcontinuum.
`SimultaneousSineResolution.lean`, `SimultaneousSineResolutionAtomic.lean`
and `SineResolutionSelectedSets.lean` resolve countably many distinct points
at once and construct the next selected set. `Spaces/ArclessDecomposableContinuum.lean`
and `ArclessDecomposableProperties.lean` construct the actual recursive
inverse limit and its complete profile, including hereditary decomposability
and singleton path components. No planar identification is asserted.

### Order/cardinal bounds and van Douwen's space

`Theorems/LocalCharacter.lean` constructs minimum-attaining neighbourhood bases.
`OrderRefinement.lean` proves the principal-initial-set construction and its
character, regularity and zero-dimensionality preservation theorems.
`CoveringDegree.lean`, `ClosureCardinality.lean`, `SuccessorCardinalStages.lean`,
`CardinalClosingOff.lean` and `LindelofCharacterBound.lean` construct closure nets
and the closing-off recursion proving the full Hausdorff Lindelöf–character
cardinal bound. `CompactCharacter.lean`, `PerfectCardinality.lean`,
`GdeltaSplitting.lean`, `BinaryClosedTree.lean` and `CechPospisil.lean` construct
the countable and transfinite binary trees giving the full Čech–Pospíšil bound,
including singular infinite cardinals.

`Theorems/MADDiagonal.lean`, `MADPositive.lean`, `MADPCollection.lean`,
`MADRestriction.lean`, `MADSplitting.lean`, `MADSlicing.lean`, `MADPullback.lean`
and `MADLabelled.lean` construct an actual countably sliced labelled maximal
almost-disjoint family, reusing the existing ZFC MAD existence theorem.
`MADPartition.lean` constructs two complementary positive sets.
`Spaces/VanDouwenTopology.lean`, `VanDouwenCompact.lean`, `VanDouwenFrechet.lean`,
`VanDouwenSequences.lean` and `VanDouwenProperties.lean` build the basic ZFC
closed-subbasis space, prove compactness, the Fréchet property, unique sequential
limits and the full property profile. `Spaces/VaughanLocalCountability.lean`
enriches the existing Vaughan construction with countability of bounded-rank
parts and compact countable open neighbourhoods.


### Todorčević's strong S-space

`Theorems/EventualBounds.lean` and `BoundingScale.lean` provide the shared
bounding-number and actual increasing unbounded-scale interfaces.
The `Theorems/TodorcevicStrongS*` modules construct coherent ordinal codes,
meeting relations, the recursive compact clopen neighborhoods and their
finite-power hereditary-separability and perfect-normality proofs.
`TodorcevicStrongSRealRefinement.lean` constructs a genuinely finer topology
on an arbitrary real subset of cardinality aleph one under the same hypothesis.
`Spaces/TodorcevicStrongS.lean` selects the actual space under b=aleph one;
`TodorcevicStrongSResults.lean` packages its published construction results.
`Theorems/FullNormalSeparable.lean` proves the shared implication from
separability and full normality to Lindelöfness without separation assumptions.


### The universal dendrite

`Theorems/DendriteArcs.lean`, `DendriteRetractions.lean`, `DendriteFiniteTrees.lean`
and `DendriteTreeRepresentation.lean` establish finite-tree approximations and
inverse-limit representations. The arc-attachment, marked-extension and prefix
modules construct compatible embeddings; `DendriteUniversality.lean` and
`DendritePlanarity.lean` prove the universal and planar embedding theorems.
`DendriteFiniteBoundaries.lean` and `InfiniteComponentBoundaryOrder.lean`
provide the finite-boundary basis and its unbounded finite lower bounds.
`Spaces/UniversalDendrite.lean` and its companion modules construct the actual
inverse limit, its retained stages, branch points, universality, boundary order
and complete property profile.

### Nyikos's diamond Dowker space

`Axioms/Diamond.lean`, `Theorems/DiamondLadders.lean` and
`DiamondEnumerations.lean` give the standard stationary guessing principle and
its ladder and enumeration consequences. The discrete compact extension,
compact open refinement, coherent open union and well-founded choice modules
supply the shared recursive topology machinery.
`CountableClopenSeparation.lean` and `CountableClopenEnvelopes.lean` contain
the countable separation and envelope lemmas independently of the construction.
The `Spaces/Nyikos*` modules perform the actual recursion on ordinal blocks,
prove the global and finite-height separation invariants, and construct the
locally compact, hereditarily normal, hereditarily separable scattered space.
`NyikosDowker.lean` selects the space under diamond;
`NyikosPublicationResults.lean` collects its construction, closure, normality
and ladder properties. Its failure of countable metacompactness proves that
it is a Dowker space. The separate alpha-one compactification refinement is
not asserted by these modules.


### Cover selections and cardinal characteristics

`Theorems/OmegaLindelofPowers.lean` proves that a space is ω-Lindelöf exactly
when every finite power is Lindelöf. `Theorems/CpTightness.lean` applies this
criterion to countable tightness of spaces of continuous functions with
pointwise convergence. The forward transfer allows any metrizable target.
The converse uses a nonconstant path in a T₁ target and complete regularity
of the domain. `Theorems/CpOrdinalRestriction.lean` uses the real case to
distinguish the pointwise function spaces on the open and closed ordinal
intervals at ω₁, despite the continuous bijection given by restriction.

`Theorems/CpCountability.lean` and `CpSeparable.lean` treat countable
networks, local bases, separability, and pullback along injections and
quotient maps. `CpInterpolation.lean` prescribes values on a finite set.
`CpTransfers.lean` applies this to category and also treats pointwise group
operations, contractions and full products on discrete domains.
`CpOrdinalLinear.lean` proves linearity of pullback and shows that extension
to the terminal ordinal is discontinuous.

`Theorems/SelectionCovers.lean`, `SelectionPrinciples.lean` and their companion
modules define family-based omega and gamma covers and single, finite and
finite-union selections. The continuous-image modules prove the Hurewicz and
Menger characterisations for zero-dimensional Lindelöf spaces. The critical
cardinal and selection diagram modules construct extremal real witnesses for
the eight minima determined by b and d. `SplittingNumber.lean` adds the actual
splitting-number minimum to the shared eventual-domination foundations.

The scale, compact-prefix and support-enumeration modules construct the
bounding-scale example with Hurewicz finite powers, and the exact-size-d
Menger non-Hurewicz example. `MengerNotHurewicz.lean` combines the b=d and b<d
cases without assuming regularity of d. `SelectionCardinalResults.lean`
collects the general statements used by the exposition.

`Theorems/LuzinGeneric.lean`, `LuzinGenericRecursion.lean` and
`LuzinRealSubsets.lean` provide the persistent-cover recursion and the general
real Luzin lemmas. `Spaces/GenericLuzinSpace.lean` constructs its CH example;
`GenericLuzinSelection.lean` passes from enumerated ambient covers to arbitrary
omega covers and proves Rothberger selection in every finite power.

`Spaces/LongLexicographicOrder.lean`, `LongLexicographicPaths.lean`,
`LongLexicographicOrdinals.lean` and `LongLexicographicProduct.lean` construct
the long sum of lexicographic Hilbert-cube blocks and its compact endpoint
extension. Their product is connected, locally connected, totally path
disconnected, countably compact and nonnormal. Closed block-minimum embeddings
reduce nonnormality to the ordinal product. The factor files also prove that
the long sum is weakly locally compact, countably and sequentially compact and
fails the countable chain condition (the intervals between consecutive block
minima), and that the extension is sequentially compact and not first countable
at its final point; the product file transfers these to the product, which is
ω-bounded, and computes that every one of these spaces has cardinality continuum.

`Theorems/PathlessCone.lean` and its `Regular`, `Connected` and `Dowker`
companions construct the uniform cone with lexicographic Hilbert cube height,
including the empty-base case. They prove separation, connectedness,
pathlessness and reflection of local connectedness and covering properties.
The `Local` companion proves that height fibres are closed copies of the base,
reflects first countability, pseudocompactness and (to compactness of the base)
weak local compactness, refutes the countable chain condition over a nonempty
base, proves second category over a base with an isolated point, and computes
the cardinality over a base of at least continuum size.
`Spaces/LexicographicDowkerCone.lean` specializes it to Rudin’s space.

`Spaces/SolomonTopology.lean` and its `Families`, `Maximality`, `ZeroDimension`
and `Covering` companions construct Solomon’s three-layer scattered space from
maximal almost-disjoint reflected sequence families. `SolomonScattered.lean`
collects its completely regular, totally separated, scattered profile and the
failures of zero-dimensionality, normality and countable metacompactness.
The dense-interior Baire obstruction is shared through
`Theorems/CountablyMetacompactDecreasing.lean`.

`Axioms/BinarySouslinTree.lean` states a purely combinatorial tree-existence
context. `Theorems/SuslinTreeOrder.lean` and `SuslinTreeCompletion.lean` construct
a complete nonseparable ccc line from it. `NowhereSeparable.lean`,
`SuslinCarrier.lean` and the `Ordered*` modules supply its local reduction,
covering, separation and path properties. `Spaces/SuslinProperties.lean` and
`SuslinLine.lean` collect the selected line and its profile. No formal implication
from diamond is claimed.

`Theorems/PerfectlyNormalCompact.lean` proves perfect normality for compact
products with a second-countable factor and for closed continuous images.
`CompactPathlessCone.lean` collapses the bottom fibre of a compact product;
`Spaces/SuslinCantorCone.lean` uses a bounded closed interval in the selected
Suslin line as its height. The resulting compact perfectly normal space is
connected and totally path disconnected, but not locally connected.

`Axioms/ClubGuessingStar.lean` states Good's club-guessing principle using only
ordinal ladders and cofinal intersections. `Spaces/GoodDowker*` constructs the
ordinal Dowker example from it. `Spaces/GoodManifoldConstruction.lean` constructs
the actual manifold by coherent transfinite attachment of intervals to a long
strip. The topology on the origins is induced from the resulting surface;
its closed embedding transfers the covering and complete-normality obstructions.
The surface is normal, arc connected and locally arc connected. Six direct facts
in `GoodManifoldProperties.lean` determine its full 28-property study profile.

`Forcing/Bridge/` and `Axioms/Independence/` connect the forcing library's internal axioms to the
Lean propositions used by the axiom records. `Forcing/Bridge/Universe.lean` and `Order.lean`
compute the library's relativised notions in the universe `Set.univ : Set ZFSet.{0}` and transfer
between `o.ToType` and von Neumann ordinals; `Forcing/Bridge/Tree.lean` translates `ZFSet` binary
sequences to integer codes; `Forcing/Bridge/Poset.lean` translates between the library's forcing
posets in the universe and Lean preorders; `Forcing/Bridge/Basic.lean` defines the certificates
`ConsistentWithZFC`, `IndependentOfZFC` and `SplitByConsistentHypotheses`. `Axioms/Independence/`
proves, for the continuum hypothesis and the five cardinal-arithmetic axioms (`CH.lean`), clubs
and stationary sets (`Club.lean`), diamond (`Diamond.lean`), club-guessing-star
(`ClubGuessingStar.lean`), normal binary Souslin trees (`BinarySouslinTree.lean`) and Martin's
axiom at `ℵ₁` (`MartinAxiomAleph1.lean`, using the reduction of Martin's axiom to small posets in
`Axioms/MartinsAxiomSmallPosets.lean`), that the library's sentence read in `ZFSet.{0}` is
equivalent to the Lean proposition, and packages the library's countable transitive models as
`IndependentOfZFC` certificates for those propositions; `Joint.lean` gives two joint
`ConsistentWithZFC` certificates, `BinarySouslinTree.lean` three more and
`MartinAxiomAleph1.lean` three more. `DiamondStatGch.lean` certifies diamond for stationary systems jointly with GCH (Model 1, `L`). `SmallPowerAboveContinuum.lean` gives an `IndependentOfZFC`
certificate for "some cardinal `κ < 𝔠` has `𝔠 < 2 ^ κ`", which fails under the continuum
hypothesis and holds when `ℵ₁ < 𝔠 < 2 ^ ℵ₁`. A certificate concerns the sentence only: a Lean proof of `H → P` is not a ZFC
derivation, and no topological statement is certified independent of ZFC.

`Axioms/PseudoIntersectionAlephOne.lean` proves that `MA(ℵ₁)` gives `ℵ₁ < 𝔭`.
`Theorems/WeissCountablyCompact.lean` proves Weiss's theorem in the form: if `ℵ₁ < 𝔭`, every
countably compact regular space whose closed sets are `G_δ` is Lindelöf, hence compact; no `T₁`
hypothesis is used, so it applies to Mathlib's `PerfectlyNormalSpace` under `MA(ℵ₁)`.
`Theorems/CompactPerfectlyNormalSeparable.lean` removes the Hausdorff hypothesis from "under
`MA(ℵ₁)` every compact perfectly normal space is hereditarily separable" through the separation
quotient. `OpenProblems/Conditional/` uses these for twelve perfectly normal frontier problems
(TBE-OP-4826 to 4829, 4862 to 4867, 4871 and 4872): each holds under `◊` (`UnderDiamond.lean`:
Ostaszewski's space, the uniform cone over it, or the compact Suslin interval), fails under
`MA(ℵ₁)` (`UnderMartinsAxiom.lean`), and gets a `SplitByConsistentHypotheses` certificate
(`Splits.lean`). A split is not a proof that the problem is independent of ZFC, nor that Lean
leaves it undecided. `MeasurableCardinal.lean` shows that four frontier problems asking for a space
that is not realcompact (TBE-OP-6657, 6721, 6722 and 6774: fully normal, completely metrizable,
metrizable, CW-complex) are each equivalent to the existence of a measurable cardinal, using
`Theorems/NonRealcompactMeasurable.lean`; it settles none of them and carries no certificate.

The shared `BrownMonotone*` theorems prove increasing open-plane exhaustion by
radial engulfing and stabilization. The generic `PrueferAttachment*` and
`PrueferCorridor*` modules construct compact fibre envelopes, supported motions
and controlled slit maps. `RelativeOpenEmbedding.lean`, `SlitCompletion.lean` and
`SlitCompletionContinuity.lean` give identity extension, the exact completed sum
carrier and continuity across its new fibre. The real-product normality theorem
uses the general locally finite closed-cover lemma in `NormalRealProduct.lean`.

`Theorems/UniformConeCompact` proves compactness and perfect normality of the
bounded uniform cone, and reflection of local connectedness and metrizability.
`Spaces/CompactSuslinInterval` supplies the compact nonseparable interval used
in five additional conditional study constructions.

`Theorems/ArcObstructions` and `Theorems/UltraconnectedBiconnected` prove ZFC
study obstructions for locally arc-connected regular or ultraconnected spaces
and for ultraconnected biconnected spaces without a dispersion point.
`Theorems/UniformConeTransfers`, `Theorems/PathlessConeTransfers`, and
`Theorems/ProductTransfersExtra` complete transfer rules on existing operators.
`Theorems/HasClosedPoint`, `Operators/WedgeAt`, `Operators/Wedge`, and
`Operators/PointBlowUp` supply the closed-point wedge sum and single-point
indiscrete tail and loop blow-ups with their transfer libraries.

`Theorems/ScatteredObstructions` proves that every path-connected scattered space
and every connected, locally connected, scattered space is strongly connected.
`Spaces/CofiniteWithDiscreteTail` builds a T₁, hyperconnected, arc-connected,
locally arc-connected, non-countably-metacompact space. `Theorems/DoubleJonesConnected`
and `Spaces/BernsteinNiemytzkiCorkscrew` build the full and deleted
Bernstein–Niemytzki corkscrews: regular, arc-connected, locally arc-connected,
countably metacompact, non-completely-regular spaces (non-functionally-Hausdorff
and functionally Hausdorff respectively).

`Theorems/CompleteArcSpace` builds the complete arc space $A(X)$ over any space
$X$, preserving Hausdorffness, normality, and complete normality while embedding
$X$ as a closed subspace and achieving arc connectedness and local arc
connectedness; `Spaces/RudinArcSpace` (ZFC) and `Spaces/NyikosArcSpace` ($\diamondsuit$)
instantiate it on Rudin's and Nyikos's Dowker spaces. `Spaces/ScatteredOmegaOneInterval`
(with `ScatteredOmegaOneDoubleTop`) and `Spaces/ScatteredDoubleInterval` provide
connected, scattered, non-strongly-connected ZFC examples (normal/countably compact,
non-normal/countably compact, and non-normal/non-countably-metacompact).
`Spaces/HewittCondensedBernsteinNiemytzki`, `Spaces/KModifiedHewittCorkscrew`, and
`Spaces/SplitOriginHewittCorkscrew` supply strongly connected, locally arc-connected,
countably metacompact examples that are regular, Urysohn non-regular, and Hausdorff
non-Urysohn respectively.

`Theorems/NormalArcObstruction` proves that every normal, connected, locally arc-connected
space is arc connected. `Theorems/DispersionLocallyConnectedObstructions` proves that every
locally connected space with a dispersion point is path connected, locally path connected,
and strongly connected, and when T₀ and normal is also completely normal, scattered, and
countably metacompact. `Theorems/HewittBaseCondensation` builds a generic Hewitt condensation
over any nonempty base space $B$ with a closed embedding of $B$ and open retractions reflecting
local connectedness and local path connectedness; `Spaces/HewittCondensedRudinArc`,
`Spaces/HewittCondensedComb`, and `Spaces/HewittCondensedBernsteinCone` instantiate it on
`RudinArcSpace`, `CombSpace`, and the uniform cone of the Bernstein plane.
`Spaces/ConnectedLongPlankCorkscrew` and `Spaces/HewittCondensedLongPlank` build a regular,
strongly connected, locally connected, non-path-connected, countably metacompact space.

`Theorems/T0BiconnectedNoDispersionObstructions` proves that every non-T₁, biconnected,
dispersion-free space that is locally connected or path connected is finite and completely normal.
`Theorems/KnasterDowkerBouquet` constructs a dispersion-point bouquet over any totally
disconnected base space, instantiated in `Spaces/KnasterRudinBouquet`,
`Spaces/KnasterNyikosBouquet` ($\diamondsuit$), `Spaces/KnasterOmegaOneBouquet`,
`Spaces/KnasterTychonoffPlankBouquet`, `Spaces/KnasterDeletedPlankBouquet`,
`Spaces/KnasterDeletedCorkscrewBouquet`, `Spaces/KnasterTychonoffCorkscrewBouquet`, and
`Spaces/KnasterNonUrysohnBouquet`. `Theorems/CompleteBernsteinSpace` constructs a connected,
locally connected, totally path-disconnected, non-strongly-connected space over any base space,
instantiated in `Spaces/RudinBernsteinSpace`, `Spaces/NyikosBernsteinSpace` ($\diamondsuit$),
`Spaces/ScottArensBernsteinSpace`, `Spaces/IrregularLatticeBernsteinSpace`,
`Spaces/TychonoffCorkscrewBernsteinSpace`, and `Spaces/DeletedCorkscrewBernsteinSpace`.
`Spaces/HewittStarDoubledCircle`, `Spaces/KhalimskyOmegaOne`, `Spaces/HewittTelophase`,
`Spaces/HewittStarIndiscreteLoop`, and `Spaces/HewittStarIndiscreteTail` supply non-Hausdorff
strongly connected examples. `Theorems/RayExtensions` builds the ray extension and reverse
natural-number extension, instantiated in `Spaces/RayExtensionComb`,
`Spaces/RayExtensionBernsteinCone`, `Spaces/RayExtensionRudinArc`,
`Spaces/ReverseNatExtensionCantor`, `Spaces/ReverseNatExtensionBernstein`, and
`Spaces/ReverseNatExtensionOmegaOne`. `Spaces/BernsteinTPDCorkscrew`,
`Spaces/HewittBernsteinTPD`, `Spaces/KModifiedHewittBernsteinTPD`, and
`Spaces/SplitOriginHewittBernsteinTPD` construct strongly connected, locally connected, totally
path-disconnected, countably metacompact regular, Urysohn non-regular, and Hausdorff non-Urysohn
examples.

`Theorems/ScatteredStudyObstructions` proves that every completely normal, locally connected,
scattered space is locally path connected, every biconnected scattered space is strongly connected,
and every dispersion-free biconnected scattered space is finite and locally connected.
`Theorems/OpenExtensionArcObstruction` proves that the open extension of a nonempty totally
path-disconnected space is not arc connected. `Theorems/OpenNatExtension` builds the open
natural-number extension on `B ⊕ ℕ`, paired with `Spaces/SierpinskiCircle` and eight
instantiations (`OpenNatSierpinskiCircle`, `OpenNatHewittStar`, `OpenNatIndiscreteLoopCircle`,
`OpenNatIndiscreteLoopCube`, `OpenNatKhalimskyOmegaOne`, `OpenNatTychonoffPlank`,
`OpenNatCantorIndiscrete`, and `OpenNatBernsteinIndiscrete`). `Theorems/HewittTPDCondensation`
and `Spaces/HewittTPDRudinBernstein` build a regular, strongly connected, locally connected,
totally path-disconnected, non-countably-metacompact space. `Theorems/DispersionTail` and
`Spaces/DispersionTailOnePointNat`, `Spaces/DispersionTailSolomonScattered`, and
`Spaces/DispersionTailRudinDowker` supply non-T₁, strongly connected, dispersion-point examples.

`Theorems/UniqueSequentialLimits` defines the separation properties `UniqueSequentialLimitsSpace`
(US) and `KCSpace` (KC), proves the chain `T₂ → KC → US → T₁`, and proves that every biconnected
US space is totally path disconnected. `Theorems/CantorBendixsonRank` defines the iterated
Cantor–Bendixson derived sets and `FiniteCantorBendixsonRankSpace`, proves that discrete spaces
and finite T₀ spaces have finite Cantor–Bendixson rank, that finite Cantor–Bendixson rank implies
scatteredness, and that every regular normal space of finite Cantor–Bendixson rank is zero
dimensional. `Theorems/AuxiliaryStudyTheorems` proves that every ultraconnected space with a
closed point is compact.

`Theorems/T1BiconnectedTPD` proves that every T₁ biconnected space is totally path disconnected,
and `Theorems/NotT1BiconnectedNoDispersion` proves that every non-T₁ biconnected space without a
dispersion point has exactly three points (hence is finite and completely normal).
`Theorems/CompactBiconnectedObstructions` proves that every compact Hausdorff, weakly locally
compact Hausdorff, or σ-compact normal Hausdorff biconnected space has at most one point.
`Theorems/BiconnectedFiniteRemoval` proves Miller's finite-removal theorem and
`Theorems/PolishBiconnectedSeparators` proves the Polish countable-separator obstruction.
`Theorems/CorkscrewDispersionTree`, `Spaces/CorkscrewDispersionTreeUnit`, and
`Spaces/CorkscrewDispersionTreeRudin` construct regular, strongly connected dispersion-point
spaces (both countably metacompact and non-countably-metacompact) in ZFC.
`Theorems/DiamondScatteredQuotient`, `Theorems/DiamondScatteredConstruction`,
`Theorems/DiamondScatteredProperties`, and `Spaces/DiamondScatteredInterval` construct
perfectly normal, Hausdorff, scattered, non-zero-dimensional spaces (both totally separated and
non-totally-separated) under $\diamondsuit$. `Theorems/Miller*` and `Spaces/MillerBiconnectedSet`
complete the CH construction of Miller's (1937) planar biconnected set without a dispersion point.

`Theorems/MarkerTree`, `MarkerRigidity`, `MarkerPiece`, `MarkerSpace`, `MarkerDim`,
`MarkerPieceDim`, `MarkerSpaceDim` and `MarkerSpaceFin` build rigid biconnected Polish spaces with a
dispersion point: a railway tree in `ℓ¹` of marked pieces (complete Erdős space wedged with a
bridge whose ends no clopen set splits) over a totally separated Polish base, its point at
infinity `H Z`, and its double `H₂ Z`, whose homeomorphism group is abelian and uncountable; the
dimension of the base passes to both. `Theorems/NormInfinityExtension` adds a point at infinity to
an embedded space and transfers connectedness, a dispersion point, rigidity and commutativity of
the homeomorphism group; `Theorems/PolishBaseEmbedding` embeds a Polish space in the unit ball of
`ℓ^∞` with `G_δ` range; `Theorems/ZeroDimensionalUnions` collects transfers of zero-dimensional
pieces for countable and doubled covers. `Spaces/MarkerRSW`, `MarkerNat`, `MarkerSum` and
`MarkerCut` instantiate the base as the Rubin–Schori–Walsh–Pol space, `ℕ`, the sum of its
finite-coordinate sections and its two-coordinate section. All eight spaces have the fixed-point
property: `Theorems/ErdosInfinityBranches` shows that continuous copies of the complete Erdős
dispersion space through a dispersion point, with dense union, force every self-map moving that
point to be constant.

`Theorems/CorkscrewDispersionTreeSeparation` extends `CorkscrewDispersionTree` to preserve `T₂`,
`Urysohn`, and dispersion-point status over any totally disconnected base, instantiated in
`Spaces/CorkscrewDispersionTreeTwoLimitRudin`, `Spaces/CorkscrewDispersionTreeNonUrysohn`,
`Spaces/CorkscrewDispersionTreeNonUrysohnRudin`, and
`Spaces/CorkscrewDispersionTreeIrregularLatticeRudin`.
`Theorems/CompletelyNormalConnectedScattered` proves that every completely normal, connected,
scattered space is strongly connected, while `Spaces/ScatteredOmegaOneNatTail` adds a normal,
non-completely-normal, connected, scattered, non-strongly-connected, non-countably-metacompact
example. `Theorems/MillerConeBlowUp`, `Theorems/MillerConeBlowUpBlocks`, and
`Spaces/MillerNyikosBlowUpSpaces` build the separable-fibre `MillerConeBlowUp` functor and eight
non-countably-metacompact dispersion-free biconnected spaces under $\diamondsuit$;
`Spaces/KModifiedMiller`, `Spaces/MillerAttachmentSpaces`, `Spaces/MillerCorkscrewAttachments`,
and `Spaces/MillerDiamondCompactAttachment` build the `K`-modified Miller space and eight
separable-fibre `MillerAttach` dispersion-free biconnected spaces across the countably
metacompact separation ladder.

## Conjecture 5 examples and working proofs

`Theorems/CountableDispersionSet` defines `HasCountableDispersionSet`, without
requiring the removed set to be closed or nonempty, and proves its basic
implications and homeomorphism invariance. `Theorems/PolishBiconnectedDispersion`
proves that every Polish biconnected space has this property.
`Theorems/CdhInterpolation` moves countable sets into prescribed dense sets
in second-countable CDH spaces. It gives dispersion sets and, in the nontrivial
biconnected Polish case, closed separators inside every dense set. It also proves
a neighbourhood shrinking lemma for monotone closed-valued operators commuting
with homeomorphisms in second-countable Baire CDH spaces.
`Theorems/InfiniteRemoval` thins any prescribed infinite set to a countably
infinite deletion preserving preconnectedness under finite-deletion stability,
second countability and complete normality. For a nontrivial Polish biconnected
space without a dispersion point the remainder retains all these properties.
`Theorems/PolishGraph` proves a coordinatewise criterion for Polish graphs
and a transfer theorem for total disconnectedness on Gδ sets.

`Spaces/OscillatoryGraph` constructs the connected Polish punctiform graph of
an explicit sum of rational-pole sine functions. `Spaces/ClopenTransversalSeed`
constructs a totally disconnected Polish space with a proper compact Cantor
clopen transversal. `Spaces/DispersionDouble` constructs a Polish
dispersion-point double with a continuous circle map having no real lift.
The supporting graph lemmas are in `Theorems/OscillatoryGraph*`, and
`Theorems/ClopenPiBaseObstruction` also proves the clopen π-base obstruction
for complete Erdős space and the puncture of its dispersion-point extension.

`Spaces/ClopenDispersionTree` constructs the Polish dispersion-point space
whose puncture has no countable clopen algebra π-base but has a Polish binary
function group in the compact-open topology. `Theorems/ClopenDispersionTree*`
and `ClopenTransversalSeedPorts` build its complete metric seed tree;
`ClosedSetMetricCollapse` supplies the continuous metric identification and
puncture homeomorphism. `ClopenFunctionSpace*` proves the compact-reflection
and locally finite closed-cover theorems and applies them to the actual tree.

The CH example is canonical in `Spaces/CompleteMetricBiconnected`, with
construction modules under `Theorems/CompleteBiconnected*`.
`Spaces/CompleteMetricBiconnectedSeparable` proves that every separable
subspace is totally disconnected and that its countable core disperses it.
The superseded, identical working copies of the construction have been removed.

Completed auxiliary proofs are deliberately kept out of the library root and
the main site. Build their entry point separately:

```sh
lake build --wfail TopologyByExample.Wip.Conjecture5Research
```

The [formal proof index](../notes/connectedness-separation-study/working-notes/formal-proof-index.md)
and [research account](../notes/connectedness-separation-study/working-notes/research-account.md)
record the exact endpoints, informal arguments, corrected attempts, and
remaining separable question.

## Box products and Lawrence's theorem

- `Theorems/BoxProduct/Basic.lean`: the box topology `BoxProduct.boxTopology` (the same body as the
  copies in the problem statements), its basis and neighbourhoods, comparison with the product
  topology (`T₁`, `T₂`), criteria for continuity and for being inducing in terms of boxes, and
  closed embeddings of box products from coordinatewise closed embeddings and from extending a
  family along an injection of the index set by a constant.
- `Theorems/BoxProduct/OmegaPlusOne.lean`: `ℕ∞ ≃ₜ OnePoint ℕ`, the basic neighbourhoods `nbhd x k` in
  a box product of copies of `ℕ∞`, and closed embeddings of such box products (and of their
  countable-support `Σ`-subspaces) into box products of `OnePoint ℕ` along an injection of the index
  set.
- `Theorems/Lawrence/Regressive.lean`: pure ordinal combinatorics of gap-preserving regressive
  functions on the limits below a limit ordinal (finiteness of the finite-fibre data, the sequence
  `σ` and the set `τ`, the successor extension, and the structure of an "end" with an infinite fibre).
- `Theorems/Lawrence/PressingDown.lean`: a regressive function on the limits below `ω₁` has a
  fibre that is infinite below some limit (Fodor's lemma).
- `Theorems/Lawrence/Coding.lean`: the coding of neighbourhoods by uncountable (resp. countably
  infinite, under `2 ^ ℵ₁ = 𝔠`) subsets of `ω₁`, by fresh selection.
- `Theorems/Lawrence/Code.lean`: codes `(γ, r, u)`, their order and equivalence, the point `pt` of a
  code in the box product, chains of codes, least disagreement of incomparable codes, and the facts
  about points of successor codes.
- `Theorems/Lawrence/Closed.lean`: the open-closed sets `U(c)`, the sets `V(c)`, `D(c)`, `W(c)`, and the
  closedness of the set of points of nodes, together with open neighbourhoods of node points that
  miss the points of ends.
- `Theorems/Lawrence/Main.lean`: Lawrence's theorem (Trans. Amer. Math. Soc. 348 (1996) 187–203):
  `not_normalSpace_box_omegaPlusOne` (the box product of `ω₁` copies of `ω + 1` is not normal) and,
  under `2 ^ ℵ₁ = 𝔠`, `not_normalSpace_sigma_box_omegaPlusOne` for its `Σ`-subproduct. The proof is
  a reorganisation of Lawrence's argument.

## Lipham spaces: witnesses

Nondegenerate `T₁` biconnected spaces without a dispersion point realising rows of the
`lipham-spaces` study.

- `TopologyByExample/Theorems/LiphamGeneral.lean`: the core intersection property and the
  countable dispersion sets it gives, the failures implied by a failure of the Hausdorff axiom in
  a `T₁` space, homogeneity criteria from points not separated by disjoint neighbourhoods, a Baire
  criterion for spaces covered by open images of Baire spaces, and the failure of first
  countability at every point of an uncountable power of `ℕ`.
- `TopologyByExample/Theorems/PortBouquetSeparation.lean` and `SharpBouquetSeparation.lean`: port
  bouquets and product-collar bouquets are Hausdorff, regular or completely regular when the base
  and the fibre are; over an infinite fibre the shared ports of a port bouquet are not first
  countable.
- `Theorems/CdhPairsStabilizers.lean` shows that each connected subset of the complement
  of a finite set lies in a single orbit of its pointwise stabiliser in a separable
  perfect T₁ countable dense homogeneous space. `Theorems/CdhPairs.lean` deduces
  transitivity on ordered pairs of distinct points in the compact connected separable
  and the connected locally connected Polish cases. `Theorems/CdhPairsComponents.lean`
  extends swaps across open components and is also used in `LeafBundle029.lean`.
- `TopologyByExample/Theorems/SeparableCdhOrbits.lean`: every homeomorphism orbit of a separable
  countable dense homogeneous space is open, so a preconnected one is homogeneous. The
  countable-tightness version in `TightCdhOrbits.lean` is now its corollary.
- `TopologyByExample/Theorems/ConeBlowUp.lean`: the cone blow-up of a metric space at a point
  with a separable fibre, generalising `MillerConeBlowUp.lean`, with the transfer and reflection
  of separation, countability, covering, metrizability, Baire and homogeneity properties.
- `TopologyByExample/Theorems/DoubleJonesLocal.lean`: the Jones argument localised at the upper end
  of a deleted double Jones space.
- `TopologyByExample/Theorems/IdempotentUltrafilter.lean`: a free idempotent ultrafilter on `ℤ`
  contains every subgroup `nℤ`, `n ≠ 0`.
- `TopologyByExample/Operators/SumReflection.lean`: a sum is not regular, completely regular, first
  or second countable or Lindelöf when a summand is not, and a point of a summand with no
  metrizable open neighbourhood has none in the sum.
- `TopologyByExample/Spaces/LiphamFibres.lean`: facts about the library spaces used as fibres (the
  Arens square, the deleted rational Bernstein–Niemytzki corkscrew, the Tychonoff corkscrew and
  plank, the Sorgenfrey line, `ℕ ^ 𝔠`, the double arrow square, the rational sequence topology and
  Pol's space, which is totally disconnected).
- `TopologyByExample/Spaces/LiphamSharpWitnesses.lean`, `LiphamAmalgamWitnesses.lean`,
  `LiphamPortWitnesses.lean`, `LiphamSeparationWitnesses.lean`,
  `LiphamUniformPortWitnesses.lean` and `LiphamPolWitnesses.lean`: product-collar and port bouquets
  over the metric bridge trees and the complete metric amalgam.
- `TopologyByExample/Spaces/LiphamDoubledWitnesses.lean`: doubling a point of a Lipham space keeps
  it a Lipham space; the planar Cantor tree set and the complete metric amalgam have countable
  dispersion sets.
- `TopologyByExample/Spaces/LiphamMultipliedWitnesses.lean`,
  `LiphamRefinedWitnesses.lean` and `LiphamGluedWitnesses.lean`: a point replaced by many copies,
  the topology refined at a point, and a point blown up into a fibre space, with their witnesses.
- `TopologyByExample/Spaces/LiphamThinProductWitnesses.lean`: witnesses over the thin bridge
  product over `σ(2 ^ ℝ)`.
- `TopologyByExample/Spaces/LiphamConeWitnesses.lean`, `LiphamConeSums.lean`,
  `LiphamConeFranklin.lean`, `LiphamConeDoubleArrow.lean` and `LiphamConeCorkscrew.lean`: cone
  blow-ups of the planar Cantor tree set and the complete metric amalgam.
- `TopologyByExample/Spaces/LiphamUltrafilter.lean`: copies of `ℤ` with the topology of a free
  idempotent ultrafilter, indexed by `ℕ ⊕ ℝ` and glued along a sum ultrafilter; a homogeneous,
  separable, locally connected Lipham space that is not countable dense homogeneous.

## Homeomorphism groups: rigid slot sums, invariant summands and copies

- `Spaces/RigidSlots.lean`: the sums `RigidSlots.Space m` of `m n` copies of the `2n`-th rigid
  dendrite; every homeomorphism permutes the slots of each type, so `Homeo` is the product of the
  symmetric groups (`eq_slotHomeo`); group properties, compact-open group, orbits, separability and
  metrizability read off from `m`. `Spaces/RigidSlots/Family.lean`: the family's conditions and
  member witnesses. `Spaces/RigidSlots/Compact.lean`: one-point compactifications, whose point at
  infinity every homeomorphism fixes.
- `Theorems/HomeomorphismGroupSums.lean`: a preconnected summand lacking a clopen-hereditary
  property of the other summand is invariant under every homeomorphism of the sum, so the group
  splits; `Theorems/HomeomorphismGroupSums/Records.lean` states the resulting transfers.
- `Operators/CofinitePointHomeoTransfers.lean`: in the cofinite-point extension of an infinite
  Hausdorff space without isolated points, the added point is fixed, so the homeomorphism groups
  agree; `…/Records.lean` states the transfers.
- `Operators/DiscreteProductTransfers.lean`: the homeomorphisms of `D × X` with `D` discrete and `X`
  connected, decomposed into a permutation of `D` and slice homeomorphisms; `…/Records.lean` states
  the transfers.
- `Operators/DecoratedSuspensionCDH.lean`: decorated suspensions and two-pole extensions of nonempty
  separable spaces are not countable dense homogeneous; their unconditional `Nonempty` instances.
- `Theorems/HomeomorphismGroupNonHausdorff.lean`: a homogeneous, strongly locally homogeneous
  non-Hausdorff space is bihomogeneous, strongly 2-homogeneous when connected, and lacks the fixed
  point property when disconnected.
- `Theorems/InfinitePermutation.lean`: a permutation of infinite order on an infinite type.
- `Cardinals/FiniteProfileCopies.lean`: the finite cardinal profiles of two copies of the four-point
  crown and of the open extension of a point.
- `Theorems/CofiniteTopologyHomeomorphisms.lean`, `Spaces/FreeUltrafilterTopologyHomeomorphisms.lean`,
  `Theorems/PuncturedPlaneHomeomorphisms.lean`: homeomorphism-group values of the cofinite topology,
  the ultrafilter topology on `ℕ` and the integer-punctured plane.
- `Spaces/RigidContinuumCube/Connected.lean`: the rigid continuum cube is connected (powers of
  contractible spaces are contractible). `Spaces/RigidCubeQuotient/Nonempty.lean`: the large rigid
  dyadic continuum is nonempty.

## Polish spaces: rigid attachments, rigid sums and wedges

- `Theorems/EmbeddingHeredity.lean`: properties inherited along embeddings with clopen range
  (compactness, local compactness, σ-compactness, local connectedness), along continuous
  injections (total path disconnectedness, being punctiform, a countable dispersion set) and along
  embeddings (embeddability in the real line); homeomorphic images of totally disconnected sets; a
  retract of a contractible space is contractible.
- `Theorems/DenseInjectiveSequence.lean`: a preconnected separable `T₁` space with at least two
  points has an injective sequence with dense range; separable metrizable spaces are second
  countable.
- `Theorems/PreconnectedCover.lean`: a space covered by `m` disjoint nonempty open sets and by `n`
  preconnected sets has `m ≤ n` (moved out of `Spaces/RigidDendrite.lean`, whose copy in
  `Spaces/RigidAttachments.lean` is gone).
- `Theorems/CoveringDimCountableSum.lean`: the countable closed sum theorem for covering dimension
  in normal spaces, with the swelling lemmas it uses.
- `Operators/SumPreconnected.lean`: a preconnected sum has a summand with at most one point.
- `Theorems/SumRigidSeparation.lean`: a sum of rigid spaces is rigid when a preconnected summand
  has no clopen copy in the other; the seventeen separations by clopen-hereditary properties.
- `Operators/RigidAttachmentGeneral.lean`, `RigidAttachmentOp.lean`, `RigidAttachmentDimension.lean`
  and `RigidAttachmentDispersion.lean`: the rigid-attachment operator `RigidAttachmentOp`
  (rigid-dendrite subtrees attached along a dense injective sequence) and its transfer theorems.
- `Operators/PuncturedRigidAttachment.lean`, `…Dense.lean`, `…Rigid.lean`, `…Dim.lean` and
  `…Op.lean`: the punctured rigid attachment `PuncturedRigidAttachmentOp` (the free ends of the
  attached edges removed) and its transfer theorems.
- `Operators/WedgeAtHomeomorph.lean`: homeomorphisms of a summand fixing the basepoint extend to
  the wedge. `Operators/WedgeRigidity.lean`: closed-point wedges with a summand that has a
  dispersion point, is homogeneous, or is strongly locally homogeneous are not rigid.
- `Theorems/ProductNonGroup.lean`: if the product of a preconnected space and a totally
  disconnected space admits a topological group structure, so does the preconnected factor.
- `Spaces/CubeBouquet.lean`: the convergent bouquet of cubes, main's shrinking bouquet
  `Sweep30F2Witnesses.BouquetOfCubes` (`Theorems/Consolidated/Sweep30Part05.lean`): it is metrizable,
  has the fixed-point property, has the origin as a cut point and is not rigid.
- `Spaces/DyadicL2GroupDimension.lean`, `Theorems/PolishSpacesPlaneValues.lean`,
  `Spaces/ErdosNormExtensionValues.lean` and `Theorems/PolishSpacesPseudoArcValues.lean`: values of
  the dyadic `ℓ²` group, the integer-punctured and irrational-coordinate planes, the Erdős
  norm-graph extension, and the pseudo-arc and its countable power.
- `Theorems/PseudoArcExtensionSwaps.lean` and `Theorems/PseudoArcExtensionPower.lean`: the swap
  and countable-power fixed-point arguments of the pseudo-arc solutions, moved from
  `OpenProblems/Resolved/` into the main library.

## Compact groups

`Theorems/CompactCharacterDuality` realises characters of the discrete dual
of a compact Hausdorff abelian group by evaluation. The other
`CompactCharacter` modules construct one-parameter subgroups distinguished
by finite-dimensional unitary representations. In particular, every closed
subgroup with a nontrivial identity component contains an arc through the
identity. The three `CompactCube` modules use nested compact cosets to
embed the Hilbert cube in every infinite-dimensional first-countable
compact Hausdorff group.

## Rays with repeated attachments

`Spaces/AttachedRays` specialises the construction in `Spaces/AttachedRay/` to
the acyclic binary icosahedral complex, the suspended real projective plane,
and a wedge of both kinds of complex. The basepoint is a zero-cell. The
construction includes the ray itself as well as the attached copies. The
modules give a CW structure, dimension bounds, homeomorphisms supported on
an edge, compact-stage induction and obstructions to finite generation.
`Theorems/CompactVanishing` tests vanishing of singular homology and simple
connectivity on subspaces containing arbitrary compact sets.
`Theorems/SphereProductHomology` uses the sphere splitting to transfer finite
generation and compute Euler characteristics without a compactness assumption.
