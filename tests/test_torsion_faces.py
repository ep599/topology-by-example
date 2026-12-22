"""Replay the torsion obstruction and the alternative 34-cube coordinates."""

from pathlib import Path
import json

import pytest

from topology_by_example.cube_recipes import additional_suppliers, replay_many
from topology_by_example.finite_sums import EULER, FG, HFPP
from topology_by_example.profile_dag import OperatorEngine, extract_theory_cnf
from topology_by_example.torsion_faces import FiniteCorrections, variants


@pytest.mark.integration
def test_torsion_orbit_cardinality_obstruction(real_content):
    theory = extract_theory_cnf(real_content)
    axes = ("semiregular", "countable-pi-character", "torsion-homeomorphism-group",
            "finitely-many-orbits", "density-at-most-c", "cardinality-at-most-2-to-c")
    rows, truncated = theory.enumerate_models(axes)
    assert not truncated
    assert set(range(64)) - set(rows) == {0b011111}


@pytest.mark.integration
def test_torsion_without_weak_lindelofness(real_content):
    tree = "private-extension(closed-extension(rigid-cardinal-tree))"
    names = (tree, f"sum({tree},two-pole-three-point-discrete)")
    with OperatorEngine(real_content, extract_theory_cnf(real_content)) as engine:
        leaves, corrected = (row for _, row, _ in additional_suppliers(engine, names))
    for row in (leaves, corrected):
        assert row["torsion-homeomorphism-group"] and not row["weakly-lindelof"]
        assert row["pseudocompact"] and row[FG]
    assert not leaves[EULER] and corrected[EULER]


@pytest.mark.integration
def test_thirty_projections(real_content):
    seed = json.loads((Path(__file__).parents[1] / "notes/full-cubes/orbit-h34.json").read_text())
    certificates = list(variants(seed))
    original = list(variants(seed, original=True))
    assert len(original) == 20 and all(c in certificates for c in original)
    with OperatorEngine(real_content, extract_theory_cnf(real_content)) as engine:
        for marker, mode in (("complex-projective-plane", True),
                             ("four-square-suspension-wedge", "signed")):
            proofs = (dict(c, marker=marker, euler=mode) for c in certificates)
            cubes = {frozenset(c) for c in replay_many(engine, proofs)}
            assert len(cubes) == 30 and all(len(cube) == 34 for cube in cubes)


@pytest.mark.integration
def test_unmarked_euler_corrections(real_content):
    signs = {"torsion-homeomorphism-group": True, "semiregular": True, "h-space": True}
    with OperatorEngine(real_content, extract_theory_cnf(real_content)) as engine:
        suppliers = additional_suppliers(engine, ["discrete-three"])
        corrections = FiniteCorrections(engine, tuple(signs), suppliers)
        assert corrections.row({**signs, EULER: True})["euler_zero"]
        proof = corrections.row({**signs, EULER: False, HFPP: False})
        assert proof["double"] and not proof["euler_zero"]
        assert corrections.row({**signs, HFPP: True}) is None
        # The point always supplies an H-space. A change still needs
        # its own supplier, even if a correction has the required sign.
        assert corrections.row({**signs, "h-space": False}) is None
        assert corrections.row({**signs, "semiregular": False}) is None


@pytest.mark.integration
def test_rigid_comb(real_content):
    with OperatorEngine(real_content, extract_theory_cnf(real_content)) as engine:
        _, row, _ = next(additional_suppliers(engine, ["reverse-ordinal-comb"]))
    assert row["rigid"] and row["torsion-homeomorphism-group"] and row["h-space"]
    assert row["sequentially-compact"] and row["contractible"]
    assert not row["weakly-lindelof"] and not row["cardinality-at-most-2-to-c"]


@pytest.mark.integration
def test_torsion_with_large_closed_discrete_sets(real_content):
    names = ["finite-subset-order", "rigid-continuum-upper-set-sum"]
    with OperatorEngine(real_content, extract_theory_cnf(real_content)) as engine:
        finite, continuum = (row for _, row, _ in additional_suppliers(engine, names))
    for row in (finite, continuum):
        assert row["torsion-homeomorphism-group"] and row["closed-discrete-continuum"]
    assert finite["finitely-many-orbits"]
    assert continuum["radial"] and continuum["finite-dimensional"]
    assert continuum["weakly-locally-compact"] and continuum["weight-at-most-c"]
