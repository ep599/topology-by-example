"""Replay the torsion obstruction and the alternative 34-cube coordinates."""

from pathlib import Path
import json

import pytest

from topology_by_example.cube_recipes import additional_suppliers, replay_many
from topology_by_example.finite_sums import EULER, FG, HFPP
from topology_by_example.profile_dag import OperatorEngine, extract_theory_cnf
from topology_by_example.torsion_faces import (
    BALANCED, CORRECTIONS, FIVE, NINE, FiniteCorrections, euler_value, variants,
)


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
    signs = {"torsion-homeomorphism-group": True, "weakly-lindelof": False,
             "pseudocompact": True, FG: True, EULER: True}
    with OperatorEngine(real_content, extract_theory_cnf(real_content)) as engine:
        sources = list(additional_suppliers(engine, [tree]))
        _, leaves, _ = sources[0]
        assert leaves["torsion-homeomorphism-group"] and not leaves["weakly-lindelof"]
        assert leaves["pseudocompact"] and leaves[FG] and not leaves[EULER]
        assert FiniteCorrections(engine, tuple(signs), sources).row(signs)["euler_zero"]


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


@pytest.mark.integration
def test_signed_euler_values(real_content, monkeypatch):
    pole = f"two-pole-extension({FIVE})"
    with OperatorEngine(real_content, extract_theory_cnf(real_content)) as engine:
        assert euler_value(engine, FIVE) == -1
        assert euler_value(engine, pole) == 3
        assert euler_value(engine, NINE) == -1
        assert euler_value(engine, "sum(one-point-space,one-point-space)") == 2
        assert euler_value(engine, "two-pole-extension(sum(one-point-space,one-point-space))") == 0
        assert euler_value(engine, "discrete-three") is None
        assert tuple(euler_value(engine, name) for name in CORRECTIONS) == (1, -1)
        assert euler_value(engine, BALANCED) == 0
        for theorem, expr in [
                ("rationally-acyclic-euler-value", "one-point-space"),
                ("sum-euler-value", "sum(one-point-space,one-point-space)"),
                ("two-pole-euler-characteristic", NINE),
                ("private-extension-euler-characteristic", CORRECTIONS[1])]:
            with monkeypatch.context() as m:
                m.delitem(real_content.theorems, theorem)
                assert euler_value(engine, expr) is None


@pytest.mark.integration
def test_euler_correction_with_trivial_first_homology(real_content):
    signs = {"torsion-homeomorphism-group": True, "trivial-first-homology": True,
             EULER: True, "semiregular": True}
    with OperatorEngine(real_content, extract_theory_cnf(real_content)) as engine:
        positive, negative = (r for _, r, _ in additional_suppliers(engine, CORRECTIONS))
        for row in (positive, negative):
            assert row["finite"] and row["trivial-first-homology"]
            assert row["semiregular"] and row["torsion-homeomorphism-group"]
        corrections = FiniteCorrections(engine, tuple(signs), additional_suppliers(engine, CORRECTIONS))
        fixed = corrections.row({**signs, HFPP: True})
        assert fixed["summands"] == [BALANCED] and not fixed["double"]
        assert corrections.row({**signs, HFPP: False})["double"]
        assert corrections.row({**signs, HFPP: True, EULER: False}) is None
