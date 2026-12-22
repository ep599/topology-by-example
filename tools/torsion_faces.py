"""Replay the 34-cubes and count their torsion faces. See notes/full-cubes/torsion.md."""

import argparse
from dataclasses import replace
import json

from grow_cubes import ADDITIONAL, DIRECTORY, EXTRA, catalogue
from topology_by_example.content import load_content
from topology_by_example.cube_recipes import additional_suppliers, replay_many, suppliers
from topology_by_example.full_cubes import Frontier, contexts
from topology_by_example.profile_clauses import irredundant_prefix
from topology_by_example.profile_dag import OperatorEngine, extract_theory_cnf
from topology_by_example.torsion_faces import (
    COMB, EXTRA_RECIPES, TORSION, FiniteCorrections, inspect_faces, variants,
)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--original", action="store_true", help="use the original 20 projections")
    parser.add_argument("--size", type=int, choices=(2, 3, 4, 5), default=4)
    args = parser.parse_args()
    content = load_content(study_manifests=False)
    if content.problems:
        raise ValueError(content.problems)
    theory = extract_theory_cnf(content)
    theory = replace(theory, zfc_clauses=irredundant_prefix(theory.zfc_clauses))
    seed = json.loads((DIRECTORY / "orbit-h34.json").read_text())
    with OperatorEngine(content, theory) as engine:
        cubes = list(replay_many(engine, variants(seed, original=args.original)))
    props = sorted({TORSION}.union(*cubes))
    extra = list(EXTRA_RECIPES)
    if "pointed-higman-order" in content.spaces:
        extra.append(f"product({COMB},pointed-higman-order)")
    with OperatorEngine(content, theory) as engine:
        # Preserve torsion while forcing semiregularity, isolated points and small
        # local π-bases. The engine checks the T₀ hypothesis of the transfer.
        extra.extend(f"private-extension({name})"
                     for name, row, _ in suppliers(engine, expanded=False)
                     if row.get(TORSION) and row.get("t0"))
        extra = list(dict.fromkeys(extra))
        witnesses = catalogue(engine, props, {}, extra)
    with OperatorEngine(content, theory) as engine:
        sources = list(suppliers(engine, expanded=True, extra=EXTRA))
        sources.extend(additional_suppliers(engine, [*ADDITIONAL, *extra]))
        corrections = FiniteCorrections(engine, props, sources)
    with Frontier(theory, contexts(content, theory)) as frontier:
        result = inspect_faces(cubes, witnesses, corrections, frontier, args.size)
    print(json.dumps({"projections": len(cubes), **result}, indent=2))


if __name__ == "__main__":
    main()
