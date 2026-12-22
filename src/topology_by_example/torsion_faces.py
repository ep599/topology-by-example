"""Small faces of the orbit cubes, including Euler corrections without a marker."""

from itertools import combinations, product

from .content import established_conditions
from .cube_growth import Sums
from .cube_recipes import CLOPEN_AXES, _finite_rational, additional_suppliers, matrix
from .finite_sums import EULER, HFPP, sum_laws
from .full_cubes import Pool

TORSION = "torsion-homeomorphism-group"
TREE = "private-extension(closed-extension(rigid-cardinal-tree))"
COMB = "reverse-ordinal-comb"
FIVE = "two-pole-three-point-discrete"
CORRECTIONS = ("one-point-space", f"private-extension({FIVE})")
EXTRA_RECIPES = (TREE, f"sum({TREE},{FIVE})", f"private-extension({COMB})",
                 f"sum({COMB},{FIVE})")


def variants(seed, *, original=False):
    """Change the observed coordinates, keeping the actual spaces in the certificate."""
    extent = ("countable-extent", "limit-point-compact")
    if not original:
        extent += ("closed-discrete-continuum",)
    choices = (("alpha-1", "alpha-1-5", "alpha-2", "alpha-3", "alpha-4"),
               ("quasi-sober", "well-filtered"), extent)
    for axes in product(*choices):
        changes = seed["changes"].copy()
        for options, new in zip(choices, axes, strict=True):
            changes[new] = changes.pop(options[0])
        yield dict(seed, changes=changes)


class FiniteCorrections:
    """Apply SumCoordinates.realise_unmarked_signed to individual signed rows.

    Both corrections occur at least once. A property on which even one
    correction has unknown sign can only be requested on its changed side,
    and still requires an independent supplier forcing that change.
    """

    def __init__(self, engine, props, sources):
        if established_conditions(engine.content, FIVE).get("euler-minus-one") != "lean":
            raise ValueError("missing Euler -1 evidence")
        # PrivateExtension.hasEuler preserves the integer, not just its vanishing.
        pos, neg = (row for _, row, _ in additional_suppliers(engine, CORRECTIONS))
        if not pos.get("rationally-acyclic") or not all(r.get("finite") for r in (pos, neg)):
            raise ValueError("missing finite correction evidence")
        laws = sum_laws(engine, props)
        laws.update(dict.fromkeys(set(props).intersection(CLOPEN_AXES), True))
        laws = {p: v for p, v in laws.items() if engine.content.properties[p].lean_invariant
                and p not in (EULER, HFPP)}
        self.one_sided = {p for p, v in laws.items() if neg.get(p) != v or pos.get(p) != v}
        # The ordinary matrix also checks finite clopens for the group laws.
        eligible = ((n, r, m) for n, r, m in sources if _finite_rational(engine, n, r))
        rows, labels = matrix(engine, laws, marked=False, expanded=True, sources=eligible)
        self.sums = Sums(Pool(tuple(laws), rows), labels, laws)

    def row(self, assignment):
        if assignment.get(HFPP) or any(assignment.get(p) == self.sums.laws[p]
                                       for p in self.one_sided):
            return None
        signs = {p: v for p, v in assignment.items() if p not in (EULER, HFPP)}
        if proof := self.sums.row(signs):
            return {**proof, "corrections": CORRECTIONS, "double": True,
                    "euler_zero": assignment.get(EULER, True)}
        return None


def inspect_faces(cubes, witnesses, corrections, frontier, size):
    """Test every assignment even when an extension or a smaller face is blocked."""
    faces = {axes for cube in cubes for axes in combinations(sorted(cube), size - 1)}
    missing, extra, excluded = [], [], []
    complete = ordinary = 0
    for axes in sorted(faces):
        coordinates = (*axes, TORSION)
        before = len(missing) + len(excluded)
        start = len(extra)
        for bits in product((False, True), repeat=size):
            row = dict(zip(coordinates, bits, strict=True))
            if witnesses.row(row) is not None:
                continue
            if proof := corrections.row(row):
                extra.append({"row": row, "proof": proof})
            elif obstruction := frontier.obstruction(row):
                excluded.append({"row": row, **obstruction})
            else:
                missing.append(row)
        if len(missing) + len(excluded) == before:
            complete += 1
            ordinary += len(extra) == start
    return {"size": size, "faces": len(faces), "before_corrections": ordinary,
            "full": complete, "additional": extra, "excluded": excluded, "missing": missing}
