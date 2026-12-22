"""Small faces of the orbit cubes, including Euler corrections without a marker."""

from itertools import combinations, product

from .content import established_conditions, parse_expr
from .cube_growth import Sums
from .cube_recipes import (
    CLOPEN_AXES, _evaluate, _finite_rational, _inputs, additional_suppliers, matrix,
)
from .finite_sums import EULER, HFPP, sum_laws
from .full_cubes import Pool
from .profile_seeds import supplement

TORSION = "torsion-homeomorphism-group"
TREE = "private-extension(closed-extension(rigid-cardinal-tree))"
COMB = "reverse-ordinal-comb"
FIVE = "two-pole-three-point-discrete"
NINE = f"two-pole-extension(two-pole-extension({FIVE}))"
CORRECTIONS = ("one-point-space", f"private-extension({NINE})")
BALANCED = f"sum({CORRECTIONS[1]},{CORRECTIONS[0]})"
EXTRA_RECIPES = (TREE, f"private-extension({COMB})")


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


def euler_value(engine, recipe):
    """Recover the integer from the actual expression, or None if unsupported.

    This local calculation never adds a theorem or an inferred catalogue
    property. In particular a false Euler-zero bit supplies no integer.
    """
    named = _inputs(engine, (recipe,))

    def verified(key, decl):
        t = engine.content.theorems.get(key)
        return (t is not None and t.status == "lean" and not t.axioms and not t.conditions
                and t.lean == f"TopologyByExample.{decl}")

    def value(expr):
        # hasEuler_zero_iff is definitional. The equivalence
        # hasEuler_iff_over_rat identifies both alternating-sum conventions.
        row = _evaluate(engine, named, expr)[0]
        if row.get(EULER):
            return 0
        if row.get("rationally-acyclic") and verified(
                "rationally-acyclic-euler-value", "CWComplexes.HasEulerOver.of_acyclic"):
            return 1
        if isinstance(expr, str):
            if established_conditions(engine.content, expr).get("euler-minus-one") == "lean":
                return -1
            return None
        op, args = expr
        if op == "sum" and verified("sum-euler-value", "IndependentProjection.HasEuler.sum"):
            a, b = map(value, args)
            return None if a is None or b is None else a + b
        if op == "two-pole-extension" and verified(
                "two-pole-euler-characteristic", "TwoPoleExtension.hasEuler"):
            z = value(args[0])
            return None if z is None else 2 - z
        if op == "private-extension" and verified(
                "private-extension-euler-characteristic", "PrivateExtension.hasEuler"):
            return value(args[0])
        return None

    return value(parse_expr(recipe))


class FiniteCorrections:
    """Apply SumCoordinates.realise_unmarked_signed to individual signed rows.

    Both corrections occur at least once. A property on which even one
    correction has unknown sign can only be requested on its changed side,
    and still requires an independent supplier forcing that change.
    """

    def __init__(self, engine, props, sources):
        if tuple(euler_value(engine, n) for n in CORRECTIONS) != (1, -1):
            raise ValueError("missing signed Euler evidence")
        pos, neg = (row for _, row, _ in additional_suppliers(engine, CORRECTIONS))
        if not all(r.get("finite") for r in (pos, neg)):
            raise ValueError("missing finite correction evidence")
        # Evaluate the actual sum separately. A single point next to a
        # nontrivial connected summand is fixed, even if that summand
        # admits fixed-point-free permutations. No doubling in this case.
        self.balanced = {}
        if euler_value(engine, BALANCED) == 0:
            _, direct, _ = next(additional_suppliers(engine, (BALANCED,)))
            self.balanced = direct.copy()
            supplement(self.balanced, EULER, True, BALANCED)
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
        if assignment.get(HFPP):
            if assignment.get(EULER) and self.balanced.items() >= assignment.items():
                return {"summands": [BALANCED], "double": False, "euler_zero": True}
            return None
        if any(assignment.get(p) == self.sums.laws[p] for p in self.one_sided):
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
