"""Find a largest Boolean subcube of the full profile theory, or replay the experiment."""

import argparse
import hashlib
import json
from collections import Counter, defaultdict
from dataclasses import replace
from fractions import Fraction
from functools import cache
from itertools import product
from pathlib import Path
from random import SystemRandom

from pysat.examples.rc2 import RC2
from pysat.formula import WCNF
from pysat.solvers import Solver

from topology_by_example.content import load_content
from topology_by_example.profile_dag import exact_model_count, extract_theory_cnf, has_pyganak

RULES = {
    "k1-space-network-implies-countable-tightness",
    "weakly-locally-compact-network-meta-lindelof-implies-para-lindelof",
    "injectively-path-connected-isolated-implies-subsingleton",
    "connected-locally-injectively-path-connected-isolated-implies-subsingleton",
}
FIRST_NINE = {
    "hyperconnected-isolated-implies-countable-pi-weight",
    "hyperconnected-isolated-implies-homeomorphism-fixed-point",
    "locally-countable-locally-injectively-path-connected-implies-discrete",
    "locally-injectively-path-connected-isolated-implies-closed-point",
    "t0-focal-point-implies-homeomorphism-fixed-point",
    "t0-generic-point-implies-homeomorphism-fixed-point",
    "t0-torsion-finitely-many-orbits-implies-d-space",
    "td-generic-point-implies-isolated-point",
    "ultraconnected-closed-point-implies-homeomorphism-fixed-point",
}
ELEMENTARY_RULES = FIRST_NINE | {
    "core-compact-network-meta-lindelof-implies-para-lindelof",
    "core-compact-sigma-locally-finite-network-implies-countable-tightness",
    "locally-countable-baire-td-ccc-implies-countable-pi-weight",
    "locally-countable-baire-td-implies-countable-pi-character",
    "locally-countable-meta-lindelof-implies-para-lindelof",
    "locally-countable-second-category-td-implies-isolated-point",
    "nonempty-t0-torsion-finitely-many-orbits-implies-closed-point",
    "open-orbits-isolated-implies-closed-point",
    "weakly-lindelof-core-compact-network-implies-separable",
    "weakly-lindelof-locally-countable-implies-separable",
    "weakly-lindelof-weakly-locally-compact-network-implies-separable",
}
FOLLOW_UP = {
    "connected-core-compact-meta-lindelof-network-implies-countable-network",
    "connected-locally-countable-meta-lindelof-implies-countable",
    "core-compact-locally-pseudometrizable-meta-lindelof-implies-sigma-locally-finite-base",
    "core-compact-locally-pseudometrizable-weakly-lindelof-implies-countable-pi-weight",
    "finite-cantor-bendixson-rank-generic-point-implies-fixed-point-property",
    "generic-point-t0-torsion-finitely-many-orbits-implies-fixed-point-property",
    "locally-countable-baire-open-orbits-implies-partition-topology",
    "locally-countable-meta-lindelof-implies-sigma-locally-finite-network",
    "locally-countable-second-category-open-orbits-t0-implies-isolated-point",
    "locally-countable-van-douwen-large-implies-closed-discrete-continuum",
    "separable-scattered-countable-dense-homogeneous-implies-discrete",
}
SHATTER_44 = {
    "connected-core-compact-para-lindelof-implies-lindelof",
    "core-compact-pseudonormal-closed-point-implies-not-nowhere-locally-compact",
    "core-compact-pseudonormal-t0-meta-lindelof-countably-metacompact-implies-locally-relatively-compact",
    "core-compact-pseudonormal-t0-submetacompact-implies-locally-relatively-compact",
    "core-compact-pseudonormal-van-douwen-d-space-implies-locally-relatively-compact",
    "pseudonormal-t0-meta-lindelof-countably-metacompact-connected-locally-injectively-path-connected-implies-injectively-path-connected",
    "pseudonormal-t0-submetacompact-connected-locally-injectively-path-connected-implies-injectively-path-connected",
    "pseudonormal-van-douwen-d-space-connected-locally-injectively-path-connected-implies-injectively-path-connected",
    "semi-hausdorff-density-at-most-c-implies-below-measurable",
    "t0-semiregular-density-at-most-c-implies-below-measurable",
}
COMBINED = RULES | ELEMENTARY_RULES | FOLLOW_UP | SHATTER_44

# SHA-256 of sorted property names and sorted clauses before the relevant additions.
SAVED = {
    "a4d86878cc455541850ca567dbc30ab88637930e0521352e4190d8f5021c0897": "cube.json",
    "dac49160380e48c9c83ecd195662c0ae9e1f2d3a70029e95f717fbeca5e3158a": "cube-c10162590.json",
    "c5ba9569c35a4c805832d87acd302defafc664df8da66c686dc3ccd022d3bdb0": "cube-26f2d88f3.json",
    "b6b978742583a1cd140edfff62163ca19f73383632e848185fcec190aa24d0fa": "cube-b3c84db49.json",
    "82b86b2c9d703489fe6d30b67a7b33c9d7751983c5cc05a1d95b6886ba5b631a": "cube-8f80bafb4.json",
    "863dd415ad2cd8f6b9ac39f377cc200b76ffa94b9c8315a619ed8d92366ebe3e": "cube-0bd37990c.json",
    "4ca157e7c282bb47d967742c0a30569af761a7ba2a4699334e346fc364e4dc83": "cube-a258a6c85.json",
    "5f03f9681b5d9c0ecf6b828c0f60c6c0b43d192e678e497e49118409af68e92d": "cube-c0d24a887.json",
    "b105eb73786fd6d00d6450e7ad23d2120e12d062b81b53029083d456de16c020": "cube-db944c480.json",
    "42756bf21429cdba466ec30f58965b6a5464294094589cf56276d454bdb8c917": "cube-7f05ba90d.json",
    "e39746cee34d9f89e7aab5f8e3dadd2b0c060484834dc3b91f63f3e5e184175b": "cube-2e4a95a57.json",
    "aff2f39851ebef01f59445ec16fe8d3b2c90f577d242c77beae233e59b94e495": "cube-efd557876.json",
    "578afbec2a55171cda60add637c5c5c3a7e02a235a856fc1b63cfea04c3ba196": "cube-0ff82a1dc.json",
    "553cf315b0e16c13026f36dbf8e34b1e379edbb064368fc3a9a50b674b1ceddb": "cube-539142315.json",
    "673eef86c98cfdadfb1578ada1a3a089c6db7ebd807bcf2b9c6bbcf0bbd6fac7": "cube-801254e91.json",
    "888f107825f28d330f499af9945f3b9c53f981bba36e682ccf9d05f53d4a8ecf": "cube-8e14a5a37.json",
    "1abe36dbd4304a4979f2a36a8adf5b7bd36cf080312e4b1c4e46907a2cde8693": "cube-3c25c8c1e.json",
    "146411c6398f40c5cd1ad1c231e6024b32a8aabb855fb0d358b16cbca5e3abcf": "cube-01f4fac51.json",
    "8950d612c0b8ef18dc53f8d4d64b4a663039fe441dd684335b51b1dc3bb41020": "cube-e0ab73627.json",
    "75748f054b49267d293a2ae1c6636bc7b2488ee10f3cc73a0a1ada4a1cad45a9": "cube-b643b7654.json",
    "31dfa8cfe4e56c6cf695b05cb73c1e76562bdfdc3e2df4ea6a69605cf6301b9e": "cube-5d75a8a24.json",
    "4a7bf59827dcbff0fd21bf432d2da13662a4f58ab4ac46106c9e103c3fbe55d7": "cube-d59f08f0c.json",
    "f9fd3c133a929f193c499282a6f9eba54a1dacbe12138ffa5047c2dfc8918892": "cube-9899fa165.json",
    "a2e0b96dedbe109909cd9007bdb8fded7614890fcaf300d85463d02a8a1e7ccf": "cube-d74915338.json",
    "025b89cd9f76536be363b518794b967d5d168d12193c8cb42766196ea374cc48": "cube-f2d3c5232.json",
    "9ce39257cdf2943fc0e6becf3132687908ea76f6fb514f99c0950fb349175c32": "cube-bd1b86ca5.json",
    "42a2265a03501e36aea23e93455ec95adf85a1d2aade32072b645b2d204a4e28": "cube-9a77e8b92.json",
    "ed2466988874ff752e61bb6966391509628978a9038c3f033fb562f723c2fa5c": "cube-a3ea2d512.json",
}


def clauses(theory, all_contexts):
    result = set(theory.zfc_clauses)
    if all_contexts:
        for group in theory.conditional_clauses.values():
            result.update(group)
    return sorted(result)


def check(n, cnf, fixed):
    if not all(1 <= abs(x) <= n and -x not in fixed for x in fixed):
        raise ValueError("Invalid partial assignment")
    if any(fixed.isdisjoint(c) for c in cnf):
        raise ValueError("Some clause can be falsified by a completion")


def maxima(n, cnf, project=None, *, retired=()):
    """Largest unretired cubes, optionally one per distinct restriction to project."""
    def selector(x):
        return x if x > 0 else n - x

    w = WCNF()
    # The bit for clause j is set on each literal that satisfies it. This
    # lets us check a reported cube against every clause in a few hundred ORs.
    hits = [0] * (2 * n + 1)
    for j, c in enumerate(cnf):  # TheoryCNF already drops tautologies.
        w.append([selector(x) for x in c])
        for x in c:
            hits[x] |= 1 << j
    for i in range(1, n + 1):
        w.append([-i, -(n + i)])
        w.append([-i], weight=1)
        w.append([-(n + i)], weight=1)

    # A cube is contained in R iff it fixes every literal fixed by R.
    # Block that conjunction of selectors. Negating R in the profile
    # theory instead would destroy other cubes that merely intersect R.
    for background in retired:
        if not background:
            return
        w.append([-selector(x) for x in background])

    optimum = None
    with RC2(w, solver="g4", adapt=True) as solver:
        while (model := solver.compute()) is not None:
            if optimum is None:
                optimum = solver.cost
            if solver.cost != optimum:
                break
            fixed = {x if x <= n else n - x for x in model if 1 <= x <= 2 * n}
            covered = 0
            for x in fixed:
                covered |= hits[x]
            if covered.bit_count() != len(cnf) or len(fixed) != optimum or any(-x in fixed for x in fixed):
                raise ValueError("Invalid optimum")
            yield fixed
            if project is None:
                # No other optimum can strictly contain this set of fixed literals.
                solver.add_clause([-selector(x) for x in fixed])
            else:
                # Block the exact three-way state (+, -, free) on the selected properties.
                solver.add_clause([-selector(x) if x in fixed else selector(x)
                                   for i in project for x in (i, -i)])


def describe(names, fixed):
    return {"true": [p for i, p in enumerate(names, 1) if i in fixed],
            "free": [p for i, p in enumerate(names, 1) if i not in fixed and -i not in fixed]}


def sample_record(names, fixed):
    """Draw five distinct completions in advance, or all if there are fewer."""
    cube = describe(names, fixed)
    cube["false"] = [p for i, p in enumerate(names, 1) if -i in fixed]
    free = cube["free"]
    draws = {}
    rng = SystemRandom()
    while len(draws) < min(5, 1 << len(free)):
        bits = rng.getrandbits(len(free))
        draws[bits] = {
            "true": [p for j, p in enumerate(free) if bits & (1 << j)],
            "outcome": "untried", "evidence": "",
        }
    return {**cube, "status": "pending", "samples": list(draws.values())}


def retirement(record, names, cnf):
    """Validate the search record. Evidence itself needs mathematical review."""
    status = record.get("status")
    if status == "pending":
        return None
    if status not in ("provisional", "certified"):
        raise ValueError("Expected pending, provisional or certified status")
    true, false, free = (record[key] for key in ("true", "false", "free"))
    if not all(isinstance(xs, list) for xs in (true, false, free)):
        raise ValueError("Expected lists for true, false and free properties")
    if sorted(true + false + free) != sorted(names):
        raise ValueError("Record must partition the current property list")
    if status == "certified":
        if not record.get("evidence", "").strip():
            raise ValueError("Missing general construction reference")
    else:
        seen = set()
        for sample in record["samples"]:
            if sample.get("outcome") != "realised" or not sample.get("evidence", "").strip():
                raise ValueError("Every provisional sample needs a realised witness")
            if not isinstance(sample["true"], list):
                raise ValueError("Expected a list of true free properties")
            row = frozenset(sample["true"])
            if not row.issubset(free) or len(row) != len(sample["true"]) or row in seen:
                raise ValueError("Expected distinct completions on free coordinates")
            seen.add(row)
        if len(seen) < min(5, 1 << len(free)):
            raise ValueError("Too few distinct completions for provisional retirement")
    index = {p: i for i, p in enumerate(names, 1)}
    fixed = {index[p] for p in true} | {-index[p] for p in false}
    check(len(names), cnf, fixed)
    return fixed


def read_retirements(path, names, cnf):
    with path.open(encoding="utf-8") as rows:
        for line, row in enumerate(rows, 1):
            try:
                fixed = retirement(json.loads(row), names, cnf)
            except (KeyError, TypeError, ValueError, AttributeError) as exc:
                raise ValueError(f"{path}:{line}: {exc}") from exc
            if fixed is not None:
                yield fixed


def survivors(n, fixed, extra):
    """Enumerate just the relevant free coordinates, then restore the other factors of two."""
    extra = [c for c in extra if fixed.isdisjoint(c)]
    relevant = {abs(x) for c in extra for x in c} - set(map(abs, fixed))
    count = 0
    for values in product(*[(i, -i) for i in sorted(relevant)]):
        row = fixed.union(values)
        if all(not row.isdisjoint(c) for c in extra):
            count += 1
    return count << (n - len(fixed) - len(relevant))


def surviving_dimension(n, fixed, extra):
    """Largest subcube left inside a fixed cube, or None if it was eliminated."""
    remaining = [tuple(x for x in c if -x not in fixed)
                 for c in extra if fixed.isdisjoint(c)]
    # Only formerly free literals remain, so each new selector costs one dimension.
    additional = next(maxima(n, remaining), None)
    return None if additional is None else n - len(fixed) - len(additional)


def pack(literals):
    """Two bits per property, low bit for fixed false and high bit for fixed true."""
    result = 0
    for x in literals:
        result |= 1 << (2 * (abs(x) - 1) + (x > 0))
    return result


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def fixed_mask(cube):
    """Select both bits of each fixed property."""
    pairs = (cube.bit_length() + 1) // 2
    even_bits = ((1 << (2 * pairs)) - 1) // 3
    return ((cube | (cube >> 1)) & even_bits) * 3


def unpack(cube):
    result = set()
    for bit in bits(cube):
        pair, sign = divmod(bit.bit_length() - 1, 2)
        result.add(pair + 1 if sign else -(pair + 1))
    return result


def group_counts(n, cubes, forbidden):
    """Count assignments in a union of cubes, before and after excluding forbidden cubes."""
    # Put coordinates with similar frequencies together. In particular we
    # often see pairs where exactly one or the other is free in every cube.
    freq = Counter(bit for cube in cubes for bit in bits(cube))
    variables = {b if b.bit_length() % 2 else b >> 1
                 for b in set(freq).union(*(bits(c) for c in forbidden))}

    def order(bit):
        a, b = freq[bit], freq[2 * bit]
        return min(a, b), min(a + b, len(cubes) - a - b)

    weights = {sign * bit: sign << (2 * i)
               for i, bit in enumerate(sorted(variables, key=order)) for sign in (1, 2)}

    def encode(terms):
        return frozenset(sum(weights[b] for b in bits(t)) for t in terms)

    @cache
    def size(width, keep, avoid):
        # The empty conjunction matches everything. Missing coordinates
        # contribute a factor of two, including those skipped by reordering.
        if not keep or 0 in avoid:
            return 0
        if len(keep) == 1 and not avoid:
            return 1 << (width - next(iter(keep)).bit_count())
        if 0 in keep:
            return (1 << width) - size(width, avoid, frozenset())
        top = (max(max(keep), max(avoid, default=0)).bit_length() + 1) // 2
        bit = 1 << (2 * top - 2)

        def restrict(terms, inconsistent):
            return frozenset(t & (bit - 1) for t in terms if not t & inconsistent)

        return sum(size(top - 1, restrict(keep, v), restrict(avoid, v))
                   for v in (bit, 2 * bit)) << (width - top)

    terms = encode(cubes)
    result = size(n, terms, frozenset()), size(n, terms, encode(forbidden))
    size.cache_clear()
    return result


def union_counts(n, cubes, extra):
    """Partition packed cubes by the coordinates fixed in every cube."""
    always = (1 << (2 * n)) - 1
    for cube in cubes:
        always &= fixed_mask(cube)
    groups = defaultdict(list)
    for cube in cubes:
        groups[cube & always].append(cube & ~always)
    # Each extra clause forbids the cube falsifying all its literals.
    forbidden = [pack(-x for x in c) for c in extra]
    before = after = 0
    for assignment, group in groups.items():
        common = group[0]
        for cube in group:
            common &= cube
        fixed = assignment | common
        mask = fixed_mask(fixed)
        avoid = [c & ~mask for c in forbidden if not c & mask & ~fixed]
        a, b = group_counts(n - fixed.bit_count(), [t ^ common for t in group], avoid)
        before += a
        after += b
    return before, after


def replay(content, theory, after, args):
    # Recompute the characterisation clauses as well as the explicit implications.
    rules = args.rules or RULES
    old = replace(content, theorems={k: v for k, v in content.theorems.items() if k not in rules})
    before = clauses(extract_theory_cnf(old), args.all_contexts)
    digest = hashlib.sha256(json.dumps([theory.all_props, before]).encode()).hexdigest()
    print("Baseline SHA-256:", digest)
    extra = sorted(set(after) - set(before))
    if len(extra) != len(rules) or set(before) - set(after):
        raise ValueError(f"Expected exactly {len(rules)} additional clauses")
    with Solver(name="g4", bootstrap_with=before) as solver:
        gaps = sum(solver.solve(assumptions=[-x for x in c]) for c in extra)
    essential = 0
    for c in extra:
        with Solver(name="g4", bootstrap_with=[d for d in after if d != c]) as solver:
            essential += solver.solve(assumptions=[-x for x in c])
    print("Not implied before:", gaps, "Still needed alongside the other additions:", essential)

    n = theory.nvars
    support = sorted({abs(x) for c in extra for x in c})
    print("Properties in pattern order:", *(theory.all_props[i - 1] for i in support))
    cubes, intact = [], []
    dim = None
    results, counts, dimensions = {}, Counter(), {}
    for fixed in maxima(n, before, None if args.census else support):
        if dim is None:
            dim = n - len(fixed)
        pattern = "".join("+" if i in fixed else "-" if -i in fixed else "?" for i in support)
        counts[pattern] += 1
        if pattern not in results:
            results[pattern] = Fraction(survivors(n, fixed, extra), 2**dim)
            if args.census and results[pattern]:
                dimensions[pattern] = surviving_dimension(n, fixed, extra)
        if args.census:
            cubes.append(pack(fixed))
            if results[pattern] == 1:
                intact.append(cubes[-1])
    if dim is None:
        raise ValueError("The baseline theory is inconsistent")
    print("Before:", len(before), "clauses, maximum dimension", dim)
    if not args.census or args.patterns:
        for pattern, fraction in sorted(results.items()):
            print(pattern, fraction, f"({counts[pattern]} cubes)" if args.census else "",
                  f"largest subcube dimension {dimensions[pattern]}" if pattern in dimensions else "")
    print("Largest fraction left:", max(results.values()))
    if args.census:
        histogram = Counter()
        for pattern, count in counts.items():
            histogram[results[pattern]] += count
        for fraction, count in sorted(histogram.items()):
            print(f"{count} cubes retain {fraction} of their assignments")
        print("At least half excluded:", sum(c for f, c in histogram.items() if 2 * f <= 1))
        by_dimension = Counter()
        for pattern, dim_left in dimensions.items():
            by_dimension[dim_left] += counts[pattern]
        for dim_left, count in sorted(by_dimension.items()):
            print(f"{count} cubes have largest surviving subcube dimension {dim_left}")
        fixed_sets = set(map(fixed_mask, cubes))
        print(len(cubes), "cubes with", len(fixed_sets), "distinct sets of free properties")
        ever_fixed = 0
        for mask in fixed_sets:
            ever_fixed |= mask
        print("Always free:", n - ever_fixed.bit_count() // 2)
        print("Union before and after:", *union_counts(n, cubes, extra))
    if args.global_count:
        if rules == ELEMENTARY_RULES:
            omit = ELEMENTARY_RULES - FIRST_NINE
            first = replace(content, theorems={k: v for k, v in content.theorems.items() if k not in omit})
            middle = clauses(extract_theory_cnf(first), args.all_contexts)
            print("All rows after the first nine:", exact_model_count(n, middle)[0])
        print("All rows before and after:", exact_model_count(n, before)[0],
              exact_model_count(n, after)[0])
    if digest in SAVED:
        cube = json.loads(Path(__file__).with_name(SAVED[digest]).read_text())
        fixed = {i if p in cube["true"] else -i for i, p in enumerate(theory.all_props, 1)
                 if p not in cube["free"]}
        check(n, before, fixed)
        if describe(theory.all_props, fixed) != cube or n - len(fixed) != dim:
            raise ValueError("Invalid saved optimum")
        print("Saved cube:", survivors(n, fixed, extra), "of", 2**dim, "left")
    # If an old optimum survives intact, the dimension cannot have fallen.
    # Every current optimum must then have been an old optimum as well.
    return intact


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--replay", dest="rules", action="store_const", const=RULES,
                      help="measure the four rules on this checkout")
    mode.add_argument("--elementary", dest="rules", action="store_const", const=ELEMENTARY_RULES,
                      help="replay the twenty elementary exclusions instead of the original four")
    mode.add_argument("--shatter-44", dest="rules", action="store_const", const=SHATTER_44,
                      help="replay the ten implications targeting the remaining 44-dimensional cubes")
    mode.add_argument("--combined", dest="rules", action="store_const", const=COMBINED,
                      help="replay all 45 implications together against the same baseline")
    mode.add_argument("--batch", type=Path, help="replay a file of theorem IDs, one per line")
    parser.add_argument("--save-maxima", type=Path, metavar="FILE",
                        help="save all current maxima as JSON lines for the next search")
    parser.add_argument("--retirements", type=Path, metavar="FILE",
                        help="omit retired cubes and their subcubes from the current search")
    parser.add_argument("--draw", type=Path, metavar="FILE",
                        help="write a fresh pending sample record for the first optimum")
    parser.add_argument("--census", action="store_true", help="replay and count all maxima before and after")
    parser.add_argument("--patterns", action="store_true", help="show individual patterns during a census")
    parser.add_argument("--global-count", action="store_true",
                        help="replay and count the entire theory before and after (needs pyganak)")
    parser.add_argument("--all-contexts", action="store_true",
                        help="also require the full row to survive each conditional theory")
    args = parser.parse_args()
    if args.global_count and not has_pyganak():
        parser.error("--global-count requires pyganak")
    content = load_content(study_manifests=False)
    if content.problems:
        parser.error("\n".join(content.problems))
    if args.batch:
        args.rules = set(args.batch.read_text(encoding="utf-8").split())
        if not args.rules:
            parser.error("The batch is empty")
        missing = args.rules - content.theorems.keys()
        if missing:
            parser.error("Unknown theorem IDs: " + ", ".join(sorted(missing)))
    theory = extract_theory_cnf(content)
    after = clauses(theory, args.all_contexts)
    intact = []
    if args.rules or args.global_count or (args.census and not args.retirements):
        intact = replay(content, theory, after, args)
    retired = []
    if args.retirements:
        try:
            retired = list(read_retirements(args.retirements, theory.all_props, after))
        except ValueError as exc:
            parser.error(str(exc))
        print("Active retirements:", len(retired))
    if intact and not retired:
        current = map(unpack, intact)
    else:
        current = maxima(theory.nvars, after, retired=retired)
    fixed = next(current, None)
    if fixed is None:
        if retired:
            print("No unretired strong cubes remain.")
            return
        parser.error("The theory is inconsistent")
    label = "Unretired" if retired else "Current"
    print(f"{label}:", len(after), "clauses, maximum dimension", theory.nvars - len(fixed))
    if args.draw:
        with args.draw.open("x", encoding="utf-8") as out:
            print(json.dumps(sample_record(theory.all_props, fixed)), file=out)
    if args.save_maxima:
        with args.save_maxima.open("x", encoding="utf-8") as out:
            print(json.dumps(describe(theory.all_props, fixed)), file=out)
            total = 1
            for total, cube in enumerate(current, 2):
                print(json.dumps(describe(theory.all_props, cube)), file=out)
        print(f"{label} maximum cubes:", total)
    elif args.census:
        print(f"{label} maximum cubes:", 1 + sum(1 for _ in current))
    print(json.dumps(describe(theory.all_props, fixed), indent=2))


if __name__ == "__main__":
    main()
