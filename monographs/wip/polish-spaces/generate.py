"""Deterministic generator for data-backed LaTeX tables, diagrams, and appendices
of Topology by Example WIP: Polish Spaces.

Reads canonical data from content/, data/sources/index.yaml, and
content/certificates/polish-spaces/witnesses.json.
"""
from __future__ import annotations

import argparse
import datetime as dt
import re
import sys
from pathlib import Path

MONOGRAPH_DIR = Path(__file__).resolve().parent
ROOT = MONOGRAPH_DIR.parents[2]
sys.path.insert(0, str(ROOT / "src"))

from topology_by_example.content import load_content, parse_expr, space_requirements
from topology_by_example.monograph_bib import BibliographyError, cited_entries
from topology_by_example.yaml_load import safe_load_yaml

STUDY_ID = "polish-spaces"
GEN_DIR = MONOGRAPH_DIR / "generated"

PROP_SHORT = {
    # Group 1: Connectedness from Volume 1
    "connected": r"$\mathrm{C}$",
    "path-connected": r"$\mathrm{PC}$",
    "locally-connected": r"$\mathrm{LC}$",
    "biconnected": r"$\mathrm{BiC}$",
    "has-dispersion-point": r"$\mathrm{Disp}$",
    "totally-path-disconnected": r"$\mathrm{TPD}$",
    "totally-disconnected": r"$\mathrm{TD}$",
    "totally-separated": r"$\mathrm{TS}$",
    "zero-dimensional": r"$\mathrm{ZD}$",
    "scattered": r"$\mathrm{Sc}$",
    "discrete": r"$\mathrm{Disc}$",
    # Group 2: Polish connectedness and homotopy
    "punctiform": r"$\mathrm{Pct}$",
    "has-countable-dispersion-set": r"$\mathrm{CDS}$",
    "contractible": r"$\mathrm{Ctr}$",
    "fixed-point-property": r"$\mathrm{FPP}$",
    # Group 3: Compactness and local structure
    "compact": r"$\mathrm{Cmp}$",
    "locally-compact": r"$\mathrm{LCmp}$",
    "sigma-compact": r"$\sigma\mathrm{C}$",
    "nowhere-locally-compact": r"$\mathrm{NLC}$",
    "has-isolated-point": r"$\mathrm{Iso}$",
    # Group 4: Homogeneity and group structure
    "homogeneous": r"$\mathrm{Hom}$",
    "bihomogeneous": r"$\mathrm{BiH}$",
    "countable-dense-homogeneous": r"$\mathrm{CDH}$",
    "admits-topological-group-structure": r"$\mathrm{Grp}$",
    "rigid": r"$\mathrm{Rig}$",
    # Group 5: Order and dimension
    "linearly-orderable": r"$\mathrm{LO}$",
    "embeddable-in-real-line": r"$\hookrightarrow\mathbb{R}$",
    "dim-at-most-one": r"$\dim{\le}1$",
    "finite-dimensional": r"$\mathrm{FD}$",
    "countable-dimensional": r"$\mathrm{CD}$",
    "weakly-infinite-dimensional": r"$\mathrm{WID}$",
    # Ambient / auxiliary
    "completely-metrizable": r"$\mathrm{CMet}$",
    "separable": r"$\mathrm{Sep}$",
    "metrizable": r"$\mathrm{Met}$",
    "second-countable": r"$\mathrm{C}_2$",
    "baire": r"$\mathrm{Baire}$",
    "t1": r"$T_1$",
    "t2": r"$T_2$",
    "subsingleton": r"$|X|\le 1$",
}

PROP_GROUPS = [
    ("Connectedness and disconnectedness", [
        "connected", "path-connected", "locally-connected", "biconnected",
        "has-dispersion-point", "totally-path-disconnected", "totally-disconnected",
        "totally-separated", "zero-dimensional", "scattered", "discrete",
    ]),
    ("Polish connectedness and homotopy", [
        "punctiform", "has-countable-dispersion-set", "contractible",
        "fixed-point-property",
    ]),
    ("Compactness and local structure", [
        "compact", "locally-compact", "sigma-compact",
        "nowhere-locally-compact", "has-isolated-point",
    ]),
    ("Homogeneity and group structure", [
        "homogeneous", "bihomogeneous", "countable-dense-homogeneous",
        "admits-topological-group-structure", "rigid",
    ]),
    ("Order and dimension", [
        "linearly-orderable", "embeddable-in-real-line", "dim-at-most-one",
        "finite-dimensional", "countable-dimensional", "weakly-infinite-dimensional",
    ]),
]

OP_DISPLAY = {
    "sum": r"\oplus",
    "product": r"\times",
    "wedge": r"\vee",
    "uniform-cone": r"\mathrm{Cone}",
    "countable-power": r"(-)^{\omega}",
    "one-point-compactification": r"\alpha",
}


def tex_escape(text: str) -> str:
    parts = re.split(r"(\$[^$]+\$)", text)
    out = []
    unicode_map = {
        "\u2013": "--",
        "\u2014": "---",
        "\u2019": "'",
        "\u2018": "`",
        "\u201c": "``",
        "\u201d": "''",
        "\u00e9": r"\'e",
        "\u00e8": r"\`e",
        "\u00e1": r"\'a",
        "\u00ed": r"\'\i{}",
        "\u00f3": r"\'o",
        "\u00fa": r"\'u",
        "\u00fd": r"\'y",
        "\u00f6": r'\"o',
        "\u0151": r"\H{o}",
        "\u00fc": r'\"u',
        "\u00e4": r'\"a',
        "\u010d": r"\v{c}",
        "\u010c": r"\v{C}",
        "\u0107": r"\'c",
        "\u0142": r"\l{}",
        "\u015b": r"\'s",
        "\u0144": r"\'n",
        "\u017c": r"\.z",
        "\u00e3": r"\~a",
        "\u0161": r"\v{s}",
        "\u0160": r"\v{S}",
        "\u017e": r"\v{z}",
        "\u017d": r"\v{Z}",
        "\u0159": r"\v{r}",
        "\u011b": r"\v{e}",
        "\u016f": r"\r{u}",
        "\u00df": r"\ss{}",
        "\u00f8": r"\o{}",
        "\u00e5": r"\aa{}",
        "\u00f1": r"\~n",
        "\u00e7": r"\c{c}",
        "\u012d": r"\u{\i}",
        "\u012c": r"\u{I}",
        "\u03c0": r"$\pi$",
        "\u03b2": r"$\beta$",
        "\u03c9": r"$\omega$",
        "\u03ba": r"$\kappa$",
        "\u03b4": r"$\delta$",
        "\u03b1": r"$\alpha$",
        "\u03b3": r"$\gamma$",
        "\u03bb": r"$\lambda$",
        "\u03a9": r"$\Omega$",
        "\u03c3": r"$\sigma$",
        "\u00a7": r"\S",
        "\u2212": r"$-$",
        "\u2135": r"$\aleph$",
        "\u2115": r"$\mathbb{N}$",
        "\u211d": r"$\mathbb{R}$",
        "\u211a": r"$\mathbb{Q}$",
        "\u2124": r"$\mathbb{Z}$",
        "\u00d7": r"$\times$",
        "\u2216": r"$\setminus$",
        "\u2080": r"$_0$",
        "\u2081": r"$_1$",
        "\u2082": r"$_2$",
        "\u2083": r"$_3$",
        "\u2084": r"$_4$",
        "\u2085": r"$_5$",
        "\u2086": r"$_6$",
        "\u00bd": r"$_{\frac{1}{2}}$",
        "\u2264": r"$\le$",
        "\u2265": r"$\ge$",
        "\u2260": r"$\ne$",
        "\u2208": r"$\in$",
        "\u2282": r"$\subset$",
        "\u2286": r"$\subseteq$",
        "\u2205": r"$\emptyset$",
        "\u221e": r"$\infty$",
        "\u2192": r"$\to$",
        "\u2194": r"$\leftrightarrow$",
        "\u21a6": r"$\mapsto$",
        "\u2295": r"$\oplus$",
        "\u2227": r"$\land$",
        "\u2228": r"$\lor$",
        "\u00ac": r"$\neg$",
        "\u2200": r"$\forall$",
        "\u2203": r"$\exists$",
        "\u2209": r"$\notin$",
        "\u2229": r"$\cap$",
        "\u222a": r"$\cup$",
        "\u02e2": r"$^s$",
        "\u2070": r"$^0$",
        "\u00b9": r"$^1$",
        "\u00b2": r"$^2$",
        "\u00b3": r"$^3$",
        "\u1d48": r"$^d$",
        "\u1d9c": r"$^c$",
        "\u27e8": r"$\langle$",
        "\u27e9": r"$\rangle$",
        "\U0001d520": r"$\mathfrak{c}$",
        "\U0001d51f": r"$\mathfrak{b}$",
        "\U0001d531": r"$\mathfrak{t}$",
        "\u25c7": r"$\diamondsuit$",
        "\u2113": r"$\ell$",
    }
    for i, part in enumerate(parts):
        if i % 2 == 1:
            for u, rep in unicode_map.items():
                if u in part:
                    part = part.replace(u, rep.strip("$"))
            out.append(part)
        else:
            s = part
            s = s.replace("\\", r"\textbackslash{}")
            s = s.replace("&", r"\&").replace("%", r"\%").replace("#", r"\#")
            s = s.replace("_", r"\_").replace("{", r"\{").replace("}", r"\}")
            s = s.replace("^", r"\textasciicircum{}").replace("~", r"\textasciitilde{}")
            for u, rep in unicode_map.items():
                s = s.replace(u, rep)
            out.append(s)
    res = "".join(out)
    assert res.isascii(), f"Non-ASCII remained in tex_escape: {res!r}"
    return res


def lean_code_tex(text: str) -> str:
    s = tex_escape(text)
    s = s.replace(".", r".\allowbreak{}")
    s = s.replace(r"\_", r"\_\allowbreak{}")
    s = re.sub(r"([a-z])([A-Z])", r"\1\\allowbreak{}\2", s)
    return r"\texttt{" + s + "}"


def extract_spaces(expr) -> set[str]:
    if isinstance(expr, str):
        return {expr}
    if expr[0] == "solution":
        return set()
    _, args = expr
    out: set[str] = set()
    for a in args:
        out.update(extract_spaces(a))
    return out


def format_expr_tex(expr, space_names: dict[str, str], top: bool = True) -> str:
    if isinstance(expr, str):
        return tex_escape(space_names.get(expr, expr))
    op, args = expr
    if op == "solution":
        return f"Witness for {tex_escape(args[0].upper())}"
    if op == "sum":
        inner = format_expr_tex(args[0], space_names, False) + r" $\oplus$ " + format_expr_tex(args[1], space_names, False)
        return inner if top else "(" + inner + ")"
    if op == "product":
        inner = format_expr_tex(args[0], space_names, False) + r" $\times$ " + format_expr_tex(args[1], space_names, False)
        return inner if top else "(" + inner + ")"
    if op == "wedge":
        inner = format_expr_tex(args[0], space_names, False) + r" $\vee$ " + format_expr_tex(args[1], space_names, False)
        return inner if top else "(" + inner + ")"
    sym = OP_DISPLAY.get(op, tex_escape(op))
    inner = ", ".join(format_expr_tex(a, space_names, True) for a in args)
    return f"${sym}$({inner})"


def generate_meta(m: dict) -> str:
    meta = safe_load_yaml((MONOGRAPH_DIR / "monograph.yaml").read_text(encoding="utf-8"))
    date_obj = dt.date.fromisoformat(str(meta["date"]))
    date_fmt = date_obj.strftime("%d %B %Y").lstrip("0")
    series = tex_escape(str(meta["series"]))
    title = tex_escape(str(meta["title"]))
    subtitle = tex_escape(str(meta["subtitle"]))
    version = tex_escape(str(meta["version"]))
    n_cands = len(m["candidate_patterns"])
    n_zfc = len(m["witnesses"])
    n_unres = n_cands - n_zfc
    return "\n".join([
        "% Auto-generated from monograph.yaml and manifest.json",
        f"\\newcommand{{\\MonographSeriesHeader}}{{{series} --- Work in Progress}}",
        f"\\newcommand{{\\MonographFullTitle}}{{{series} (WIP): {title}}}",
        f"\\newcommand{{\\MonographTitle}}{{{title}}}",
        f"\\newcommand{{\\MonographSubtitle}}{{{subtitle}}}",
        f"\\newcommand{{\\MonographVersion}}{{{version}}}",
        f"\\newcommand{{\\MonographDate}}{{{date_fmt}}}",
        f"\\newcommand{{\\MonographYear}}{{{date_obj.year}}}",
        f"\\newcommand{{\\PolishCandCount}}{{{n_cands:,}}}",
        f"\\newcommand{{\\PolishZfcCount}}{{{n_zfc:,}}}",
        f"\\newcommand{{\\PolishUnresCount}}{{{n_unres:,}}}",
        "",
    ])


def generate_summary_tables(c, m) -> str:
    props = m["properties"]
    cands = m["candidate_patterns"]
    zfc_set = {w["pattern"] for w in m["witnesses"]}
    n_cands = len(cands)
    n_zfc = len(zfc_set)
    n_unres = n_cands - n_zfc

    lines = [
        "% Auto-generated summary and per-property coverage tables",
        r"\begin{table}[htbp]",
        r"\centering",
        r"\caption{Current status of the 31-property Polish spaces classification (ambient hypotheses $\mathrm{CMet} \land \mathrm{Sep}$, total space $2^{31} = 2{,}147{,}483{,}648$ truth assignments).}",
        r"\label{tab:polish-status}",
        r"\begin{tabular}{@{}lrr@{}}",
        r"\toprule",
        r"Category & Profiles & Share of candidates \\",
        r"\midrule",
        f"Candidate cover (after $\\ZFC$ exclusion theorems) & {n_cands:,} & 100.0\\% \\\\",
        f"Realised in $\\ZFC$ (verified by replay) & {n_zfc:,} & {100.0 * n_zfc / n_cands:.2f}\\% \\\\",
        f"Remaining unresolved candidates & {n_unres:,} & {100.0 * n_unres / n_cands:.2f}\\% \\\\",
        r"\bottomrule",
        r"\end{tabular}",
        r"\end{table}",
        "",
        r"\begin{table}[htbp]",
        r"\centering",
        r"\caption{Per-property distribution across the " + f"{n_cands:,}" + r" candidates and " + f"{n_zfc:,}" + r" verified $\ZFC$ witnesses.}",
        r"\label{tab:polish-property-coverage}",
        r"\scriptsize",
        r"\begin{tabular}{@{}l c r r r r@{}}",
        r"\toprule",
        r"Property & Sym. & Cand.\ T & Cand.\ F & $\ZFC$ T & $\ZFC$ F \\",
        r"\midrule",
    ]
    idx = {p: i for i, p in enumerate(props)}
    for gi, (gname, plist) in enumerate(PROP_GROUPS):
        if gi > 0:
            lines.append(r"\midrule")
        for p in plist:
            i = idx[p]
            ct = sum(1 for pat in cands if pat[i] == "1")
            cf = n_cands - ct
            zt = sum(1 for pat in zfc_set if pat[i] == "1")
            zf = n_zfc - zt
            pname = tex_escape(c.properties[p].name)
            lines.append(
                f"{pname} & {PROP_SHORT[p]} & {ct:,} & {cf:,} & {zt} & {zf} \\\\"
            )
    lines += [
        r"\bottomrule",
        r"\end{tabular}",
        r"\end{table}",
        "",
    ]
    return "\n".join(lines)


def generate_hasse_diagram() -> str:
    return "\n".join([
        "% Auto-generated implication Hasse diagrams for Polish space properties",
        r"\begin{figure}[htbp]",
        r"\centering",
        r"\begin{tikzpicture}[",
        r"  node distance=0.85cm and 1.05cm,",
        r"  prop/.style={draw=linknavy!65, fill=boxbg, rounded corners=2pt, inner sep=3.2pt, font=\scriptsize\sffamily, align=center},",
        r"  arr/.style={-{Stealth[length=2.1mm]}, thick, linknavy!80}",
        r"]",
        r"  % Row 1: Dimension & order chain",
        r"  \node[prop] (disc) {$\mathrm{Disc}$};",
        r"  \node[prop, right=of disc] (sc) {$\mathrm{Sc}$};",
        r"  \node[prop, right=of sc] (zd) {$\mathrm{ZD}$};",
        r"  \node[prop, right=of zd] (d1) {$\dim{\le}1$};",
        r"  \node[prop, right=of d1] (fd) {$\mathrm{FD}$};",
        r"  \node[prop, right=of fd] (cd) {$\mathrm{CD}$};",
        r"  \node[prop, right=of cd] (wid) {$\mathrm{WID}$};",
        r"  \node[prop, above=0.75cm of d1] (emb) {$\hookrightarrow\mathbb{R}$};",
        r"  \node[prop, left=of emb] (lo) {$\mathrm{LO}$};",
        r"  % Row 2: Connectedness & homotopy",
        r"  \node[prop, below=1.0cm of disc] (ctr) {$\mathrm{Ctr}$};",
        r"  \node[prop, right=of ctr] (pc) {$\mathrm{PC}$};",
        r"  \node[prop, right=of pc] (conn) {$\mathrm{C}$};",
        r"  \node[prop, right=of conn] (bic) {$\mathrm{BiC}$};",
        r"  \node[prop, right=of bic] (disp) {$\mathrm{Disp}$};",
        r"  \node[prop, above=0.75cm of disp] (cds) {$\mathrm{CDS}$};",
        r"  \node[prop, below=0.75cm of conn] (fpp) {$\mathrm{FPP}$};",
        r"  % Row 3: Compactness & Homogeneity",
        r"  \node[prop, below=0.85cm of ctr] (cmp) {$\mathrm{Cmp}$};",
        r"  \node[prop, right=of cmp] (lcmp) {$\mathrm{LCmp}$};",
        r"  \node[prop, right=of lcmp] (sigc) {$\sigma\mathrm{C}$};",
        r"  \node[prop, right=of sigc] (grp) {$\mathrm{Grp}$};",
        r"  \node[prop, right=of grp] (bih) {$\mathrm{BiH}$};",
        r"  \node[prop, right=of bih] (hom) {$\mathrm{Hom}$};",
        r"  \draw[arr] (disc) -- (sc);",
        r"  \draw[arr] (sc) -- (zd);",
        r"  \draw[arr] (zd) -- (d1);",
        r"  \draw[arr] (d1) -- (fd);",
        r"  \draw[arr] (fd) -- (cd);",
        r"  \draw[arr] (cd) -- (wid);",
        r"  \draw[arr] (zd) -- (lo);",
        r"  \draw[arr] (lo) -- (emb);",
        r"  \draw[arr] (emb) -- (d1);",
        r"  \draw[arr] (emb) to[bend left=18] (cds);",
        r"  \draw[arr] (ctr) -- (pc);",
        r"  \draw[arr] (pc) -- (conn);",
        r"  \draw[arr] (disp) -- (bic);",
        r"  \draw[arr] (bic) -- (conn);",
        r"  \draw[arr] (disp) -- (cds);",
        r"  \draw[arr] (fpp) -- (conn);",
        r"  \draw[arr] (cmp) -- (lcmp);",
        r"  \draw[arr] (lcmp) -- (sigc);",
        r"  \draw[arr] (grp) -- (bih);",
        r"  \draw[arr] (bih) -- (hom);",
        r"\end{tikzpicture}",
        r"\caption{Selected principal implications among the dimension, connectedness, compactness, and homogeneity properties under the ambient Polish hypothesis ($\mathrm{CMet} \land \mathrm{Sep}$).}",
        r"\label{fig:polish-hasse}",
        r"\end{figure}",
        "",
    ])


def generate_bucket_tables(c, m) -> str:
    props = m["properties"]
    idx = {p: i for i, p in enumerate(props)}
    cands = m["candidate_patterns"]
    wits = [w["pattern"] for w in m["witnesses"]]

    def render_table(caption: str, label: str, rows: list[tuple[str, object]]) -> list[str]:
        out = [
            r"\begin{table}[htbp]",
            r"\centering",
            f"\\caption{{{caption}}}",
            f"\\label{{{label}}}",
            r"\footnotesize",
            r"\begin{tabular}{@{}l r r r r@{}}",
            r"\toprule",
            r"Stratum & Candidates & $\ZFC$ witnesses & Unresolved & Share realised \\",
            r"\midrule",
        ]
        tot_c = tot_w = 0
        for name, fn in rows:
            nc = sum(1 for p in cands if fn(p))
            nw = sum(1 for p in wits if fn(p))
            tot_c += nc
            tot_w += nw
            pct = f"{100.0 * nw / nc:.1f}\\%" if nc else "---"
            out.append(f"{name} & {nc:,} & {nw:,} & {nc - nw:,} & {pct} \\\\")
        pct_tot = f"{100.0 * tot_w / tot_c:.2f}\\%" if tot_c else "---"
        out += [
            r"\midrule",
            f"Total & {tot_c:,} & {tot_w:,} & {tot_c - tot_w:,} & {pct_tot} \\\\",
            r"\bottomrule",
            r"\end{tabular}",
            r"\end{table}",
            "",
        ]
        return out

    compact_rows = [
        (r"Zero-dimensional ($\mathrm{ZD}$)", lambda p: p[idx["zero-dimensional"]] == "1"),
        (r"Compact, non-zero-dimensional", lambda p: p[idx["compact"]] == "1" and p[idx["zero-dimensional"]] == "0"),
        (r"Locally compact, non-compact, non-$\mathrm{ZD}$", lambda p: p[idx["locally-compact"]] == "1" and p[idx["compact"]] == "0" and p[idx["zero-dimensional"]] == "0"),
        (r"$\sigma$-compact, non-locally-compact, non-$\mathrm{ZD}$", lambda p: p[idx["sigma-compact"]] == "1" and p[idx["locally-compact"]] == "0" and p[idx["zero-dimensional"]] == "0"),
        (r"Nowhere locally compact, non-$\mathrm{ZD}$", lambda p: p[idx["nowhere-locally-compact"]] == "1" and p[idx["zero-dimensional"]] == "0"),
        (r"Neither $\sigma$-compact nor $\mathrm{NLC}$, non-$\mathrm{ZD}$", lambda p: p[idx["sigma-compact"]] == "0" and p[idx["nowhere-locally-compact"]] == "0" and p[idx["zero-dimensional"]] == "0"),
    ]
    dim_rows = [
        (r"Zero-dimensional ($\dim = 0$)", lambda p: p[idx["zero-dimensional"]] == "1"),
        (r"One-dimensional ($\dim{\le}1 \land \neg\mathrm{ZD}$)", lambda p: p[idx["dim-at-most-one"]] == "1" and p[idx["zero-dimensional"]] == "0"),
        (r"Finite-dimensional, $\dim > 1$", lambda p: p[idx["finite-dimensional"]] == "1" and p[idx["dim-at-most-one"]] == "0"),
        (r"Countable-dimensional, not finite-dimensional", lambda p: p[idx["countable-dimensional"]] == "1" and p[idx["finite-dimensional"]] == "0"),
        (r"Weakly infinite-dimensional, not $\mathrm{CD}$", lambda p: p[idx["weakly-infinite-dimensional"]] == "1" and p[idx["countable-dimensional"]] == "0"),
        (r"Strongly infinite-dimensional ($\neg\mathrm{WID}$)", lambda p: p[idx["weakly-infinite-dimensional"]] == "0"),
    ]
    sym_rows = [
        (r"Admits topological group structure ($\mathrm{Grp}$)", lambda p: p[idx["admits-topological-group-structure"]] == "1"),
        (r"Bihomogeneous, non-group ($\mathrm{BiH} \land \neg\mathrm{Grp}$)", lambda p: p[idx["bihomogeneous"]] == "1" and p[idx["admits-topological-group-structure"]] == "0"),
        (r"Homogeneous, non-bihomogeneous ($\mathrm{Hom} \land \neg\mathrm{BiH}$)", lambda p: p[idx["homogeneous"]] == "1" and p[idx["bihomogeneous"]] == "0"),
        (r"$\mathrm{CDH}$, non-homogeneous ($\mathrm{CDH} \land \neg\mathrm{Hom}$)", lambda p: p[idx["countable-dense-homogeneous"]] == "1" and p[idx["homogeneous"]] == "0"),
        (r"Nontrivial rigid ($\mathrm{Rig} \land \neg\mathrm{Disc}$)", lambda p: p[idx["rigid"]] == "1" and p[idx["discrete"]] == "0"),
        (r"Asymmetric ($\neg\mathrm{Hom} \land \neg\mathrm{CDH} \land \neg\mathrm{Rig}$)", lambda p: p[idx["homogeneous"]] == "0" and p[idx["countable-dense-homogeneous"]] == "0" and p[idx["rigid"]] == "0"),
    ]

    lines = ["% Auto-generated structural stratum tables"]
    lines += render_table(
        "Partition of the candidate cover and verified $\\ZFC$ witnesses by compactness and local structure.",
        "tab:polish-compact-strata",
        compact_rows,
    )
    lines += render_table(
        "Partition of the candidate cover and verified $\\ZFC$ witnesses across the six dimension-theoretic strata.",
        "tab:polish-dim-strata",
        dim_rows,
    )
    lines += render_table(
        "Partition of the candidate cover and verified $\\ZFC$ witnesses across the six symmetry strata.",
        "tab:polish-sym-strata",
        sym_rows,
    )
    return "\n".join(lines)


def generate_frontier_triage(m) -> str:
    props = m["properties"]
    idx = {p: i for i, p in enumerate(props)}
    wit_set = {w["pattern"] for w in m["witnesses"]}
    unres = [p for p in m["candidate_patterns"] if p not in wit_set]
    n_unres = len(unres)

    buckets = [
        (
            r"Homogeneous, non-bihomogeneous ($\mathrm{Hom} \land \neg\mathrm{BiH}$)",
            r"Kuperberg continuum frontier",
            lambda p: p[idx["homogeneous"]] == "1" and p[idx["bihomogeneous"]] == "0",
        ),
        (
            r"Weakly inf.-dim., non-$\mathrm{CD}$ ($\mathrm{WID} \land \neg\mathrm{CD}$)",
            r"Pol compactum combinations",
            lambda p: p[idx["weakly-infinite-dimensional"]] == "1" and p[idx["countable-dimensional"]] == "0",
        ),
        (
            r"Connected non-$\mathrm{LCmp}$ $\mathrm{CDH}$, $\neg\mathrm{LC}$",
            r"Fitzpatrick--Zhou problem",
            lambda p: p[idx["connected"]] == "1" and p[idx["countable-dense-homogeneous"]] == "1" and p[idx["locally-connected"]] == "0",
        ),
        (
            r"Bihomogeneous, non-group ($\mathrm{BiH} \land \neg\mathrm{Grp}$)",
            r"Manifolds, continua, Lie obstructions",
            lambda p: p[idx["bihomogeneous"]] == "1" and p[idx["admits-topological-group-structure"]] == "0",
        ),
        (
            r"Biconnected, dispersion-free ($\mathrm{BiC} \land \neg\mathrm{Disp}$)",
            r"Separable Conjecture~5",
            lambda p: p[idx["biconnected"]] == "1" and p[idx["has-dispersion-point"]] == "0",
        ),
        (
            r"Non-compact fixed-point ($\mathrm{FPP} \land \neg\mathrm{Cmp}$)",
            r"Non-$\mathrm{LCmp}$ or non-$\mathrm{LC}$ $\mathrm{FPP}$",
            lambda p: p[idx["fixed-point-property"]] == "1" and p[idx["compact"]] == "0",
        ),
        (
            r"Totally disconnected, $\dim > 0$ ($\mathrm{TD} \land \neg\mathrm{ZD}$)",
            r"Erd\H{o}s and RSW combinations",
            lambda p: p[idx["totally-disconnected"]] == "1" and p[idx["zero-dimensional"]] == "0",
        ),
        (
            r"Nontrivial rigid ($\mathrm{Rig} \land \neg\mathrm{Disc}$)",
            r"Rigid continua and non-$\mathrm{LC}$ spaces",
            lambda p: p[idx["rigid"]] == "1" and p[idx["discrete"]] == "0",
        ),
        (
            r"Residual $\mathrm{NLC}$, non-$\mathrm{ZD}$",
            r"Infinite-dim.\ and Erd\H{o}s-type products",
            lambda p: p[idx["nowhere-locally-compact"]] == "1" and p[idx["zero-dimensional"]] == "0",
        ),
        (
            r"Residual compact and locally compact",
            r"Non-$\mathrm{LC}$ continua and Lie groups",
            lambda p: p[idx["locally-compact"]] == "1",
        ),
        (
            r"Residual mixed non-$\mathrm{LCmp}$, non-$\mathrm{NLC}$",
            r"Operator sums, wedges, and cones",
            lambda p: True,
        ),
    ]

    lines = [
        "% Auto-generated disjoint frontier triage of all unresolved candidates",
        r"\begin{table}[htbp]",
        r"\centering",
        r"\caption{Disjoint priority triage partitioning all " + f"{n_unres:,}" + r" remaining unresolved Polish profiles (each profile is assigned to the first matching row).}",
        r"\label{tab:polish-frontier-triage}",
        r"\scriptsize",
        r"\begin{tabular}{@{}l l r r@{}}",
        r"\toprule",
        r"Priority sector & Mathematical frontier & Unresolved & Share \\",
        r"\midrule",
    ]
    rem = list(unres)
    tot = 0
    for label, frontier, fn in buckets:
        matched = [p for p in rem if fn(p)]
        rem = [p for p in rem if not fn(p)]
        cnt = len(matched)
        tot += cnt
        pct = f"{100.0 * cnt / n_unres:.1f}\\%" if n_unres else "---"
        lines.append(f"{label} & {frontier} & {cnt:,} & {pct} \\\\")
    assert tot == n_unres and not rem, f"Triage partition mismatch: {tot} != {n_unres}"
    lines += [
        r"\midrule",
        f"Total unresolved candidates & Disjoint cover of frontier & {tot:,} & 100.0\\% \\\\",
        r"\bottomrule",
        r"\end{tabular}",
        r"\end{table}",
        "",
    ]
    return "\n".join(lines)


def generate_zfc_appendix(c, m, space_names) -> str:
    props = m["properties"]
    witnesses = m["witnesses"]
    lines = [
        "% Auto-generated ZFC witness table",
        f"This appendix lists all {len(witnesses)} $\\ZFC$-verified Polish space profiles obtained by replaying constructions with the verified library. Each 31-bit string records truth values in the canonical property order of Table~\\ref{{tab:polish-property-coverage}}.",
        "",
        r"\begingroup\scriptsize",
        r"\begin{longtable}{@{}r l >{\raggedright\arraybackslash}p{5.8cm}@{}}",
        r"\toprule",
        r"\textbf{\#} & \textbf{31-bit profile} & \textbf{Verified witness} \\",
        r"\midrule",
        r"\endfirsthead",
        r"\toprule",
        r"\textbf{\#} & \textbf{31-bit profile} & \textbf{Verified witness} \\",
        r"\midrule",
        r"\endhead",
        r"\bottomrule",
        r"\endfoot",
    ]
    for i, w in enumerate(witnesses, 1):
        pat = w["pattern"]
        grouped = f"{pat[:11]}\\,{pat[11:15]}\\,{pat[15:20]}\\,{pat[20:25]}\\,{pat[25:]}"
        rec_tex = format_expr_tex(parse_expr(w["recipe"]), space_names)
        lines.append(f"{i} & \\texttt{{{grouped}}} & {rec_tex} \\\\")
    lines += [r"\end{longtable}", r"\endgroup", ""]
    return "\n".join(lines)


def generate_spaces_appendix(c, m, space_names) -> str:
    zfc_spaces: set[str] = set()
    for w in m["witnesses"]:
        zfc_spaces.update(extract_spaces(parse_expr(w["recipe"])))
    all_spaces = sorted(zfc_spaces, key=lambda sid: (space_names[sid].lower(), sid))
    lines = [
        "% Auto-generated base-space inventory",
        f"This appendix lists the {len(all_spaces)} base Polish spaces appearing in the {len(m['witnesses'])} verified $\\ZFC$ witnesses, together with their canonical Lean~4 carrier types.",
        "",
        r"\begingroup\scriptsize",
        r"\begin{longtable}{@{}r >{\raggedright\arraybackslash}p{5.2cm} l >{\raggedright\arraybackslash}p{5.5cm}@{}}",
        r"\toprule",
        r"\textbf{\#} & \textbf{Space} & \textbf{Axioms} & \textbf{Lean declaration} \\",
        r"\midrule",
        r"\endfirsthead",
        r"\toprule",
        r"\textbf{\#} & \textbf{Space} & \textbf{Axioms} & \textbf{Lean declaration} \\",
        r"\midrule",
        r"\endhead",
        r"\bottomrule",
        r"\endfoot",
    ]
    for i, sid in enumerate(all_spaces, 1):
        sp = c.spaces[sid]
        req = space_requirements(c, sid)
        ax_s = r"$\ZFC$" if not req else ", ".join(tex_escape(a) for a in sorted(req))
        if isinstance(sp.lean, dict):
            lean_raw = str(sp.lean.get("carrier") or sp.lean.get("type") or sid)
        else:
            lean_raw = str(sp.lean or sid)
        lines.append(f"{i} & {tex_escape(space_names[sid])} & {ax_s} & {lean_code_tex(lean_raw)} \\\\")
    lines += [r"\end{longtable}", r"\endgroup", ""]
    return "\n".join(lines)


def generate_theorems_appendix(c, m) -> str:
    props = m["properties"]
    ambient = set(m.get("ambient") or ())
    allowed = set(props) | ambient

    direct = []
    for tid, t in sorted(c.theorems.items()):
        if not t.zfc or t.status != "lean" or t.kind != "implication":
            continue
        lits = list(t.hypotheses) + ([t.conclusion] if t.conclusion is not None else [])
        if all(p in allowed for p, _ in lits) and any(p in props for p, _ in lits):
            if any(p in ambient and not v for p, v in t.hypotheses):
                continue
            direct.append(t)

    def lit_tex(p: str, v: bool) -> str:
        sym = PROP_SHORT.get(p, tex_escape(p))
        return sym if v else r"$\neg$" + sym

    def thm_formula(t) -> str:
        non_amb = [(p, v) for p, v in t.hypotheses if p not in ambient]
        if not non_amb:
            hyps = r"$\mathrm{CMet} \land \mathrm{Sep}$"
        else:
            hyps = " $\\land$ ".join(lit_tex(p, v) for p, v in non_amb)
        if t.conclusion is None:
            return f"{hyps} $\\Rightarrow \\bot$"
        return f"{hyps} $\\Rightarrow$ {lit_tex(*t.conclusion)}"

    lines = [
        "% Auto-generated exclusion theorem list",
        f"Under the ambient Polish hypotheses $\\mathrm{{CMet}} \\land \\mathrm{{Sep}}$, the canonical Lean~4 implication library restricts all Polish spaces to {len(m['candidate_patterns']):,} candidate combinations by projection onto the study properties. The table below lists all {len(direct)} unconditional Lean-verified implication theorems stated directly within the 31 study properties and ambient hypotheses (additional multi-step exclusions pass through auxiliary properties such as $T_1$, $T_2$, second countability, complete normality, and the Baire property).",
        "",
        r"\begingroup\scriptsize",
        r"\begin{longtable}{@{}r >{\raggedright\arraybackslash}p{4.8cm} >{\raggedright\arraybackslash}p{5.4cm} >{\raggedright\arraybackslash}p{3.2cm}@{}}",
        r"\toprule",
        r"\textbf{\#} & \textbf{Implication (under $\mathrm{CMet} \land \mathrm{Sep}$)} & \textbf{Theorem name} & \textbf{ID} \\",
        r"\midrule",
        r"\endfirsthead",
        r"\toprule",
        r"\textbf{\#} & \textbf{Implication (under $\mathrm{CMet} \land \mathrm{Sep}$)} & \textbf{Theorem name} & \textbf{ID} \\",
        r"\midrule",
        r"\endhead",
        r"\bottomrule",
        r"\endfoot",
    ]
    for i, t in enumerate(direct, 1):
        tid_s = tex_escape(t.id).replace("-", r"-\allowbreak{}")
        lines.append(f"{i} & {thm_formula(t)} & {tex_escape(t.name)} & \\texttt{{{tid_s}}} \\\\")
    lines += [r"\end{longtable}", r"\endgroup", ""]
    return "\n".join(lines)


def bib_ascii(text: str) -> str:
    rep_map = {
        "\u2013": "--", "\u2014": "---", "\u2019": "'", "\u2018": "`", "\u201c": "``", "\u201d": "''",
        "\u00e9": r"{\'e}", "\u00e8": r"{\`e}", "\u00e1": r"{\'a}", "\u00ed": r"{\'\i}", "\u00f3": r"{\'o}",
        "\u00fa": r"{\'u}", "\u00fd": r"{\'y}", "\u00f6": r'{\"o}', "\u0151": r"{\H{o}}", "\u00fc": r'{\"u}',
        "\u00e4": r'{\"a}', "\u010d": r"{\v{c}}", "\u010c": r"{\v{C}}", "\u0107": r"{\'c}", "\u0142": r"{\l}",
        "\u015b": r"{\'s}", "\u0144": r"{\'n}", "\u017c": r"{\.z}", "\u00e3": r"{\~a}", "\u0161": r"{\v{s}}",
        "\u0160": r"{\v{S}}", "\u017e": r"{\v{z}}", "\u017d": r"{\v{Z}}", "\u0159": r"{\v{r}}",
        "\u011b": r"{\v{e}}", "\u016f": r"{\r{u}}", "\u00df": r"{\ss}", "\u00f8": r"{\o}", "\u00e5": r"{\aa}",
        "\u00f1": r"{\~n}", "\u00e7": r"{\c{c}}", "\u0141": r"{\L}", "\u00c1": r"{\'A}", "\u00c9": r"{\'E}",
        "\u00d6": r'{\"O}', "\u00dc": r'{\"U}', "\u00c4": r'{\"A}', "\u012d": r"{\u{\i}}",
        "\u03c0": r"$\pi$", "\u03b2": r"$\beta$", "\u03c9": r"$\omega$", "\u03ba": r"$\kappa$",
        "\u03b4": r"$\delta$", "\u03b1": r"$\alpha$", "\u03b3": r"$\gamma$", "\u03bb": r"$\lambda$",
        "\u03a9": r"$\Omega$", "\u00a7": r"\S", "\u2212": r"$-$",
        "\u2135": r"$\aleph$", "\u2115": r"$\mathbb{N}$", "\u211d": r"$\mathbb{R}$",
        "\u211a": r"$\mathbb{Q}$", "\u2124": r"$\mathbb{Z}$", "\u00d7": r"$\times$", "\u2216": r"$\setminus$",
        "\u2080": r"$_0$", "\u2081": r"$_1$", "\u2082": r"$_2$", "\u2083": r"$_3$", "\u00bd": r"$_{1/2}$",
        "\u03c3": r"$\sigma$", "\u039b": r"$\Lambda$", "\u03a8": r"$\Psi$", "\u25c7": r"$\diamondsuit$",
        "\u2264": r"$\le$", "\u2265": r"$\ge$", "\u2260": r"$\ne$", "\u2208": r"$\in$", "\u2282": r"$\subset$",
        "\u2286": r"$\subseteq$", "\u2205": r"$\emptyset$", "\u221e": r"$\infty$",
    }
    for u, rep in rep_map.items():
        text = text.replace(u, rep)
    assert text.isascii(), f"Non-ASCII remained in bib_ascii: {text!r}"
    return text


def load_source_index() -> list[dict]:
    return safe_load_yaml((ROOT / "data" / "sources" / "index.yaml").read_text(encoding="utf-8")) or []


def generate_bib(bib_entries: list[dict]) -> str:
    out = ["% Auto-generated from data/sources/index.yaml"]
    for e in bib_entries:
        eid = e["id"]
        authors = " and ".join(e.get("authors", [])) if isinstance(e.get("authors"), list) else str(e.get("authors", ""))
        title = bib_ascii(str(e.get("title", "")))
        authors = bib_ascii(authors)
        year = str(e.get("year", ""))
        if e.get("publisher"):
            entry_type = "book"
        elif e.get("journal"):
            entry_type = "article"
        else:
            entry_type = "misc"
        fields = [
            f"  author = {{{authors}}}",
            f"  title = {{{{{title}}}}}",
            f"  year = {{{year}}}",
        ]
        if e.get("publisher"):
            fields.append(f"  publisher = {{{bib_ascii(str(e['publisher']))}}}")
        if e.get("journal"):
            fields.append(f"  journal = {{{bib_ascii(str(e['journal']))}}}")
        if e.get("volume"):
            fields.append(f"  volume = {{{bib_ascii(str(e['volume']))}}}")
        if e.get("pages"):
            fields.append(f"  pages = {{{bib_ascii(str(e['pages']))}}}")
        if e.get("edition"):
            fields.append(f"  edition = {{{bib_ascii(str(e['edition']))}}}")
        if e.get("url") and entry_type == "misc":
            fields.append(f"  howpublished = {{\\url{{{e['url']}}}}}")
        out.append(f"@{entry_type}{{{eid},\n" + ",\n".join(fields) + "\n}\n")
    return "\n".join(out)


def build_all() -> dict[str, str]:
    c = load_content()
    m = c.slices[STUDY_ID].sparse.manifest
    space_names = {sid: sp.name for sid, sp in c.spaces.items()}

    outputs = {
        "meta.tex": generate_meta(m),
        "summary_tables.tex": generate_summary_tables(c, m),
        "bucket_tables.tex": generate_bucket_tables(c, m),
        "frontier_triage.tex": generate_frontier_triage(m),
        "hasse_diagram.tex": generate_hasse_diagram(),
        "appendix_zfc.tex": generate_zfc_appendix(c, m, space_names),
        "appendix_spaces.tex": generate_spaces_appendix(c, m, space_names),
        "appendix_theorems.tex": generate_theorems_appendix(c, m),
    }
    outputs["references.bib"] = generate_bib(cited_entries(
        MONOGRAPH_DIR.name, MONOGRAPH_DIR, ROOT / "monographs" / "preamble.tex", outputs, load_source_index()
    ))
    return outputs


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Verify generated files are up to date")
    args = parser.parse_args()

    try:
        outputs = build_all()
    except BibliographyError as exc:
        print(exc, file=sys.stderr)
        sys.exit(1)

    if args.check:
        stale = []
        for name, content in outputs.items():
            p = GEN_DIR / name
            if not p.is_file() or p.read_text(encoding="utf-8") != content:
                stale.append(name)
        if stale:
            print(f"Stale generated files in {GEN_DIR}: {', '.join(stale)}", file=sys.stderr)
            sys.exit(1)
        return

    GEN_DIR.mkdir(parents=True, exist_ok=True)
    for name, content in outputs.items():
        (GEN_DIR / name).write_text(content, encoding="utf-8")
    print(f"Generated {len(outputs)} files in {GEN_DIR}")


if __name__ == "__main__":
    main()
