#!/usr/bin/env python3
# generate_lattice.py
#
# Generates four Boolean lattice diagrams for the AM verb example.
# Requires only the Python standard library + Graphviz (the `dot` command).
#
# Usage:  python3 generate_lattice.py
# Output: lattice_1_homogeneity.png
#         lattice_2_supraset_vs_fiber.png
#         lattice_3_cx_mah.png
#         lattice_4_cx_mh.png
#         (matching .pdf versions alongside each .png)

import subprocess, os
from itertools import combinations
from pathlib import Path

# ── Data ──────────────────────────────────────────────────────────────────────
#
# Features are already projected onto τ = {m, a, h}
#   m = monosyllabic   a = alveolar-final   h = high-frequency

TAU = ['m', 'a', 'h']

DATABASE = [
    ('walk',  frozenset('mah'),  'R'),
    ('talk',  frozenset('mah'),  'R'),
    ('bring', frozenset('mh'),   'I'),
    ('sing',  frozenset('mh'),   'I'),
]

# ── Boolean lattice ────────────────────────────────────────────────────────────

def powerset(iterable):
    s = list(iterable)
    return [frozenset(c) for r in range(len(s)+1) for c in combinations(s, r)]

NODES  = powerset(TAU)
COVERS = [(p, p | {f}) for p in NODES for f in TAU if f not in p]

# ── AM computations ────────────────────────────────────────────────────────────

def sigma(p):
    """σ(p) — supraset: exemplars whose match pattern ⊇ p."""
    return [e for e in DATABASE if p <= e[1]]

def delta(p):
    """δ(p) — disagreement: ordered pairs in σ(p) with different outcomes."""
    s = sigma(p)
    return sum(1 for a in s for b in s if a[2] != b[2])

def theta(p):
    """θ(p) — fiber / AM subset: exemplars whose match pattern = p exactly."""
    return [e for e in DATABASE if e[1] == p]

def is_homogeneous(p):
    if not sigma(p):
        return False
    d = delta(p)
    return all(delta(q) == d for q in NODES if p < q and sigma(q))

HOMOGENEOUS = {p: is_homogeneous(p) for p in NODES}

# ── DOT helpers ────────────────────────────────────────────────────────────────

def fstr(p):
    return 'ø' if not p else '{' + ','.join(sorted(p)) + '}'  # ø or {…}

def nid(p):
    """Safe DOT node identifier."""
    return 'empty' if not p else ''.join(sorted(p))

RANKS = {}  # rank (level) for each node, keyed by frozenset
for p in NODES:
    RANKS.setdefault(len(p), []).append(p)

# Stable left-to-right ordering within each rank
RANK_ORDER = {
    0: [frozenset()],
    1: [frozenset('m'), frozenset('a'), frozenset('h')],
    2: [frozenset('ma'), frozenset('mh'), frozenset('ah')],
    3: [frozenset('mah')],
}

def make_dot(title, color_map):
    """Build a Graphviz DOT string for the Boolean lattice.

    color_map: {frozenset → hex_color_string}
    """
    lines = [
        'digraph {',
        '    rankdir=BT',
        f'    graph [label="{title}", labelloc=t, fontsize=13,'
        '            fontname="Helvetica", margin=0.4]',
        '    node  [shape=box, style="filled,rounded",'
        '           fontname="Helvetica", fontsize=11, margin="0.18,0.10"]',
        '    edge  [color="#888888", arrowsize=0.7]',
        '',
    ]

    # Emit nodes
    for rank_nodes in RANK_ORDER.values():
        for p in rank_nodes:
            label = fstr(p)
            f = theta(p)
            if f:
                label += r'\n' + ', '.join(e[0] for e in f)
            color = color_map.get(p, '#ffffff')
            # Choose black or white text based on background lightness
            dark_bg = color in ('#66bb6a', '#64b5f6', '#e53935', '#ef5350')
            fontcolor = 'white' if dark_bg else 'black'
            lines.append(
                f'    {nid(p)} [label="{label}",'
                f' fillcolor="{color}", fontcolor="{fontcolor}"]'
            )

    lines.append('')

    # rank=same groups for proper Hasse layout
    for rank_nodes in RANK_ORDER.values():
        if len(rank_nodes) > 1:
            ids = '; '.join(nid(p) for p in rank_nodes)
            lines.append(f'    {{ rank=same; {ids} }}')

    lines.append('')

    # Cover edges (deduplicated)
    seen = set()
    for lo, hi in COVERS:
        key = (nid(lo), nid(hi))
        if key not in seen:
            seen.add(key)
            lines.append(f'    {key[0]} -> {key[1]}')

    lines.append('}')
    return '\n'.join(lines)


def render(dot_src, stem):
    """Write DOT source, then call `dot` to produce PNG and PDF."""
    dot_path = Path(stem + '.dot')
    dot_path.write_text(dot_src, encoding='utf-8')
    for fmt, extra in [('png', ['-Gdpi=180']), ('pdf', [])]:
        out = stem + '.' + fmt
        subprocess.run(['dot', f'-T{fmt}', *extra, '-o', out, str(dot_path)],
                       check=True)
    dot_path.unlink()   # clean up intermediate .dot file
    print(f'  {stem}.png  +  {stem}.pdf')


# ── Colour palette ─────────────────────────────────────────────────────────────

C_HOM   = '#66bb6a'   # medium green  — homogeneous node
C_HET   = '#ef9a9a'   # light salmon  — heterogeneous node
C_FIBER = '#ffd54f'   # amber/gold    — fiber (AM "subset"): exactly one node
C_SUPRA = '#90caf9'   # light blue    — supraset nodes
C_GREY  = '#e0e0e0'   # light grey    — outside region of interest

# ── Plot 1 — Homogeneity overview ──────────────────────────────────────────────
#
#  Every node coloured by homogeneity status.
#  Non-empty fibers are annotated with exemplar names.

color1 = {p: C_HOM if HOMOGENEOUS[p] else C_HET for p in NODES}

render(
    make_dot('Homogeneous (green) vs heterogeneous (red) nodes', color1),
    'lattice_1_homogeneity',
)

# ── Plot 2 — Supraset vs fiber ─────────────────────────────────────────────────
#
#  Supraset σ({m}) — all exemplars matching on AT LEAST feature m — shown in
#  blue.  It spans 4 nodes (the entire upward closure of {m}).
#
#  Fiber θ({m,a,h}) — exemplars whose match pattern = {m,a,h} EXACTLY — shown
#  in gold.  It occupies one single node.
#
#  Nodes outside the supraset of {m} are grey.

FOCUS_P = frozenset('m')
FOCUS_X = frozenset('mah')
upset   = {q for q in NODES if FOCUS_P <= q}

color2 = {
    p: C_FIBER if p == FOCUS_X  else
       C_SUPRA if p in upset    else
       C_GREY
    for p in NODES
}

render(
    make_dot(
        r'Supraset σ({m}) = blue+gold | Fiber θ({m,a,h}) = gold alone',
        color2,
    ),
    'lattice_2_supraset_vs_fiber',
)

# ── Plot 3 — c_x for fingerprint {m,a,h} (walk, talk) ────────────────────────
#
#  c_x counts homogeneous nodes in the downward closure (downset) of x.
#  x = {m,a,h} is the top node, so its downset is the whole lattice.
#  Green nodes are counted; red nodes are not.
#  Result: c_x = 4.

X1       = frozenset('mah')
downset1 = {q for q in NODES if q <= X1}
c_x1     = sum(1 for q in downset1 if HOMOGENEOUS[q])

color3 = {
    p: (C_HOM if HOMOGENEOUS[p] else C_HET) if p in downset1 else C_GREY
    for p in NODES
}

render(
    make_dot(
        f'c_x for fingerprint {{m,a,h}} (walk, talk) = {c_x1} green nodes',
        color3,
    ),
    'lattice_3_cx_mah',
)

# ── Plot 4 — c_x for fingerprint {m,h} (bring, sing) ─────────────────────────
#
#  x = {m,h} has downset {ø, {m}, {h}, {m,h}} — the lower-left diamond.
#  None of those nodes are homogeneous, so c_x = 0.
#  Nodes outside the downset are greyed out.
#  Result: the irregular exemplars contribute nothing to any outcome's score.

X2       = frozenset('mh')
downset2 = {q for q in NODES if q <= X2}
c_x2     = sum(1 for q in downset2 if HOMOGENEOUS[q])

color4 = {
    p: (C_HOM if HOMOGENEOUS[p] else C_HET) if p in downset2 else C_GREY
    for p in NODES
}

render(
    make_dot(
        f'c_x for fingerprint {{m,h}} (bring, sing) = {c_x2} green nodes',
        color4,
    ),
    'lattice_4_cx_mh',
)

# ── Console summary ────────────────────────────────────────────────────────────

print()
print(f"{'Node':<14} {'σ(p) — supraset':<30} {'δ':<4} {'hom?':<5} {'θ — fiber/subset'}")
print('─' * 72)
for p in sorted(NODES, key=lambda s: (len(s), sorted(s))):
    sp = sigma(p)
    fp = theta(p)
    print(
        f"{fstr(p):<14} "
        f"{', '.join(e[0] for e in sp) or '—':<30} "
        f"{delta(p):<4} "
        f"{'yes' if HOMOGENEOUS[p] else 'no':<5} "
        f"{', '.join(e[0] for e in fp) or '—'}"
    )

print()
print('c_x and score contributions:')
for x in sorted(NODES, key=lambda s: (len(s), sorted(s))):
    fp = theta(x)
    if not fp:
        continue
    cx = sum(1 for q in NODES if q <= x and HOMOGENEOUS[q])
    for out, label in [('R', 'regular'), ('I', 'irregular')]:
        n = sum(1 for e in fp if e[2] == out)
        print(f'  {fstr(x):<14} c_x={cx}  |θ∩D_{out}|={n}  → {cx*n:>3}  ({label})')

total = {o: sum(
    sum(1 for q in NODES if q <= x and HOMOGENEOUS[q]) *
    sum(1 for e in theta(x) if e[2] == o)
    for x in NODES)
    for o in ['R', 'I']}
print()
print(f"totalScore(τ, D, regular)   = {total['R']}")
print(f"totalScore(τ, D, irregular) = {total['I']}")
