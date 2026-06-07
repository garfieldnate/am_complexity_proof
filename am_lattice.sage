#!/usr/bin/env sage
# am_lattice.sage
#
# Generates Boolean lattice diagrams for the verb past-tense AM example
# from lay_reader_guide.md.
#
# Usage:  sage am_lattice.sage
# Output: four PDF files in the current directory.
#
# ── The example ───────────────────────────────────────────────────────────────
#
#   Query τ = {m, a, h}
#     m = monosyllabic
#     a = alveolar-final
#     h = high-frequency
#
#   Exemplar features are shown already projected onto τ
#   (i.e. as τ ∩ d.features):
#
#     walk   {m, a, h}   outcome: R (regular)
#     talk   {m, a, h}   outcome: R
#     bring  {m,    h}   outcome: I (irregular)
#     sing   {m,    h}   outcome: I

from itertools import combinations

# ── Data ──────────────────────────────────────────────────────────────────────

TAU = ['m', 'a', 'h']

DATABASE = [
    ('walk',  frozenset(['m', 'a', 'h']), 'R'),
    ('talk',  frozenset(['m', 'a', 'h']), 'R'),
    ('bring', frozenset(['m',       'h']), 'I'),
    ('sing',  frozenset(['m',       'h']), 'I'),
]

# ── Build the Boolean lattice ─────────────────────────────────────────────────

def powerset(iterable):
    s = list(iterable)
    return [frozenset(combo)
            for r in range(len(s) + 1)
            for combo in combinations(s, r)]

NODES  = powerset(TAU)                                   # 8 frozensets
COVERS = [(p, p | {f}) for p in NODES for f in TAU if f not in p]

POSET = Poset((NODES, COVERS), cover_relations=True)

# ── AM computations ───────────────────────────────────────────────────────────

def sigma(p):
    """σ(p) — the supraset: exemplars whose match pattern ⊇ p.
    In AM practitioner terms: the supracontext for pattern p."""
    return [e for e in DATABASE if p <= e[1]]

def delta(p):
    """δ(p) — disagreement: # ordered pairs in σ(p) with different outcomes."""
    s = sigma(p)
    return sum(1 for a in s for b in s if a[2] != b[2])

def theta(p):
    """θ(p) — the fiber / AM 'subset': exemplars whose match pattern = p exactly.
    In AM practitioner terms: the subcontext for pattern p."""
    return [e for e in DATABASE if e[1] == p]

def is_homogeneous(p):
    """True iff p is a homogeneous pattern (non-empty support, stable δ upward)."""
    if not sigma(p):
        return False
    d = delta(p)
    return all(delta(q) == d for q in NODES if p < q and sigma(q))

HOMOGENEOUS = {p: is_homogeneous(p) for p in NODES}

# ── Label and colour helpers ──────────────────────────────────────────────────

def fstr(p):
    """Short display string for a feature set."""
    return 'ø' if not p else '{' + ','.join(sorted(p)) + '}'

def node_label(p):
    """Two-line label: feature pattern on top, fiber members below (if any)."""
    f = theta(p)
    return fstr(p) + ('\n' + ', '.join(e[0] for e in f) if f else '')

def make_colors(color_map):
    """Convert {element: colorname} → {colorname: [elements]} for SageMath."""
    out = {}
    for elem, color in color_map.items():
        out.setdefault(color, []).append(elem)
    return out

# Named colours used across all plots
C_HOM   = 'mediumseagreen'   # homogeneous node
C_HET   = 'salmon'           # heterogeneous node
C_FIBER = 'gold'             # highlighted fiber (AM "subset")
C_SUPRA = 'cornflowerblue'   # highlighted supraset nodes
C_GREY  = 'lightgrey'        # outside region of interest

SHARED = dict(vertex_size=3500, label_elements=True, figsize=[9, 9])

# ── Plot 1 — Homogeneity overview ─────────────────────────────────────────────
#
#   Every node of the Boolean lattice coloured by homogeneity.
#   Green = the pattern is homogeneous (disagreement is stable going upward).
#   Red   = heterogeneous (disagreement drops if you extend the pattern).
#   Non-empty fibers are annotated with exemplar names.
#
#   Reading the plot:
#     - Nodes containing 'a' (alveolar-final) tend to be homogeneous because
#       only the regular exemplars (walk, talk) have that feature.
#     - Nodes without 'a' pull in both regular and irregular exemplars, so
#       extending upward toward {m,a,h} would suddenly drop the disagreement —
#       which is exactly what heterogeneity means.

g1 = POSET.plot(
    element_labels = {p: node_label(p) for p in NODES},
    element_colors = make_colors(
        {p: C_HOM if HOMOGENEOUS[p] else C_HET for p in NODES}
    ),
    **SHARED,
)
g1.save('lattice_1_homogeneity.pdf')
print('Saved lattice_1_homogeneity.pdf')

# ── Plot 2 — Supraset vs fiber ────────────────────────────────────────────────
#
#   Illustrates the difference between:
#
#   SUPRASET (AM "supracontext") for pattern p = {m}:
#     σ({m}) = all exemplars whose match pattern ⊇ {m}
#            = all exemplars (everyone is monosyllabic)
#     In the lattice, this is the entire upward closure of {m}:
#       {m}, {m,a}, {m,h}, {m,a,h}  →  shown in blue.
#     The supraset "spans a sublattice."
#
#   FIBER / SUBSET (AM "subcontext") for fingerprint x = {m,a,h}:
#     θ({m,a,h}) = exemplars whose match pattern = {m,a,h} exactly
#                = {walk, talk}
#     In the lattice, this is one single node  →  shown in gold.
#     The fiber is one point, not a sublattice.
#
#   Nodes outside the supraset of {m} are grey (here: ø, {a}, {h}, {a,h}).

FOCUS_P  = frozenset(['m'])            # pattern whose supraset we illustrate
FOCUS_X  = frozenset(['m', 'a', 'h']) # the fiber/subset to highlight
upset_of = {q for q in NODES if FOCUS_P <= q}

g2 = POSET.plot(
    element_labels = {p: node_label(p) for p in NODES},
    element_colors = make_colors({
        p: C_FIBER if p == FOCUS_X  else
           C_SUPRA if p in upset_of else
           C_GREY
        for p in NODES
    }),
    **SHARED,
)
g2.save('lattice_2_supraset_vs_fiber.pdf')
print('Saved lattice_2_supraset_vs_fiber.pdf')
print(f'  Blue  = supraset σ({fstr(FOCUS_P)})  '
      f'= {[e[0] for e in sigma(FOCUS_P)]}')
print(f'  Gold  = fiber    θ({fstr(FOCUS_X)})  '
      f'= {[e[0] for e in theta(FOCUS_X)]}')

# ── Plot 3 — c_x for fingerprint x = {m,a,h}  (walk + talk) ─────────────────
#
#   c_x = the number of homogeneous nodes in the downward closure of x.
#   These are the patterns that contribute to the AM score for outcome R
#   via the {m,a,h} fiber.
#
#   x = {m,a,h} is the top of the lattice, so its downset is all 8 nodes.
#   Green nodes count toward c_x (4 of them: {a}, {m,a}, {a,h}, {m,a,h}).
#   Red nodes do not.
#
#   totalScore(τ, D, R) = c_{m,a,h} × |θ({m,a,h}) ∩ D_R|
#                       = 4          × 2    (walk + talk)
#                       = 8

X1       = frozenset(['m', 'a', 'h'])
downset1 = {q for q in NODES if q <= X1}
c_x1     = sum(1 for q in downset1 if HOMOGENEOUS[q])

g3 = POSET.plot(
    element_labels = {p: node_label(p) for p in NODES},
    element_colors = make_colors({
        p: (C_HOM if HOMOGENEOUS[p] else C_HET) if p in downset1 else C_GREY
        for p in NODES
    }),
    **SHARED,
)
g3.save('lattice_3_cx_mah.pdf')
print(f'Saved lattice_3_cx_mah.pdf  —  c_x for {fstr(X1)} = {c_x1}')

# ── Plot 4 — c_x for fingerprint x = {m,h}  (bring + sing) ──────────────────
#
#   x = {m,h} is the fingerprint of the irregular exemplars.
#   Its downset = {ø, {m}, {h}, {m,h}} — the lower-left sublattice.
#   None of those four nodes are homogeneous, so c_{m,h} = 0.
#
#   This means the irregular fiber contributes nothing to any outcome's
#   total score, regardless of how many irregular exemplars are in it.
#   Nodes outside the downset of {m,h} are greyed out.

X2       = frozenset(['m', 'h'])
downset2 = {q for q in NODES if q <= X2}
c_x2     = sum(1 for q in downset2 if HOMOGENEOUS[q])

g4 = POSET.plot(
    element_labels = {p: node_label(p) for p in NODES},
    element_colors = make_colors({
        p: (C_HOM if HOMOGENEOUS[p] else C_HET) if p in downset2 else C_GREY
        for p in NODES
    }),
    **SHARED,
)
g4.save('lattice_4_cx_mh.pdf')
print(f'Saved lattice_4_cx_mh.pdf   —  c_x for {fstr(X2)} = {c_x2}')

# ── Console summary ────────────────────────────────────────────────────────────

print()
print(f"{'Node':<14} {'σ(p) supraset':<28} {'δ':<4} {'hom?':<5} {'θ fiber/subset'}")
print('─' * 70)
for p in sorted(NODES, key=lambda s: (len(s), sorted(s))):
    sp = sigma(p)
    fp = theta(p)
    print(
        f"{fstr(p):<14} "
        f"{', '.join(e[0] for e in sp) or '—':<28} "
        f"{delta(p):<4} "
        f"{'yes' if HOMOGENEOUS[p] else 'no':<5} "
        f"{', '.join(e[0] for e in fp) or '—'}"
    )

print()
print('Coefficient c_x for each non-empty fiber:')
for x in sorted(NODES, key=lambda s: (len(s), sorted(s))):
    fp = theta(x)
    if fp:
        cx = sum(1 for q in NODES if q <= x and HOMOGENEOUS[q])
        outcomes = [e[2] for e in fp]
        print(f"  {fstr(x):<14} fiber={[e[0] for e in fp]}  "
              f"outcomes={outcomes}  c_x={cx}")

print()
print('Total scores:')
for outcome in ['R', 'I']:
    score = sum(
        sum(1 for q in NODES if q <= x and HOMOGENEOUS[q])   # c_x
        * sum(1 for e in theta(x) if e[2] == outcome)         # |θ(x) ∩ D_o|
        for x in NODES
    )
    label = 'regular' if outcome == 'R' else 'irregular'
    print(f"  totalScore(τ, D, {label}) = {score}")
