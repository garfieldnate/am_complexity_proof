"""
Biologically-plausible EXACT samplers for Analogical Modeling predictions
=========================================================================

Three classical, non-Monte-Carlo samplers that each draw ONE outcome with
*exactly* the AM probability, without first computing the whole distribution.
"Exact" means: a single draw is distributed exactly as classical AM.  "Non-MC"
means: no burn-in, no chain, no rejection, no averaging-to-estimate — one draw
is one answer.  (We do run many draws in `main` only to *display* that each
sampler reproduces AM; the averaging is a check of the demo, not part of any
algorithm.)

The three mechanisms, each mapped to something a brain plausibly does:

  1. gumbel_wta        — winner-take-all + independent noise.  Add i.i.d. Gumbel
                         noise to each option's log-weight and take the argmax.
                         P(argmax = i) = wᵢ / Σw exactly (the Gumbel-max trick).

  2. associative_recall — Skousen's "one homogeneous pointer" rule.  Draw one of
                         the Σ sizeᵢ² homogeneous pointers uniformly and return
                         the outcome it points to.  The squared-count rule falls
                         out of pairing (a pointer is a pair of exemplars); no
                         explicit squaring, like a single content-addressable
                         recall over stored exemplars.

  3. sequential_marginal — self-reducible sampling.  Decide feature-by-feature
                         which supracontext to draw, using O(n) marginal weights
                         and never forming any per-outcome probability.  This is
                         the one that literally "does not compute all the
                         probabilities."  Exact by the chain rule.

Honest efficiency note
----------------------
On this toy set every marginal/enumeration is cheap.  In general the weights are
sums over the 2^n lattice, so these become efficient only on FAVOURABLE data —
the small-N (few-concepts) regime characterised in blueprint Chapter 7.  On
adversarial data (`exists_no_savings`) there is no shortcut: see JVV.md for why
an *efficient* exact sampler is impossible in the worst case unless NP = RP.
"""

from __future__ import annotations

import math
import random
from collections import defaultdict
from itertools import combinations


# ---------------------------------------------------------------------------
# AM core (deterministic homogeneity) — identical model to qam/qam_demo.py
# ---------------------------------------------------------------------------
TEST = (1, 1, 1)
DATA = [
    ((1, 1, 0), "A"),
    ((1, 0, 1), "A"),
    ((0, 1, 1), "B"),
    ((0, 0, 1), "B"),
]


def _agreement(exemplar, test):
    return frozenset(i for i, (e, t) in enumerate(zip(exemplar, test)) if e == t)


def homogeneous_supracontexts(test, data):
    """(G, size, outcome) for every non-empty deterministic supracontext."""
    n = len(test)
    ag = [(_agreement(x, test), o) for x, o in data]
    good = []
    for r in range(n + 1):
        for combo in combinations(range(n), r):
            G = frozenset(combo)
            members = [o for a, o in ag if G <= a]
            if members and len(set(members)) == 1:
                good.append((G, len(members), members[0]))
    return good


def classical_scores(test, data):
    """AM score per outcome: Σ size² over homogeneous supracontexts."""
    scores = defaultdict(int)
    for _G, size, outcome in homogeneous_supracontexts(test, data):
        scores[outcome] += size * size
    return dict(scores)


# The common weight of a homogeneous supracontext = its pointer count = size².
def _weight(size):
    return size * size


# ---------------------------------------------------------------------------
# 1. Winner-take-all + noise  (Gumbel-max)
# ---------------------------------------------------------------------------
def gumbel_wta(good, rng):
    """argmax over supracontexts of (log weight + Gumbel noise) → its outcome."""
    best_outcome, best_key = None, -math.inf
    for _G, size, outcome in good:
        # standard Gumbel(0,1) sample:  -log(-log U),  U ~ Uniform(0,1)
        gumbel = -math.log(-math.log(rng.random()))
        key = math.log(_weight(size)) + gumbel
        if key > best_key:
            best_key, best_outcome = key, outcome
    return best_outcome


# ---------------------------------------------------------------------------
# 2. Associative recall  (Skousen's one homogeneous pointer)
# ---------------------------------------------------------------------------
def associative_recall(good, rng):
    """Draw one of the Σ size² homogeneous pointers uniformly; return its outcome."""
    total = sum(_weight(size) for _G, size, _o in good)
    r = rng.randrange(total)                # a uniformly-chosen pointer index
    acc = 0
    for _G, size, outcome in good:
        acc += _weight(size)                # this supracontext owns size² pointers
        if r < acc:
            return outcome
    raise AssertionError("unreachable")


# ---------------------------------------------------------------------------
# 3. Self-reducible sequential sampling  (no per-outcome probabilities)
# ---------------------------------------------------------------------------
def sequential_marginal(good, n, rng):
    """
    Sample a supracontext G with probability ∝ its weight by deciding each
    feature IN/OUT in turn, using only marginal weight ratios.  The chain rule
    makes P(G) = weight(G) / Σ weight exactly, so returning outcome(G) gives the
    exact AM distribution — without ever forming any outcome's probability.
    """
    items = [(set(G), _weight(size), outcome) for G, size, outcome in good]
    chosen, excluded = set(), set()

    for i in range(n):
        def consistent(Gset, feature_in):
            return (chosen <= Gset
                    and not (Gset & excluded)
                    and (i in Gset) == feature_in)

        w_in = sum(w for Gset, w, _o in items if consistent(Gset, True))
        w_out = sum(w for Gset, w, _o in items if consistent(Gset, False))
        if w_in + w_out == 0:
            raise AssertionError("reached a zero-weight prefix")
        if rng.random() < w_in / (w_in + w_out):
            chosen.add(i)
        else:
            excluded.add(i)

    Gf = frozenset(chosen)
    for G, _size, outcome in good:
        if G == Gf:
            return outcome
    raise AssertionError("sampled a non-homogeneous supracontext")


# ---------------------------------------------------------------------------
def _empirical(sampler, draws, rng):
    counts = defaultdict(int)
    for _ in range(draws):
        counts[sampler(rng)] += 1
    return {o: counts[o] / draws for o in sorted(counts)}


def main():
    n = len(TEST)
    good = homogeneous_supracontexts(TEST, DATA)
    outcomes = sorted({o for _x, o in DATA})

    scores = classical_scores(TEST, DATA)
    Z = sum(scores.values())
    target = {o: scores.get(o, 0) / Z for o in outcomes}

    print(f"test item     : {TEST}")
    print(f"homogeneous supracontexts (weight = size²):")
    for G, size, outcome in sorted(good, key=lambda t: (len(t[0]), sorted(t[0]))):
        feats = "{" + ",".join(map(str, sorted(G))) + "}"
        print(f"    G={feats:<9} size={size}  weight={_weight(size)}  outcome={outcome}")
    print(f"\nclassical AM target : " + ", ".join(f"{o}={target[o]:.4f}" for o in outcomes))

    # Exactness (analytic): all three samplers are, by construction, categorical
    # draws with weights = size², so their exact per-draw law equals `target`.
    draws = 200_000
    for name, sampler in [
        ("gumbel_wta          ", lambda rng: gumbel_wta(good, rng)),
        ("associative_recall  ", lambda rng: associative_recall(good, rng)),
        ("sequential_marginal ", lambda rng: sequential_marginal(good, n, rng)),
    ]:
        rng = random.Random(20260907)
        emp = _empirical(sampler, draws, rng)
        line = ", ".join(f"{o}={emp.get(o, 0.0):.4f}" for o in outcomes)
        err = max(abs(emp.get(o, 0.0) - target[o]) for o in outcomes)
        print(f"{name}: {line}   (max |emp−target| = {err:.4f} over {draws:,} draws)")
        assert err < 0.01, f"{name} deviates from AM by {err}"

    print("\nAll three exact samplers reproduce classical AM ✓")


if __name__ == "__main__":
    main()
