"""
Scaling demo: the distributed lattice computes exact AM scores where brute force
is impossible.

First we verify the distributed scorer against brute force at a size where brute
force is still feasible (n = 18 features → 2^18 supracontexts).  Then we run it
at n = 40 features, where the flat lattice has 2^40 ≈ 10^12 supracontexts and
brute force is hopeless — yet the distributed lattice materialises only the
handful of DISTINCT supracontexts (at most 2^{#exemplars}) and finishes
instantly.  This is the efficiency the product decomposition buys on favourable
(low-N) data (blueprint Chapter 7; AM/Distributed.lean).
"""

from __future__ import annotations

import random
import time

from bio_samplers import (
    classical_scores,
    distributed_supracontexts,
    efficient_sample,
    efficient_scores,
)


def random_dataset(n, m, seed):
    """m exemplars over n binary features (test = all-ones), two outcomes."""
    rng = random.Random(seed)
    test = (1,) * n
    data = [
        (tuple(rng.randint(0, 1) for _ in range(n)), "AB"[rng.randint(0, 1)])
        for _ in range(m)
    ]
    return test, data


def _timed(fn):
    t0 = time.perf_counter()
    result = fn()
    return result, time.perf_counter() - t0


def main():
    # --- feasible size: verify distributed == brute ------------------------
    n, m = 18, 6
    test, data = random_dataset(n, m, seed=7)
    brute, t_brute = _timed(lambda: classical_scores(test, data))
    eff, t_eff = _timed(lambda: efficient_scores(test, data))
    assert eff == brute, f"{eff} != {brute}"
    print(f"n={n} features, m={m} exemplars   (2^n = {2 ** n:,} supracontexts)")
    print(f"  brute-force scores : {brute}   [{t_brute * 1e3:.1f} ms]")
    print(f"  distributed scores : {eff}   [{t_eff * 1e3:.1f} ms]   == brute ✓")

    # --- infeasible size: distributed only ---------------------------------
    n, m = 40, 8
    test, data = random_dataset(n, m, seed=7)
    (combined, peak), t = _timed(lambda: distributed_supracontexts(test, data))
    scores, _ = _timed(lambda: efficient_scores(test, data))
    distinct = sum(1 for mem in combined if mem != 0)
    Z = sum(scores.values())
    print(f"\nn={n} features, m={m} exemplars   (2^n = {2 ** n:,} supracontexts)")
    print(f"  brute force        : infeasible (would enumerate {2 ** n:,} supracontexts)")
    print(f"  distributed scores : {scores}   "
          + ", ".join(f"{o}={scores[o] / Z:.4f}" for o in sorted(scores)))
    print(f"  distinct supracontexts materialised : {distinct}   "
          f"(bound 2^#exemplars = {2 ** m})")
    print(f"  peak table size                     : {peak}")
    print(f"  wall-clock time                     : {t * 1e3:.1f} ms")

    rng = random.Random(20260907)
    draws = 50_000
    from collections import defaultdict
    emp = defaultdict(int)
    for _ in range(draws):
        emp[efficient_sample(scores, rng)] += 1
    print(f"  sampled predictions ({draws:,} draws) : "
          + ", ".join(f"{o}={emp[o] / draws:.4f}" for o in sorted(scores)))
    print("\nThe distributed lattice scored a 2^40-supracontext problem exactly, "
          "in milliseconds ✓")


if __name__ == "__main__":
    main()
