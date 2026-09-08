# Biologically-plausible exact sampling of AM predictions

A classical counterpart to the quantum demo in `../qam/`: three exact,
non-Monte-Carlo samplers that each draw one outcome with exactly the Analogical
Modeling probability, plus a written treatment of why none of them (nor any
classical algorithm) can be *efficient* on every dataset.

## Run

```bash
cd sampling
python3 bio_samplers.py      # the samplers + a small efficiency demo
python3 scaling_demo.py      # exact scoring of a 2^40-supracontext problem in ms
```

Expected (toy dataset, AM prediction A : B = 6 : 1):

```
classical AM target : A=0.8571, B=0.1429
gumbel_wta          : A≈0.857, B≈0.143
associative_recall  : A≈0.857, B≈0.143
sequential_marginal : A≈0.857, B≈0.143
All three exact samplers reproduce classical AM ✓
```

Each sampler is **exact per draw** (its single-draw law equals AM); the many
draws in `main` only *display* that, they are not part of the algorithm.

## The three mechanisms

| sampler | mechanism | brain analogue |
|---|---|---|
| `gumbel_wta` | add i.i.d. Gumbel noise to each option's log-weight, take the argmax | winner-take-all + noise (single-shot, feed-forward) |
| `associative_recall` | draw one of the Σ size² homogeneous pointers uniformly; return its outcome | one content-addressable recall over stored exemplars (Skousen's "one-pointer" rule; the squared-count rule falls out of pairing) |
| `sequential_marginal` | decide feature-by-feature via O(n) marginal weight ratios; never forms any per-outcome probability | hierarchical/streaming stochastic decision |
| `efficient_sample` | compute exact scores via the **distributed lattice** (product + merge), then draw | the "lattice-filling" path made efficient |

`sequential_marginal` is the one that literally answers the original question —
it produces a correct sample *without computing the probability of every
outcome* — and it is exactly the self-reduction that Jerrum–Valiant–Vazirani
turn into an approximate counter. The three pedagogical samplers enumerate every
homogeneous supracontext (up to `2^n`); `efficient_sample` does not.

## The efficient path (exploiting the product structure)

`efficient_scores` computes the exact AM scores with cost governed by the number
of **distinct** supracontexts `N`, not by `2^n`, using the product decomposition
proved in the Lean development (`AM/Distributed.lean`: `σ_union`, `mult_factor`,
`card_supracontexts_le_pow_D`):

* features are split into small blocks; each block's `2^{block}` sub-supracontexts
  are enumerated once;
* blocks are combined by intersecting member-sets and **multiplying** their
  counts, **merging** identical member-sets as it goes — so the lattice is never
  expanded to `2^n`.

The demo's second half shows this on 12 features with 4 exemplars:

```
full lattice size 2^n    : 4,096
distinct supracontexts N : 6      (bound 2^#exemplars = 16)
peak table materialised  : 7      → the lattice was never expanded to 2^n
distributed == brute     : True ✓
```

This is efficient exactly on the favourable (low-`N`) data of blueprint
Chapter 7 — few exemplars, or highly structured features — and degrades to `2^n`
only on the adversarial `exists_no_savings` inputs. Note the honest trade-off
predicted by JVV: `efficient_sample` *does* compute the (small) set of distinct
supracontexts and all outcome scores; `sequential_marginal` avoids the full
distribution but pays per-marginal. You cannot have both cheap *and*
distribution-free in the worst case (`JVV.md`).

## Why efficiency is dataset-gated (the wall)

Each sampler is exact, but the weights/marginals it needs are sums over the `2^n`
lattice. On **favourable** data (small concept count `N`, the regime of blueprint
Chapter 7) these are cheap and the samplers are fast and genuinely brain-like. On
**adversarial** data (`exists_no_savings`, `N = 2^n`) there is no shortcut.

`JVV.md` proves this is not an accident of these particular samplers: an
efficient exact/near-uniform AM sampler would yield an FPRAS for the AM score,
which counts the *homogeneous* supracontexts — the inapproximable
`#IS`-complement of an (easy) union of subcubes. So no efficient exact AM sampler
exists on all datasets unless `NP = RP`. Read `JVV.md` for the full argument,
including why *homogeneity* is precisely the step onto the hard side.
