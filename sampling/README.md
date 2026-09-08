# Biologically-plausible exact sampling of AM predictions

A classical counterpart to the quantum demo in `../qam/`: three exact,
non-Monte-Carlo samplers that each draw one outcome with exactly the Analogical
Modeling probability, plus a written treatment of why none of them (nor any
classical algorithm) can be *efficient* on every dataset.

## Run

```bash
cd sampling
python3 bio_samplers.py     # pure standard library, no dependencies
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

`sequential_marginal` is the one that literally answers the original question —
it produces a correct sample *without computing the probability of every
outcome* — and it is exactly the self-reduction that Jerrum–Valiant–Vazirani
turn into an approximate counter.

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
