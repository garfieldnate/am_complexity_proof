# Why exact AM sampling hits the same wall — a Jerrum–Valiant–Vazirani treatment

**Claim.** There is no efficient classical algorithm that, on *every* dataset,
draws an outcome with exactly (or even approximately) the Analogical Modeling
probability — unless `NP = RP`. This holds for any mechanism, biological or not,
and it is the *same* worst-case wall as this repository's `#P`-hardness proof and
its `exists_no_savings` corner. What follows makes that precise, and along the
way isolates *why* AM is hard: the restriction to **homogeneous** supracontexts
is exactly what moves the problem from the easy (approximable) side of the
counting world to the hard (inapproximable) side.

Throughout, "sampler" means a randomized algorithm whose single output is
distributed as (or close to) the target — no chain, no burn-in, no rejection
loop, no averaging. That is stronger than Monte-Carlo estimation, so the barrier
below applies to it *a fortiori*.

## 1. Two tasks: counting vs. sampling

Fix a test item and database. AM assigns each outcome `o` a score
`score(o) = Σ_x c_x · [θ(x) has outcome o]`, and predicts `o` with probability
`score(o) / Σ score`. The scores are sums over the `2^n` supracontext lattice;
computing them exactly is `#P`-hard (the Lean development). The question is
whether one can *sample* a prediction without paying for the scores.

The two tasks are, in general, different in difficulty — but for **self-reducible**
problems they are tightly linked, which is the content of the JVV theorem.

## 2. The Jerrum–Valiant–Vazirani theorem

> **JVV (1986).** For a self-reducible relation, a fully-polynomial almost-uniform
> sampler (FPAUS) exists **iff** a fully-polynomial randomized approximation
> scheme (FPRAS) for the corresponding count exists. The two are
> polynomial-time interreducible.

*Self-reducible* means a solution can be built one coordinate at a time, and
after fixing a coordinate the residual problem is another instance of the same
type. Both directions are constructive:

- **Counting ⟹ sampling.** Build the object coordinate by coordinate; at each
  step set the branch bias to the ratio of (approximate) counts of the two
  sub-instances. The product of the biases telescopes to the object's
  probability. (This is exactly the `sequential_marginal` sampler in
  `bio_samplers.py`, run with *approximate* marginals.)
- **Sampling ⟹ counting.** At each self-reduction step, *estimate* the ratio
  count(child)/count(parent) by drawing samples and seeing what fraction land in
  the child. Multiply the reciprocal ratios down one path; the result is the
  count. Near-uniformity of the sampler makes each estimate accurate.

The direction that bites here is the second: **an efficient sampler yields an
efficient approximate counter.**

## 3. AM is self-reducible

The object AM samples over is the **analogical set** — the homogeneous
supracontexts, i.e. (in the hardness encoding) the subsets `p ⊆ x_A` that avoid
every `Sᵢ`. Fixing whether a fixed element `j` lies in `p` splits this set into
two smaller instances of the same "avoid-every-`Sᵢ`" form on `n−1` elements. So
the analogical set is self-reducible on the elements, and JVV applies directly:

> An efficient (near-)uniform sampler over homogeneous supracontexts ⟹ an FPRAS
> for their count `c_{x_A}` = the AM score.

## 4. The punchline: homogeneity is the inapproximable side

Is the AM score approximable? Here the structure is beautiful, and it turns on a
subtraction that the complementary-counting proofs make explicit:

`c_{x_A} = 2ⁿ − |⋃ᵢ ℘(Sᵢ)|`   (Lean: `c_xA_counting`, `exact_AM_scoring_is_hard`).

- **The heterogeneous side, `|⋃ᵢ ℘(Sᵢ)|`, is EASY.** Each `℘(Sᵢ) = {T : T ⊆ Sᵢ}`
  is a subcube (the assignments that are `0` off `Sᵢ`), so the union is a **union
  of subcubes** — equivalently a **monotone DNF**. Karp–Luby–Madras (1989) give
  an FPRAS for DNF counting *and* near-uniform sampling of a covered point. So
  drawing a *heterogeneous* ("thrown-away") supracontext is efficient.

- **The homogeneous side, `c_{x_A}`, is HARD.** It is the *complement*
  `2ⁿ − (union of subcubes)` = `|{T : ∀i, T ⊄ Sᵢ}|`. With the vertex-cover
  encoding this is exactly the number of vertex covers, and `#VC = #IS` (via
  `T ↔ V∖T`). Counting independent sets has **no FPRAS unless `NP = RP`**
  (Dyer–Frieze–Jerrum 2002; sharpened to the exact bounded-degree threshold by
  Sly 2010). Because the reduction makes the AM score *equal* a `#IS` value by a
  poly-time instance map (no lossy step in the transfer), an FPRAS for the AM
  score would be an FPRAS for `#IS`.

So the two sides of `2ⁿ = (homogeneous) + (heterogeneous)` sit on *opposite*
sides of the approximation-complexity divide. Subtracting an approximable count
from `2ⁿ` need not stay approximable — and here it doesn't. **AM's defining move,
keeping only homogeneous supracontexts, is precisely the step onto the
inapproximable side.** Naïve "count all `2ⁿ` supracontexts" is trivial; "count
the *homogeneous* ones" is `#IS`-hard.

## 5. Conclusion, and the tie to the rest of the repository

Chaining §3–§4:

> An efficient exact (or near-uniform) sampler for AM predictions on all datasets
> ⟹ FPAUS over the analogical set ⟹ (JVV) FPRAS for the AM score ⟹ FPRAS for
> `#IS` ⟹ `NP = RP`.

Hence no such sampler exists unless `NP = RP`. Biology gets no exemption: a
winner-take-all circuit, an associative recall, or a self-reducible cascade
(`bio_samplers.py`) is exact and single-shot, but its *efficiency* is gated by
the same dataset structure the formalization isolates —

- **favourable data** (small concept count `N`, the regime of Chapter 7's
  savings): the weights/marginals these samplers need are cheap, and exact
  sampling is fast and genuinely brain-like;
- **adversarial data** (`exists_no_savings`, `N = 2ⁿ`): no shortcut exists, for
  the same reason exact scoring is `#P`-hard.

This is the honest reconciliation with the quantum story: QAM's Born rule embeds
the hard state directly and *samples* it, which is why it does not contradict
`#P`-hardness (§ `qam/README.md`); a classical sampler must instead *construct*
that state, and JVV says it cannot do so efficiently in the worst case. Sampling
is easier than exact counting — but for AM it is exactly as hard as *approximate*
counting, and approximate counting of the homogeneous set is where the wall is.

## References

- M. Jerrum, L. Valiant, V. Vazirani, *Random generation of combinatorial
  structures from a uniform distribution*, Theoret. Comput. Sci. 43 (1986).
- R. Karp, M. Luby, N. Madras, *Monte-Carlo approximation algorithms for
  enumeration problems*, J. Algorithms 10 (1989) — FPRAS for DNF / union counting.
- M. Dyer, A. Frieze, M. Jerrum, *On counting independent sets in sparse graphs*,
  SIAM J. Comput. 31 (2002) — inapproximability of `#IS`.
- A. Sly, *Computational transition at the uniqueness threshold*, FOCS 2010 —
  the sharp `#IS` inapproximability threshold.
- C. Maddison, D. Tarlow, T. Minka, *A\* Sampling*, NeurIPS 2014 — exact,
  non-iterative sampling via Gumbel perturbation + search (the `gumbel_wta` idea
  lifted to structured spaces).
