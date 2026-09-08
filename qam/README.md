# Quantum Analogical Modeling — reference implementation

A small, runnable Qiskit demo of **Quantum Analogical Modeling (QAM)**, the
quantum reformulation of Analogical Modeling (AM) due to R. Skousen. It samples
a predicted outcome with AM's exact probabilities, and a test asserts the
circuit's Born-rule distribution equals a classical AM baseline.

This is the *essential / pedagogical* version: it isolates the three ideas that
make QAM work and maps each to a few lines of circuit. It is **not** a scalable
implementation (see *Honest simplifications* below).

## Run

```bash
cd qam
python3 -m venv .venv && . .venv/bin/activate
pip install -r requirements.txt
python qam_demo.py
```

Expected output (toy dataset, classical AM prediction A : B = 6 : 1):

```
classical AM probs  : A=0.8571, B=0.1429
QAM (Born rule)     : A=0.8571, B=0.1429
MATCH ✓  QAM's Born-rule squaring reproduces classical AM.
sampled predictions : A≈0.85, B≈0.15
```

## The three quantum ideas (and where they live in the code)

1. **Superposition over supracontexts** — `qc.h(label)`. `n` Hadamards put the
   `n` context-label qubits into a uniform superposition of all `2^n`
   supracontexts at once. Everything else is applied *once*, to the whole
   superposition. This is the "lattice filling in parallel" that classically
   costs `O(2^n)`, and it is the only strictly-quantum step.

2. **A homogeneity oracle that zeroes heterogeneous supracontexts** — the
   controlled `RYGate` leaves the `keep` ancilla at `|0>` for any supracontext
   that is not homogeneous, so post-selection on `keep=1` discards it. (In
   Skousen's full construction, a heterogeneous pointer drives the
   supracontext's amplitude to zero.)

3. **The Born rule gives AM's squared-count rule for free** — we set the `keep`
   amplitude of a homogeneous supracontext of size `s` to `sin(θ/2) = s/s_max`,
   so `P(keep=1 | G) = (s/s_max)²`. Measurement probability ∝ `s²` is exactly
   AM's quadratic pointer rule. Skousen's disagreement measure `Q = 1 − Σ pᵢ²`
   was chosen precisely because squaring "parallels the amplitude→probability
   squaring of quantum mechanics."

The final measurement **samples** a prediction with AM's probabilities.

## Relation to the #P-hardness proof in this repository

The Lean development proves that computing the **exact** AM score is `#P`-hard.
QAM does **not** contradict this: it *samples* a prediction, it does not compute
the exact score. Sampling is strictly weaker than exact counting — quantum
machines routinely sample from distributions whose exact probabilities are
`#P`-hard (this is the basis of boson-sampling "quantum supremacy"). Reading the
exact counts back out of this circuit would still need exponentially many
measurements, which is where the `#P`-hardness reasserts itself.

## Honest simplifications

* **Deterministic homogeneity.** A supracontext is "kept" iff it is non-empty
  and all its exemplars share one outcome. Full AM homogeneity is the weaker
  "no heterogeneous pointer" condition; the deterministic case is a clean,
  faithful special case that both the classical and quantum sides use
  *identically*, so the match is meaningful.
* **Precomputed oracle.** Which supracontexts are homogeneous — and their size
  and outcome — is computed classically to keep the circuit readable. A scalable
  QAM computes homogeneity *reversibly in-circuit* from the data (Skousen's
  `V²/W²/P²/H²` arrays and a reversible `ONES` scan), which is what makes the
  superposition do the `2^n` work. That faithful version is deliberately out of
  scope here.
* **Post-selection, not amplitude amplification.** We post-select `keep=1`
  (success probability ≈ 0.22 on the toy set). A real QAM would use amplitude
  amplification (Grover) to boost the kept subspace; the exact statevector
  distribution is unaffected.

## Does it need error-corrected qubits?

The papers assume idealized, perfect qubits. The scalable construction is
Toffoli-heavy and deep over `O(m²)` ancillas (`m` = number of exemplars) plus
`n` label qubits, so for any real dataset it would need **fault-tolerant,
error-corrected qubits** — it is not NISQ-friendly. For this small *simulated*
demo, no error correction is needed: exact statevector simulation on a classical
computer handles it.

## References

* R. Skousen, *Quantum Analogical Modeling with Homogeneous Pointers* (2010),
  arXiv:1006.3308.
* R. Skousen, *Quantum Analogical Modeling: A General Quantum Computing
  Algorithm for Predicting Language Behavior* (2005), arXiv:quant-ph/0510146.
* The `#P`-hardness of exact AM scoring: this repository's Lean development and
  `blueprint/` (Chapter 5), with the average-case savings in Chapter 7.
